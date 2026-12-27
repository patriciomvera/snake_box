import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s23753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318682636312) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 136353804124246) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 801722100888010760) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896951) (lf 8117450195821876772914) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624254603) (lf 119859854393420) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 1117015860944175200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 712729) (lf 7231790286609372577804) (lf 712729) (lf 712729)) (node (lf 2105591) (lf 8707773037675025088580) (lf 2105591) (lf 2105591))) (node (node (lf 10268876947) (lf 92369177608216) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 909832138022010900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 6567779561946705330196) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 105015709433912) (lf 12685107357) (lf 12685107357)) (node (lf 15638257833) (lf 7453286336677250744356) (lf 15638257833) (lf 15638257833)) (lf 3178857))) (node (node (node (lf 1204363) (lf 878301994170105896) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 8265006131814288850990) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893165199) (lf 90167738400776) (lf 13893165199) (lf 13893165199)) (node (lf 136905775456441) (lf 1044932977870307378) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 702640716170477700) (lf 119859854573658) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362461225) (lf 122608834625544) (lf 4362461225) (lf 4362461225)) (node (lf 121510733373595) (lf 8560036924712169029644) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 8560235114981610897478) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 10201464856) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 891817740586237988) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 7231925398996240449556) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 8117414157133615890572) (lf 138549740404776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 107764958265412) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 846766897684250660) (lf 16846250187) (lf 16846250187)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 14631329882) (lf 11074117765) (lf 11074117765)) (node (lf 7046766631) (lf 9150548936441364922432) (lf 7046766631) (lf 7046766631)) (node (lf 761939) (lf 882806686598234120) (lf 761939) (lf 761939)) (node (lf 16846315739) (lf 909828287583830072) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 95667175669776) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 860288693293219852) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 7453331359479384997900) (lf 8389402717) (lf 8389402717)) (lf 3187075)) (node (node (lf 828750302635278484) (lf 8265069170114444247064) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288604825) (lf 105014501474342) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638241477) (lf 8707709960891962720276) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 1564823) (lf 138550143057966) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1044957722653294666) (lf 1663171) (lf 1663171)) (node (lf 138554371817700) (lf 7231925408891845099558) (lf 138554371817700) (lf 138554371817700)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 981891932828155950) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 1117015860944044108) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852499013) (lf 1044942872669356040) (lf 7852499013) (lf 7852499013)) (node (lf 139105067180221) (lf 8117477222917199183932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570453523) (lf 7084369458605781860368) (lf 5570453523) (lf 5570453523)) (node (lf 101167016476820) (lf 860278798225293332) (lf 101167016476820) (lf 101167016476820)) (node (lf 138553297944732) (lf 891789699818504204) (lf 138553297944732) (lf 138553297944732)) (lf 3227925)) (node (node (lf 12550627475) (lf 100066027552796) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 1004410480989077554) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 8560235087493820203028) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 10805813401) (lf 119859653066816) (lf 10805813401) (lf 10805813401)) (node (lf 1908933) (lf 1062977070374420584) (lf 1908933) (lf 1908933)) (node (lf 7986913395) (lf 8560181056392919564330) (lf 7986913395) (lf 7986913395)) (lf 878287699444989976)))) (node (node (node (node (lf 90119) (lf 878301993364799516) (lf 90119) (lf 90119)) (node (lf 1315106069458231330) (lf 136354475212896) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59929625468941) (lf 945837291111350280) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130775) (lf 7453376416366379712562) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 138546787221539) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 105012755791880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 991329) (lf 666609718449569804) (lf 991329) (lf 991329)) (node (lf 2056439) (lf 8707809066472044118084) (lf 2056439) (lf 2056439))) (node (node (lf 10268876933) (lf 7600815246673852039192) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 1004423673115541524) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8707601874500905631764) (lf 1892581) (lf 1892581)) (lf 3244331)) (node (node (lf 88521223348365) (lf 9298275991627431346204) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 1062972120223285308) (lf 16980123837) (lf 16980123837)) (node (lf 16712016041) (lf 801730901410463780) (lf 16712016041) (lf 16712016041)) (lf 3309929))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9150548926545760272430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101190289) (lf 1062940778772611080) (lf 15101190289) (lf 15101190289)) (node (lf 140754200477880) (lf 846777892800528440) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85771370446980) (lf 1117015865977405536) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 120959097602056) (lf 7583834159) (lf 7583834159)) (node (lf 9224371956933029609626) (lf 7231925394598193938444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034785) (lf 8560235117180634153034) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 7895990173451506008088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 945860936114782244) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876069) (lf 8117369114535909539860) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 188431) (lf 8265069178910537269288) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 945864786217418822) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930667) (lf 8707745998485074772004) (lf 68727060930667) (lf 68727060930667)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 917571) (lf 13221798021) (lf 13221798021)) (node (lf 3825541157) (lf 9298276011418640646208) (lf 3825541157) (lf 3825541157)) (node (lf 6241804357) (lf 1062950674377408520) (lf 6241804357) (lf 6241804357)) (node (lf 16846119099) (lf 1044936276405190712) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973577) (lf 9664299024) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 909832137485139980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 846753703544717324) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)) (node (node (lf 101165808427158) (lf 963853890657894424) (lf 101165808427158) (lf 101165808427158)) (node (lf 9150449853405433495704) (lf 860290894329774122) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15369543845) (lf 8117450179329202356244) (lf 15369543845) (lf 15369543845)) (lf 3162439)) (node (node (lf 8191210140627507527822) (lf 12214730806) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 122609103437898) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584210991) (lf 8707691956389057855526) (lf 7584210991) (lf 7584210991)) (lf 10939924496))) (node (node (node (lf 9740061023700435124228) (lf 878307492667850806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580068) (lf 963883577471844430) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 945866977925742600) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 945859283626115132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 9150449830861283524624) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1004396185324437524) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 8707773006888699510796) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 990896933328093234) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 8707854076080038838292) (lf 15503777959) (lf 15503777959)) (lf 3375457)) (node (node (lf 10805780625) (lf 138551351017536) (lf 10805780625) (lf 10805780625)) (node (lf 58829174317131) (lf 129757338304620) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255332403) (lf 8707809052178392956970) (lf 8255332403) (lf 8255332403)) (lf 878301993096364056)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 11342749829) (lf 138555109113976) (lf 11342749829) (lf 11342749829)) (node (lf 1695823) (lf 747687700647411720) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 8560199075189475590194) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 1117005970372755534) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 90166329114632) (lf 7449468971) (lf 7449468971)) (node (lf 51133398278219) (lf 7231862344203410636812) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 990899677946413124) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 95667712540696) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 105013293514772) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 747678909788897300) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 103914386137229) (lf 105564391079976) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 909834889686761540) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 7453313358275015016484) (lf 7315742763) (lf 7315742763)) (lf 3260781))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 864791191529979958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 1044928579017981960) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 8117450199120411656248) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 83572547584016) (lf 5301739535) (lf 5301739535)) (node (lf 7583637521) (lf 129755190755336) (lf 7583637521) (lf 7583637521)) (node (lf 53332555817037) (lf 7231952416195958210572) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657838145) (lf 8707854105766852788298) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677893641) (lf 8265006119719660945432) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297257) (lf 1062939679261450276) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258149) (lf 7231952420594004721684) (lf 7047258149) (lf 7047258149)) (lf 3277117)) (node (node (lf 1319055) (lf 9298167911833444024360) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 1044957722384859206) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314408036) (lf 8560199067492894195748) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 117655261069388) (lf 57728185999397) (lf 57728185999397)) (node (lf 5570600981) (lf 909830483788398600) (lf 5570600981) (lf 5570600981)) (node (lf 70926889558077) (lf 7748515319844572790844) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10035172900632860393480) (lf 123154966773776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685041813) (lf 1044912086343737356) (lf 12685041813) (lf 12685041813)) (node (lf 139103322218715) (lf 8117450174931155845132) (lf 139103322218715) (lf 139103322218715)) (lf 3326217)) (node (node (lf 3959660571) (lf 9298140881439586730008) (lf 3959660571) (lf 3959660571)) (node (lf 33539064422427) (lf 909832139498405930) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986815079) (lf 8560181044298291658772) (lf 7986815079) (lf 7986815079)) (lf 3391821)) (node (node (lf 4362346525) (lf 12482871354) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1062972121699680338) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 8560280133385698639910) (lf 16040911023) (lf 16040911023)) (lf 878307490117713936))) (node (node (node (lf 1138699) (lf 1116999922186387510) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9150566962934502342742) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 111058459639816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606779068) (lf 1044938475428446268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013756563) (lf 1008885488885170192) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1004400583371014164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 945832895347048460) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 51129237020685) (lf 136349911810076) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 105015306780722) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500754985) (lf 1062930883705405460) (lf 66527500754985) (lf 66527500754985)) (lf 3490145)) (node (node (lf 15100813457) (lf 16643981388) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 882782497342062600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315731) (lf 1062942978333311018) (lf 16846315731) (lf 16846315731)) (lf 107212584878104)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 819750797209681966) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 909817289648668680) (lf 13893198023) (lf 13893198023)) (node (lf 8121131113) (lf 945853786067976242) (lf 8121131113) (lf 8121131113))) (node (node (lf 9887797112474035109892) (lf 117660831318102) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 105015708942344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 8117306059743079727116) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 8560199086184591867974) (lf 1958079) (lf 1958079))) (node (node (lf 10268893319) (lf 10201169944) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 860285396368900132) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 8560054943508725055508) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 6936696433977169445004) (lf 119858042454056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 1004423676336767044) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 7231970443788607258660) (lf 16846266603) (lf 16846266603)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 1597516) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9298167921729048674362) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380672499858) (lf 945853783786012680) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 8707755016679445807160) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 1004384090159480844) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 8707691942095406694412) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 990907374527807570) (lf 17249018081) (lf 17249018081))) (node (node (lf 3825410057) (lf 1008889885857775640) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 1004418176765280294) (lf 16711688377) (lf 16711688377)) (node (lf 7852564549) (lf 7231970434992514236436) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1269903) (lf 11677564974) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1004418179181199434) (lf 614467) (lf 614467)) (node (lf 13429788193594314358860) (lf 8560280132286187012132) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 878301994572759086) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 119854284357708) (lf 7046766601) (lf 7046766601)) (node (lf 761877) (lf 103361878130696) (lf 761877) (lf 761877)) (node (lf 68726792364093) (lf 882808888842813500) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1204243) (lf 6715398548333900709904) (lf 1204243) (lf 1204243)) (node (lf 12416491669) (lf 122604942688268) (lf 12416491669) (lf 12416491669)) (node (lf 138553499295962) (lf 7453376395475658784780) (lf 138553499295962) (lf 138553499295962)) (lf 3326221)) (node (node (lf 10537361555) (lf 1116976278525575192) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 105014769909802) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 8560199058696801173524) (lf 6912794663) (lf 6912794663)) (lf 3457359)) (node (node (lf 6509830169) (lf 138550948364346) (lf 6509830169) (lf 6509830169)) (node (lf 14430036103) (lf 1062970471157170268) (lf 14430036103) (lf 14430036103)) (node (lf 7584194665) (lf 801734199945347114) (lf 7584194665) (lf 7584194665)) (lf 981891930814890000))) (node (node (node (lf 5033517067) (lf 107215269527616) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 1117010363386036310) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553853078) (lf 1062977062656868360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 891820486144081988) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 882810540257738772) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821469) (lf 8707908114877520871436) (lf 17248821469) (lf 17248821469)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 9150449837458353291292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1423205656064114716) (lf 891817741928415288) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13282196226605860044840) (lf 747687705881919524) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195235)) (node (node (lf 352291) (lf 138552290541646) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 1044912086343319560) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389599349) (lf 846774594265645106) (lf 8389599349) (lf 8389599349)) (lf 981891931351760920))))) (node (node (node (node (node (lf 90117) (lf 878294296783290396) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 138552827412566) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 828743699054886920) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986798647) (lf 8560172053591711318066) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476787339) (lf 123158389325900) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 1135030259722092640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120967255) (lf 7453151215494289850380) (lf 8120967255) (lf 8120967255)) (node (lf 2105583) (lf 909834884653596740) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 6715371531134182948888) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1004413777510744084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 6789140490831622602772) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 121506572230805) (lf 7896134290838605381660) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 882810542942093372) (lf 16980091067) (lf 16980091067)) (node (lf 16712016101) (lf 7748434241857140441124) (lf 16712016101) (lf 16712016101)) (lf 3211625))) (node (node (node (lf 1597579) (lf 963877533915988008) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 9150449847353957941294) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 828753594659684360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956185273) (lf 1062947376379822130) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 702640716170477700) (lf 1117012567442522202) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154452497) (lf 111063492804616) (lf 3154452497) (lf 3154452497)) (node (lf 138003407855819) (lf 7305676342096147333132) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 8560280150977884684358) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 136349643374616) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 1004411579561197604) (lf 12416639145) (lf 12416639145)) (node (lf 1990819) (lf 7305712375291212873748) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 270363) (lf 8264961092519480180776) (lf 270363) (lf 270363)) (node (lf 4362575929) (lf 122608700784708) (lf 4362575929) (lf 4362575929)) (node (lf 16846250155) (lf 7453367401470543560740) (lf 16846250155) (lf 16846250155)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 1008911877164236864) (lf 31338833174537) (lf 31338833174537)) (node (lf 680005) (lf 909828284765110280) (lf 680005) (lf 680005)) (node (lf 16846315707) (lf 8560280143281303289912) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 882810539720867852) (lf 16308953267) (lf 16308953267)) (node (lf 6510321693) (lf 7748479264659274694668) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 87971199107220) (lf 9150512885654113337368) (lf 87971199107220) (lf 87971199107220)) (node (lf 136902151184553) (lf 122606687518758) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638241445) (lf 846758101591228436) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 1826967) (lf 105565330604086) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 1062960575552520266) (lf 1728707) (lf 1728707)) (node (lf 16913375460) (lf 801732000922091558) (lf 16913375460) (lf 16913375460)) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 1008913530592428078) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 138546787516492) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241689621) (lf 1062957271447273480) (lf 6241689621) (lf 6241689621)) (node (lf 139105067049149) (lf 8560199080687033729084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 82814444134824463330082835) (lf 819734304535265296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103366039732372) (lf 1004393986301149204) (lf 103366039732372) (lf 103366039732372)) (node (lf 138553499295900) (lf 7748542315054057996300) (lf 138553499295900) (lf 138553499295900)) (lf 3490073)) (node (node (lf 14698111123) (lf 102265050841116) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 891817741525762098) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 8707809040083765051412) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 10805813393) (lf 123158187999296) (lf 10805813393) (lf 10805813393)) (node (lf 15570878660) (lf 127556167565416) (lf 15570878660) (lf 15570878660)) (node (lf 7852679251) (lf 8707755008982864412714) (lf 7852679251) (lf 7852679251)) (lf 878294296514854936)))) (node (node (node (node (lf 155659) (lf 878304192388087836) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 138553498501216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124496039062568972) (lf 1044916484389896200) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130743) (lf 7748524321546269409330) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 138551552344140) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 105013292728328) (lf 1433647) (lf 1433647)) (node (lf 794649) (lf 6125057699778824273932) (lf 794649) (lf 794649)) (node (lf 2056431) (lf 945863681672626244) (lf 2056431) (lf 2056431))) (node (node (lf 10537312389) (lf 7895963151853741735960) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 1044940126843371540) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 738671710534139924) (lf 1925349) (lf 1925349)) (lf 3260715)) (node (node (lf 121506840682645) (lf 95668786282536) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472861) (lf 105015977869372) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117020816129425576) (lf 6936804524210208047140) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342697))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1008901981559586862) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1843345) (lf 91267250044936) (lf 1843345) (lf 1843345)) (node (lf 136905708339384) (lf 7305793459875714990136) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85771571798148) (lf 1135030264486920288) (lf 85771571798148) (lf 85771571798148)) (node (lf 7583686673) (lf 122610311200776) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956382669815962) (lf 8560090967907697573900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 8707809069770579001418) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 8264925054926368129048) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 990896932388569124) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 8560090972305744085012) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 8265105207707556298792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 1004418178912763974) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129722712141) (lf 882795694703280164) (lf 62129722712141) (lf 62129722712141)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1597552) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 963883575726948428) (lf 2751766537) (lf 2751766537)) (node (lf 7852499027) (lf 101162854842376) (lf 7852499027) (lf 7852499027)) (node (lf 2072701) (lf 1062950674914705464) (lf 2072701) (lf 2072701))) (node (node (lf 18143082815497) (lf 113259361976336) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416606373) (lf 945860934504169484) (lf 12416606373) (lf 12416606373)) (node (lf 6241755165) (lf 7305793435686459179020) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 101165808427156) (lf 9150548914451132366872) (lf 101165808427156) (lf 101165808427156)) (node (lf 1531963) (lf 882810541734133802) (lf 1531963) (lf 1531963)) (node (lf 1062977070777794724) (lf 8560172037099036901396) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 990907379560972370) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 828753598686363686) (lf 7449927727) (lf 7449927727)) (lf 13087408144))) (node (node (node (lf 9740061028098481635332) (lf 107214598144054) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 9298276019115222040654) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839151175) (lf 990902974870536200) (lf 5839151175) (lf 5839151175)) (node (lf 139104127525053) (lf 8560280145480326545468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 963849492611383312) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 801722101760671764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 909804098328018956) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1044940128856637490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 990873289667346452) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 12953329817) (lf 14362001484) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233316286277107722) (lf 765688905285599240) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 8707854088174666743850) (lf 7718199347) (lf 7718199347)) (lf 878304192119652376)))) (node (node (node (node (lf 1138821) (lf 107212853608476) (lf 1138821) (lf 1138821)) (node (lf 15369314469) (lf 7084369475098456277038) (lf 15369314469) (lf 15369314469)) (node (lf 12322920488879339946054) (lf 828752495148040200) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577650871) (lf 909824989048946738) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 1135020368882270286) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 122606686879752) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626072629275) (lf 7305649320498383061004) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023647) (lf 8707908145663846449220) (lf 2023647) (lf 2023647))) (node (node (lf 5838659603) (lf 100065759117336) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136297) (lf 122605479559188) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 6567806583544469602324) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 121506572181645) (lf 11274911784) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 1004413780731969604) (lf 516155) (lf 516155)) (node (lf 8255266859) (lf 8560118002699601379364) (lf 8255266859) (lf 8255266859)) (lf 3309933))) (node (node (node (lf 1409392645) (lf 12885450816) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 9298023804341949300790) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 1062942977795899400) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 8560172056890246201400) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 7895891089861657165840) (lf 5301985295) (lf 5301985295)) (node (lf 7583834129) (lf 129757338238984) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057755) (lf 7453313345080875483148) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050873) (lf 8707908148962381332554) (lf 17249050873) (lf 17249050873))) (node (node (lf 3825410069) (lf 9150449835259330035736) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297241) (lf 105014367256612) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852630117) (lf 7305739396888977145876) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 1564833) (lf 100067235512366) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 1062972120894373958) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144652) (lf 8707773020082839044132) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 1117010363385823308) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852417045) (lf 990895278289027080) (lf 7852417045) (lf 7852417045)) (node (lf 68727329366109) (lf 8117450201319434911804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956877) (lf 9664593936) (lf 9731956877) (lf 9731956877)) (node (lf 12013838485) (lf 1044940126306500620) (lf 12013838485) (lf 12013838485)) (node (lf 123709890977949) (lf 8560172032700990390284) (lf 123709890977949) (lf 123709890977949)) (lf 3178765)) (node (node (lf 6107144219) (lf 1008889886931681304) (lf 6107144219) (lf 6107144219)) (node (lf 67624059232299) (lf 1004413778987139114) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 891794097865015316) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 115461539659858) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 8707908129171172032550) (lf 16040714415) (lf 16040714415)) (lf 107212048007184))) (node (node (node (lf 2885787659) (lf 107214866579514) (lf 2885787659) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 9298140915524447191126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553951430) (lf 115456506216456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513899808129212) (lf 1062952873937961020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161240211) (lf 9150593946049359642640) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 860288693830090772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 8560280119092047478796) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 51131384569877) (lf 138548935098396) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 97864320278578) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 6789149506826970382372) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 15101075617) (lf 16912449612) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173196812426) (lf 909804095508938760) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 7231952437086679138354) (lf 16846315699) (lf 16846315699)) (lf 927848735823216664)))) (node (node (node (node (lf 1138823) (lf 11275624488) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 9297978763947629002798) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714443) (lf 990882084149297160) (lf 16040714443) (lf 16040714443)) (node (lf 66528306077753) (lf 8560280139982768406578) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797112474236461060) (lf 1117010368419266646) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 107764957872136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 8560027917512914272268) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 8707773038774536716358) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 113259898847256) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 860288694903832612) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 8707628896098669903892) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 8117414157133615939732) (lf 123156577386536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 1044957722250641476) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 7453331372673524531236) (lf 15906726091) (lf 15906726091)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 13826023502) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 9298276008120105762874) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089988771729391762) (lf 990889780730806280) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 8117477220718175928376) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 756683907336044560) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 860277698176778252) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605901) (lf 828739305035202572) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018049) (lf 1062964968565866578) (lf 17249018049) (lf 17249018049))) (node (node (lf 84626873552489231146975240) (lf 1116976278525280280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 1004423674323501094) (lf 12416524441) (lf 12416524441)) (node (lf 7852564517) (lf 7305757411287486660628) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 1564827) (lf 123156980039726) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 990902981514461258) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 8707908128071660404772) (lf 138554371817700) (lf 138554371817700)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 1117012562409111628) (lf 57728185999369) (lf 57728185999369)) (node (lf 958533) (lf 909834881834975240) (lf 958533) (lf 958533)) (node (lf 114852675792889672658288700) (lf 7453376421863937851452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 7895990169053459496976) (lf 3422724115) (lf 3422724115)) (node (lf 12684927125) (lf 860277698713649172) (lf 12684927125) (lf 12684927125)) (node (lf 123160135155868) (lf 8117459182130410602508) (lf 123160135155868) (lf 123160135155868)) (lf 3408145)) (node (node (lf 10537361547) (lf 92369446043676) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 860288695843356722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 8707773011286746021908) (lf 16040927463) (lf 16040927463)) (lf 3490127)) (node (node (lf 4362346513) (lf 12885524544) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1062972122370768988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8657969261) (lf 7453367404769078444074) (lf 8657969261) (lf 8657969261)) (lf 107212048302096))) (node (node (node (lf 9597722763) (lf 1116999922857476160) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 9150593986731289870426) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 127551134302216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 7748542345840383574084) (lf 1007727) (lf 1007727))) (node (node (lf 1946361877) (lf 702645109854011416) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418983) (lf 1004410478975811604) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 1044912087149379596) (lf 15101304993) (lf 15101304993)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 963856087936237596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1423205656265465884) (lf 990896933730746424) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 13282196226605860028456) (lf 8560054952304818077732) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3228003)) (node (node (lf 417827) (lf 119861129461846) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 1062926485121237000) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 7305793456577180106802) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 14630649946) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 846758097832804360) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 8707746006181656166450) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 13087146060) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 9298276029010826690656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510272537) (lf 8559955859918876213260) (lf 6510272537) (lf 6510272537)) (node (lf 2105567) (lf 8117513256112264724548) (lf 2105567) (lf 2105567))) (node (node (lf 86321931657349) (lf 6862945483724127797272) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 945860935041040404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 6936714443421567451156) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 103914386186381) (lf 8265123215508996046876) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 990896933999181884) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899561) (lf 8117369123332002562084) (lf 136904835899561) (lf 136904835899561)) (lf 3228009))) (node (node (node (lf 1597587) (lf 1116999921246863400) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 8265105211006091182126) (lf 100616656707719) (lf 100616656707719)) (node (lf 1843407) (lf 909818389160312840) (lf 1843407) (lf 1843407)) (node (lf 140754200477928) (lf 8560136028093227171896) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 79174300680324) (lf 1135026965952036954) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583686697) (lf 122609103093768) (lf 7583686697) (lf 7583686697)) (node (lf 9224371956933029675210) (lf 8560054939110678544396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 1044943972986585158) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 138548666662936) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 909832139095752740) (lf 12416639129) (lf 12416639129)) (node (lf 1597603) (lf 7453286327881157722132) (lf 1597603) (lf 1597603)) (lf 3211577)) (node (node (lf 270351) (lf 8264979106917989695528) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 909835989198389318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 8117450188125295378468) (lf 15772246187) (lf 15772246187)) (lf 3195253))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 9150593972437638709312) (lf 57728185999399) (lf 57728185999399)) (node (lf 958547) (lf 990893079265738760) (lf 958547) (lf 958547)) (node (lf 16846250203) (lf 8707854095871248138296) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 102264245534736) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824083) (lf 1004410478438940684) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057741) (lf 8560136003903971360780) (lf 68725987057741) (lf 68725987057741)) (lf 3285391)) (node (node (lf 828750302635278484) (lf 8043744270026546003992) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184537) (lf 860285396771553322) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906676933) (lf 7453367392674450538516) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 1564815) (lf 12214435894) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 1062960569982378058) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 8117396146029278461990) (lf 1957999) (lf 1957999)) (lf 878285499884830736))) (node (node (node (lf 79790579942186610048679940) (lf 107214061568046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101166412513444) (lf 1135043453861691468) (lf 101166412513444) (lf 101166412513444)) (node (lf 7852498965) (lf 107759924707336) (lf 7852498965) (lf 7852498965)) (node (lf 141304224653533) (lf 8707773033276978577468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 7896071233846752313360) (lf 10134659219) (lf 10134659219)) (node (lf 103366442385556) (lf 860280997248581652) (lf 103366442385556) (lf 103366442385556)) (node (lf 794719) (lf 8117477196528920117260) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 12550627467) (lf 105563585773596) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 909832140035276850) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 945837293393559572) (lf 16577781959) (lf 16577781959)) (lf 3539291)) (node (node (lf 12953329821) (lf 12885819456) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 127558315049064) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 8707773023381373927466) (lf 7852679219) (lf 7852679219)) (lf 10939990040)))) (node (node (node (node (lf 548875) (lf 107212853313564) (lf 548875) (lf 548875)) (node (lf 10773348921001831055364) (lf 16643981424) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285601153036) (lf 1062930883167813640) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880279) (lf 8117459203021131530290) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 1008919579315667022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 122605478772744) (lf 3154468903) (lf 3154468903)) (node (lf 991257) (lf 6789140486433576091660) (lf 991257) (lf 991257)) (node (lf 2056415) (lf 8560280149878373056580) (lf 2056415) (lf 2056415))) (node (node (lf 702645114753925252) (lf 8264898033328603856920) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 1044957719029415956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 6936723450620822208532) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 103914654638221) (lf 100066832859176) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091037) (lf 122608163913788) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 7231952429390097743908) (lf 1925227) (lf 1925227)) (lf 3178861))) (node (node (node (lf 1409359877) (lf 12483584058) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 9150593962542034059310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15034073232) (lf 882798990016725000) (lf 15034073232) (lf 15034073232)) (node (lf 1153058410315186360) (lf 7453367412465659838520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1171471) (lf 136352529055856) (lf 1171471) (lf 1171471)) (node (lf 4362412049) (lf 127556167467016) (lf 4362412049) (lf 4362412049)) (node (lf 1810525) (lf 801717707270930444) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 945866980207509578) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301641) (lf 9150368770466037219352) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184567) (lf 1004423674189283364) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 801722105317441556) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 1319067) (lf 9150548923247225389096) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 1004423676470984774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930637) (lf 7453376408669798318116) (lf 68727060930637) (lf 68727060930637)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 16643981347) (lf 1006706695) (lf 1006706695)) (node (lf 7046766629) (lf 981902372551442508) (lf 7046766629) (lf 7046766629)) (node (lf 6241804309) (lf 882808885621522440) (lf 6241804309) (lf 6241804309)) (node (lf 68727732084845) (lf 7305793462074738245692) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140957193) (lf 117657408552976) (lf 1140957193) (lf 1140957193)) (node (lf 12416606357) (lf 1004418175020449804) (lf 12416606357) (lf 12416606357)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (lf 3227913)) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 1004410480452206634) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 2214830105) (lf 138550679928886) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 1044950575089516626) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 8707745999584586399782) (lf 7449731119) (lf 7449731119)) (lf 878297594512916496))) (node (node (node (lf 9740061028098951421958) (lf 1008913531129298998) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 8265123247394833252438) (lf 127555698237606) (lf 127555698237606)) (node (lf 7986667591) (lf 1044946171204288520) (lf 7986667591) (lf 7986667591)) (node (lf 1153060609606910172) (lf 8707854098070271393852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013723795) (lf 9150548910053085855760) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 860285395295158292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 8560235083095773691916) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1062954527366152242) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642343) (lf 8707908119275567382548) (lf 66528037642343) (lf 66528037642343)) (lf 3440993)) (node (node (lf 15100813465) (lf 15033172044) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 828739301008310280) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880275) (lf 8707908131370195288106) (lf 16577880275) (lf 16577880275)) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 1116999920441557020) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 819750794793762862) (lf 15369281669) (lf 15369281669)) (node (lf 12322920488879339945998) (lf 846766893925957640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9150697582724241866934) (lf 8117513246216660074546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887797105876965343236) (lf 981902379597906006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 105014769303560) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 7453223273088327909388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 1044942873474957380) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 102264782405656) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 1004393987374891044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 7231889370199221420052) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 121508719730837) (lf 113260972589096) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 945863686705791044) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8707691955289546227748) (lf 7181262891) (lf 7181262891)) (lf 3342701))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 9150449853951027707962) (lf 2751782949) (lf 2751782949)) (node (lf 133605092909203) (lf 882803388063301640) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 8707746009480191049784) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 9150269686876188377104) (lf 9731956875) (lf 9731956875)) (node (lf 1369155863667130408) (lf 12818743304) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53332555816989) (lf 8117396131735627300876) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 1044946172009840714) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338296188937) (lf 963853888912982040) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 882810541465698342) (lf 12953526441) (lf 12953526441)) (node (lf 7315693637) (lf 8560117993903508357140) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 1826977) (lf 102266258800686) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 108864469893190) (lf 565315) (lf 565315)) (node (lf 13429788193594314408012) (lf 909817292467552292) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 1135024762163740748) (lf 3825541129) (lf 3825541129)) (node (lf 761925) (lf 1044938474622779400) (lf 761925) (lf 761925)) (node (lf 68727329366077) (lf 8560172059089269456956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805715085) (lf 136349106503696) (lf 10805715085) (lf 10805715085)) (node (lf 12685090981) (lf 1044957718492545036) (lf 12685090981) (lf 12685090981)) (node (lf 139103053766813) (lf 8707745985290935238668) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 3959644179) (lf 9150593950447406153752) (lf 3959644179) (lf 3959644179)) (node (lf 67624059232283) (lf 945860936517435434) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047274535) (lf 7748542319452104507412) (lf 7047274535) (lf 7047274535)) (lf 3408207)) (node (node (lf 2214797329) (lf 12483166266) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 122609640308818) (lf 14430101703) (lf 14430101703)) (node (lf 1076488969238724782) (lf 1062940779310055462) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 927848735286345744))) (node (node (node (lf 5033271307) (lf 963877535123947578) (lf 5033271307) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 1008923971792142422) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999917328870719638) (lf 1044956066809085960) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 7453376426261984362564) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161436819) (lf 1116971880479064080) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 1004403881905946644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 8707854071681992327180) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 51131384569869) (lf 9150422815860589019164) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 860290895269298232) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 8560036937906308562980) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539297)) (node (node (lf 303139) (lf 13825343566) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 945832893064773640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 828760195756130354) (lf 16309182643) (lf 16309182643)) (lf 963859940656201752)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9297996778346138517550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 1044925280483049480) (lf 13893197967) (lf 13893197967)) (node (lf 8121131065) (lf 990889782341763122) (lf 8121131065) (lf 8121131065))) (node (node (lf 86321394720907) (lf 1135024766928781398) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 122608700391432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 8707601870102859120652) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 909835984165224518) (lf 2105473) (lf 2105473))) (node (node (lf 14429659287) (lf 117657945423896) (lf 14429659287) (lf 14429659287)) (node (lf 66524279021593) (lf 882810541331480612) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 765693308298412052) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 11275206696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 1062957277017636932) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 8560136017098110894116) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 8265105220901695832128) (lf 3825541159) (lf 3825541159)) (node (lf 1089990970752647314) (lf 97864319909896) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 8560199078488010473528) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 7895963147455695224848) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 860280996711710732) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398229021) (lf 7231970430594467725324) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248821441) (lf 1044956067614490716) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 1134990677303197720) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622825) (lf 1044926379995160614) (lf 16711622825) (lf 16711622825)) (node (lf 6778560549) (lf 7453331363877431509012) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1826971) (lf 11677859886) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1044946177043005514) (lf 1614019) (lf 1614019)) (node (lf 15906717924) (lf 1044925281288912932) (lf 15906717924) (lf 15906717924)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 107214061273134) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 1135026961187029068) (lf 101716168335525) (lf 101716168335525)) (node (lf 565269) (lf 945863679390810120) (lf 565269) (lf 565269)) (node (lf 114852675792889672121417788) (lf 8560181066288524214332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 8264925050528321617936) (lf 5570207763) (lf 5570207763)) (node (lf 103366442500260) (lf 738671709124853780) (lf 103366442500260) (lf 103366442500260)) (node (lf 1135030266232520860) (lf 8560181039900245147660) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391763)) (node (node (lf 12550643867) (lf 8264898035527627112476) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 860290894866645042) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 909808496374530068) (lf 16577798375) (lf 16577798375)) (lf 3539279)) (node (node (lf 6509830161) (lf 113262583201856) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 120959097798748) (lf 1630405) (lf 1630405)) (node (lf 8657969257) (lf 8560172049193664806954) (lf 8657969257) (lf 8657969257)) (lf 1116999919636250640))) (node (node (node (lf 10403029131) (lf 113262784528460) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 1135026961187209306) (lf 129205167055019) (lf 129205167055019)) (node (lf 794711) (lf 129750157590536) (lf 794711) (lf 794711)) (node (lf 115457138689183988937637950) (lf 8117477227315245695044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182728842672787832836) (lf 8043483061248158040088) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 891817739512496148) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564941984) (lf 1062926485658894348) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 981870486714155036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559227) (lf 1004423675531460664) (lf 12953559227) (lf 12953559227)) (node (lf 16712016103) (lf 8707628904894762926116) (lf 16712016103) (lf 16712016103)) (lf 3260771)) (node (node (lf 1351843) (lf 123159664394326) (lf 1351843) (lf 1351843)) (node (lf 59929625469003) (lf 76973598670856) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023543) (lf 7453367409167124955186) (lf 2023543) (lf 2023543)) (lf 107212585173016))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (node (lf 1315073083908046852) (lf 15033303136) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928551661581) (lf 882786895388639240) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130803) (lf 882803391284674610) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 136352529055820) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 1135043453861691504) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120885273) (lf 8707529812508821061644) (lf 8120885273) (lf 8120885273)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535))) (node (node (lf 10537345173) (lf 756688305382555672) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 1004418175557320724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 8560027921910960783380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 1004423675799896124) (lf 12953559197) (lf 12953559197)) (node (lf 15638241449) (lf 8707664933691781955620) (lf 15638241449) (lf 15638241449)) (lf 3260777))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 963865985285799982) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 1044926379994693640) (lf 1695889) (lf 1695889)) (node (lf 1153058410315186360) (lf 8707709980683172020280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85771571798154) (lf 123158389456992) (lf 85771571798154) (lf 85771571798154)) (node (lf 4362461201) (lf 115461539381256) (lf 4362461201) (lf 4362461201)) (node (lf 8191345281055680184474) (lf 8707628891700623392780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 1062958371496099910) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 783709903146827800) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 1004413778584485924) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 7748434233061047418900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 221199) (lf 1008898681950797864) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 1004413780866187334) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 8560172045895129923620) (lf 1941613) (lf 1941613)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 1335408) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1116998268758130752) (lf 57727112241161) (lf 57727112241161)) (node (lf 679957) (lf 1044936275599491080) (lf 679957) (lf 679957)) (node (lf 16846250171) (lf 8707908139066776682552) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973581) (lf 105562780467216) (lf 1140973581) (lf 1140973581)) (node (lf 16308986035) (lf 891817738975625228) (lf 16308986035) (lf 16308986035)) (node (lf 53332555702301) (lf 8707709956493916209164) (lf 53332555702301) (lf 53332555702301)) (lf 3293443)) (node (node (lf 101165338640532) (lf 8265105198911463276568) (lf 101165338640532) (lf 101165338640532)) (node (lf 136901614182553) (lf 860288695306485802) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906676901) (lf 7748515297854340235284) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 1826959) (lf 117659958689846) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 1062972121162809418) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 8560118003799113007142) (lf 7584211023) (lf 7584211023)) (lf 878287698908119056))) (node (node (node (lf 9739988966106397196292) (lf 1116999921649516590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279962468516) (lf 8265105228598277226574) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7852302357) (lf 909835981346619400) (lf 7852302357) (lf 7852302357)) (node (lf 141304224653501) (lf 909830486607085628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403094675) (lf 8265006115321614434320) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 765693306889125908) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 8560199054298754662412) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 14698111115) (lf 10469605404) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 945860937054306354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781927) (lf 8560280123490093989908) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 15100813469) (lf 136352327729216) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 129755190820972) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 909820591002435626) (lf 7986896947) (lf 7986896947)) (lf 13087473688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877533110681628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 16912449648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601103884) (lf 81371645247496) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880247) (lf 891810590539431986) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 113262784806990) (lf 1155085) (lf 1155085)) (node (lf 3154468879) (lf 105014366601224) (lf 3154468879) (lf 3154468879)) (node (lf 8120967193) (lf 6936714439023520940044) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 8707854102468317904964) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 9150341748868272947224) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 1062972117538930708) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 8707610881700160389140) (lf 1876163) (lf 1876163)) (lf 3326251)) (node (node (lf 121506840682637) (lf 102265856147496) (lf 121506840682637) (lf 121506840682637)) (node (lf 1135012671898730652) (lf 891820491177246788) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 7305739405685070168100) (lf 7315742795) (lf 7315742795)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 13087752250) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1116988373153480750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 891806189405683720) (lf 1728595) (lf 1728595)) (node (lf 140754200363192) (lf 7748515317645549535288) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3154255887) (lf 1135043458626453624) (lf 3154255887) (lf 3154255887)) (node (lf 7583834153) (lf 127558314950664) (lf 7583834153) (lf 7583834153)) (node (lf 6510321755) (lf 6936804511016068513804) (lf 6510321755) (lf 6510321755)) (node (lf 8657969217) (lf 8560280153176907939914) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 7896071238244798824472) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 1062939679261188132) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047258181) (lf 6936804515414115024916) (lf 7047258181) (lf 7047258181)) (lf 3178813)) (node (node (lf 1319063) (lf 9150593959243499175976) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 1044943978019749958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 110016824881924623630630988) (lf 8117477209723059650596) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1008923970718318668) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852417093) (lf 891816085010481160) (lf 7852417093) (lf 7852417093)) (node (lf 68727732084797) (lf 7453367414664683094076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 2214731785) (lf 119856431841296) (lf 2214731785) (lf 2214731785)) (node (lf 12685041829) (lf 990896930777956364) (lf 12685041829) (lf 12685041829)) (node (lf 68725718491165) (lf 7748515293456293724172) (lf 68725718491165) (lf 68725718491165)) (lf 3293449)) (node (node (lf 1946378251) (lf 9150566928849641881624) (lf 1946378251) (lf 1946378251)) (node (lf 67624059232307) (lf 891817740988891178) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 882786898610257940) (lf 7449944167) (lf 7449944167)) (lf 3375437)) (node (node (lf 2214830097) (lf 105565599039546) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 1044957723190165586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 882796794214907942) (lf 16040943791) (lf 16040943791)) (lf 878301992559493136))) (node (node (node (lf 9740061028098951421956) (lf 107214598438966) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237604) (lf 981902374027870294) (lf 127555698237604) (lf 127555698237604)) (node (lf 135804116164807) (lf 1062960569982205960) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606910140) (lf 8707908141265799938108) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161207443) (lf 9298122862643030704144) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 801722103908155412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 8707809035685718540300) (lf 1827035) (lf 1827035)) (lf 3408159)) (node (node (lf 33537050976269) (lf 10469900316) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 97864320016434) (lf 1548349) (lf 1548349)) (node (lf 62129454243881) (lf 1044916485195890708) (lf 62129454243881) (lf 62129454243881)) (lf 3473761)) (node (node (lf 12953329809) (lf 917580) (lf 12953329809) (lf 12953329809)) (node (lf 981897982089117834) (lf 846753699786227720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 1044928579823796266) (lf 16577880243) (lf 16577880243)) (lf 89620398833688)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 8264961095818015064110) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920488879339913230) (lf 882795691481792520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122665) (lf 8560235103986494619698) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461066) (lf 1008923977362178134) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 131403384938639) (lf 105015306240008) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 7748371178268217606156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 1062957271984472132) (lf 1958111) (lf 1958111))) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 860280998322323492) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 7453250299084138692628) (lf 1892547) (lf 1892547)) (lf 3227955)) (node (node (lf 121508719730829) (lf 117659019165736) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 1004418178778546244) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 828752499174735908) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1335372) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 9298140900131284402234) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970954113218) (lf 909824986230177800) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 882806689819557944) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862459121680) (lf 860268902083624972) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 6241869901) (lf 8560117989505461846028) (lf 6241869901) (lf 6241869901)) (node (lf 17249050817) (lf 1062960570519355466) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797321) (lf 981868287690899480) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 945860936248999974) (lf 12953526425) (lf 12953526425)) (node (lf 7315693605) (lf 828743703081713684) (lf 7315693605) (lf 7315693605)) (lf 3440961)) (node (node (lf 1269911) (lf 105564793733166) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 122608835002438) (lf 581699) (lf 581699)) (node (lf 13429788191944845590604) (lf 8707809048879858073636) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 7046897705) (lf 1008926169741606988) (lf 7046897705) (lf 7046897705)) (node (lf 958557) (lf 1062952873400696840) (lf 958557) (lf 958557)) (node (lf 68727329235005) (lf 8707746011679214305340) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87970662170764) (lf 138548129792016) (lf 87970662170764) (lf 87970662170764)) (node (lf 12685090965) (lf 1062972117002059788) (lf 12685090965) (lf 12685090965)) (node (lf 139103322218653) (lf 882782500563746828) (lf 139103322218653) (lf 139103322218653)) (lf 3293453)) (node (node (lf 6107389979) (lf 9298167903037351002136) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 990896932791222314) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449927751) (lf 8117477200926966628372) (lf 7449927751) (lf 7449927751)) (lf 3440975)) (node (node (lf 4362346521) (lf 136351925076026) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 1044957723861254236) (lf 13893165191) (lf 13893165191)) (node (lf 7584211053) (lf 7231925411090868355114) (lf 7584211053) (lf 7584211053)) (lf 963877532305375248))) (node (node (node (lf 2885902347) (lf 1008913531397734458) (lf 2885902347) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 9150593984532266614870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 1062970465587003400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060608667254972) (lf 8707755023276515573828) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1220629) (lf 6198808653873847435288) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1004406080929234964) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 990868891620835340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195173)) (node (node (lf 85837127537679366701088780) (lf 9297996768450533867548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 882810542673657912) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004648) (lf 8707610890496253411364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162467)) (node (node (lf 319523) (lf 136353267253326) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 990868890009567240) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126035163082014898) (lf 7231970451485188653106) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 963877532842246168)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 7896071250339426730030) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714439) (lf 1062939679260966920) (lf 16040714439) (lf 16040714439)) (node (lf 8121032761) (lf 8707908135768241799218) (lf 8121032761) (lf 8121032761))) (node (node (lf 86321394720901) (lf 1008926176385433690) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 108864469516296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 738667312487628812) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 8117513257211776352326) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 123155503644696) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242289688) (lf 1004410480049553444) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1925283) (lf 6936777493816350752788) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 136350717116456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 1062972120760156228) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 8707709969688055742500) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 963875880890449984) (lf 2751782921) (lf 2751782921)) (node (lf 8929206034056095482002) (lf 846777889042399240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 8707773031077955321912) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 756683909751963664) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 860285394758287372) (lf 12550856883) (lf 12550856883)) (node (lf 6510321741) (lf 7305757406889440149516) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1062977063193772136) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349909) (lf 7896134288639582126104) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 1062972118746890278) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 8560136008302017871892) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1044946171204460618) (lf 1630403) (lf 1630403)) (node (lf 16913375466) (lf 1062939679798427684) (lf 16913375466) (lf 16913375466)) (lf 3473791))) (node (node (node (lf 891803995751956615) (lf 927848737299611694) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128104447402149) (lf 123152819290188) (lf 128104447402149) (lf 128104447402149)) (node (lf 958485) (lf 990899676335603720) (lf 958485) (lf 958485)) (node (lf 139105067180253) (lf 7748542341442337062972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422740499) (lf 9150368766067990708240) (lf 3422740499) (lf 3422740499)) (node (lf 103366442500244) (lf 1004392886789505044) (lf 103366442500244) (lf 103366442500244)) (node (lf 1135030266232520860) (lf 8707754992490189996044) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195157)) (node (node (lf 14698127515) (lf 95667980976156) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 882810542271004722) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257831) (lf 8117513229723985657876) (lf 15638257831) (lf 15638257831)) (lf 3359067)) (node (node (lf 6510092321) (lf 117660629778496) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 122610311397468) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242088) (lf 8707746001783609655338) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1135014318145765392))) (node (node (node (lf 11476770955) (lf 117660831105100) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 9298276025712291807322) (lf 129204361715851) (lf 129204361715851)) (node (lf 991319) (lf 6936642381429482881036) (lf 991319) (lf 991319)) (node (lf 2105595) (lf 8560199085085080240196) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657363) (lf 8264843990133075312664) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 1004411578487455764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 6125057704176870785044) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 1008892084881031196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472891) (lf 1062972119954849848) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835915945) (lf 7231925407792333471780) (lf 136904835915945) (lf 136904835915945)) (lf 3342691)) (node (node (lf 1368227) (lf 14362214486) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 738671705165299720) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 7748515314347014651954) (lf 8121147447) (lf 8121147447)) (lf 1116999920173121560))))))
set_option maxRecDepth 524288 in
private def p23753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d027a6c5951e993c961e08f249e6717d47994f1387823c4a78dc3c11e353c1e1db8f069dc7010c7714ed38a923b4a14dc39f0535108e279842285030804140428584020a12141c20105053eb61e08ec4894b13bc25243c9877a0f221fac3c107e90fbe1e083ee87db0f041f64301873a0c02182c39d06090c1e1ce8306886f0f0c21b436987360da21b3c39b06cd08be0ff822e845707fc115423183fe08c2143c201050d294e0418a52887f0f0c21f4439878610e2114c1ff045111ee278847a88f313c423c447789e211da17fc39d05fd0c0e1ce83028593080c164428984020a221edc3bf07b50fc61e083f087e70f041f9443d878610f2239c4f108e511d62788474875b0e641d643af87320eba1d5c399075513f627684fc895713bc25544a789de129a254c4ef09513e7e1df8f9e9f330ccc7cc4f818a8e3c9a7b8c3c31ee13d6e1008f5a8a4b14947c0438b83ca0e2a770c4f11dc13b961ce8ee48b6b07fc2da429d845208bc2b1829c8f5738b4117855f07c51bbe37781aa8e3f1eac38f4fab80aa07227d4c1e507613e9e02a8f9b04593e962a283c89f4701741f14fa18d360a5c0e44f9f80ba15a41ed4f9d840618fc31c82c89f3702fc05e80269f330e74305811b06053e5e222845f08b6351a21dc3c308753e560fe855f1e5e00441174f9383a20dc40a881789f23074c3ba81790dd71cf43754f8f82ae18dc21884949f1b18fc1b44f8b891211fc4d54947891a122423f89469f130e7408d82fe9f0f157c2c54f8587f2101c6754f498a923d227c1cd4f088e3a2a530c6810d1219b221dc5f50875261e7c18970930307b40a2443b81ea10ea25fca61130e12fc4c04a618986132c5304f8393ce0dc44eb4f818a2e007c1174f7f89da07b435a84fc86d70e6c1b54f7d835a3dee0db81409ef307b427e470f8e661c3a7bbc04907913dd6075843c9ee70b24013827b02ca0db27b8c4ef09e210da7b7c5670ac61a6a15dc1fb0575288e1558a229edb0f0c075843a9ed718fc1b54f698d6e0eba7b3c3c308753d962a380aa9ec7154c028857700d63d863c486cf8ece1b3a7afc1ff0abe08aa7aec39903d60e241d7436d87360db27adc5a501160a1a14fc39f053d3d661cc81e507553d5e297857699eb07e4039827299d30a6c672c5d10b9e149a668c1f900e609e2666c3e3083e0f6a1d9c6bd0765298e5318ccd19a20fe467a4ccd94c633341fb8cd4999b0ff4531cce919ca100c6664a5f8d1219fc3164a5994b2298c2598a5e9eab30a41208c789ea71a8432d4f51823a11da747c3ff07f63a3a7a7c1ad036e050a7a6c1f900f209e23a2c7670e893d2e0d681b702913d2602480aa9c5b15a47164f4787321af40f983ae9e8b1af40f983b087170e2c7a1c6b707611a9635283a49e83139435684f69e7f07bc1d84f3d8a6600bc7774f3b8a6619542db420f8a6e16440fc8073041e09dc76886f49e73085c359869a9e6f0efc27984f107b5188e31086230d353cd603c82768e2b1eb438a4dab93da16b4505414b829614ec29b8e96829736a42998daa828f051c0d7814a9e6703d421f42ef872a0bba798c6cb0e813cbe2a180aa9e5b00c41e34f2b877e015c06083da9e53150c793c04101553c9604083ee9e4713c4092802702b20722790c4e509ee05dc78fc76b0dcf1ecc3734f1d83d618ee08e8148842f18ec31c8526815707f410b40a7814e004c055422d83fe08b278dc08107e138b60ff8e2c9e330e6435d832d07653c5e1cc83b29e2b054c24b4f1381020fca788c53f1e1f166c2de4f0d8e721dc63b987709e1700fc76d80269e13046c0f5832b0291068605c81ef01ad067e0cf81ad03413bc62838ef10b6d0836298820c9e0f156402983d29e0b07a40a44f0384723c061058eff80d23bf637b86cb8f5e1b2a317c1f50dea0832315c62f0d0218aa77dc0c301493be63c786f89def094c1054ef58cd616fa779c24d04153bc63c687ad0eed083e0fa8035041d3bbe0fa820e9ddb02840c0818903913bae384878c9dd30f1c2db8ee78e861e3e3d4878e9dcb184c09383029dc7148428683c89dc3184c09384769dbf06c40d7829f0d220c122dcc3c11dbd16d62af826105ee016411745018b7214042da4edf8b4a022c1f84edd9a860b5469b4ecd859e34b2003c007000a3b3276dc0e701ca0722769c5410a8a36ea380ced30e013b661cf829c8cef13cc2e984228ceb19d433f86769daf016c0134ed58f0215da766c5e505751d3608d832502811c1e76687068e931eb43a646c18d821d22769c7ad0f013b463d687069bb704740e447838b22163c6ed47198aa60f42361c6c30f051b1636287189d9f18642bb4ecd8f5a1e32381c7af0e053b2e2a185490a8e3a4a14cc39f05311c263d687008b871c5c3d48708824b048409280268b7f170c28585be9d93048c08f8026822f046408b802687630e641d84e2d80ba08ba529c1ff05260a024a5c48b091211f44a5493b927638c41fd8e3a92770ffc2028e2c90f324ec530848514a521964328e3f080e38b2432c40107f638d242dc4071c9d1f460d881b90339082e0fa820a8f9b1f3443c87d10556216a3e6c7cd10ca0a9c3ed47cd85520acc3e64ec78d0e1a1453dc05500b2072246fc2a90566237a538ca71091211fc5364a7194f611f45384ec580860f22761c44308aa357a760c1df0749) (q (ReplayFast.packedGroup 6 0x2484823816d03de02e40d0807f20760b847608321066e41042459025206a16fc8288573124540d62af9034a0a305b403f904901520854793504f80fe0a1c491850b0ae6412e7938f872091411e7608321066e07bc820848b0172068403f903b05c24094823904b07620e1c47c504b875224940f7839911f201fc05c809f0b7e14940ae82871246142c7938f8720962484826c5ad1231412e82485731241412663c824b1b75411e760833709160b844804ec1834201fc17081ef017240ec78b83ab06fa0a1c289851d070e0dbc342848b04e24094760902100b23c127f7cfef1d6140861cc8f0b204208ba822c5c70efd410e1be8f5b070e07bc05c81a100fe40ec14a82e1084602a4716803f2043046c8105041867240fe35d8f169f7f0dd47df4fef84ae09246dd4eb19d6209641258d929d63311c1268c128a4b1494342867f1d8e07241178fef1d6140f6764802705820c0a81dc29f0d060ec41be8fcea0730a1c81bc513206b08bc00880a89e1701fc1008f0a9fb301fc0544dab9b56281a170c1ef066a0eac0d0838706fa3fec03f82870a3602a400a803f00820b241704ec1922a23e4492815103a63f6431a8ec0a0672724818c315022217fc10e502fa05e391c30e8ebea05f186430f8e4a9fdf080413d8fef06d540b638f82eaa057049c23d4eb18a260a1a73eca630f5e39f42038eb081df03cc07781c8a05316b45085027924a16b449041459f8a046c1688144a04b0e247a1429d86420a74811c011003602a2810c3370281407e1cd815d039140760ae836ca0030454800501b80fe16741425019817e089c14f50038ba6400a80bc6bd09f940562d18286a02715247d7501183a63f62395c72b02f1403e3ac876ea01b049c23c500b8562267a804c7230f6d3eee3518fbaa00f3e6c14f500587860f04253500381820a7a800c60505dd3ffe36e875c9ffb0454302877c9ff70ca478b8ff98d021a0c7f9472b8dd21caa7dfc1510c6a3efc0bd4ff787261c9c363835b021e0ae41814ff58d861bca7f9c21f053e06fc1824ff187d61052790c0c11e411b6604a86d90e8d1d0636187409f4b010c7d24fef81da009a26bc6b509ad3fb604e8f23813e3c8a1aec15106b9056e0ac815b004d3fae08e847886bb0dd41ae4f4383de3d0a7f4c0990b6e3f9e36c87949fcb183434d45cd87ce173420a45ef8bde1a6a7f1c5771fc31b0c37b4fdf8d060a7a7eec1e102913f6e0a8837102f53f6626486a307a53f5e0a8835d8c6a0d727eac59d0505376e2788dda9fa7041407f80269fa31af42e54ef38d5a3bcc7a04fcf85320a7c2e782869f9b1bfc3a34fcb837e05027e4c4d109f9125e31b83e7092d3a3e32484aa8b9707ac1a08f16857718d40a8839309921a8c0e984e50ed21dac39386e70f4e0d741ad817902f6197432d8e8f00e616442f280db012216cc3c68ed10e2a1bc413b82bb0c06172c3bc4fc783d2035a7e2c11b06053f0e01f80a29f831d7c3724fbf8cba1ed637587b49f7b06c40df81429f773bcc1e94fb982be12a27d9c1d31f653ede0e983d29f6b02e476c44d789ae3dca7d9cf411e3e05ea7d8c11d01ee050a7d3cf0d07a53e8608d81449e6b1ac479a4f8f810202a27c1c1f109f93dce0f384fc9e6b0c5c39e4f2d82a618cc21884949e43174c76c4f158f4e1dfa781c1bf02913bce32e87a70ed53bb61cc83b28e1f1c3c3764ee983ca3c5a76fc1eb1e2d1df60d5877c9d9b0f5423c4ec186ba1cb639687749d1f196c299865c99d3080c7b947c3873e3e823e0c03f1dd91efe1da8ee8853b07fc14e47ab83fe1eaa3dec39f19d11eee0e98f208f7300bc78147b383fe3e9a3d8cf971f05139e2738f8e8f5f100474746a587221a923d6c3b51e591ea62ca8f348f3f139c78a477383663b7a38cc3b70e3108360fa820c8ecf1acc33847638a623bca27bc2db1d99081e0fa820684eb07e413a427983f209e213bc1f904ed0f4e27284f6879b0edc1e642f1876e0f4a10ec39505e107de0fb821c85db0e5417642eb872a0baa104c1f5041109ce0fc8272857b07ec15e473d87223b021d2c39107490f1e1da83c6879f0edc1e743d1876e0f4224bc4e7092d105627584148dbb1cf436e473b8e7a1cea396c73d0e591c8e39e872283571dcc0d546e98ee61ba23adc7730eb51cce3b987628dc71dcc37146ff8e661bfa36cc7330db11b4639986d08e371ccc38d400f8ece003a36bc7670dad1e763cf879c8eb31e7c3ac40e38f66038a3d3c7b30f611d863d987608ea31ecc3a847298f661ca23bcc7b90ef11b1e3dc86c68ebf1ee43af47538f721d4a393c7b90e4d1c763dc871c8f2f1e5c3d347318f2e1cc2389c7a90e251b563d486d48e4b1ebc39247118f5e1c42378c7ad0de11afe3d686be8cfb1efc33e47b78f8619f23bfc7bb0cf91df63e0867c8ef71ef433e47798f6e19f2283c77d0a0d1dde3bd85068de71de428346f18eee141a376c77f0a0d06ae37881aa8dbb1bcc0d546c78dda06aa071c6dd01c5003e363800e8d7f1afc0074faf808e0f221adc39306b50d761c9835c892b139c24a441389d6104a20bc4eb082d0fae1dc83ea9d8711747614fa5877a3e927cac25f1f293e361cd8f8c9ed30e647b443b383e60eca7bcc4ed1ef13b161de8ec49eef0ef47bb4f5189e23d427b5c39b1ed53dd61e18f749ebb0cdc7ae4f4183ba) (ReplayFast.packedGroup 6 0x1b3c55e4aed93160a9c4c84ae58a2616ea569c6c31ead2afe5708029157d2b2628485130b792b1e1cd839d01d303a41644abfa0be0f8a547c031151d2af6028806a956300e4097824f13452ab60668068851301fc1444aa38dfa1d141e34a9f87360e7c54ac5a501160a2238cc5d90ae900a6570905f07360e741cf80290a1214a4285850d0a9215042a2822b046208cc025801b003a0a241648a950e322ed45f18b7116662f9c5ac83b70aa607ec017859104161bd436086f105e217ac2348f6717a51c661cd839d05920e7c144871916c62c645b58b4516da0edc2a981f5005e164410586f50d821bc417885e315451c660e0869503f6179423c8f67153e1c642228ba88e3318641cd839f0512154c5448577162e1c643c04a9f888a2f3238cc553076e1b0437887190b2a164420883f117852a5e37a8208952b2ad45588a9f155a2a3c54a8a970b220edc2a9861903ea17947fa857695773f842ba4ab78b221bc2544c5530aee1e2c37f88f2950b123c5274a4188d221e42418487127128a67d78142805300a4570420d8a623f8c10648f3805e0832476ca290552290245acefd00d5160647688b5090a23ca2a6c52d0c323d8a1e6c6cf00f304c40354029a0be07041cd839d0d2a0e7c7bb83c90022004c00a8029008e010c11482310466144c28a854d0b020a2403c83f1082211e47b383cd156e111c56543cd8d2a070423c8f6707360e741648a89076e0f345858a8b15b62b945768b050a6201440fa807301c2418410543cd876e3d9c55d8073150a0f345474abb9ece111c5aa43cd876e01cc1038a850dea2a9c360846b07992a2657e8447175101e61cd839d0592070434a807915120ee403a8abd15762a145d78b4f16422d8c29881f90b2a082c23c86f51ece1bc42f58ba895770ee41cd839d0592070434a8a8f152a2ab454b81f50b2a14c423c820b1ece1bd455d8aa6957b0ee41cd839d0592070434a8b0b15b62b94576853103ea165423c820b1ece1bd45828abb8bd61bc2542c05107360e741648a85162e2c640fc80db0d7e04c4364806a950b01441cd839d059207d454286c10d7e0bc406e80db154711a47b38b66950b1bd45424a8996022e945a88aa3164a2d941db81f900e6014406d9061150901e65698ab7158e2afc5648a8915762af41db81fb01b6014403c820d20c3003c37e505f873a0e7c82ec56900ba08c282dc513003608c2789c59b1e25411e01f81931f1d2d0609c806a966f15047d74b35883216e2570cae1166e11145a04ae1a08e2b8482d8faf1669416e8238ae10a1a3db482d8b35966a116c5a0505b83821a541ee8478a0b31264789505786ea273a82ac6fb0f2e17ea827c38d12c941361cd839d209703d42fa82c8a0930e6c1cf8fd6a08f117c5a05045825e22c2821c9e7061a272a81fc39b073e3f5281dc5d92073195450750378a5617642d9503580e60262810c3471e0940661a68cd18b2233427ebc07f05013efe2a9805105e13b5e34386950c513b1e34386950c493b061c986350ef136ae38e87348be708040ff829a8bdf17cc2f7465d8c6a1972542c039040d26c604881cf02f526a608e8142934f07ac1d549a5805e093c29d89a380d6257677e820a921307240778ed6920b1acc31449038d7218a247bc0b5016e009a394c6b91ee50d6e0a8863506b516d63418ec7053d149630281150439133e0f782e1868640fa14ec37513a906860f78399017206841708ed905321a0c1d88f17070e0cd414e43b3899205ea170c3b31d8240941708daa87670ecc170c1ef0172068403f903b05c20e6448143b39d82281c76081ef208202e40d0807f20760a541708271204a0e6426783371e2e0ecc1d5868506de0e1c1be8a09050e144c285851d0b3a3c9c7c39043204240647f789a50e5226c2267c1ef0172068403f903b05c2149448286a1099e0c842da89091e8916d676081ef208228241708ec1133606840f7904100fe0b8405c903b0a4a241435084cf064223dc1d886850ae6257414385b5204a16fc4d145b5817207bc2da901f2069268e2b98c7920920b640988d6c92bb142c2ce904a91ef07bc05c81a100fe40ec1708525120a1a8447b84ce92130e1c1be90388e5318d41c986a112ba268c4d48fd70bfe1ca2267cec103de410405c81a100fe40ec170808f07320ecc1d5838706fa2824143850b1e4e3e1c484895d134a07347df84cf134d242618e8eb0920b3b048128399120a0ecc50549059d82068403f902506422414143837d1e8a282a482cec103de410405c81a100fe40ec17090250a26142c2ce822f1e4e3e1c00880a9070e3d1454289b10ae64122292cec103de02e40d0807f20760b8481283990a4a255c481cf45076623de1c3837d064240e2292cec10732149419083b3123d149647b81ef208202e40d0807f20760b844818525050e167482745259d8207bc05c81a100fe40ec170839906fa3d141d888ff013e057429249039d8207bc05c81a100fe40ec170816d12060a1c1be8f45123d240e03f903691ef1a8476081ef0172068403f903b052a0b8413890410732243c4868f4507660dbc1c3837d064223dc7ad89051c5a240c21183930c6a3f5c2ff89090e531ca427590449d830b842458ec1066e24047608337091640948239055209a249282acec120a70cdc828c48b1241411e76083370916))) (q (ReplayFast.packedGroup 6 0x295a029c0530ab20f4201bcbe5006e22cc5cd4037889613bc279803715aa3c945e0887917c20ff44a08bd690f3112c01b8fa515a900de01b8939178210045f08951161a04c455744bb88723dc400e85151e6d112e25d803709da13c422544bb806e04ac34284ed09e21a4c31288788897121c542403788962e6c01b8bd7097611245e748b388ce113c4a68b0c806f255c2d3868d0d0a13b427784d909b6250c27784ed09b613644ab844b173614d44598bc10b1e169c03a803711f9112e27684ef0896136426d8983129d2506346868509da13bc26c894109b5112e25d8bcf17ca112c5eb44bb8976070c0da8baf028525ee2848ae492af2f845f2894f175e2f3c4a8844f173525462a28fae916722cc5e7893589e213bc27983ef07da008428d843e8ce70b6c33948fd8c962f840b689351fd10fd627784f3011616941fa48b39166254447e8b9a92a3113c5f2494f92f612ea4a6cbaf179d23f623583dd176112ee47e84bb0d1a1a1427684ef09b613641c6866e926b13b427784d909b62f843468685126a2e6c49c8bc10802250e56a8941832e19ba49cc4ef09e60fbc1f680130a160f2249ac93507f22f0247ecba5178222cc34284ed0d2613cc49c862511fa0f9c4a08483128523f627684ef129a22cc34286930c4a23f249cc8b30d0a13b43498625148123fe27884ef175123f6241894e91f71a34342866c89772f5c34284bb0d1a19c41c688ff09de23ec47e84c7126d23ee25a84b111f523fe27684ef11fe253425e893889772f5c27689511496255c25d8938949712cc258893c92a32f5c27684ef129a25442628936945313c42778a4d096629524c1c68d0d0a3ebc0ca85450cdd25ee0e181b5028524fe0c980a6926b13bc2798f25174a2b542038be0916713b4279842d116613c427784ed0d0a1a4c3128a70916722cc0e184ed09e206d427784f3127e299c49a8a4e927f22cc0e181b5028622cc49f86ad145212bc27984ef1e4a2f044c183e7011e03dc2788bd7032629444bd4983811e03dc27884f3149612c45eb8193130629460a987ba9453071c0da80d6928b1b54366493f838613c40da84ef09e629a45288a6f126b0f9c5e08f2507da2e9456a850b17c2101c5148b9a916724d456a88b3155d24d627984f1127e13bc4a28f25126a0f9c5e048b3811e071c27881b501ae03344594bcb805603344aec95d00dd2f0e14681f6976b116c56c4baf89e213bc075843897530f0c7994ba589de13cc2cd83ec974313b4277866b09b12e56324816906d92e3e0f583451e2d2de61c18f6a96db0cbc18247418e8215d238cc2590e312dae02981f696cf0af42e18cd096cb18f42524b638b3a16f25aac5a507e52d467f0820a969f01d4200809491e7094c4794b338aa601441e84b2b85e608ba594c5530aed2c9634486810cdd2c86044808b06d92c6e309902a963300d40178bf081c3038415e8b191ddd2c5e24c8f7495f32c5c57c4b198e2a1bd24bbc97716952be657c845f17412c5e22e845b162128e629e803d1ddd28de1fc858f0b6d002e00582bc92ef0a34014471b946e28e425a89768ddb0af438d86ec960b1c543974af386ee2762563cac716392b8624c83ee958f116c5994abd8e1207da553c6270c36261a144cabd05122b1c2288467154d2b6e010801501492b3e00a802101452b2e0e081b302852b1e8268b05089e2c4255ec289209a2e5457c845317410196027812f00c90a26563851b059a0b4455e8ac316ee0a245a58b83158300a41cf8399051a0e8c4db4abf846a082a55ed04d15790a261cd839f05112af622d844317a52ad61cd839f0b3a0a22551c02105912a3e1048ef90b652a2e0348f610ae90f362a9857480d72a8c105402995c20e741cf8029157e3d7c12f83cd15162af4035803d151d01ae1ce839f1ebe097c599853d073a0e7c7af823304161bf4367839d073e157c118804b1ebe08cc560806b15692b0609c8ab4957b0f341ce839f1ebe08cc12f905f171e2c7454d802f040e1bf43678aa982722af2553d04d17a52a2e1e6839d073e157c118801b009600447af823304be2a9c5548a8b08ce2b6a545cac1027204cc5454ac18a7200f410586fd0d9e01ac2338a8a95532c7454d8af90a7600bc097820b0dfa1b3c03280c3019a02945614aa7879a0e741cf855f04623d7c119825f154e2c7429d8a9b005e082c37e86cf0036012c0088aa902723bec0324aa98a762a6c017820b0dfa1b3c0258ac3019a04e40324aa7873a0e7c2af8231003a012c0088f5f0466098412f8539154e11842278b2b15522f2c01e904d0416269437e812b0d9e043403482dd019a06445674aa7873a0e7c2af8231003a012c0088f5f0466098412f8aa6955b064c0544aa78a72113c5798ac1032a2c6401e820b0dfa1b3c5568b17154d2ab616e904d155a2b2a58ccb29162f413416e4ac1838206cc5604af3838206cc0c98ac1829204321e6c39d073e157c118801b009600447af823304c2097c82f8b1b16ee2a6429e803d04161bf436780691582030c051839d073e3d7c1308a9904be2c6c01e823320be14f410586fd0d9e2b041e6819308aa2dea1e6c39d073e3d7c1308a9904be2c6c01e853d0abe08c4025823315e60f3437e820a8e1f16543878f4c96170c5418d89c295832de4560805115592c061cd839d073e0a0c82d828095fb) (q (ReplayFast.packedGroup 6 0x14a42e2808f00fe103c142874f0516174c3bc8983132a16e42f087031b660fa43794b078d161a0c3378b3b0bb22c1c59d85d9133a09644f782d90a92313428583f9080e2e1c5c4846718fd2e265bf8c50970f33247338b7f88363c6a5bec15d16192cee34586830cde2cec5be8b07853a2c545834b7d8d161a0c3378b3b16da090416c854916fa375468784671b992df634586830cde2db415785730ad61a4458a8ae30c4a279a5b6c68b0d06268459f898f161a2d0e4d08b3f131e06b40ae83b116052cfe1b9837513223ea44ad4b3b8a92395c73982d908ce350259cc5f9067a2832595c99d1647096460f4b198bca036c15e4b158a160b2c57447418e820f1a587c28b052a1ea46be4af58a16142457a4b0d85960daa584c1e301ad2c1e2b5868b0d060b2c1b581ad02ba0ec4581824104b23d5481d8c2a960726844ad837713212bfe15689e48f4b0a543d2429d941e275414e83731f52279257bc2ab0ae92bd614a822d15e3006c1424ae98d160da41b58295010e0a12572c29505052b8e1d88fa9053a0ac40f78aaf916e23141ba88d6853b25bc14e8a0e951f143428482f31656007416445eb8a6e2a3a070c5eb01c11c3e1dc870e8f7f14d43df43d98c1a0f62032c24300c929ae1258bca8767074c1d94145864a05124a5caaf0f91156e2ad8a6a928f251c4a54943896a250a56fc03504152b5601c820a946f14d451b4ab78712413a2dac0bf0b69173605985cc892f055c24b44cb89723cb2112c53d156d048e091822487a3132c1e84ad382362db2566c03d16310d6e1ba835a958b07b431d47a983f21ea239ec6b10e791dde07b877695731adc7ae4ab7807a0f1a557c2a310352a9e29787ac954317644ce4a939d62092412b8c1c951b312c12b8c7a950f01cc2c882768a4712641f943d98a461484092802707b211e2542c61320192a0e2ad855d0d3529fe2648ef294fb09942a1826c94ef01fc03d8ed894e30f4c807841694df008400a80d5031e028a535c5970a7e149a02bc05703910896112830494d309547584a6788c2119c6b341f78aaa07da52ecf6f045e04647d547f789e602ec0e447f58fea1fdc293495592aa100c1fc8e6092ab394c1fe8e4e9297252c4aa894b090229da52cc1f3202d295e03f8286949b1a0c345866c94971acc31249578d762e3a4a1c15302f7074c0bd48ff83a23f6a459c2b311a1222622e845f174512ee4448943149e12ec2b583e2897722cc25d88ff0ad622244a18453037912ee27884ef0975250e27884f312852226444802f0a623bdc459888904a614c44a086f70d863b3a38cc02f0a621c643c586ff12ad1d0e3a1878f0b5d25062a985551166154c2aa856b088a117c47f8939975e0fd247fc4f109e62ce47cf8baa911313c42798aa11f3e2a4a317c1f50dda1bc4002862e8f4b01fc142471b809e268a2cacbb51589137e126803687eb2c4c2258ab907ea2c3c01b81bd09be2bec2ca850d089e3dc4583459595be00f4589888909de3c4c581853109e216541e383f7089e2c245838ba107863ccc171459589de3c4c58183b90a6207d449c873f0de216545b18ae889bf112c55c83f51f4a2c3a1fac44b157213bc27984df037a2b7c0fa83f51626222401b89390a620ee437986c30e350fd62c7859116060fd4574471b92721c6454644df9e4a2c0a25fcff50ae906f63bb871b097e00dc0de8b0f1f0208cc5898619111213b427784df09b106f62d3877709e61c6c2778b131e4a2c0c0de80370d0a1a4c312861905aa1e92444c4f109de178c2f28b0717522bc20dec0370eee1c6c25f86850d26189c5898af50c3613b427784f31e4a2c0c0de87a5032e136a3d2cb0f16261a3434284ef09e62bdc337865514d629fc1f38a64837b2c4c57a861b00823e0411981bd032e0b7c47f8b070bc616fc26fc52d1272192c2fd8fa50f4a2b4c57d41bd8d1a1a1427681b5037a13bc26f80a90cd601fc57b83af06da261a3bbc71b097e13b4277819309b51c6e2258ab915b22ebc339c4451599194e0fc852b156d12fe3468685097e1c6c339871b097e1ddc3298be917be196452546539112194c32b8a4c91132f6c32a82db170d1dde38d84bf0d0a00dc34982d90c4e1ddc2ec8be916fe186c5084777911213b42778a7d0eee2a0a444cbdb17be2df42ec861b150d1dde2588a588e3712fc22580370d1a1a1427884ef09e62ae449c8b0f161214ac589866d0ca63c9458183b90b1e0ff4444888b14ba12445838f3315e217943bb878f128112fe5338b09006e1a143498b130e360b5457a8627097e0e342df44bf8c3613b425f471b8896299c5898ab900822c2434681b5037a066c57b80a900fe2ba41b68a570e362bc2533c2db0d1a1a1433885be94af2c4c01b868d0d0a06d40de8693059e0b2c0cd8af706da2bd41d78aa68e371a3434284ed036a06f4277836f0cae0d340cd86710e351bae37587b68f73013c3dc444b811e071c27681b509e6112a52ac99b132e12144804a51806a1d8a527c5491eed293616d8b8894970b6c5c64a418ade1bc24c1c555009e091c0fb49578a623bda4a7c4f109e601440278bb31f3e2cfa4a6c59d050d250e58a8f9f164525062ec85ae927313c427985550aa62b8c7cf8afe91fb3ffc20a48b389e213cc5a18f9f176d21e659d8f9f1759112e06b842c87a313b427784b90986) (ReplayFast.packedGroup 6 0x279c157899e8c37150c109861a971b174c2164b8993ce2e1e15988d48c371a4434186270c36267c5978eed1e2e266c0f5848f12012db646a82ab137d2c5616a809a9423284415582a9118d28464db82b3118127e60cb80a6939b27a4328c2b311ad186e158857311a9178634186910c49026e34185e10c36026c1d6868b13f219444f289cd074619bc81c8d96939b1a0c3458d9d0cde368450789cd133a16142fc8a0c939b362c34183ad13ca1a4418c862914191946341809b075a142c34589cd0ca215043378a1113d20aa41d189c11b1a174c4f9840707f2323478d8d90942316b432a8a8f1b2d19464e6868301360eb43458d930746194433789e88ca3364c1d18683075a19424e6c68301360eb434586911b3a362c3378b1515d227a42c282a914222704187831b139a2494569c21f15a52c562c38683075a2d0a4fcc683075a1a2c34885430cde189c4fc89e5141e283458a83a30caa392258ac5431c4a0c64109899c93f31a0c4fc4a8f8746276a4fcc3ad13f2084c57449f98b5a084c59849d9856222da3fbc4071661160628585090d322c8c06b87f7017217520b2cb6d1191026e34586830cde2a3c2c08b1501360594507409b8d161a0c3378a8f0b022c5404d834306823d140b28a11124a123c50541658caa2e1a04dc68b0d0619bc5478581162a2e2432a85870d161a0c33781650a95025e04d8003012d05964f482a913820acc46b80b90d1609a414a8d7b02ca035c59181e306da25cc1b889d882cb27a415489c1043e273410c85d313f213ac1c885db0a1617140b289f3067a0cec4ec9029124a0d4c81885ff20112e2658a8b878b0e36f258ac683170e283c14e865517122c544f24b89933a1a2c1bb896f203a2bd46bc823f18412e1e345868315d219545c383b11f5206b40f780a7193e308406688b9155e08fc1b68af51af12e1e3418b4315d12df616681988b032a3c34586830cde16046ce4ae380622b8a2c0c5870b012db615989da8b031a0c2c08a0f15d3268459582af1e7e27a22c0c5410b02142c57489ee8b0316b42c04b438b5a2cc2597cb2f118e0abc45c45818d061a445988f4507623ea40f58339035e07bc0538c8f07be305423c80cd0b022cfe4588b3b891e2342598c9db055e264a597c2b105662642547c68b0d0619bc1098a8e95c701a479887ac951f0b642a185490d161a0c5718a8f165e2db41578a0f053a0ddc5be896e965f39c45978e54961b26842d6899295c71a2c34183b1035a2cc45b68b0d15c52cc62a18e710a86152472a82d9165f119c69f4b2b93420ac446b4a8f93ca27a4328c5ad13b5186e2f086830c3619441d68a8f1b7636541d18b2b0b0a36546df861d13cd2cae2f0861b0ca22a3c6ca83a30d060eb44c88255183d2a3e2a18683075a391c1d186910d06189c81789e68ca3178432882130b0e36ea369c0b90531194634586830cde178430d86d31b7e1944507899d053a2c544f2837712de407457a8a8f1aed2c567a283b103d6281c49083390e9f123c50646519da636a430d868b0d0619441d082af16861d3c1b582cd0e07119c68446519b76186c34185c50e0635dc58a8f45076207ac0f78651056222c44688583091e2352328c9a1133622e432886571e822c863b7879d0bbd2c564c88a8f847e307a381c68b0d062bd46be8a8f076206b41b68ae30e052a3e4f485830bf2279a369c68b0d0619bc3698a0f053a0b2c1b581ad02ba0ec44b7837713c91b4e2a18b6d055e1b4c6e9823f18f11b4e5b685430d062bd458a8ded151e2b8c4e7834d1c3d186e73785431b3d178636985e10c352c3e4698af1854e26f230dc5d90d060eb44f2856b0d161a443378627141e283430d83a3053a19541bb8d9712de084c80e899d15ea09046e5461b8bb22bc44ce82131b42186c6c54af184ae096461f46d38d0617841d6856b0d221b4c6cf8d95074618b430f89e68da7084c2b586910d06189c345866f075a1b4c5788b0f164240bc4cf4b218482095c6e44b0f8ad61a4434186270da61a2c3378af506da2d0c12b825918912bc614e874f0ae60abc4f3474f932226841b9898e8da739cc713861b04ae267a2f0c5e10e9e1b4a572ccc107f232f23a7c5d904261d3a40cc8191b4610046484819880e0fe464a474f903227bc2b5850b0d161a0c337854b141e2c8432a874f1b6a10045728c9e95d3366420383f9191e2dfc6cd48198ad61a2c34186910cde0a7440c4ae582ca09a24ebc3fb198d1e9603f80a48da71784109856b04d2084c2b5854b183e367c2858509067a0c8c4eb834b15d20b34684802d0e9e36cc0b28c9d019a05bc03a80930da63b445878f4d04622bc46be41658d16010c3d2816493af36fc286850b15ca35f44eb82c9059a03d468484531b6d275e6df8d9f1b0e0d3430c89d6964706b40dc80d6960f3a5c75b83fb19f905961b6901d02ca02a22f0cb070bc217644ce8259182a1a2c341866f141e19546104b218ad61a0c34888199b42189430c8a0c8bc32c1c591868b0d0619bc2f0474f8d16106c59083f08e072a3c4c7834d1b0d17863418b071b3e2d0c34589a1167e263c1b58b2b0bba15ac2a58dbf078a0b3460f89a11b3e195c327868316861a2c59f898f06da178464e8703019a22e2381cc9d1b3e34240b7895b0de7078c0cc45e195ea35dc2aa881d1032264c5988b2f0a16)))) (q (q (ReplayFast.packedGroup 6 0x174c1458aff0d060ac46d989d91b6a0eb47768f1711a2072c1b7837d0712231459581510c6a13248088fbb0ed21dac39386e706ba083c1d94db58562232c27582350b8a36d26dbc4ad14b136d619b833906422f9c5e688c30d4e0e542ff848f2062234438f8f450ef60df41c488c50c6a2caa6d9caff0d0636a61c38fa89aef2bfc3418d77075a3bb478b81e506de0b3c1458aff06fa0e244ce89d91172266c4c78b2b099240440a886350ed23ecc7798727041e0d726bbcda91b662bfc19b833906420df41c4899d059e174c2e289d911722654595898f1202267c4c681cf09d602c4350839302a218d46bb4db39b520e1c57f4da995fe1a0c7a283b103d636a26d5c3cb08f136a619c8da1933624046cfc48f133d366e34586970d061a443fb87c29b3313248088f1f02fd2cbe2c185e093b327644ad42cf859e267446982a313792bfe597899d15fe234a6cbcf9f1e560a6253cc48514f13646109826e9b1701641174d879b0e311c1208c229b0f096411f8dc69a83095411e8c10814301f40504c3f810202925ffcda9193a0fec6d94bdb842a25642458a80976f24cc2458a4480bb01741164a5d9822090460e47f780b21fda3dbc0bd17b51c062aa89830e0215d2381c6ab03ae2ffa25fc555097d0856246848912a5031e6a58a671add026e04d8215018e1edc61f8683133a1c0c4f28f17174207ac469892100c6304c5498bb70b062832381c99d0a121a0c15688d30e0628345db8c13047e35cc6a0892103d2160452e811b1e091a7e1be8389070e0c844ea8a0f12de27241c981510c6a1a7c6bbc5ff02221df23dbc0c7042a026c6bb8335133a142c284837d07120e1c19c8321066e2754507896f141a272449083930d3e18d40e681510bfe04443db88d31afb0684548c4270ba91ede2e2806305462a444de87b70ba61b7405889f49af73e8c1174d77818e085404d836f13ca35dc6bcc309067a0c8c19d8a0d1392248435581d7074a1cdc38f90310432161c1344d77818e35dc4f24be1a03e027c5f04d77818e267415089bd055a234c05c809b0d320b5c6bb8583141a350449081e90856281c7a784831bb627fa6bbc09b018e267415089bd055a234c05c82150a1e142434c86970a9617845068d4112420c940f48581008629740a28be1039135062478d0f8856281a53fc8d10562266a52ec6990d161a5c3418a5d14fe08ba386c6cf0e1902860c280a0859f0b3c15282b1118134261fc87ac99ff2444152890094ff00440a247f785ee08ba167c8b90556262a0a2c07d030a02a2063c21501360dbc34182cf028a0df41c483871dda3c5c5d081cb03d630fc06347239222123c4dd431d9162245449288f914fe247a063cb2b17ce1c8c67f85ad1a121a4406385831799031e3fb831d131e256c4cd88b90c6a0544272901109923ecc3b480c71fed342660980a7191a03344644cff9b2a307c12a8cfe8e471c8c68485d9183a09544c7895b133622e40a884c9019a3eca684cfef19ff263c4ad899b117229fe31a8a7e828b0b3c10a8145187f161c1374c21922e0aa44884a8d951a279a60bc2a913712ffe8188dab07492b761878912951b0aa44df47239b2a17646c94145859e026c2878b2f17961c0c61f8cc703d216040f486990d161a5c34186911e0a051c7a581450212343a381c6830c9b1a4431445db861a0c444c842cf842a026c16b82cf066a0e2419c8321066e176c48082a5056224440d088b08bb7171454685410a121c0c58682a5056234242ed8c21182e119c5ff45db854a0ac46a085ff072a176c11f90310e4604c46858add19fe1edc115864d03422caa6a0c9b30342230a684c9bf03422352546c7030bb235046834703951a3422167c09b042a0b3c2c3809b042a0b5c16785830a82142c34c868b0d2e1a0c5978bcb187e331c19281e90b023d3c5988a5d0da6295c1c187030b5a268415789e88e0736a43818dbe9adb10ac4cd4bd797ae2cc2167c2d7059e36f422f8d069a8304c460e4c3f891a2e3a58ac35f050d0b3e2ec8dbf1a120b3c30c85d9171e0cec4918a8d8262307a167c56b0bc1085610a8a8d059e026a30dc48f140d0b3e2a185490d061a4410982d505b626743138a0d176e186a10aca8d01362c5410a86831e2e07ac0d78ba10a861a44313854904260b6c1678bcd0606186c3fb8be791620ac448047f7862a0c744c6461b9c9238cc2338d34842b2c5430d8a8d01362f9c2a186910d06189c2a48213042a0b6c1678b8f187e1fdc6608cc71f8a30ac189830f13211fde71987f7196d30fe5e586910d06189c5c7850f187e331c0f48fc50d321a2c34b868302823df4687ca5d17c1331e48082af122d30fe6608c3f188d330618d831d132130fe0988d349857270c157898c97cf084c5974be580e20fc25f0c1bf022e2f6e03f829897af16b44f44bcf922e0acc4584bcda01623525e5cbcb05520abc4c54bcb93220a944db4a8d8c36176458a821315192f0610c821f20652a362a186910d06189c506899d04b218645464bb1890e27fa30dc09b0c362ec25dbc319063a279476f89209763150c75f8bb11d952ed676887a897630b6c2338d6c8c37186c58a85430d221a0c313902f141916062c08bab837e035a5d4cf0d0e792e6e7b080688c37150c3418691162a189c30d8ba10a86084c5cd4ba183de3c5a5cdd02f171f) (q (ReplayFast.packedGroup 6 0x174c4fa80b11392076c184850b0a52171478d800f041600bc1ab400f89d60e4437a86f71da21b0c3d48eb3082a15d42bd87570eba1d6428185510d561c7c39d867d04ea0bb41a783a4801b08142c382691422174c14a80610bb20034053842d165e37bc26b8b890bf22732006c0610bb208cc2c38a110ba60814134821f043209bc28585911e360cec0bd8a110ba60a2c18485290b8a2f3c006827318d90036088839514220a2c0fa802f04161bd437e8ed10d9e1ea413b8bbf001a003c02640618b0e28442e9820504d20a54137868300c230cc053842d1ee60ecc207c33b179d0ece0c981311a35018611985871422174c1028269043e0864137850b1e360cec0bd8a110ba60a2c18485290b8a2f3c1ab802f00c2082c7598bb50de90d5e2948c6f04e71ea4064ced1152d0186088839514220a2c0fa802f11e61bd437e8ed10d9e1ea45e2804d056620cc007404d8f5204441ca88c7119601a40eb8009009a09cc47e841506ae40b43ab400f8f520acc0ea80610192277447e8077001e0554139420f8ab22daa0bdc9c30566230a0a7c20f02f6053a15dc683044f0ce45d041a59d6633e41fd8e92829f053c10781a513ca26744f782bb044e248215dc42b140e0aec4b781e30b010aee35881df098e0f4c3ba873b1e6a0dbc1bb869f141d0a760e883770d4906960a7820f034a0abc5e580b901ae10ac0f489e3122e2cbc2f341a5841e053c6b681a5044e0c243418691120233043148b8e834b2cc40d28cc7044f07a42c041a58b0226440ef86af035e078c4ad84c707a61da43ba87270e761cf41b7895b0d06069434f862e834b1a4418485db18560c0c34f82b9057e26841ad898e830b2f2c4ce417b8a1614246be414f841e142c284814f02f610a40d085d482f71a0c0a7820f174205ec8298a0682ff1d3c490417b829e083c812817f054a053c04d824d041e171440e81a112be27044dd89b90d4216b45909010829f026c0bf824b04920814285840f029e279415089bd0ba627bc78d8c491d62310c2a083f91881053e0a7840f013605fc12582490a160abc5e585d313ba05ec5988f1b149a13444f083e7188505ee04d817f0492092c20782af17ae31220a7c40f013605fc124820f029e279450381df0d6221244f282a1137a08d41248a0f053a0dbc39e87390ee21e6c05c850f0a121a6434b81e3013a027c0c281970392089c4f78d8b098a37120a7c235049a092404782af1796278c35682bb06de053c0bd81a38172143c28486990d2e078c04e809f030a0e140e482270345053e1b78bcb0ba62774356808f0a1e14a42e289e9034a25940e990111b321da43b5876f00721d4c373879d1dde250c1d985df0dea069c0a785ad0b521d247f842bb855e1ab411a824d0492143c2e2869f13d2069415d8964881f083c215809b02fe0924107840f0dd6279450381df0d62212634f836f074a1ce43b88b4307a51e862448a0c8dd7023c1578bcb13c61ab434f836f0dd605ee4b281d31662131c1e9876b0dce05ec0a88383139d103e04d817f046a0924107840f13ca281c50782a103be1ac44de829d06de0e9439c87710dd61e6e808896e8dd71424574429d8d62077c507850f053a25bc1bb84c90ad73e9c1d2429d854226f405c86b103be283c34b868303c6027404f822713de272426283d30eda1dd438f873b0a4a1cf44ff829d024a407a207c235049a092428782af13c627a40d289650b8a1ab415dd0110ede1e7442441a59796174c4ee86ad0172171434881e3013a027c1138b31185616b426285df0f361e8438f87710eb614941e989df034a0494595417f841e026c4ce868305762e8421589910d5e023c4cd81df02fe103c4ad8b4316061dac37388ff131e0e0c34f440f979602e428785090d321a5c0f1809d013e089c34f8185070a07240d1cd8b1f9d05fe4cd8205134226440ef86af011e171459885ad098a0f4c3b5876f0ea21e7420785df078a15ac2a5417d82fa068c0bf42bb841e0aec40e86ea96871a2c34184ad0cd91bae047895b0d0607bc1d8836f133a142c28485c5204a0ce419081a106fa26844cf898d0baa263c35085ff072a054431a86eb0852266a375c4e50dd60eca40ec68303de0e1c1d842bb933a2f2c4c886af0612083c28482bb06de2ba44ad81d1074a1ce43b8881d16070f4c80884ad149a2682574c0b903c602740c283811b363f3a15dc2bb103b20744cd48499686177a40ec42b041d089e34c86971d92407c0e48fcf02b2089c01342bb8d06267434f8ae91796083c05c89910d5e0c24287868b0d2e077c31781e3013a027c15d8b31043213147e783d3203e05743b68ec9024a0dac38f8c2b132e0ae4800469f8d161a0c337462f92b626445748b031752404215dc99d1796083c05c809b0a1e1a6434b81e3013a027c59882bb020e045c7a781c88577023c66382bb0bcf123c5c742bb9796174c4ca899103be1abc184881d0a521a2c34185c5064e19bc6158ae9022216b426283d30eda1dac3b787750e3e1d443ce873b043a0bac20685df0d4a15442f383e906e618ba107c09b041e2bfc0fa86830d3e0eb47768f17140e07944b7836f11a621241be838913aa283c15d90108d3f083c46982cf0ba627d405884eb15fe17146d9896f039e1a7a595cdab082d1a7e19b83391242283434f848f1e8a281a107cd77059e) (ReplayFast.packedGroup 6 0xf9c50281691bb62de421d84aa82f70afc5bc416593ca053607c8aff0856053407c83b3055e1abc0b28aff001a14fc34186911336077c598817b0c4a069a0bdc5d30da616e44ca80b90a22143c285869703d216043db8a5717c2023c2d3850d0d321a2c4ad80a9098e00541e9876b0ea210341f3817b1331069e0a680f9171e0abc4cd848f198d05ee0b484ab1bb63d9a0a6c00d0a7e1a0c348862502990596006853f0d061a4431280f915fe10ac57a83b30ba60034288850f0a161a2c34b86830d22053415786af171e26544cd85bf1662123c66381e90b02023c5bf816512b6027c04e81a3022e19c40c387c282cb077c2d384c707a61dac373875111fe10344c783e713322e540b4866b0951053607c8aff08562e3c24489e282771ac42b540f98766003429f86830d2203e409d862511a627940ed85d313ea02c42a3853f04d209bc19d821f139228342ff89e50d56174c4fa84eb07220a5434585c512422f040888d790e421c7c1b781ab0ef605341aa82ea8277003429f86830d2218941d9800d0a8e14fc134821f01f205ec2e9813b043209bc184854517121a9c0d482b3085a16fc0b2840f0d161a0c2e281d720621c8438e875b0e6a0e941b7867109a20f8c46783cb034d06a607c8b890d4e0ecc00685470a7e09a410f817b0ba604ec10c826f118e10b42df840f016217fc1ca84eb0d1617140ea811120621c8438f875b03561dec20a814d09260f944f084d1095103e61d9800d035210ac29f86830d2218944f28a070d62151c29f826904420a5c10f85d301f10bae1b689d4835310ac1d9800d0a8e14fc1348221052e087c2e986830d2218942a3853f04de0c1435780f91412123419d891e834f0f9c20940f98a8a14fc1f183cb0a12143c666854704d2086413783090a521a642e281df0bbe160404785e90676077c18481a91246272c428884d13ee27c44b88111098e0f4c538876d0ed21dac0d3871f0ea61b9c0bb821d05d6104c47f80f90c02180c1f445e98a22143c7f645df8b8a07a40f181a90916248a0d4c48f1226246c48c88f90bfe131c1e98a710eda06a438f821c87d30fa43764305860a278a1d9c3b30bb7284446985a995e227920c2c1851796279415089bc8b27245c48882a91241152e19a8ba08767142c2848a90829f2e6c1e6409b9db604a2006c511013608140a7858704de0cf41d9851101360814006814f0b0e09bc215833b123e0cec24489228767144404d8205029e161c137833d0a220034215848b06b3123450443058912279a176c02f12b90ad64328cb919620fe46594275940616b44f540c998f231b42008bf880c3278c026c2a9137500e601788f300a23bfa006c09b029e003402688d30b0e081413780390ba60c144de40398a52026c0a78233001a01342c388d3040a09a410c826f0612142c28485d513ea0a5410f89c901920a2c01c8adf019a1bd437c86f71da21e3c3618a8718620f342ba8c2f0a060f742d98407185900e604d814f001a01343418529040a161c13782690432142c28485d50516087c01c823311a60c244fa8295139203240308beb194a1c642a98ca307ba152a01cc30904660e842e5834300710326058828b0b8a0ecc10586f50df21bdc76887130d860ad413a80cd18f203242ba80730a0609da13ac39509d6329c67c87a90aea15ec20a85030aa21aac3ab875904ea1c7c33e835905d90c16153833513c901ae0938304809b01ac02644298e460aac59f440b866a3bb21abc03d041509ce55e86f4809b08cc102850b0a52284414585d30b0e09a414a8165009a17642d5854b06ae1bd437e8ed10d9e09cc6528c3107ba00d4066806900a237821abc20b15be00bc5fc4273950e1ea413b8be519cd013650885d3027608cc1458587040a09a414a821f02f60864137830909d614a42e2827306ae0ecc10586f50dfa3b44367840b00d2013402883dd1bc5102e63c8c7d165e18645c443b3805e00d45fd4357878a28442e9813b0516059429485c501622cbc5c486a70bfe082437a8ed106ae37b430c8df086af0e5427587a9082a1d5c3aa87590e3e1d4433e82ed08160d6467a42739422174c09d82330516161c1028269052a059410f817b043209bc18484eb03ea142c29485c5159a082c37a86fd1da21b3c36b827306ae377c65383fb080a37946f583ed0932110c6f44357918e1ea40268bfb18c631bc0398cf5085a10141f68093069631dc26984d106e20e3c62b404d809a01ba139ca110ba6171413980c9019a329a139c2b3106604ec0588ed1072a0c242758a11051614a43d484150eae1d4c3ac871f0f320cf45c486a70bfe177c33e82ed0ada164c2f486f083cf0acc464413b93ba0acc465406b8b0e081419a826e8073248446989c9141a0ad40ea903102221c4439086f70dc6082c017803902750036035800c819330cc14a8c2880d71a0c6d480a6801f00f4035400d829e161c119809b040a142c341826f04d2086400689e511a60a9c4de85d3052a087c4fa800f00c2029c21689ef1e36079c27e84d709a6283c5028b3907ce379a030c591137a174c4fa80b1040a161c134821f139227940ed839104de08cc29485c50676248408880c909d61ea413b807711f9003e46989e5054e26f42e989f50a161a0c00780a7085a27bc78d8de507ce3dcc2698a04801f234c4f282a7137a))) (q (q (ReplayFast.packedGroup 6 0x193a3abc67d0e4e1214476475587f6353239ec0510e7700bc78047358a6e2ac2091c12320791cae0d78baa8e4f256449982a912591c664a98931055224aa327c64f14491bae19d81488d3314d457146018d321a2c34b86830c011aae2cf83f08cfb2a0452282a91459193e53a82a91479193603e807b03910fa603e83e88c6f035c05c81848c4f021c0e446019ede08c2254c1170952009a2e7c1810151171681182308b530084086456b866a0eb21aacec10ed102fe00d80bf1f9d0c561c48f44844f131c3dd41db8fda0c54434406193b225ba006c1db0c6e01840ed800d0d06089c0c2406183b6018400682cf11a6189c1a185a883b70d54030800d03b616a421588d283b7076c265c3371dd912a6080814086ab018438c41db83b60184391431d851a26e215dcb0506f1076e030892083530c743004061835210ac00682bb00c2076c610818506aa003415d848915190aee00681a903b61a0c5d08335066e33fa0edc00d0576061431b81da8577076c15d81a8882f0f5423941db801a076c546800d091e105c03041db83b6105e21581a883b71a0c0d48ba1001a105c19a81da882f1a0c0d48ba1001a0cd42478416892713a4265863308531d843bf435b86b60dd40a8872a882f266c15289ba87b300bc77f88f284eb165c2de41db937e0a944cf41a9801a1a0c1678a1103520d0c32641a983520034508840b059d06a60068b6d0d060b3c50885cb085100360d4827503b61a440068495140e0f6423e89fe87b31bac327856a801b09d40068493141900360ed80b9001a09d4423884b19ca1c9c1ec892083b709d446984a903521bac2e9827513ea02c40068847109633940d485cf0d161a0c2e28691141a1c9c49085cb15a627944e4830f03b61aac2ff8417092711fc4ff4433858e0daa20bc39109d63d447f584330796281420b875d0eb21cec33e83a50c660dbc2498a0e8e4f09d4391c48d14191c764b78377141d12a613a81a90e3212a41aa8920895309d425447198f42281a388ce6513ae395a376cd63088635321acc019004602a213ac1a904ea0d64375c691092b0cf4481435984ea10ac13a81a906b22e243758bcf06762b1423f84948dd70d642468b888dc705745bc45df86762b12161c32305850d6613a840b03510b0e10f82c284eb06a431b82750bbe278c45980b9001a17442e7843514120d6448f83d90d4f11fc4fe435984ea0d62352c03f021909d60d4863704e9193e08e902086ab0d1c31342758916177c0d4800d06aa1a943538275096311f4500427583be02e435685cf0d161a44241891d1f8e2b4c4e385ff061e2dfc2de89eb04ea0f4c26384c5096225ac50181d513f509d61c886ad09ca17143b487750ef21cec39e836f0d161a0c3378a0304ea193c19d8e4a8d4f279c24189de85870b0c18046a59712120c24ac9df056623321aac48b0bbe173c2e8800d0d221a9405c8355092a0f6418e89228d4b12245c443d983d20f647e34495892a149c08e83c3077e11ea32dc3c3077e11ca31bc33d0c4d18be585904286530ca47fd821f0ee5177e0d485df0686189e34186910c07162431645df8bbe06a434185cb0c03248c2458a088bd30cd41c483ac8bbf06a434185cb063912563f287e70a4d10d642188450a4d0fa60c380a886070b0c18141a983522bfc21581a915fe12540f4835501720034341869107d2212c5038ce501ae0f644ff84830b0228321f4c1a915fe12540f4835501720034341869101ae0fa4157883513c633941ec89df0b0210d21f4c4950d061a444cd83e90b030cfc31443e983522bfc05c849503d2035c00683e907b2265c21ac483171d0cce08d83331e090f6634c86911ea2376c4d4843500fa00fc1ec449583522bfc21584950ad72484254c48b140d125620981a9198e0abc24589e2892716f433744139336122c48041578c6e055c24a440f88e624720d4c1a103510ece1ed83e286ab08040ff86d2863b1234244891e835306a418e8eed06720c1c2468354863b1a0c348831d067218a218ec3b306390fa640d881f19c90ece1aa848f060d0d565f38920863b29fc5034307979a2832182ca6915250bae19d8d9083531a0c0d4416588f2059423942ad81060a120bcc63302a6196c3da81788547093411a8c26852f123c48c426784b208fc1258d7483ab13547dc41a7861209ba093c127034e231c15088c0834f22e4093caed055a0a8c4db40f9824e0c1a006c68301f206a400681a71241003607c8683001a06a619b8ede801b069c07c8683001a2e840d0833519fd00360d380f9001a169c3418be7066a0eb4776836f06fa0e241c3831c834f00342df80f903523d140d3800c835306a450381a9001a14fc07c82eb0e9d06a6006853f01f20bac0d48683052e07545e6826713350bae34186910672189a14bc1a901f20034341829703ab0cd40ea4297891e2f3214acf9107a5099e1588b3a83af12144d641d5875a06ae1c485be8353003407c90250b7d069e3358a5883471d3c503417f88562bfa0b2c1210879053610f832304cd03e607c8aff0856003429f86830d2218940a683b30ba627d450380f902ca2bfc05c800d0b4e1444287850b0d321a2c34b86830b7e27bc0bf81e90b02023c5bf81a712de068c04f809d0ce2045c0c381c8834f1ac40ef86990d16131c1e9876b0dce1d4447f840d13aa) (ReplayFast.packedGroup 6 0x7b408d832f02910d061a089a68e0f16dc3838f4c868b1aec1a2403984a600e24d9c28d150d262e146898292ef13c47f2456b86fa15aa43cc5ef059120762a3826e8fe3078c0cd47ef872a044436e44338c8610ca32ec6a10cb91eb619083aa8da70df4313c3350755174605c86d31db207242e88d8a850306dc0cc40838502020c31346ed8fe21fbc013409b81360722317c0f505b917ae376862e8b7714d429785391d7d1636221845b19e1162e289850b0b15140628c85110b150c6e28e850f0b750bfe4ed89f106362462160cee11c590a8616082fe85071a2c1b54095819a025204cc03302de026204bc501012e2ddc14182a1005207141ce839f13660ba41868b5f12220a240478fc68a03025c5bb8283054207141ce8977055241244e48fc7061a2482150c39f07322844587428380520e6c1ce839f073226dc4e1897705d20a0c1408b5f0a362a8a04bc39b0a022e7440e8f5b20922b0c5c884010f5a21e404b8b8305420aa41cf82830b1a0b542f58b1c90f3207482481c503660e7c1cc887901ae284243cc39913c9025e15482a713a20dc41b980968f5b14043d6481d8a0225dc3d6c7ad103a2e0a3d6c39f073626d41cc89b70d1e1a1c1b783730cde2702280c39b036606ec1cf83990f5a0dbc81f8b4b12ee2b044db89b516ee0d341b88b5f12be0b3428082888f5b2e0c3d6881d85ae2be23d6c39d073e2e0c81f897713660e644db8029153608fc4c58219038206cc5bb8265061a0b6c0a089108ddb0e8440e454d8dda11742238e8889bf16442db40ab808a3cba024c0490f5a2e62024c4df165a152402483dd07c22aac5d68037037a00b409880ab046615345ef414f819a053a26fc9f709be00dc27684f3085a2aac061887907b127de4fb8aab10f214f401e84ed09e610b4061824b1e011eb622d8bde8db31b643d649f787c22e6243cc4f109e6013c028887893c311ac7df49dd8a62094c544427384e6082a239c60908e5275e19a8f4682cf059c4eb464983de0eaa0b4c1690c920daa1a2c34503d60eba4ecc6091d99275e0b18026939b1acc2c0464582d23a3a320c6410c8a149a2d4c0130b5118362ae860d0a4d271e00e810c82ab00fc0aa49bd83263f0a4d5c6c11f7d05560c88f8e80ef3b4403b827902aa1afa4ccc61f0af5127635b83ac8873127421e84390c1a3faa4cac53d157d2626015806892eb1bd4479495d8e961bfc47949598d723de20efc6550a6616c209dc1df0275254e1ce860b0d3525262fe8691043a086414f494381162d52499c38d0ce924c653d8230925f0d8480a49299ad235341fb8d5a817b16e405e83f08bdb17c42f6869a817b02f476c491d8abe08ba48dc10302163e6a487c6bb06723ba2486c6bb174124262be890892171a2452549098b06085a47fc6b30cd914060478198812f14047f3809680df182423c406d80de000403648fd8702407247ac5650d3523c635c84fc91db16841f648e98cfe1a2431248e78a7e144c2cc86230b15238e12588e0829f01442ec852b04b2053a422c58f206d037606e80db1bfd019601680649087064c42247ed8b4e210a307c63f0fd917a635b85e88607183c18142c38c1e0b0a470c53715bd075631e81d480d7184c035405d8ad2017246fc3bf1211237627588fc91b719ac17248d989321e6a21fc471087d233623e848b123922ce44c843111411f0e4ed87c312cd21ee4d789ab090e24323d8c7b11f2e11742218d6490d33dd426a867c90cb02e406b45638ac608aa0ebc1d7121e120c48541d7891e075a428c6ad16420f4a426c72b1e0917562b0841f0ba921260f4872b02851c3622384591d710c6622f8457088a357a151c1ef07123da2133c26705462972189c70d00d10bce18c83131385089651c8fcd0449091617282f305c508de4268237183a30441228c12846f21241288237184d21264248c46909b213412d8243049e35d2426c84d1ae6091c6c9484d84a608e46e348498476308a228c451180e30242278c0e88a32124233845118e52126632845318b9211601f867c8beb17d474b84451d1117d6221845b1d7503d62fa80f4908714d40a54833a0462c8a317c62f122d20763178add12451fb61c1836c852f0a5c4f84727976e123439347c386e2274238cc0ef0871076e0ed87188f7714fc2de47b7842616f2007c53d001d1c9e244893083b71c9c18d81da8f6b0efc1de83e28e5b0b24171435da0221cb41ae47198e321ffa3d7c7af06e60ddc4ba47af93120dc451d479d949e0f8a3cdc59f08360fb23aec4830eb91dbe5318e7d0f5e10242028e808d5f1abc720465d8b5a19723b0c76f0ec11e662698fb88ee709bc17b82688edf1dcc159876e8eff045c0a4477b87aa2a1207ac0f508791de6268866c8ee71dcc518476191c21d8447147738556284a3b8c6a314e11dbe1538a188ec30aa446c475d8ec21dbc46d47598eba1d623b0c77105560a9c51f475d8ec20acc3ae4771943e0acc51347598eb223c23b7c8e5055223aa3b0ca43054e28aa3abc7570ec2291c1538a2e8ec3237c51147578eae23d23aec2ab14411d6646e82a911cd1d5e46f88e88e4f076c18787e88e3321ec18688708d5f05745be836a874b1abc1d2467d81d60432327c7570cfa193c38c8483129119f63ab867d14f21c9a3abc7570c9e1c64241892f055224a2327c48f090e)) (q (ReplayFast.packedGroup 6 0xe1c3d6449d87121272475c8a90ff6121c44b48e587820f0c5b248e3899a1304408435d84e20d720afc4d302bd03062e983bf0782030421148e18c12196a33bc3bf0786047423a415f82be40120cdc0c10ced05660ac8103033517c62f88436917f07941c3819a903320645ff44a38d36128c45f48d98cca197c34d48bf8bda10f2195c32b1f1112d60e984b5052922f64dc8993054a27ba43dc4c903a63eea1ddc87b046a0eea43dcca1049a322a2ccc5970b321a6a3cac1af037e3f7c1d8478b801a03e23a5c67f0bed18b6359862c8dff123c4b846ef9b3e266a355d0030d561bba14bc29713d90ea649783a90d351bbe2dc829a8ca7279c2f1cb87141916c62d88d3908b6350a2d8c45d08be39620ebc1d710f51596244847d1359148e71784451c6d127e6a784571a9110fe22e845b1ae110be2b2860907b51076146859103ee002413b43bb8482326a1adc3871eb102ee05d80b507e10c4e2f282bc84f329dc054400b869a002c13c42c18b361eda121c6b90c1218b20b5c6b3121619ba07cc0b9053d0376304847680e7167452b40698236362a029c61301f100ce0b587950066101c0298d7f00e608cc47086fd0dae1b3c37a8ed10a6e00cc2038c35005610046fe8409019a29ac03487b9027204c409b800900a237046f980931bf6098459a8e031bae17642c88cd106b616c2029c0730066101c0298df304c6097406e8e0280a7101c0198073186a04e412186c91da21e2c3a5823300a6380c29585d91331014e03984070066102470084011bfa0f7c12f80531bf5090e11981cb819a01b20b5c033080e30d4015807304661b4437f88e11afe05ac70183df04c637ec5548df282d7101c019807304661bfc4708d7f0da230d406686ef00da370409c825d1be5044e027824280e7101c0198073186903763778dc080e701cc06e84070066025c5b084091c0210046fe81131bfe126404280ef07c610641f783ed0112146c21f81c8822700cc2038e07077610bc203803300e6380c29584011bfa178c0898dfb166a10646eb861902d637042aa82470ca63b520b5c2c11f3d044e203803300e6053c7014073880e00cc2048e01080237f403985a50116148c6ff84450066101c70340738066101c6eb8033080e0f7c6fd8c3500a200ac066807300d2019c12a824b026237cc6bf82d91a4101ce0198407186a0f7c6fd8051022637042af80cd00e607e41db802b01ba025c5b084091c0210046fe86c90d9a3b4435f86d5083a2a1c66880d901260a2c1a5816d045a016402a81c9094205aa089c0cd0056044a06ec4070066102470084011bfa072c1ef8c351bf600ac0668051093e22f46eb80dd1b82044e11f8313136503762038033080237f42048e01039630d4066849f117a06c42af80dd003608b40068ed881bb101c01984011bfa102470081cb186a033424f88bd07be37ec028802b012e2d8406e81131be6095403486cb0dee238c0558d7e8227044c1ef84fb035e04fc46c83ef07e2126423a88be91b3109c79082ce917f167c311894681bb00cc20384011bfa102470081cb186a033424f88bd1bae01cc0fc83df1bf60edc028802b09f6348409880670d921b3435f86d501ba024c24c816d09b522f61ef8dfb186a06bc2d385a5011616e40898523084e37fc23a846b11d622f42d682af04aa23bc4728df30d6e0e9c337449f8066101c0e583df1bf630d402880cd0056102470084011bfa08cc03486c90d963b4436086f711c635fc12f80539b8226cc029808b1bad072e01984071c061bbc6e085d90a56102470081cb080237f424f823307c62cd461a8dd7019a22fc2bd86191c0d22fe2c8807300561e043c487851da21b3c36b878f19a201b404985b102620d6a377c033080e176429584091c0210046fe82410aaa15d43c08ed10d8226cc6eb808b166a014c6fd449f9f46380c61a83e30f56033412c8b3508323e7c02e88bf1dc223647da40539e0e014c235841115c237fa121c2431681053e015814e883b100420380331bfa006c045822d1bae0a2c54341138b42127c1f94085810a10741f740e388d637ea065c49f11d903162228e06806727ec019840107c203146928e11186e3ebc2a48e131b0218644ee40c587c200cc4e08d2b1802031469384451a5903164fd8051005600cc2048d2915de2bac1db842f0932293c4a18d011a2607d40398591007225d44ae86bf0196031403b8fbf0226038c37749c187c227ec1e584010812011c4e08e1d1876386c2228e1501d6293c1e4850d142127061f08faf0a1a152458b8a03138211147104a0393f6280c2228d89187a25744f04a039b0630e44ee86191c3127ee019840108120f746918e0d1c123ebc2868e0f088a2c5c70549c187c2385a019c401081227ec00a80210792142c019845f1c26148c70e4033938200cc0988447140528467b38469142227dc50c8d84942328446c049fb93f62704527803308021024098844714063d9c2348a1f13ee36041f083dd1c2228465088e08943f293c6c283e107ba386c50cce0d142325747df4a03949e360c1f083dd1c2e382c479825314032bf437e49fb9382293c20084090a3614341e4801308be111c1ee8e1307c20fcc4fd8e1b0932385a4fdc51b07e20fcc20889fb093238724fdcd831c16257459949f7893210f24e0c45f187926d610f829e865f) (ReplayFast.packedGroup 6 0x16b40e9454d8a9a0f9c0e985e30122204c2d688168bc70efc1e083c319b211ac671454d8f6a228214ac42b084a009400f802300320f041e187c50dda1fcc14a84d709d61f843fc809108620f9c6714295803e006401280230dda1ff423483bd0786200418d82950b5a04342a644d9910e22bc18d88ad0b5a10940e983e7112110d641f88e1086a20ac4434435907e13641df83c308ea06dc1e0865b0d1212ac33b88e10869136641f8677077a0f0c26c86b106361f1c3fe85e310011f1e470831b077a0f0c24688af0bc622b2358c67709ae1ac43f044d989b220fa3dac2ab05660b9c43047218faa0aac15982e710bd1ac61df83c308ea06dc1e0865b0d1212ac41084e089b305b41e18677004a0ef400c810d0f6110d626c88210ff6043e24487fe81c71484287851d0a2e122c24487f51136200c3da858911320abc41140c5821e038c062880f086a22741de83c311320c6c43f85e38b5a17d221ac51d0a2e143c29084d7112e122c3fa81db820e1ac2062c0c501c6043c21a81db08fa220a2e6c47f1151148e23e84810ff5076e062810f01c610d41e083c303b6148c23e848108fe136445488ab0ff619141a2887706e620d2291c47f07820314071810f086a148c0ea847d090222a444f87fb08620d142f183e7111a03042e645e3877a0f041e18e7b19c6116c3e7452388fa204221ac481086a135c3f0847f102a10ac1a287c710260acc41a4435877a0f041e18435102e057c452888b08620c6c212889307ce39ec671840703a510d623f8481086a1fa4443880d050307b419f81070502260225ac3bd0786041c7cb443589020ef41e18435102a1ffc08387b0886b076c24083c107860a543f084e1068a191441a837310150a560af83bd0786109418d8295086a1fe445085ad020e153221ac3bd07860f9c44784310b5a33bc1fd8e88852b0ef41e083c303a616b44598ce3080e39ea0e9c3bf07820f0c755846b1d35038e071847f03a5076e0ed843507f6178a0e9c10f107d038e08781d301c621fc3ad809108561f5a071c1d3018a0a5425a80e3106a1c843ad87cd0a46221421582b30fa5148e1de83c30f9e116c3f785228f9f0ef41e083c31d5a0fec74547cd877a0efc221844508d639e23adc3bd078616362c68ccf088a335a390c83506ee0f041e188af09d6221c4518425086210ac44887dd07ce024467140e38d620b3440f845b01c51ac61de83c30f6112d67a38339066e12043ff4295818a076c21a85e307f620e20e9c10f018a0f0c0e982950bc6110c22d8e68852b05b41e083c308fa120445487fb068a20d41b8829510ed074e0b684ad0a42143c28e851707820f0c44d889709161fd41a2883503a60dc443a82958c8a136a0e9c51d0a2e143c290848b0fea0d1441a86b10e42074c44a81530969074e0e983c10786191443a815105291c861de83c3088e117472846af9cf611ac73a45e3877a0efc1e18e5108d639322e6c4270f9910d61df83c3197e11ac66142ef8a42143c28e85170869076e1df83c10786396c2358e5e821f03141df83c31636196c23a88e10cee1a040d781db0d5e23841df83c308ea06fc1e0865b0d22108c44881b70d1212ac45186770ffe17f408787cf05de1c843ad848b1152221c2e6886705ce10ac2f146af818a1aba399c48d0ff51abe32d85fd077e0f0c58d88e10cee1a0423a81af03b6043c3e782ef0e421ccc0df83c10d22108c0db8689095612b4412882b09c212343fc88010fe6125c2fc83e70d5e1faa415c677091a1fa6012801f0046006437647cf877e0f0c33b88e116361fa4438848f10da10ac43787cf05660aac173885883b70c240ed4825877e0f0c23a81bf0782196c3488423036e1a24255810f0cee238458d8025003e008c00c88210ff21fa43ff87f3072a12243fd84d708561ff43f086ed0f8a171c0a983e7039e02c446e4821877e0f0c23a81bf0782196c3488423036e1a24255867711c2009400c848d0916228c44888a909ae10ac0868815110e1f7407d809107ce320a40fc3bf078638642358e0e81c70ef41df83c301c637fa062c0c508b6110c1de83c30f620b4470c40c5877a0f0c3d882d1077a0f0c0628dfe86af14f41ab48098c160c022e1c3271f0d0af61a682bd0b863d320edc3af03b5200e4ab88348fdf0dbc1d188350fcf1aec1d647e38b1e0fe42d947cb8a6a34223d6c2e710b91e562e485c70eeb2174060887c8ed31a2433f862889d7134447242e785ce068441a447b801a3ed2173c83509d61da43ba88070f960e1c487812b05ce007c28b83bf07863d147ac8fa9066a1a04117879508f623ac3d6848f11591eb61588823090620923bac7cb100e0e1c3ba87fd1eb20cd415887e28ed313ac41a87cb0ed20efc1e187ad16360ca419087e710262264487848711591f9e158835b10051eb640483871eb20cd441082b110dd1da641a84eb0ed220243f48775870e0cdc7ac4769906a0ca427587cb0ed2200c15888128ed31eb441a46c785f208ba0f2c1e505c113ae41a88ef0f96073c06085210a1e147428b83bf078620ec42b84eb0162207c194882b072a102c21a90110ed21dd441787ef0d8e1f9c08781150b9620fc340847a905f0f041e1815302a22104322882e903f1f2c40f82b1109523be41a849d0bd21adc00f851707120c841d8822f0362003414f47ad83ca))))) (q (q (q (ReplayFast.packedGroup 6 0xdc12c8697038e13c427983e307963e7c25d829f009e406c5a6828d0896260c58f81bd00f21c121fac4910b9225441fa45c981ee070c34284ed09e206d434986250286251a248c3d1096e0fdc1fe8037095a1a343428b9f07ba2acc5d9894f04b219b45f484910a5a18645e88b29175e1e241fa80798d9e01e21e8cba507a112de25b8575972611845e444b78aea12dc2ce8b53154a13cc276842d018600dc0e184f1036a1a4c2258b270eee050c2df8a4b128d12de01b8bc707ba2a945d385d904b212da2bac0370aea17342ec8bc68aeb2a9401b85c9164e094c2ba85cd8a8a16f22e4c0370a9209642de8575896e0f745d344b7806e2f1c2958051006e25042ba87810f121b0436789e100f224e45dc444b805e1d8c01c86f5089612ea248c4ed09e213bc248846b14e61314536444b8e12262a1e8c4ef09e624d479283d1081219cc56c43d188962b5a161c4ed09de0f444bf84b713090536128824f0191047e0a6821f05860844109811f092600622d2c5890c55160e244848b125915ee1318f488af3182431445778f920c6c15588468ae71dbc41b4561822e050a2adc8cd123e12044fe405780b6015a2a6c5830afa0f0a293c6ad1f6d148e73183fd1cd50a1604585a505090e160ae83850fe1148604f86f28a3b027404f811689ff00f412788b506ad01f603e85ce826f15ec27f857880f300b403c40cf819e04dc03645178ac223d200cc019200d143e00c864089d7006430641678032059a274c0191e45056e00c815a89cf006448444d98032246a25cc0190efd048e00c81228953006425444b58032156a253c01911ed129600c8fd2892b0064785449380323392236c0190f65111e00c8ce8886b00643de443180323ce210bc019042d0f6600c8ec8822f006408b412580320492013c019004d0f0e00c8526878300f44ca42a182323c1208fc11f05410efe00c828b06363e6a1dec25307b10ebe0fc870e872f117c38643938c0e12521c8c30d0e050d667908d96865b00cc654432b8c12292a029c31b00a60cac3e48f430407080c418432b80a60c6c06182a7129617a4418405380a60c6c101c2a9108d014e418820304020e4c423805310a61a8419683690c620caa196c84710a61a840298393105a18d4195c31b1036086c2e4839703fe0d641c88501109e1f942b985ff20622cf480440539052080c0ff805306561f9441e832d090e213a196c20303fe0cb21c9c39303de189a1c9c39303fa080c16e4393866a252c18d432d865a2022195c20303fe0caa1c8c20303fa0cdc16e4359840607f419c82dc868b0474037431b904e0bbe00685f285cf18f433842b980321a244848a4a85030cd41ad41db832602047e141d18a061d0a0d6c5550a6208ec2bb41798956129c31e84e2822b1c9437b410f8d1619c2071c6b90c05031649d8cb481831a2433840af960e3e14741840119ad00964aa8e651cae0fdc7364023817226d200fc36706d206b433f83ae8033007c00c867711c2043a00fc3bf0786006423a81af015e196c34084fd02290066057801f003225640bc80251156008c453402582f202bc00f801912b2009440880e3077a0f0c472889f086212e4742845b1d71008e057801f003225640bc80c1004a0f041e188e30d420cfc011889f0ed21292011c179015e007c00c8959018a009440880e3077e0f0c218849308da3a7a00cc0e3004a007c057802300320f041e181d103da13f47bf842b084a19fc051831b094a153414041d182f21734071417988fa038e012880f003e02bc1e083c301c6225c52c81ed09fa20d4478869d0cfe1ad40e8889b094a227444a8377099a17e4386817882bf3b0c6a484471d0900960ed801f815e1484287851d0a2e057c00f87f5112e0094394848d113500960af801f101e147428b850f0a421fd40578025077a00641e1810d01f60a567618d490882351a00fc0af004a006417382b90a46043435c842509fa06b48028481004a007c01180190ff21fcc14a86ec85730ae40578a59106a0bbc243842b115a0acc3ee42ef815e296441a842b0ffa0acc3e242e785ce120423f87fe85cf02bc394852285731fec24388a8852b0f041e1843107ce1abc22e8d54850311fc44340af815e0ef41e1828103261ec2140c359015d074e0f08f7b0331043e245810e82bf13d4290850f0a3a145c291848b0fe9045647086770e6622a2057c115015e0bba08ac47d086903161c8839705ce218a060c5c70b9222340608862815f10d408a831b03a61ac408a8435052a0c6c0e9888b018a0ae421587d3110a1e5435080af110218cc27484ad08fe138426c84b51f320a04435836f0c0a3c547a940af815e13a41e083c30c8a057c439880d0726054431a847f039e221c7cc8ffd10d502be05880af0ee9074e1de83bf0786074c2f186af08021eb466741d3877e0f0c39081d307f633bc2358cde822b10d414a842b018a0ae425684d709d6109408a875b068a1f643ea83e70f690d1626b8091100d045627488850fa62204406887d039e054c23f80b1110e3e644358395022a1b743b284e710e60acc41a837f06891ed635783c1078610c422d8eac8f5b11ac66546af877a0efc1e083c30d5d178e20383f90bc51c861de83bf07863a242358e76852b120414a46b187220e5c3d6454d8a9a1c84447454d8a9a1f643ed87df07ce) (q (ReplayFast.packedGroup 6 0x2ac2be82ad028e08dc1698f8905e6361a055c0ab0abe15f41568f4b047a01a60348afe81570ab40a380ab049115f6156895708270ab478e84b0855b0ab431581a8855b156c1568f2903520f7c03781af0e56410457f42ad8ab606a42be83df055a104c124c77f049235021b4c36911a11dd63ba8d3108be38da3e0c3d10a2e18523dac37d03423f5a3bac45b08ba34da156ca8505591c1607682c886d72e5447e84da86d3235424788b0855b38b46c5806e84f702e4156416186d20dac13d8160893f1c1451a83751491116624f84588917182400686b305720f42116c22d0916282c3ba89e28e0b1ebc4bc4199836e0662380c16709551b1e3c5818487030e0417140f199fe2482076c0ed01e1113618885be852b3b344a3415f82be0a54232844c818b24ec062870507ee32ca358c6b10d8e10042038d448b2f167c1f640c7818e1c042cb45a1873200343da459f8b3e16823dec00d1f6a06120d6c1ad0a622d423dac6a11e85162e2c587ba8e83292c2df4705927632c2380c0c714ce118c75e46ab8d561c02219c165128d0fbe21283ee862300342c0430b88660c2c4e18311122d1206490848113fd1c064a1816915291b664648993056227ba2f9c49d0b7d165e74a84651d1912ee25d87ba86b315a41ac45658aca165c6d283ff1921165e1fb83fb1931159664a8da3080a36ba0ccc1af0331015e0698056823f0c8c08f40198be6006221ac2ef086908f611e87b487e7126428583f30042143421e443980621b620fcc39f0ac901de0fc807684b7096c4cc40f381e610e225dc5970975091e1238700893f1154382445988b2127a382c45b0e81113622687051d1503c607881c88f6b00a411f8a98847b08f401447b380a6129a3d6cc41080e31223d2c4011c751e561ff81c28f131e245f983f917f51e2620383fb18dd184682582e28bc7092c6dc43738c220f42116c373122d01a603481e90b9a178c116477f8492304c11f8d72849308d412582491845022604483ee862f027404f802686170c5c18589128eef0dc45794373924a0dcc48a477586e6274a3b4c1030216009a353ca85128d12c625886a7141112c624484b08ecb0424080802685e70bcc4f3830b139510ce4c88901061a2632115c219045600a42194763923227ac24289ec8eb7277c242891682b7056c04d475598b231342338c0480b7016c08e83da8c63091c318474d95ca100442d47439fba1c922aec55d0c2912a60fe833b042212a2043c08716291ca60d88f028c8f09940f583991e123d2c394464388de0f422a6c6470c86153229cc5390a7a1fb46df474188b235aa399c0810845160e2c1892b091a28b2394c55f09d90fd652683f489d30274274472589e202a2094c01b02511c8601b83da838b06cc0e280d6892b12541f141bd9f1606f238dc6630c7a23b43b746dd8cc61b7238cc0d501a60722383c1b10bda1d321d4c39f05363b6402a8706874f0e9c1d44673813e19ca387ce2d07c51c3635984b68e0f10cc117470588c60a52308c9770c220f0a381c2db05aa051a379ccb919660ff465a46ed80821e9236ec66907a11b1e3aa8d5a8d63320464383f91905116622e845f08b23a42357c54716c516862d083d08d5b18541e84129804204a21afc35f010e2532350c6610cce0f4234dc2590c8105060d881bf0bda0502344c6890c3e187473846899c52186471245c18b2a16042e0436d96461bca161c36d0c8e0b0a316c6850d1218b234bcb790b811a4e02981b9036213640cc45678ace1b1a346cf590bb505e60bc84da8d0b1acc337427d84fa0b0a33bc0411fb10b0e0298213058519ce117815b07b2072232dc18f030e072203ec0d500f91936790842c80fb00fc02b807d0b9907860f08dda8c8b108c21646418a5e1d02319c32320b918c602785551515189e30f8cc48c4b13c4052408d811a009a311c0ed025118362c887068c0f0e8c519416182c2009a302c1b11f95180e1ce811b039117be5ca80f48bdb040408483be8bc707a405c81c88ba3092c1268c7a8b9f1ad47e445cd80b201540e4436386c607222e4c06b08750ea61cc82f905ee0ea404381c88b330cf431541238646048a02bc0d5089500de01b80568a2f00dc28b4595806e1662251c0370945160601b88d8875300dc1d4409b806e026a041c037010515d601b88788acb00dc2e844f3806e1c62278c0370c9913be01b85ec89db00dc49844bb806e239a25bc03712a512ce01b8a82895f00dc2f74495806e237a248c037203d112e01b849481df00dc0774441806e1f02219c0371edd10c601b862287eb00dc21843d1806e1a6a0e4c0370391070e6358c5b080a2fca0dac3770275012637b86c3079900de1fa80370092070c27684f1036a13bc4a383d102850fd634286930c4a0f8444483f517462c4c2218baf17a90fd6444845b088a2bec5d78b96847300bc11c871a87a3041c26d42c388660f0a143c407001d071e0108286837b15944d74037806e13b44f684ad037a23ec01b8a290d0a1a4c2418485038e12cc53285811279071e342869309de296c2c08936837b12b434686850b7e19c41c6803709de0b0c26184af12f901e628d850d0b7900de01b83d100f215d201bc3f700f200dc1fe8b9f0a7e16f428d8f7108822e5a03cc3e1006f0f4427684f3096e0ffc1fb849107ea165421680c3153a) (ReplayFast.packedGroup 6 0x6440a340b780b6040405a809f03d214743a1405b820202d404e809f03d20cec02d8053020e158202dc101016a016c04e809f03d206442b0833f0a0102d602d810116121cac05a80b710920f8408280ff022e129428f87bb017615ca08dc1e90285045e0ca87b30935016e0808107084e04040f481431092027c28e85190a220f2402d410182020e7c1cc818503d204040e086ea8203040403481170b1210ac0f4863b0961046631f86b50cdd045e080806903d2052408d863b028e1ca41508117089609b408c835920b90466034879d04dd045e426810182020f8408081e90986045c09e80470e4a035a08bc325067e130c080842b149e0cec0f481431e9e045c0f48143023226a41148632822f0a2c18d811b03d23f1c0fc8043022d130e0808fbd01a63ebc28884c282030cec080833f0a020cdc19284c32046247436344c383d21d62211c819049611d2080c42708560cec0f484c30a720b5c09e81090202014c39284228a730c94355833f135206f2261c1e905b2050c390872b0a123c9a23ac78908e9031e2f180c68983175426184c112e5052e29c814a8bab282c266896c8b7708640148fa11efa13b22c5c9ef055e276a250c5bb09423a542998e92894314ac2968e968113128404445758aea100473f456588de1752287c74d0e21017e255805f0e0112d620183f91aad11d66318c5b08022fc221ac00d136a176a190c00d0bb60e7c1e841b986420cec19e83350371107e19d81a886430c8419c8afe883b19ac00a432195fe06ac00a4303837e0c0a163c3e104dd028e09f803f027a041c0514225844a159412685ee8587090420e411f85de047a15fc1e30ce501f6580807c84fb198438d41e784fa0b0a0ebc0310d3505861638160811b27a43288a0e80b72b2c39040158b7e005455c8aff0b7e2b2403c85770676051c4a8805b0676051c08380a712a2040408487291e96075c2a387b704ea2d8c2cd80ab0119016e35a8f7f065e197c02d41d786761ca403c857703ae12d478880aa83af0cec13741c793b6079c4f7401583723d1400a8951038e162c3e641c78b7e17a40dcc6530372123448b82b3124106e646a848d116100560dc8f45002a2bfa0dcc0150b161f0456480790b7e15dc0dc85471e92085c57f83990d6e0c843d741b983722d8c2a2903f05c600542c587c100f216fc21682bf0d6e0c841f187af083e071a0dcc2e3002a162c3e0842d03ae0c840dc8f2107c6160c173c2671b41075e1a482450ef6075a15fc2e30692091415f90031fa900563e08335002a151c12e827516c61f2200ac5bf086a1ad43e08323159201e417182e70a8a16f45b1857d079200541cd860f0b2a06dc23a861485cf10d42df82e305ce1f1221ac7c1066a01e4356854516c6143c12e84348a1f1ab43e0832305c606e62a285bd0b362d8c13a80790b7e143c0dc860f0eb91ab63e08335085a1ab45b1853f0f9b0f8c21683d5128d1f2614d85da8f8f234450382b313c51f0603485bf05ca151c16f82110f820b9c1e487c581ea1ec23e0c5bf0bd20b942a38b63085a1ab679085da886b10d42ed42f39db2176a02dc05b158a0bcc25a86ac8e433d3c1f189a90e411ebe1f1842d083e0f543e042e78d6a13441734795843e01aa3bfc3bf09263b62124c3051f0e0922046c577011a0f8a1edc3e3084a0f6a396ccdb19e632644ee8bf680b707b4212805b0291005600a80470e5911d61ee84748ebb0b2400a83c88c8b0e7417a859480ab38b40cd80548a1f0f74322416782ce143a3acc72b0286040408484228eaf00fc19d810c836706cc27e44eb89d63faa0e1c75703861e541fb8bf08eaf092c2b247338eb21d743ab47278eb212243ab470f98ca033466b46ab8e1e099a14cc3bf0531089611285e384b2093460d42258bc608920adc10b02b5075e13381d6884313bc2104643859a05a2320cf211286066a319c2670379160e319805c85531c9c5ed82a90b05158e193870e894f0efc76c4423894e3f1a02ac05d0452158c02a84228bab16542ea83d0821f1a0c08740c18d020302311ce1307f632b224dc18b03060722210cf750936190c3114225844a30721ebc53b20aa3bba046c42d07ae108420c808c8be318f42f8462582de33ca311c4ef1ed917be7468cf307f63aba2d9c011138d15f62f7904a844b0894630457587f6101c759455f814e042c0c48624880b10142d941c78b460d940e385748a1f143c255426b84d601a201dc03b006230122a0c2170cdd01ee03d8732893f022c35544418f5a2fb2202cee7078d0cce1998441080a101c72244419972100c65a441392ca024446343638c460d8a0e8c3c703a2190202fc1b900bd028e27880a2866738d47188409196103a616e80e905c90c7e3d7849e855b01147b2417f961a2672034c0691dda05fa08ac31f022a082a11ec5410791080635a85be80b7016c1f141e1898e264a034c2ad047a255c39480691f8e2bfa034c2ad047a255c1008f4b00d20ccc0f481f9030901a615682f30e5201a47a580a703c2104a100c23d055a255c1008afe8827266c23e899685e706cc0e08148847b0ab4034823d1e0a04740de420184021ca40a38fc71e0a00fc08bc07f022d08f62098afe846f080401f807f2092045c22040ab87be1912034c0ab0c5602ac2be823d055a3d2c11b83051e920f8c2b48068846f))) (q (ReplayFast.packedGroup 6 0x1924547408380b630f404383271bea2dc427b812f020a24440f7837d051a020c6ec4065810e32b40508c3d019a00ac12f8dc3001a007c71183271bea04cc16d84f700ca0dfc36486cd0c0a3b4436a829f13662d3c14241339bea37e41d188c71e8e1f9c4d383688143021c656801f1c4638842ec80a106ca234a096c141053d028600f8e230bb20c9c6fa805b1242028427b812f187902860998df4810f007c71183271bea028402d812d010e097c7108c3d0bb2248409784f7026737e432483a313c904b609684f71b8602841938df5001a03e4099805b020a24443da8344825b028402d83271bea37e432483a3122e04e461e40a18082007c71183271bea2dc40538087025a34b416f80a1070e06342ed813504be17347108c3d001a17640978a770952248209ac0a7064e04b416f83870bb61bb4006829a825b029c00f8e2305b6064c6fc8e1d0cea1964046832706b5021e1938df5003e388c0208f2f1c42095c550401f803e32b41938087014a17cc2ed4087864e021c00f8cad1bea02943248c3d02720412043c01f195a3e040208547064e2dc40438e07028a16fc5648275071a1a8405383e10e320a8413682fd0b89021e27b8ef508c6387200fc12d010e0c9c6fa81351bf20e8c1b288c7003e12741ad8aae826b003409680871bb20c9c6fa82db09ee30f4066837f0c0a3b642ed88c1071207ac146897b0b76370a096c087064e37d40068fb5025a0b6c27b808f187a2c8c0978ef5020a387445f817100c104b6043800d1f6a0ab46ec808f064e37d45b88b7316de37e416f8649074604144f289b7051a0a3c1488dc304be388461e8b230e561774096813506ce045c4e7806106a20d4c1ba81750efa27a470e85fd0b010ab61938df5055a30f469682df025e0ea402d825512010ea60d58afe86ff03348224365819a30f2043c59d064e1edc2ce85471eca0ab400982df129a021c34b435f818606e21acc0bb03710d161468dd8864f0c9c5278e06864f0b6422e8d2c862312644a142f987be383a162c2631e51075e2ec852b03ae140c20242859c260a146ec422b8d8e049a0f0c1b91e860dfc06bc0d7204a1b1a06bc98f001a01a418480d713221ef42ce8a5714a618dc58481f100c2266c1b881e081af08640148f430b4207bc35b866105f2035c162822a83c326440f0813a858b0d7c1d442b78c6a0dd443d4267a0320d34385873106f1091602986b30afe16142a0422580a6139c342421d937227bc15588c8843724a425a8d4907fa35120eecd2507f234820e1c47b020106f60728718818f297c33640b5a06a3f9c26f405780ae06e405a40bd81d20b741628365088d02d629f854703b1015e29f854703b216fc05a85450a8e14fc28583e30176015c05e8e2d20be0be418840bd8a7e151c05d842b00b6144413380bd1d8e122c52a40bd8f16409429f85470a8a02ec133850b016a015c32f86650856016c1a4839d03ba06f202bc0bb204a1b1c812805b0182292c1f180bb06920e74213842b001a3e8c2c1824508f602f402b80c7044a070c2c540b5a04a15142a3853f0a123bd410d80bb0cce3e0c16b80b484370c9c19e8d7b0d8d077654285651dc10766137806882c30b7c171811d837202ec7c040a58a8e0bbc7c080410b7e0474039859d00fe18fc1c181610f1602920b0c221044605841e1411d8082151c23d8adb04ea129a030c1d911f2016c03081d911f204741a3897108fe07744b5411d823a25b40ec88f9158a25ac10d847f0b1225c210dc11d12da076447c8ac512d611fc315897083bb076447c811d0bbe25b208ec1d911f2016c45b81dd09ea122423e897112d60d1408e89d9079625a4058821b12e613043b885c712dd086e0ec88f90c1227320ecc2b712e207640f9c5890b3107664b7895b03b20abc4b241d992de07cc4b6821b12e6076410e896683b30adc4b8821b12e607cc4b681d912cd0d0e10c80f88657182c7f942b783e60ada10dc32b12b607cc4b6800d100a123c242897112d61acc15c8609096e0f444b0839f0052086c4af432b83e625b4247848512e225ac2c4832a81c7182c07141f3868607cc35e8f1708560cd4030434392de2594159842b116d09062d28068843b131435188b703ba0f4c3b587a7043a13d4030834111f2090435d86fe84830d041d6834306b108761b7865d06fa258a0ecc6a3098a1aec02d81ef099e25bc47c895b0b5a07641e9876d0e3e243478c83b1061225841b781111f7619e433d821d048221422d7ca15061a249a283c5330e2e1b1438a878f0a0e1e8c2d785938ada17ea2bec84300b6028a2b9c02f134515862e4857c8a730b5c321451d86760cdc57f4177839e02440bb40d78b9a159a041c72b01ae02e404140c780b6368205ac05b016a36841c480c7055e162c55b84c713c5146602182788a0311d412988188987065447488fe833b1a043a5411783c60674081810b022d013602681050346123c54644b180a61ad42a0404d93c6013450344a583520cac2ad43b380f20b221acc97111f20ade247896c85430e0c00680731f6908a638e89e483f3176415b41b788e20f8a02fc1b700bd07a62ec86308287415c4f4411b801a03e4080410580b6164a080c9db182e27ba07fc427076502ee19e80b78856016c0d440b597b6016e080810700b6070408d405b816a040402d80b700a6) (q (ReplayFast.packedGroup 6 0x16f42f4859b0bb635741fb8d6b01aa19ac22683e909da0bec0b041d787f616f42cd8d5c83833c446ae41bb87c200e4607418d861235bc0a3862b0c3e012609c8922807335bc01c8c891f4a35c42ec83dd1aa601240dd40399ade063406680390377293c68541b7880e045a0d9cae3001210e20d6c051009506361ee8d5282eb094c028802f0ae6082c4ee86f5090e26aa0aac139049e15ca0a2c43100d1050614d831c8267303c09983591a6d04ce119853f07c20f7c6a78d530062014455486c90e1204cc12f8d110ab22f0c09acb631a3904ce6a7813909fe342a093c41301220dc446240bf814e0b6c05f82d90d1902fe01e82d90302062408380690426040c16982db0aee00fc26c81c9017e049c225802704be087c253877f02521a4434585f7149e06da093c1030312060401e803f09b202fc2258298817f173405f82830031045e01881d6807b00f449f8116807b10ac01e4117826600f2070c05b014d00f601e80e105ae3b5a070c13503821a541cf8399024e11dc421805b0e4d00f609a81c10d2a0e7c1cc803d01c211dc08b81278c9e016c399411785b23b5a070c39f0732210c02d85da807b04d40c9808f022e0a241cf8399007a03ac421805b05ba1d5c093403d822e025c0478ac70a7a00f409a819305121a3c34381bb0282113c0008b8b01c20d345ac8ab5153e19bc25584dc8283045c04b845b17a504d60478117026a2b1c144809700520e741cf8399007e05040c8814505ae1184224800117022f4c174867d00b61d820a2d0490052045c04b83c10dea3b445ab828d0f5205545dd4141828a045c5c2808f05122da45ee86870d1e19c482485bf16ae2f6432a8140828b045c22a8096826b0e7c1cc81350bb50506014839b073e051209ac1352092023c08b828900521a3c1cd8687073e0b6416d867102822e045ba8b4716b6195c0a2c28d069a28720a0d04900520e741cc814505d205041468b591692195c303414596ba2b045a2414180b60e741cf83991436284c50b84c50b5d04d68248b5705b20b6c5bd8ac1170904ce34381b2822f045c1cc839f0266016c0934133822e0e741cc83e11d8e0d240344117822e0f84014821905b209a208bc029043203fe1f0826c81430db4591872b022d021e0218c3e80e71624310806880bb00d411d81ac809f101c34c404b84961cea019c5430b863e5200fc53b005e093c10540018096370c00f8d89046a01cc711853700021bd43c083c11c0e0f841ee8e211c1e17641e640018002384c019801f1b1201cc711804b1b8608d47688709041e383c59a8dd905860f7c7104001803e36240398e230a6e012c6e1823500020fe470383e11c4215542ec8abb00e6388c00083f91c0e0f84710801f1b1223cc61e40018066007c6c480731c4614dc0258dc3046a013c1e0820b1c0e00041f08e21108a3bac0fb404f80e6388c0258dc3003e362411a86f90f1e211471083e100b900ce0398e23006638842ec804b1b86155400f8d890a6e08d455d801f1b1201cc71185370096370c11a8208806730f400f8d890096370c1f08e0707821bf43a2828d1bb201cc711804f0f9604cc01940738096370c039808705160a3480d8dd8810f012c6e180a1003e36240438e0707821bd43848235041e0be2050c01f1b12012c6e180871c0e388461e855507821bdc36186f50e1214f411a898315ee1ee2043c04b1b86007c6c4823507c2388461e83dd0a621554017804f1c1e1ee413982ab009101ce0258dc3003e362465680731c0e30f4066808680e701cc656804b1b86007c6c482350a7a0f0431186f70d863c4471085551eae12345358c3c80e732b41b2804b1b86007c6c480731c0e30f4043c04f07c20ef471040738096370c00f8d89046a003a02ec00f1c0d012e025805d06ca32b202ec0871c4201742ec8e2300960acc15580c300e6029c2df838b09ae19344db407380e6029c37185be80bb021c00f805d1c46012c06181b903b1017600f8d89010e388402e8e0f009230f202ec3dd0096030c00f8d89010e388412685311c0e00f41ab86fd0df21bdc3a2878f0d861f8c1e68e131c1e0f1c1438403195a387420c81db1e4a12643d8404b803e36240438e21049a028470383570dfa1be43678713026a30f401c83bd00da383c025812b0ad20174716828b03f2388c45c842b01fe184c3a08da0826b30f400f8d89010e388412680a11c0e0d5c37b86c30dfa1b3c036826f017606e471185d9091a04da050cc3d003e36240438e2100720f747074087803e36240438cad006a30f412580a10dfa081a050c087195a30f4066801f1b12092c36782f900a22622043cc3d010e0f7c0508e0e8267007c6c4824b0a6e15cc1f08e0708ba04e469682d71be9028602880a1003e3624125853d0e76030c053845d032234b2043c01f05c630f40438e2307c2007c6c4824b1c0e0d5c37e86cf0a7a00bc1ef8e0f00a22aa439d835f1be9021e04380a187c2381a043cc3d003e36245b8824b001e110c2018e1905ba15f470e40498a62094c02488f280cb14c40248ad48067127c709401f80ca028461e801f1c46021c6568033064e37d406682551175028661e83271bea04e41938c3d00ca007c7118087195a00cc6fa825500b6241a041c5350809019600f8e23010e32b401983271bea0034050825f1b86019407c80831bf2) (ReplayFast.packedGroup 6 0x6340018005000e0fac1898395069e10a40ab40f18caa14cc2c884df0f1a002e7688715001503be6958d591a320d34306400b8bca002a070c2d5019e0b6401d8a4f01c1039e37680bb1e4d03862d386750062195410d89f281bf01047c740cf85b200c422d82d9019e293c04b8132819f293c22c408388b600c201dc2d900620b54067803b1a7a116c69c85491f5900ee2c783b9019e0b6401882d50596347c2f281fb0a6600ec119825d04c6343469f85d9097d00ee2c783b9180a01042998f491e5e34e469f803b07f21f2c04187bf0e7e192c378856f02fd033e16a82d918fe301401580cf1a7203347a482d9006214cc16a825d04c634340f48d3e819f0b5416c83c50b6102ce6068c7d08ce318a03bc501004100e601983dd0042102403b845f00723a8c7d783f3088a3a8203bc3dd1d4900e61ee8d50806706f40108033190a0f7466e8537007201445fc403987ba337401c83b703ea2b441f28faf17f2142c01781551dde32dc37a86fd1da21b0436783cf05e20b3420885030aae32ac2dc83f1194a01c403b86bf04ee037c059824b019e237201cc46908d633b47b6850d1f5d00ce1ee8cdd17f204c40288537049615ca010c14d07f210040108cd301de14dc1028039190a0f7467d8bf919ba00bc0288155196e0b3465585e505ae331432a83d7091a00ca01cc20507ba2fe466e813100a200ce0198572804300e40a683f9004200fc6a5845f1d2900e60a683f900423a540a683f9004200e422f8d4a807305341fc802101e2025c070402181e203bc29b802117c631ec01c83dd1d4a01442e88572807304ac09880390326039c352402188be0f7407881c1181603bc07881c11aa2010c0a6805103ae00bc29b858f0042092c025820b01521bec37c816d032e1cc43c78d3f03be1954159837a83af03c477180ef038208140eb816d032e34fc79e86550df61cc422283791ac20d2c7b38a850c21075e07880ef0a6e07040eb8d508383010c0f740f1829a0ff407780f11d7a31d401781c10272390c16b85230caa0b3470d85e5091a0f5a0e0c14d07fa0fe474680f11d7a03bc2008cf30a6e076c11c8dd107ba3a8c02889a50ae6390c1198043079214243fb81c083b7030c12582ec81e305341fe8d6708be3af2077c0ef029a0ff41fc8e8d149e36e2077c14d08020fe40f08da719a603c472a80ef1a9602fc02d80d505b231841d58e33074604e448b412f89aa03d2077c14d07f2100466980f101de07dc71980f718c204bc74a8e330c56051c0ed41f79caa1bb46ee8e9503a20b2c70141d181b6179415e40ef87f210046698c6101a60354078804103fa025c1f4800d0e3207dc04e8e9508a63a1c077802700b2006409881d083ef0034020806104f203ec0e8c1d11e860412078c041032e27e405480d501a601fc630800d1db20b6c6a580f1025e0b5471940f180b6074407881050cd202ec78b41e1829a10040de804303c207be01e80e083c305340f08a4f1a0d07860f0854908be36f20f0c4011d8a06f20edc61d124506f65278c9a829b169c0de8ce70aea05345278db0829b076c0de8ce70b4e15d429b8ce7006a3bbc37e86cf1c7a339c01a8c6d029a2aa41ee8e9883b706f467384091d5e169c2ba81db03c2011c7d78a4f05ae3ad42868db118da398c32a8f3d0df61cc42228ea90cfa3dd4434816d09a614e41bd83a1045907860de8ce70b4e15d452781bd19ce36c429b8d591b6231b40988a6a83b706f467385a70aea31b45278db10a6e293c6d8812b14d506f60ed8e7f08063abc0de845d1ab106f65de803f01c3064c070810d01cf039c0de8ace81c3064c07041d780a2075c05341db8086293c1e48db107ba14a46368eb503b6115c75741db9d3201440eb845f127e35620ebc0c30095074602d9026838300f42af41618b1205820ddc05b046d044e35a811282b7041c0ad41b783fe0afa0d9c39b06c5063629581d082f708cc124417783c613a203ec0d300f905861a3862a82a7240402d88b8822f32340078cb0822718f43bc40d78162054c1f381770dca1d4c3af84150cf61e7a019cbf90496326a018c1bb1a9e035c6b880311ade00cc64481b7181d00ce60780d71ae200c46b781bb1a9e2c440b081168063303c01882551a6e05ec6858233047e00cc6884031981e06ec6a780d71ae214d40188c89080e03340d9403181ae35c4607817b1a16150c0dd8d4f006214d40c683c70e8e1b447938c0f02f6342c0188112831b06ec6a780d71ae22c440b0411384be098c089413382661ec20bdc0d71ae206ec6a78b1104960a1c0078c8902c30fe43d884591aba04ce82c84990a36021421e8a6f01dd044e68881131a6d00c60dd8d4f0062303a06bc0d702c204cc034416181ae34dc0c68c0e81af035c1ac85bf03c22bfc0a0c7bd023b015c5b140d781ae342c1258c0e81af035c08e80d7181e3224066835901ae0c242df82d505963b7435780011f1a34741a688c5026b3d0c3de40d7981e075c64480cd1a6e095409a85bf1172127406b805b164605ec1854135838205842a3825f026a344400682710281075e0e08f81014a076a0e0c161038232240998f80838305840dd8d4f07f607020b0cd6f181e34dc12a85470376353c0b08c89019a075c29781b282c3151c0208f81014a09b40b081db8b7e17a408041618376353c58885bf1592)))) (q (q (ReplayFast.packedGroup 6 0x754219401d8142027404f819700a6034c07f83d90326061c26b80270076054c00e8f9d023a0dac1d941538142065c0c9809d013e014c06980ff07b204940c3805b09ae009c01d801d1f3a1a144a340a182de054c0ca80a082a7054c584417184060c6a0b7c38d06d9054e1c687d0820b024403040cb9336281c15789e28047016c490800d122e0414157802302a5025e06584f9012d05a6201802a82b719942df41578d7215e208bc38b0bb5013e1fc802a801f0f841ef800f009e32c422d8cba809f1eb402780cd02b614f4143873d1c71013e6c684071b29003e08b8157019a003c6c68d8f1b2a0144027400f801e056e71a8e2b0a6e06b20abcc41001e304a0aac0af0802101c2228e7a81db041c02d851d028d009e0f187690a4200ec0768026829b1dbc0154121880e00aa067c6090ba63b341ea819b0242033c2394145801a0bca0a1c397063200c209bc8f3005e2802004c0090e09028600480a0814700240514135801212ea099c00907e9046e004815a8223002421041018012126a07fc0090cb503b600480ec81fb00242cf40f98012165a078c00906e503be00486dc81cf00240db40e18012173206fc0090b81036e004851681b300242ca40cf8012128a04dc009013502e600484f2816b002427840b38012376a054c0090965026600484ae812f00241e840958012072201bc00903021da40c4803681270abc507406780c21ddc0a1404989263ed201ec009028900ae049809713e202544e2803d001a019c024891900560cd44ed81c706860e4204bc0b300790256054803d801a019c02480970656024c48c89c50222025c00680670092026404a89ef0056018405c84cf01f207344ed8219061a0e9439b871f129214944f5890313da00f403a89f281670cf403340a98646019a015c02b00ce0cd401580670176071a015c36f012a026406186490f8601844ed802b06ee27cc31f868508560a5a04cc0950126019c04b81e5013200240f180490172019c177811b044221940bb8762813310ac04a4097812a10ac0498296812b071c77680670092024c2f48281001a24644f689f300c2123c4f882e10d7606c42b58ed906ba2742049c05b038e019c02483290b96255c7e883410d3a1adc140837d13e227bc4f689c513e6274403085ff09ca0adc80885d706a901d626481b480cf1b644c9804913de0abc0d089da8093087445e8101099e016c2a586bd052d00f63598609017618a201dc2e300020b7a016c25f1f0d00ae464811d038500a62d883e107ba34fc69d8c05006218644ee8d05000234bc0a38241009100260158009005208641cf839904d208aa004c009005208647a4800101fd00ae1f0800995f200f40e2868f0d0e1a541cc8320800b072c4a2800480070e2c57f400180ea000c01d80cf012a000401582630af604c406d8f29005a335c387816f01fa1b8436f86d50d960024049402b949e00ec0018131012e033c74a85d90076096401584a1154200ec19a833b04ba02ec48b8dcf11620a9c12340098012019a04bc0cf0056293c74b409585aa293c16c85b080eb117c001403b805600ec16c8a4f016500ee52782d500760b643aa403b800200ac0018095013219542338075149e2fc40b7826708ca30b462f831108ea00ec62d407580060264000846700ea05b45278677185a074406f8c5a80eb026432a80950002000c2338a4f012e02a405a8c2d069a01d205ac04103fa0b14073807f0dda19dc28583e9031e09ec24a40a98006119462f40998006293c22e8c64812b293c16c84508003000c16580a900020f8404a4001815215ec04c82cb0002036416a8df70152000c1628655005a14cc654832d02de114c05a803b1bfe11946eb8dfd0622380206cc02b059602a4067857b1c09033e22e800281530b2c000802b000602a452784671c0902a652782cb0002000c05484671c0502a61658001000602a42338c34812b025461a40a98596000430c82cb000202a432a853304b2176409b87870f0a1e5c3c785fb0a0a077a054c2cb05aa293c6fb809980060b2c04ac467000101d615d8b188077163c03a8f3b1fce0262003c00702e605c466240078c4a39aa001ca4f05b2000c003802b86b206e416a800b823a04d42df4007887e3532001c2d90106000c16c8007149e3202003c095149e002c015803b05b200c416a82cb000e250c0b48f5a800f025c32a80071a2a1024133834d1a9205b45b38f9701b212644fb879b09b6138435a84ee812b0b64165809480170b6401882cb0bca002c04aca4f1a4100ae16c8a4f006200ac22d8d4480570b642d38003149e1ac4018803b0caa14cc2c785b70f261b5c0058c8100ea0014603400b85b2020a003cd2101e23452002c02b0129000e00185491d89000e16280cf00820b64018803b0caa14cc1658003004207740fd85e5000a01fc37680e7015202ec285816d14ae0d2c371837913422154507872f0b562902002c5e50caa14cc0028d451a2a1e0c1a6800b075e1e343d1859303bd00161fc8d170b22002c3c685d903bd000e07084ad019e0b64018803b0caa14cc165800501de000c26f80f10f2634843a28aa71801000e5738d131a2e000c68a400580820b2c07383e913e6142c5bc8a5680070ed42f281fb0caa14cc2c78a370a0e3bc43c687910a9e15443a487970bf6113c30b85710ada) (q (ReplayFast.packedGroup 6 0x10ac2ed821f004601141378091046600fc00b801300221624031800f0eca17aa049c10900e9024608480450046022c137858901163bb40d4408b866a008a041c13d027e025203ec06d0ca501e6011833500da008c03c833d0ca501e603687c700460cec2478074805f00bc4614075979e2482036c06d016d01ce0f9802280db008c05d824080bf16240114059867a008a017c9c30566272200fccc9198a14b4657862700be323c1288bef0272007c01786fd0dee045436786c300b201b202fc05f00df117c014405f88b6404c65e40598566096a02ac425012d013605a87730251012602b827500920f7c315809d0b7e018c151804c809300741f180690b12015c2de851f0b7e0a8c03c811d00b6018c02482a8803b293c00e403b8176008a00ec3e10b7e00740dc805b00c61292016c0a901b60f8a001c003023a018c02b8ef502b601e42de84db0b362e54016805500761914164904b02c605e202ac02d00aa02ec0008135084e015c13a815b01be000c02d806312a216cc1f18567085e0b9a016c055023a3bd4001806309b62e5402b85bd0b3609d40ad80df00a601e456485bf00b601a401685b300be084402c405f90d2059a02cc06905ba0164074402d80aa000c77a85bf00de0904034806300ae16f42cd8ac900e60f7c46d8ef5023a16f42cd85bf0cbe00b402984db007608442b0805f02f101ce0ad806300ae09d406f83e303b200ec039846f087501ce034821109b6014c02b81791066059a037c951149e236a02ac05503720902031c42b037201bc315842b1dda16fc35a805500c613f2001c0030b7d018e08e806280df14fc100842b16c601cc52c806e80e70804215809b00e60152037c4fd00c706c40a24055883a16fa021c53f103900f61298136804b020c6988025149e340a012cc03010634c41f080250a6234d2018c0990b7d00961ee83e11a6605d469a40238046027c0188025133600f42448306804b009401e830700620ac424488d0807b016c0128023034233fc01886ef00b6009467f8031054a26ec24789be806300c40218025007a0ac40118eed03420cdc4584043804a0b3c02d8cfe806300c4012803d0562008c7a2842b060e17e41c488d680630154021803080ab008c35e80548087008c7a282d71dd900f60118eed1e8a1af44cf803d1342010c48085f900c60b5c01840638046015607d8da900c100f618a8022804b2674011802506fa008c0508a0d1e8a00f44d38214807b008c19b802301423d145ed402580460094030803d0142283419b89211b521af430d403d804a01841ad8022804b009401180a1060e27544698151007a24840f58043140e1aa424189ff005602447d882268087132c011403d804a234c01180a100c6234c1678023001a010c76c829f1eb6068c7768f45074e01544fa80b10079010e0958023015a2f6c01ec9d502a23d141b788d3039e00ac04880d10db61b9c6db89b0804b343c02d8921004602843a7402395fe10ac57f80cb0186016c03480250692008c2f38bda804b2bfc02d80690612061436387bd052605040b880250c6e2c2439581f100c2032c045802b098e0f74037803d0d660ae4337836f02761d6a01ecaff00b60094395808b07ba01bc31b81f101961b1c0c287bd05262c2403080690612295404980750eb5009601e8aff0d8e06143de82930282003453b804314ae3d6c289850b0b463b142158fa30f5600ac073870d09c60e3c033802480872bfc02d8069001a1b1c000818514ee1ef4149817101aa022c021807d0a32057424880e105ee04940d9838081172bfc03486c70ac600f657f87bd02e20034052803d0b46022c2a68a5681172bfc03480a50c42003401e86c7030a1ef4149814102e22c241f0808b017a153457f86c7030a1ef41498b090282019c7ad850f005502f6006803d02e2139a045c00d125e0d84045838f01de0532052caff00b601a41a4842b07be1a9a049c09313d10286119809f867201a204ec11d1f69026e06c87ba8133000c053405985ea0bec132403787fe1024637402787c209aa00ec3e103b1002652782c68007002408b802700060e34499810f003a084c05287d116c63b6200ec01d0006009c1c6810f01823fcc499800905ca0b740818f9d0ece0052013c4d700122e341c6801d0006016401b8693053e087c7ca809903a606642168027164a18b414a4099800600241c68059042615dc26b8b8d006e1a4c14f8223042e087c1108ed909aa062c16981010ed2046c13f80f10786067421684710c81016626b8009171a0e3426a801d000615dc172862f00b213640c58183020e1a047fc85b5085a105c04d405985ca0b7426c810b0202026414f8ed900b2087c05e403780822b6c05286ed077e1a7c76c40278b4a005200ec027071a00ec001833b003a002426b8037025e0054592842d082e251a01bc38d003a002400a8932804f009c00180090aee00dc04e816b001215dc0018027006e130c04ec2450b0a15fc3108195026500de00184d7083d009e00481b8803b0cf4001400b81c208ba001c003001300741c68027070a02840f180d3013a027c02986750076030403c800b02460022013c0a1071a014c0f1801d02b20c5c1c5818101c2009c05d86c6804f028404e838d00a606040f1801d02b20c5c070803700b6135c0348a7d0cea030403c8f0f120a) (ReplayFast.packedGroup 6 0x1e1e2800680170f140128c4108ce312a003c5a7088200aa000c059002a04ac003800100160b640a58a6b1031002e0038001013e002c2008b37149e008400680190c3200d41ee8dac80330f7474e400d829e0082005c001000e00540958b371f5e293c294800b001a29ac6dd400d813e005430c8019005d002e5278ebf1b7e0f740ba8ea68003002c00683e1002a016467e809f006618640008049005d003602c800b002a335422d80ae8017001c02c8015001602bc00a803707c61dbc27c80990c321dbc04b81110bc20004006802e806f005409583df05b202bc22d8ccb00a220640a584230ae5002e1f083dd0042001c02c800b006e0ff422b8cea806f33dc30c8a4f0e59002e04f80591f5e293c284800b19c2324c30c803584a600be19d899e8017293c29581ed001605d464f400b949e1864222812b064a0cec01e899f192e0eec079800a800f03b402c801503da11d404f802f17fa2fec1f08faf01921434222861917ea3dd419b82d70b9e14e418f8006805f07b400a805908ea027c076802f18fa2cdc0648619008900be00a803700b211d4023840118d631c459b8faf07ba293c06485090a1a319c60c8619088a154c01a805d041a31a4612823301d63db4079846d0165007e359866d010e01ea00bc0170c56292c01d8b24802f0054112400f800a01d2006c5a700ed0016011833b004600bc006812d0442088c03f800f025600540a38f4b04de0bac08382db014e00c44d381e700e200140338987096212240564005804608cc00f80170d120114002402f805e07ac047402f801e008c3948f4b04de09b4301905d0f39003e011800f134e1c0c323800f03d60524017800f1dda00340df8ed91eb601b2017c00f03d61b4c011400f801e18142f6808e801f008c047800d053e097c01180a9011e003414f814703760884051802f00fe00542c3807d001e00c4187827f07be0284048401580c6015c011803b0b4a005202bc057007602ac39481ab16c602a2055c023007616940d4406d80da02aa056c06d0f8d00be036802e808b01b4022408d80da0232054c06d0289029e03680be812701b4049403180621d92052c06d127d028e0368434802b01b400a40a1806213aa04dc06d0825023e03685da810f00c42734081806212e2037c06d1161019603688c4809b01b4465404b80da233a020c06d085900c60368576803b1bcc20487a4802f012c6268007003a315a003c04d000e14ac0258c4d002e2fbc2ec8031182a093452886f70d860f741e68c4e8063012c0434017802e314c03680a7032601bc62c40178062315c02680070bb2010460a824d00da0204626802b07fa008c628826f07ba005c0328c4e810300c40b48c5680830204015804118a20fe4043ca4f18990106020806d187d02060188c56809b0f84626804b88b63162024c09b17f500fe03680a68073392c0268e48805300fc5564007800e389401d8e6f0052029462a8029011e001c712803b1cde39c4299802b007201445278d9d019a012a014c06d198a00a404380a3198900a60038e250076012473740078056001c0568e55080e020466240079cde028400180a90052001c0cf8060815b02b400e8e6e815b31541ee8e5d00a202a40148735149e3672054c0a9015a39bc03680bf198a04848098e54815b01b405480bf198a008c00e8e5500560fec1608e628153069c01140a582423952051ce55010301b401580a1080639ac0108081137a00a42338e70814339bc018c06d0061005e0408016813f0cfc0a38047047a18aa032c0650051027615a802a813732741298cf8813300840d240978b1a05542fa409188fe277a02fc26f133d005e00b8fc2801f05ec007405b80460cd419e833b035201d4246842b0ca5010e19980c50b36008c02185bc80a70e247a3403b807606e2026c5d900250126010802a807700ec0244033806633e2009c053140e004c01183231dda016c0268a0d12422ec477680230f2a10ac2ed405b8046016c21a87070bb501360098053140e008c19880e28027004c04b892100460cf439140139392014c5038eed13ca004c490804d061e01fc506404d80a6281c03688d300be018404c80f7009a026c2688a0513de024421289f48137014c503805f002601b4469892101323dfc026c0f700c2014c5038eed13ca283c11484cd053a1ce4374804d02f9026600981471241004e0298a071dda27944e4830d0256017c03080fb004a004c33e810d01ca04ac246848101ba283202fc05f141a03b4246892080bf014c50380ed00be090c240407f82c2008a029c7a100460584828404d820a27ba00cc259049a307a00bc0230646064c0c4801709fa1a0c33f868100460064130818101c200ec05f819100a6041c01f8769187e013453b879920ba08c428a8164802f00640c4818101c2064402987690046006413081890302038401d80bf020e02d4026877300fe10b479083d50c02005a00cc023066a00fc01d802303260624081833d013213f434180190bb5026608381a8812f0cec01140958a36157407e407580da01d2049c16d024d024625e80d680f71acc063405980b6028a022c10511a9005e03d842c802701140498091002e004c00886530eca123403a404580b20112049c03b008b01b404a8045004609bc04887c70b12194c2478092812b008c02282650122))) (q (q (ReplayFast.packedGroup 4 0x3d2c006842501660fb404a801a804f007c00384d1003a135c2d483ee80170054005401f802a007400384d109f6135c00f85a90c761ca405c80a5012e00aa00fc0530046005400e800709a213ec01480270b4a007c04e402d802a0e0c08c401f85fe17ac00f8096804f003401840219eea18e4337401d80b6051c00384fb0012134400e87b1003f03d477280b9060610da00ec00700a6002426887b10eea01a42f58157072610da004c00900d1006e35a802d07b5002e003800b164a0152003c007002a19d2003c015000e135c35a803f084a19b413e802a800f001c35a82d707ba13f40d78a610cda11e42f88142800f3dfc003801d004e008400386b50712007c2f5806b0035009e010800707120b445308301120a17aa010c00709ae00ac01f8043003b293c01340078d6a135c00e84251ef2007c1c4803f0bd6298408980f9000e00aa00ec023043e0e24047401b8cda17c40af401980c2041404d804b009a01bc032849701f63f047c940118bd6047c047400d8022006c040400b88361e6c2688040800f001c00e8e44800f12b400e86f307fe38fa001c0031882001c5278c12800f000c62083e1040a0c140038c47040a312c315861900bd001e00183e11881000e0038c490006002a003c007001711546224007800e002c823804f1885) (ReplayFast.packedGroup 3 0x2e2c48068801302b4007848f00f9001e0158013000e247c007840b0045001e00384f5001e01e41ad400789ea01bc02080070b5a24941558911035213d435980cf0ab5001e27a806f020a010415580611222131c293876b0ea210341f2819b07aa156a000c023002a1ad40038009003a000416b8b2509a2008400b802d09ae02944eb802b00c2002c4c380930b1a0f7423f848d081d002e26b80070012007400082d709a212b401689d70056005435a80a50042109400c8cc9088a330a000c00700120074268842500160004015400b810a022404140098012008c00384d109f61ad400f80850016198c0138161065e)) (q (ReplayFast.packedGroup 1 0x1402d800d0016005400781d90b320024000800700060b6c03e8039011a40bc32a8688801f0904008400380060092006c07d091a003a001c1310005) (ReplayFast.packedGroup 0 0x808b00063bb40004003800a01cc0d440018046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23753 : (runProg 6 (evenMask 217) (s23753,get4 s23753 0) p23753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h68 h86 h88 h90 h100 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5406 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R Z6735 u68 68),Z1934,Z1934⟩,⟨(R u63 Z3031 63),Z7593,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4604 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5869 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6891,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3249 127),Z7746,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4921 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1389,Z6138,Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z7040,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3498⟩,⟨⟨Z702,(R Z5163 u102 102),Z702,Z702⟩,⟨(R u90 Z1532 90),(R Z6490 u122 122),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u100 Z2683 100),Z7219,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4204,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,Z5460,Z949,Z949⟩,⟨(R u104 Z2010 104),(R (R Z6763 u68 68) u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3106,(R Z7631 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R Z294 u86 86),(R Z4700 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1187 24),(R Z5996 u68 68),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2330,Z6929,Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z7784,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4949 u22 22) u86 86) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),Z6198,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2537 113),Z7097,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3578⟩,⟨⟨Z723,(R (R Z5207 u22 22) u86 86),Z723,Z723⟩,⟨Z1606,(R Z6566 u122 122),Z1606,Z1606⟩,⟨(R u113 Z2743 113),(R Z7247 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4296 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z977 24),Z5741,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6819 u68 68),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3162 127),(R Z7666 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4784 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),Z6054,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2360 42),Z6984,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3318⟩,⟨⟨(R Z612 u68 68),Z5032,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1437,(R Z6290 u122 122),Z1437,Z1437⟩,⟨(R u113 Z2570 113),Z7126,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3633⟩,⟨⟨(R u79 Z752 79),(R (R Z5326 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7322,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3885⟩⟩,⟨⟨⟨Z146,Z4352,Z146,Z146⟩,⟨Z1005,(R Z5812 u102 102),Z1005,Z1005⟩,⟨(R u42 Z2153 42),(R Z6845 u68 68),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3212,Z7708,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z426 1),Z4827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6106,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7008 u122 122),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3415⟩,⟨⟨(R u79 Z656 79),(R (R Z5075 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,Z6412,Z1482,Z1482⟩,⟨(R u113 Z2632 113),Z7160,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3735⟩,⟨⟨(R u79 Z785 79),(R (R Z5368 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6704,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2914 49),Z7458,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5413 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1944,(R Z6742 u68 68),Z1944,Z1944⟩,⟨(R u127 Z3050 127),Z7597,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4617 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,(R Z5954 u68 68),Z1075,Z1075⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6900 u122 122),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3253 127),Z7757,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4929,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1394,Z6156,Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z7051,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3521⟩,⟨⟨Z708,Z5192,Z708,Z708⟩,⟨(R u90 Z1539 90),Z6528,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u100 Z2693 100),(R Z7226 u122 122),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3799⟩⟩,⟨⟨⟨Z35,(R (R Z4262 u22 22) u86 86),Z35,Z35⟩,⟨Z964,Z5497,Z964,Z964⟩,⟨(R u104 Z2065 104),(R Z6777 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7642 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4716,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R Z6014 u68 68),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2345,Z6961,Z2345,Z2345⟩,⟨(R u63 Z3270 63),Z7805,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,Z4960,Z562,Z562⟩,⟨Z1425,Z6210,Z1425,Z1425⟩,⟨Z2541,Z7103,Z2541,Z2541⟩,Z3591⟩,⟨⟨(R u15 Z735 15),Z5288,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,Z6578,Z1645,Z1645⟩,⟨Z2755,Z7255,Z2755,Z2755⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z981 24),Z5752,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u42 Z2141 42),(R Z6827 u68 68),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3166 127),(R Z7686 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1287,Z6070,Z1287,Z1287⟩,⟨Z2364,(R Z6991 u122 122),Z2364,Z2364⟩,Z3351⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5044 u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1445,Z6306,Z1445,Z1445⟩,⟨(R u113 Z2577 113),Z7133,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3642⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6628 u122 122),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2815 63),Z7341,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4428,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5825 u120 120),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2189,(R Z6857 u68 68),Z2189,Z2189⟩,⟨Z3219,(R Z7722 u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z440 65),Z4857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6112,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7014,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨(R u79 Z660 79),(R (R Z5080 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z6434,Z1495,Z1495⟩,⟨(R u113 Z2636 113),Z7168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3758⟩,⟨⟨(R u79 Z789 79),(R (R Z5372 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1874,(R Z6712 u122 122),Z1874,Z1874⟩,⟨(R u49 Z2930 49),Z7477,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z904 90),(R (R Z5417 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1977,(R Z6748 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3061 127),Z7609,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,Z4644,Z262,Z262⟩,⟨(R u24 Z1133 24),(R Z5963 u68 68),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2300,Z6907,Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R Z7765 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4937 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R Z6166 u122 122),Z1402,Z1402⟩,⟨(R u113 Z2529 113),(R Z7067 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3546⟩,⟨⟨Z714,(R (R Z5197 u22 22) u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6538,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z7230,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4270 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5605 u120 120),Z969,Z969⟩,⟨(R u42 Z2084 42),(R Z6790 u68 68),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3124,Z7648,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4735 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z6022 u68 68),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2350,Z6972,Z2350,Z2350⟩,⟨(R u63 Z3274 63),Z7813,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z580 44),Z5008,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1429,Z6227,Z1429,Z1429⟩,⟨(R u49 Z2545 49),Z7108,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3602⟩,⟨⟨(R u79 Z744 79),Z5309,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z6592,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2775 u22 22),Z7269,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4307 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R (R Z5804 u102 102) u120 120),Z985,Z985⟩,⟨(R u42 Z2145 42),(R Z6831 u68 68),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3190,Z7691,Z3190,Z3190⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4795 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1320 90),Z6089,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2377,Z6997,Z2377,Z2377⟩,Z3359⟩,⟨⟨(R u15 Z621 15),Z5050,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1455,Z6318,Z1455,Z1455⟩,⟨(R u49 Z2596 49),Z7142,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3672⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z6668,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),Z7392,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4008⟩⟩,⟨⟨⟨Z194,Z4464,Z194,Z194⟩,⟨Z1023,Z5855,Z1023,Z1023⟩,⟨Z2230,(R (R Z6862 u68 68) u122 122),Z2230,Z2230⟩,⟨(R Z3226 u122 122),(R Z7731 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4898 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z6120,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7026 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨Z689,(R (R Z5086 u22 22) u86 86),Z689,Z689⟩,⟨Z1503,(R Z6446 u122 122),Z1503,Z1503⟩,⟨Z2656,(R Z7172 u122 122),Z2656,Z2656⟩,Z3762⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),(R Z6721 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7488 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4189 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5440 u120 120),Z917,Z917⟩,⟨(R u104 Z2004 104),(R Z6756 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u44 Z3085 44),(R Z7622 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4684 u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),(R Z5982 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z6913,Z2326,Z2326⟩,⟨(R u127 Z3261 127),Z7773,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1412,Z6182,Z1412,Z1412⟩,⟨(R u113 Z2533 113),Z7079,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3559⟩,⟨⟨Z718,(R (R Z5203 u22 22) u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6556,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z7238,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5704,Z973,Z973⟩,⟨(R Z2131 u106 106),(R Z6812 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),Z7658,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4768 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨(R u42 Z2355 42),Z6980,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3296 127),(R Z7839 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z5025 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1433 90),Z6272,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2549 49),Z7118,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2779 u22 22),Z7287,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4320,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z989 24),(R (R Z5808 u102 102) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z6838 u68 68) u122 122),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3197,(R Z7696 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z406,Z4800,Z406,Z406⟩,⟨(R u90 Z1328 90),(R Z6100 u122 122),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z7001,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3380⟩,⟨⟨(R u79 Z645 79),(R Z5054 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z6346 u122 122),Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z7149,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3684⟩,⟨⟨(R u15 Z765 15),(R (R Z5362 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1800 100),Z6694,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u24 Z2872 24),(R Z7422 u122 122),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4544 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z5860 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2240 u108 108),(R Z6881 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7740 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z460,(R (R Z4905 u22 22) u86 86),Z460,Z460⟩,⟨Z1376,Z6130,Z1376,Z1376⟩,⟨(R u104 Z2494 104),Z7034,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3491⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R (R Z1525 u22 22) u26 26),Z6458,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2672 u36 36),(R Z7187 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5396 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R Z6728 u68 68),Z1930,Z1930⟩,⟨(R u42 Z2977 42),(R Z7587 u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4124,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5407 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,(R Z6736 u68 68),Z1941,Z1941⟩,⟨(R u63 Z3036 63),Z7594,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4608 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z5870 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2248 44),Z6893,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3250 127),(R Z7747 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4924,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1390,Z6140,Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z7041,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨Z704,Z5166,Z704,Z704⟩,⟨(R u90 Z1533 90),Z6494,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u100 Z2687 100),Z7221,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,Z5462,Z950,Z950⟩,⟨Z2029,(R Z6767 u68 68),Z2029,Z2029⟩,⟨Z3115,(R Z7632 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z295 u102 102),Z4704,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1188 24),(R Z5998 u68 68),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2338,Z6937,Z2338,Z2338⟩,⟨(R u63 Z3267 63),Z7791,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4950 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1422 90),Z6200,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2538 113),Z7098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨(R u15 Z726 15),Z5243,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1617 24),(R Z6568 u122 122),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2744 113),Z7249,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4298 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R Z5747 u120 120),Z978,Z978⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6821 u68 68),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3163 127),Z7682,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R (R Z4786 u22 22) u86 86),Z353,Z353⟩,⟨(R u90 Z1265 90),Z6062,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2361 42),Z6986,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3320⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5034,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1438,(R Z6292 u122 122),Z1438,Z1438⟩,⟨(R u113 Z2571 113),(R Z7127 u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),(R (R Z5341 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6622,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z7331 u122 122),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨Z158,Z4356,Z158,Z158⟩,⟨Z1011,(R (R Z5815 u102 102) u120 120),Z1011,Z1011⟩,⟨(R u42 Z2154 42),(R Z6846 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3213,Z7709,Z3213,Z3213⟩⟩,⟨⟨Z429,(R Z4835 u120 120),Z429,Z429⟩,⟨(R (R u90 Z1339 90) u122 122),Z6108,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R Z2400 u102 102) u106 106),Z7010,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R (R Z5076 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,Z6414,Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z7161,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3739⟩,⟨⟨(R u79 Z786 79),(R (R Z5369 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z6706 u122 122),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u49 Z2920 49),Z7459,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4144,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R (R Z5414 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1947 u40 40),(R Z6745 u68 68),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z3051 127),Z7599,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4620 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5958 u68 68),Z1129,Z1129⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6901,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3254 127),(R Z7758 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4931,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,Z6158,Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z7052 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3522⟩,⟨⟨Z710,(R (R Z5193 u22 22) u86 86),Z710,Z710⟩,⟨Z1542,(R Z6530 u122 122),Z1542,Z1542⟩,⟨(R Z2695 u120 120),Z7227,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4264 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z965,(R Z5503 u120 120),Z965,Z965⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6778 u68 68) u122 122),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7643,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4720,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1192 24),(R Z6016 u68 68),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2347,Z6968,Z2347,Z2347⟩,⟨(R u63 Z3271 63),Z7806,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,Z4962,Z565,Z565⟩,⟨Z1426,Z6218,Z1426,Z1426⟩,⟨(R u49 Z2542 49),Z7104,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3595⟩,⟨⟨(R u15 Z741 15),Z5299,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z6580,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2756,(R Z7256 u122 122),Z2756,Z2756⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R (R Z4304 u22 22) u86 86) u120 120),Z88,Z88⟩,⟨(R u24 Z982 24),(R Z5790 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u42 Z2142 42),(R (R Z6828 u68 68) u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3177,(R Z7687 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z364,(R (R Z4791 u22 22) u86 86),Z364,Z364⟩,⟨(R u90 Z1316 90),Z6078,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u42 Z2366 42),Z6992,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3352⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z5045,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1447,Z6310,Z1447,Z1447⟩,⟨(R Z2593 u122 122),Z7134,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3651⟩,⟨⟨Z758,(R (R Z5350 u22 22) u86 86),Z758,Z758⟩,⟨Z1765,Z6658,Z1765,Z1765⟩,⟨(R u63 Z2824 63),(R Z7342 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4436 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1020 u68 68),Z5837,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R u44 Z2191 44),(R Z6859 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3223,Z7727,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z441 65),(R Z4891 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z6117,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7015 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨Z669,(R (R Z5082 u22 22) u86 86),Z669,Z669⟩,⟨Z1496,Z6438,Z1496,Z1496⟩,⟨Z2647,(R Z7169 u122 122),Z2647,Z2647⟩,Z3759⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1896,(R Z6716 u68 68),Z1896,Z1896⟩,⟨(R u49 Z2932 49),Z7484,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4180 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z905 90),Z5432,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1998 u40 40),(R Z6752 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3063 127),(R Z7611 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4648,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,(R Z5968 u68 68),Z1167,Z1167⟩,⟨Z2315,Z6908,Z2315,Z2315⟩,⟨(R u127 Z3258 127),Z7766,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4939 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1403,(R Z6168 u122 122),Z1403,Z1403⟩,⟨(R u113 Z2530 113),Z7069,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3547⟩,⟨⟨Z715,(R (R (R Z5199 u22 22) u86 86) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6540,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2718 49),Z7235,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4271 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5607,Z970,Z970⟩,⟨Z2121,(R Z6791 u68 68),Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z7649,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4745,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R Z6024 u68 68),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2351,Z6974,Z2351,Z2351⟩,⟨(R u127 Z3291 127),Z7815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u44 Z581 44),Z5010,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1430,(R Z6230 u122 122),Z1430,Z1430⟩,⟨(R u49 Z2546 49),Z7109,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3613⟩,⟨⟨(R u79 Z745 79),(R (R Z5314 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z6596,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2776 u22 22),Z7270,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4310 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R Z5805 u102 102),Z986,Z986⟩,⟨(R u42 Z2146 42),(R Z6835 u68 68),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3194,Z7693,Z3194,Z3194⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1322 90),Z6090,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2378,Z6998,Z2378,Z2378⟩,Z3372⟩,⟨⟨(R u15 Z622 15),(R Z5051 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1456,Z6320,Z1456,Z1456⟩,⟨(R u49 Z2597 49),(R Z7144 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨(R u15 Z762 15),(R (R Z5359 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z6670 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),Z7395,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4480 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),Z5856,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2236 u108 108),(R (R Z6873 u68 68) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3227,(R Z7732 u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z450 65),Z4899,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6122,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7031,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨Z690,(R (R Z5087 u22 22) u86 86),Z690,Z690⟩,⟨Z1504,(R Z6447 u122 122),Z1504,Z1504⟩,⟨Z2665,Z7176,Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),(R Z6723 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),Z7568,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4190 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5442,Z922,Z922⟩,⟨(R u104 Z2006 104),(R Z6760 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3086,Z7627,Z3086,Z3086⟩⟩,⟨⟨(R Z273 u22 22),Z4688,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),(R Z5990 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z6914,Z2327,Z2327⟩,⟨(R u127 Z3263 127),Z7774,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4944 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,Z6186,Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z7080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3561⟩,⟨⟨Z720,(R (R Z5204 u22 22) u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6560,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),Z7240,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4284 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,Z5707,Z974,Z974⟩,⟨(R Z2133 u106 106),(R Z6814 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),Z7663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4775 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z6034,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2356,(R Z6981 u122 122),Z2356,Z2356⟩,⟨(R u127 Z3297 127),(R Z7842 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z586,(R Z5027 u102 102),Z586,Z586⟩,⟨(R u90 Z1434 90),Z6280,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2550 49),Z7119,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨(R u79 Z749 79),(R (R Z5323 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6614,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7290,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4328,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R Z5809 u102 102),Z990,Z990⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6840 u68 68),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3200,Z7697,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),Z6102,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z7005,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3393⟩,⟨⟨(R u79 Z646 79),(R (R Z5057 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z6402,Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z7150,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3686⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z6696,Z1817,Z1817⟩,⟨(R u24 Z2874 24),Z7445,(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4548,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5864,Z1063,Z1063⟩,⟨Z2241,(R (R Z6882 u68 68) u122 122),Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z7742,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4912 u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1382,Z6132,Z1382,Z1382⟩,⟨(R u104 Z2495 104),(R Z7035 u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3493⟩,⟨⟨Z695,(R Z5159 u102 102),Z695,Z695⟩,⟨(R (R Z1526 u22 22) u26 26),Z6478,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2673 u36 36),Z7199,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R Z6729 u68 68),Z1931,Z1931⟩,⟨(R Z2987 u26 26),Z7588,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4126 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5409 u22 22) u86 86) u120 120),Z864,Z864⟩,⟨Z1942,(R Z6737 u68 68),Z1942,Z1942⟩,⟨(R u63 Z3037 63),Z7595,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4612 u102 102) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z5871,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2249 44),Z6898,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3251 127),Z7755,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z496,Z4925,Z496,Z496⟩,⟨Z1392,Z6146,Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z7042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨Z705,Z5183,Z705,Z705⟩,⟨Z1536,Z6518,Z1536,Z1536⟩,⟨Z2688,Z7223,Z2688,Z2688⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z5495,Z951,Z951⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6771 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7640,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4708,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R Z6000 u68 68),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7795 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4951 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1423 90),Z6202,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2539 113),Z7099,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3582⟩,⟨⟨(R u15 Z728 15),Z5254,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,Z6570,Z1629,Z1629⟩,⟨(R u113 Z2745 113),Z7253,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4300 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z5748,Z979,Z979⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z6825 u68 68),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3164 127),Z7683,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,(R (R Z4787 u22 22) u86 86),Z354,Z354⟩,⟨(R u90 Z1267 90),Z6064,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2362,Z6989,Z2362,Z2362⟩,Z3324⟩,⟨⟨(R Z614 u108 108),Z5042,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1439,Z6298,Z1439,Z1439⟩,⟨(R u113 Z2573 113),Z7129,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3639⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6623,Z1712,Z1712⟩,⟨Z2806,Z7339,Z2806,Z2806⟩,Z3976⟩⟩,⟨⟨⟨Z162,(R Z4360 u120 120),Z162,Z162⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5816 u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u42 Z2155 42),(R (R Z6847 u68 68) u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3217,Z7710,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z434 65),Z4853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z6110,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7012,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R (R Z5077 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z6418,Z1491,Z1491⟩,⟨(R u113 Z2634 113),(R Z7162 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3741⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z6708 u122 122),Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z7466,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4058 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4156 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5415 u22 22) u86 86) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1948 u40 40),(R Z6746 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3056 127),Z7601,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,Z4636,Z244,Z244⟩,⟨(R u24 Z1130 24),(R Z5960 u68 68),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6905,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u127 Z3255 127),Z7763,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4933,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,Z6160,Z1400,Z1400⟩,⟨(R u113 Z2527 113),Z7057,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨Z711,(R (R Z5195 u22 22) u86 86),Z711,Z711⟩,⟨(R u90 Z1545 90),(R Z6532 u122 122),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2700,Z7228,Z2700,Z2700⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4266 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,Z5504,Z966,Z966⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z6783 u68 68),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R Z3122 u108 108),Z7644,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z300,(R Z4724 u120 120),Z300,Z300⟩,⟨(R u24 Z1199 24),(R Z6018 u68 68),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2348,(R Z6970 u122 122),Z2348,Z2348⟩,⟨(R u63 Z3272 63),(R Z7807 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z573,Z4964,Z573,Z573⟩,⟨Z1427,Z6220,Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R Z7106 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3596⟩,⟨⟨(R u79 Z742 79),Z5301,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),Z6588,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2767,Z7257,Z2767,Z2767⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4305 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z983 24),(R Z5802 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u42 Z2143 42),(R Z6829 u68 68),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3182,Z7688,Z3182,Z3182⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4793 u22 22) u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1317 90),Z6080,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2367 42),Z6993,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3353⟩,⟨⟨Z618,Z5047,Z618,Z618⟩,⟨Z1452,Z6312,Z1452,Z1452⟩,⟨Z2594,Z7135,Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u15 Z759 15),(R (R Z5351 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),Z6662,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z7360,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3992⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4456,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5853,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u44 Z2197 44),(R Z6860 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3224 u122 122),Z7728,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4892,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z6118,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7024,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨Z671,(R (R Z5084 u22 22) u86 86),Z671,Z671⟩,⟨Z1497,Z6442,Z1497,Z1497⟩,⟨Z2652,Z7170,Z2652,Z2652⟩,Z3760⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R Z6719 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2952 113),Z7486,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R Z5434 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2001 u40 40),(R Z6753 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3068,Z7619,Z3068,Z3068⟩⟩,⟨⟨(R Z270 u22 22),Z4676,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1168,(R Z5970 u68 68),Z1168,Z1168⟩,⟨Z2318,Z6909,Z2318,Z2318⟩,⟨(R u127 Z3259 127),(R Z7767 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4940 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z6172,Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z7072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩,⟨⟨Z716,(R (R Z5200 u22 22) u86 86),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6546,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z7236,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4272 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z971 24),Z5661,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2125,(R Z6808 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3128 63),Z7650,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4749,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z6026 u68 68) u122 122),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2352,Z6978,Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R Z7816 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z582,(R Z5023 u102 102),Z582,Z582⟩,⟨(R u90 Z1431 90),Z6254,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2547 49),Z7115,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3614⟩,⟨⟨(R u79 Z746 79),(R (R Z5315 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6598 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2777 u22 22),(R Z7271 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4311 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z987 24),(R Z5806 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z6836 u68 68),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3195,Z7694,Z3195,Z3195⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4797 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1325 90),Z6092,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2384,Z6999,Z2384,Z2384⟩,Z3375⟩,⟨⟨(R u15 Z630 15),Z5052,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1457,Z6326,Z1457,Z1457⟩,⟨(R u49 Z2598 49),Z7146,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3682⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R Z6672 u122 122),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2855 u120 120),(R Z7397 u122 122),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4492,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z5857 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2237 u108 108),(R Z6878 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3228 u122 122),Z7733,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4901 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z6124,Z1371,Z1371⟩,⟨Z2454,Z7032,Z2454,Z2454⟩,Z3488⟩,⟨⟨Z691,Z5136,Z691,Z691⟩,⟨Z1510,Z6450,Z1510,Z1510⟩,⟨(R Z2670 u36 36),Z7185,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z6725 u68 68),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z7577 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4191 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5453,Z940,Z940⟩,⟨(R u104 Z2007 104),(R Z6761 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u44 Z3087 44),(R Z7629 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z275,Z4692,Z275,Z275⟩,⟨(R Z1179 u88 88),(R Z5992 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,Z6915,Z2328,Z2328⟩,⟨Z3264,(R Z7775 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4946 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1414,Z6194,Z1414,Z1414⟩,⟨(R u113 Z2535 113),(R Z7081 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3572⟩,⟨⟨Z721,(R (R (R Z5205 u22 22) u86 86) u120 120),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6562,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),Z7245,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4290 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z975 24),Z5739,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2134 u106 106),(R (R Z6817 u68 68) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z7664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4778,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z6042,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2357,Z6982,Z2357,Z2357⟩,⟨(R u127 Z3300 127),(R Z7850 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z594,(R Z5028 u102 102),Z594,Z594⟩,⟨(R u90 Z1435 90),Z6283,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2551 49),Z7120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7291 u122 122),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R Z5810 u102 102),Z998,Z998⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6842 u68 68),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3201,Z7702,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),Z4809,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1336 90) u122 122),Z6103,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2397 u106 106),Z7006,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3403⟩,⟨⟨(R u79 Z647 79),Z5069,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z6406,Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z7151 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3688⟩,⟨⟨(R u15 Z767 15),(R (R Z5365 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6698 u122 122),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u24 Z2877 24),Z7450,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4592 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R Z5867 u120 120),Z1064,Z1064⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z6883 u68 68) u122 122),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u63 Z3247 63),Z7744,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4916,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1387,Z6134,Z1387,Z1387⟩,⟨(R Z2503 u108 108),(R Z7036 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3495⟩,⟨⟨Z696,(R Z5160 u102 102),Z696,Z696⟩,⟨(R u90 Z1527 90),Z6480,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u100 Z2681 100),Z7200,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3771⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5404 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1932,(R (R Z6730 u68 68) u122 122),Z1932,Z1932⟩,⟨Z3018,Z7589,Z3018,Z3018⟩,(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4128 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5412 u22 22) u86 86) u120 120),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1943,(R Z6738 u68 68),Z1943,Z1943⟩,⟨(R u127 Z3045 127),(R Z7596 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4616 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R Z5872 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2252 44),Z6899,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4928 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,Z6148,Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z7050,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨Z706,Z5188,Z706,Z706⟩,⟨(R u90 Z1538 90),Z6520,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u100 Z2689 100),Z7225,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4254 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5496 u120 120),Z960,Z960⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6776 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z3119 u122 122),Z7641,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4712 u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R Z6006 u68 68),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2343,Z6944,Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7796 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4957 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),Z6204,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2540 113),Z7101,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R Z5281 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,Z6572,Z1644,Z1644⟩,⟨Z2753,Z7254,Z2753,Z2753⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5750 u120 120),Z980,Z980⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6826 u68 68),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3165 127),Z7685,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4788 u22 22) u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1268 90),Z6066,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2363,Z6990,Z2363,Z2363⟩,Z3325⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5043,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1440,Z6302,Z1440,Z1440⟩,⟨(R u113 Z2574 113),Z7131,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3641⟩,⟨⟨(R u79 Z755 79),(R (R Z5346 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1735 u36 36),Z6624,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2814 63),Z7340,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3980⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4364,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1018 u88 88),Z5824,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u42 Z2156 42),(R Z6848 u68 68),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3218,(R Z7711 u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z437 65),Z4855,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6111,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7013,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z6426,Z1494,Z1494⟩,⟨(R u113 Z2635 113),Z7167,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3756⟩,⟨⟨(R u79 Z788 79),(R (R Z5371 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,(R Z6710 u122 122),Z1873,Z1873⟩,⟨(R u49 Z2927 49),(R Z7467 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4060 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4168,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5416 u22 22) u86 86) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1950 u40 40),(R (R Z6747 u68 68) u122 122),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3057 127),(R Z7604 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,(R Z4640 u120 120),Z247,Z247⟩,⟨(R u24 Z1132 24),(R Z5962 u68 68),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u44 Z2261 44),Z6906,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),Z7764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨Z1401,Z6164,Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z7066,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3525⟩,⟨⟨Z712,(R (R Z5196 u22 22) u86 86),Z712,Z712⟩,⟨(R Z1550 u86 86),Z6534,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2706 49),Z7229,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4268 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R Z5506 u120 120),Z967,Z967⟩,⟨Z2083,(R Z6784 u68 68),Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u122 122),Z7646,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4732,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),(R Z6020 u68 68),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2349 42),Z6971,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3273 63),Z7812,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,Z5006,Z579,Z579⟩,⟨Z1428,Z6225,Z1428,Z1428⟩,⟨(R u49 Z2544 49),Z7107,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3598⟩,⟨⟨(R u79 Z743 79),Z5308,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,Z6590,Z1655,Z1655⟩,⟨Z2774,Z7268,Z2774,Z2774⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4306 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z984,(R Z5803 u102 102),Z984,Z984⟩,⟨(R u42 Z2144 42),(R Z6830 u68 68),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3184,Z7689,Z3184,Z3184⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4794 u22 22) u86 86),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1319 90),Z6086,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2368,Z6995,Z2368,Z2368⟩,Z3357⟩,⟨⟨(R u15 Z620 15),Z5049,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1454,Z6314,Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R Z7136 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3671⟩,⟨⟨(R u15 Z760 15),(R (R Z5352 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),Z6664,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R Z7361 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4000⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4460 u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5854 u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2229,(R Z6861 u68 68),Z2229,Z2229⟩,⟨(R Z3225 u122 122),Z7730,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4893,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6119,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7025,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3462⟩,⟨⟨Z688,(R (R (R Z5085 u22 22) u86 86) u120 120),Z688,Z688⟩,⟨Z1500,(R Z6445 u122 122),Z1500,Z1500⟩,⟨Z2654,(R Z7171 u122 122),Z2654,Z2654⟩,Z3761⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1919 u102 102),(R Z6720 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7487 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),Z5439,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2002 u40 40),(R Z6754 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3082,Z7620,Z3082,Z3082⟩⟩,⟨⟨(R Z271 u22 22),Z4680,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1174,(R Z5978 u68 68),Z1174,Z1174⟩,⟨Z2319,Z6911,Z2319,Z2319⟩,⟨(R u127 Z3260 127),(R Z7768 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4941 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,Z6174,Z1411,Z1411⟩,⟨(R u113 Z2532 113),Z7074,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3557⟩,⟨⟨Z717,(R (R Z5202 u22 22) u86 86),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),(R Z7237 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,Z5701,Z972,Z972⟩,⟨(R Z2130 u106 106),(R Z6810 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7651 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4752 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6030,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u42 Z2353 42),Z6979,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3294 127),(R Z7817 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z5024 u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u90 Z1432 90),Z6270,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2548 49),(R Z7117 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3616⟩,⟨⟨(R u79 Z747 79),(R (R Z5316 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6600 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2778 u22 22),Z7281,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4312 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z988 24),(R Z5807 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6837 u68 68),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3196,Z7695,Z3196,Z3196⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4798 u22 22) u86 86),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1326 90),Z6096,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2390,(R Z7000 u122 122),Z2390,Z2390⟩,Z3378⟩,⟨⟨(R u15 Z634 15),Z5053,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,Z6334,Z1464,Z1464⟩,⟨(R u49 Z2606 49),Z7148,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3683⟩,⟨⟨(R u15 Z764 15),(R (R Z5361 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z6692,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u24 Z2863 24),Z7413,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4500,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),Z5858,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2238 u108 108),(R Z6879 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3229 u122 122),Z7739,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z459,Z4904,Z459,Z459⟩,⟨Z1375,Z6128,Z1375,Z1375⟩,⟨(R Z2478 u40 40),(R Z7033 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3489⟩,⟨⟨Z693,Z5137,Z693,Z693⟩,⟨Z1516,Z6454,Z1516,Z1516⟩,⟨(R Z2671 u36 36),Z7186,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5395 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z6727 u68 68),Z1929,Z1929⟩,⟨(R Z2961 u122 122),Z7578,(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4192 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,Z5458,Z948,Z948⟩,⟨(R u104 Z2009 104),(R Z6762 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u44 Z3091 44),Z7630,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z284,Z4696,Z284,Z284⟩,⟨(R Z1180 u88 88),(R Z5994 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,(R Z6916 u122 122),Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z7783,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4948 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1420 u26 26),Z6196,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2536 113),Z7096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩,⟨⟨Z722,(R (R Z5206 u22 22) u86 86),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6564,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z7246,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4292 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z976 24),(R Z5740 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2135,(R Z6818 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z7665,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4781 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z6050,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2359 42),Z6983,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3317,(R Z7852 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z603,Z5030,Z603,Z603⟩,⟨(R u90 Z1436 90),Z6288,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2568 113),Z7125,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R (R Z5325 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6619,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z7292 u122 122),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4340,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1000,(R (R Z5811 u102 102) u120 120),Z1000,Z1000⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6844 u68 68),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3211,Z7706,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z420 1),Z4811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u90 Z1337 90) u122 122),Z6104,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2398 u102 102),Z7007,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3413⟩,⟨⟨(R u79 Z648 79),(R (R Z5073 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,Z6410,Z1481,Z1481⟩,⟨(R u113 Z2624 113),Z7159,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3733⟩,⟨⟨(R u15 Z768 15),(R (R Z5367 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6700 u122 122),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2880 u40 40),Z7451,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4600 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,Z5868,Z1065,Z1065⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6890,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3248 127),Z7745,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z486,Z4917,Z486,Z486⟩,⟨Z1388,Z6136,Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z7037,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3496⟩,⟨⟨Z697,(R Z5161 u102 102),Z697,Z697⟩,⟨Z1530,Z6488,Z1530,Z1530⟩,⟨Z2682,Z7217,Z2682,Z2682⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z6731 u68 68),Z1933,Z1933⟩,⟨(R u63 Z3025 63),Z7591,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23753 ok23753)
