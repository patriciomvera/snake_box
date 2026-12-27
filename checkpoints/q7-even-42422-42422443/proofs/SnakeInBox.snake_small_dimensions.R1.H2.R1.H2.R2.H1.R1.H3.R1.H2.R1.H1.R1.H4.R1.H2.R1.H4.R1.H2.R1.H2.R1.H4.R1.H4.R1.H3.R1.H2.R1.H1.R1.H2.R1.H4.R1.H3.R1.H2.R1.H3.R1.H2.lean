import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s30022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 8264979098121896673304) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 1657386792661942320) (lf 882782497342357516) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10268844169) (lf 963877533110681628) (lf 10268844169) (lf 10268844169)) (node (lf 10994736881380318601250) (lf 7896134290838605381660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510223377) (lf 122606686879780) (lf 6510223377) (lf 6510223377)) (node (lf 8389615675) (lf 846758099175309332) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662154376) (lf 1080981571400237142) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443187349) (lf 6863008546213539004462) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357895706) (lf 105015306485810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 828753594659766310) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302635262088) (lf 8265006115321614434320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150619963546) (lf 8855365002464456196160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 8117197971152999383048) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 882803388868755506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 8265006124671490523280) (lf 9150512885654113337368) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663051) (lf 990896930509520904) (lf 1663051) (lf 1663051)) (node (lf 1126035163149394098) (lf 7453331359479384997900) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 13624500363) (lf 927848737299611694) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 14965932068) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 828753594659684388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046450943836164) (lf 6715299469142098378768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 8855364992568851546158) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 105015977590844) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 909818389563260966) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 9150548910053085855760) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 9150666030031676768320) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 8117315064743311228936) (lf 2023655) (lf 2023655)) (node (lf 3547567) (lf 882806687537856568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 927848735286345744) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 96218610196615) (lf 9298167903037351002136) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 122604942393356) (lf 5033730061) (lf 5033730061)) (node (lf 16980582645) (lf 990868890010140684) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 927848738104918074) (lf 5301723147) (lf 5301723147)) (node (lf 35737416622097) (lf 8855256902879259574312) (lf 35737416622097) (lf 35737416622097)) (node (lf 134155184283844) (lf 1004411579695415334) (lf 134155184283844) (lf 134155184283844)) (node (lf 1007679) (lf 134148203610148) (lf 1007679) (lf 1007679))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 8265006136212335362102) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103322218709) (lf 909835989198389318) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490077) (lf 101160573141040) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 8264843990133075312664) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 8265105231896812109908) (lf 516155) (lf 516155)) (node (lf 136355549855912) (lf 7453331357280361742344) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457359) (lf 7453376421863937851452) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541666230281) (lf 954870333587488792) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 8264925057125391384604) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 860290892853379092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 882786895388868628) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398541) (lf 1135012667535679552) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 8855364989270316662824) (lf 12282388627) (lf 12282388627)) (node (lf 8120885333) (lf 122608700391472) (lf 8120885333) (lf 8120885333)) (node (lf 9445859000902036996286) (lf 103359462211620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759285257) (lf 8264925050528321617936) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 7896134307331279798330) (lf 12416524441) (lf 12416524441)) (node (lf 1827035) (lf 12818464848) (lf 1827035) (lf 1827035)) (node (lf 3227943) (lf 1098987168514752560) (lf 3227943) (lf 3227943))) (node (node (lf 1826977) (lf 6862972505321892069400) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151800) (lf 8855446081551400173658) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211023) (lf 801717702841630732) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 107757643104324) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 7600923333064909127704) (lf 6509830161) (lf 6509830161)) (node (lf 14430101703) (lf 1004400582565707784) (lf 14430101703) (lf 14430101703)) (node (lf 1974511) (lf 990868890009862156) (lf 1974511) (lf 1974511))) (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 8043735265026314502172) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222141603906) (lf 122607492284452) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599003) (lf 882786896328556564) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 1080983770423492698) (lf 5570224147) (lf 5570224147)) (node (lf 1098981675520901268) (lf 7084387489496965791790) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9224371956933029609626) (lf 891817741928415288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952513) (lf 990883183661023270) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 7822347307946563190800) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 8265096213702441074752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 666607517010395144) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 9002902918560800620594) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 8855392002071987912728) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 860268902083624972) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 7305793435686459179020) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946296333) (lf 1080971124630487086) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810471) (lf 6715398561528040243240) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820693) (lf 122610311200804) (lf 6241820693) (lf 6241820693)) (node (lf 16980599029) (lf 990883183660941348) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312403) (lf 7822104113566684741648) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 1004411581708681284) (lf 6510321693) (lf 6510321693)) (node (lf 3408145) (lf 1098971775351783466) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 9150666003643397701648) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581245) (lf 8265096221399022469198) (lf 1581245) (lf 1581245)) (node (lf 16040911015) (lf 801715503818473480) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 909828285167910968) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 1008913528579162128) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 6420223628153316507676) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787917) (lf 1004423672578670604) (lf 6241787917) (lf 6241787917)) (node (lf 2023543) (lf 828743699055018004) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 1008913531397734458) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446953) (lf 8264979106917989695528) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653250196) (lf 105014501195814) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105583) (lf 909824986230177828) (lf 2105583) (lf 2105583))) (node (node (lf 10268893331) (lf 7822176171160722800656) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520916) (lf 990900782491205702) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440927) (lf 891816085010481200) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939732) (lf 6420223625954293252120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 8855446078252865290324) (lf 1564859) (lf 1564859)) (node (lf 2056427) (lf 9002893888271801679880) (lf 2056427) (lf 2056427)) (node (lf 3277139) (lf 8117477222917199183932) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061028098481635332) (lf 1008889885857701912) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 9150404801462079504412) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 891817739512496148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131065) (lf 7231925398996240449556) (lf 8121131065) (lf 8121131065))) (node (node (lf 82209907356971112272592904) (lf 1008919579315667022) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16308920467) (lf 8855392010868080934952) (lf 16308920467) (lf 16308920467)) (node (lf 8120885273) (lf 12818448432) (lf 8120885273) (lf 8120885273)) (node (lf 8658067553) (lf 909834881834975268) (lf 8658067553) (lf 8658067553))) (node (node (lf 84122774184073) (lf 7084369458605781860368) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184553) (lf 8855392020763685584954) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321745) (lf 134155384815696) (lf 6510321745) (lf 6510321745)) (node (lf 3195179) (lf 5503582256) (lf 3195179) (lf 3195179))) (node (node (lf 1826971) (lf 7895990173451506008088) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 9298276037806919712880) (lf 1597507) (lf 1597507)) (node (lf 16175194347) (lf 891789696731217932) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 1098986069003223108) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 8265006119719660945432) (lf 12953329821) (lf 12953329821)) (node (lf 14430036103) (lf 882810539452432392) (lf 14430036103) (lf 14430036103)) (node (lf 7852679251) (lf 7305712370893166362636) (lf 7852679251) (lf 7852679251))) (node (node (lf 80396297311661228071944203) (lf 878307491728326696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 102816082649227) (lf 9298113862040845713436) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241820755) (lf 122608163455012) (lf 6241820755) (lf 6241820755)) (node (lf 16846250203) (lf 909808493958610964) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7600923345159537033262) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 122607895183416) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 7453313359374526644262) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 9150512881256066826256) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465914) (lf 8265105220901695832128) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990851) (lf 828737101985251336) (lf 1990851) (lf 1990851)) (node (lf 3326269) (lf 1098976173398573106) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630683653) (lf 107215269134371) (lf 4630683653) (lf 4630683653)) (node (lf 1315106069256880132) (lf 8855401009271242670104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 105012756086796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250566740) (lf 8117450174931155845132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731940485) (lf 927848737836482614) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 7895990182247599030312) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 105014500917286) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549853) (lf 101158828245028) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537345173) (lf 9150269686876188377104) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 122608700489796) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 846774590507466800) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663780156267462668) (lf 6420169582758764707864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 8855401038958056620110) (lf 16980123837) (lf 16980123837)) (node (lf 16712081639) (lf 909801896485978120) (lf 16712081639) (lf 16712081639)) (node (lf 3293511) (lf 990893079265951800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 702645109250031640) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 8043537106642709839900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1495245659191197708) (lf 860278798225293332) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16712130803) (lf 81369363677204) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 927848738507571264) (lf 11745222795) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 7600923341861002149928) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839151127) (lf 1099000915765919782) (lf 5839151127) (lf 5839151127)) (node (lf 2056431) (lf 882806686598234148) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 9150593966940080570422) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135028616763703452) (lf 111063492853834) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178789) (lf 990895278289027120) (lf 3178789) (lf 3178789))) (node (node (lf 270363) (lf 7600815246673852039192) (lf 270363) (lf 270363)) (node (lf 35738222010417) (lf 8265123247394833252438) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943787) (lf 1098953083654389768) (lf 16040943787) (lf 16040943787)) (node (lf 3211609) (lf 990895278289207356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9731907719) (lf 1116999920173121560) (lf 9731907719) (lf 9731907719)) (node (lf 10920724719606218129416) (lf 9150422815860589019164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8781650092016033906830) (lf 105013293219860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130745) (lf 7305739396888977145876) (lf 16712130745) (lf 16712130745))) (node (node (lf 82209907429036952849055752) (lf 963886881576763476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685090995) (lf 9150548923247225389096) (lf 12685090995) (lf 12685090995)) (node (lf 8120967193) (lf 120959097602096) (lf 8120967193) (lf 8120967193)) (node (lf 8658034753) (lf 909835981346619428) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349909) (lf 7084387473004291375120) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232307) (lf 8855419042361449857082) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564941984) (lf 134155384815698) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 1098999263142838320) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 7084369463003828371480) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 105014501302310) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 990868890009763852) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 111056177987658) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 7822347312344609701912) (lf 15100813465) (lf 15100813465)) (node (lf 13356277897) (lf 1004413776705437704) (lf 13356277897) (lf 13356277897)) (node (lf 16846332147) (lf 828739302619283468) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 1008913530189774888) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 8265123215508996046876) (lf 1548459) (lf 1548459)) (node (lf 51132995625029) (lf 122608834625572) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 990873288056651796) (lf 2072701) (lf 2072701))) (node (node (lf 801725406134829203) (lf 1135043458626453624) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93696104730989123407757334) (lf 8855301942174068244526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 1098983324787834936) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 7453367402570055188518) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 9150539902853831098384) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 9298140903429819285568) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 990866690986508296) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 8117414170323392626744) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 878297594512916496) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 9150566928849641881624) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 1004410478438940684) (lf 5436432453) (lf 5436432453)) (node (lf 139104664576213) (lf 8117477196528920117260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 1080971125167358006) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 7084369471799921393704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 1004403883113906214) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345000124) (lf 111055640854564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537312389) (lf 7084252365015470014480) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 7084387493895012302902) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 990899682979577924) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326229) (lf 846777889042399280) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 7600761203478323494936) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 9150593980134220103758) (lf 16980091037) (lf 16980091037)) (node (lf 1892521) (lf 7231952413996934955016) (lf 1892521) (lf 1892521)) (node (lf 3457357) (lf 882808886426894396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 6862972507520915324956) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 860285395295158292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880279) (lf 765693305882492948) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 981891934036115520) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 8855301938875533361192) (lf 63225878470707) (lf 63225878470707)) (node (lf 122060220711062) (lf 122607492284464) (lf 122060220711062) (lf 122060220711062)) (node (lf 2023647) (lf 101160573141028) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 7084333429808762830864) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 8265006138411358617658) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 990902981514461258) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 107757643006000) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 8264898033328603856920) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 9150593984532266614870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2072811) (lf 6936642381429482881036) (lf 2072811) (lf 2072811)) (node (lf 3473755) (lf 9002902928456405270596) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92918464454789) (lf 878304192388087836) (lf 92918464454789) (lf 92918464454789)) (node (lf 101166412513416) (lf 8265006121918684200988) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 990896931314827284) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018041) (lf 8117396136133673811988) (lf 17249018041) (lf 17249018041))) (node (node (lf 720655664502898824) (lf 1117009268907638868) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220147) (lf 8855446054063609479208) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278219) (lf 860288695843356722) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050873) (lf 1098989367538040868) (lf 17249050873) (lf 17249050873))) (node (node (lf 720660063086346376) (lf 9297996761853464100880) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816351084699) (lf 9150666026733141884986) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 630578717843881992) (lf 876645) (lf 876645)) (node (lf 3227955) (lf 828760193474428978) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 9150404799263056248856) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 8855513644349823500462) (lf 7231871351402665394188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441009) (lf 134148203888720) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 8855274908481676066840) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 860280996443275272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323012656) (lf 909804095509233676) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11342585993) (lf 981891931620196380) (lf 11342585993) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 8855364982673246896156) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965201) (lf 105014769303588) (lf 7583965201) (lf 7583965201)) (node (lf 8255135803) (lf 846758099309527060) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 1117010368419266646) (lf 1204243) (lf 1204243)) (node (lf 16443220117) (lf 7084369475098456277038) (lf 16443220117) (lf 16443220117)) (node (lf 1126021967399051466) (lf 122607492546610) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 17249018081) (lf 846767993437683750) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 8855301925681393827856) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9150512907644345892928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 666607514057605128) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 882803389002973234) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 1004423672310235144) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 846753701128798220) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 954870335063883822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 12818464804) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227422780) (lf 846767993437601828) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182981046451145187332) (lf 6862873421732043227152) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 9150512897748741242926) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 122608163635260) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522827) (lf 1098969576328790054) (lf 3522827) (lf 3522827))) (node (node (lf 33537051025421) (lf 9298122862643030704144) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107357) (lf 9298239982621621616704) (lf 12685107357) (lf 12685107357)) (node (lf 1892551) (lf 9002758780282980319240) (lf 1892551) (lf 1892551)) (node (lf 3178821) (lf 8117450199120411656248) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 9150666008041444212760) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241738765) (lf 105012756365324) (lf 6241738765) (lf 6241738765)) (node (lf 16712114389) (lf 1098955282677645324) (lf 16712114389) (lf 16712114389))) (node (node (lf 3154239495) (lf 954870335869190202) (lf 3154239495) (lf 3154239495)) (node (lf 62126769446959) (lf 9150404808059149271080) (lf 62126769446959) (lf 62126769446959)) (node (lf 120960574849172) (lf 909832139229970470) (lf 120960574849172) (lf 120960574849172)) (node (lf 115457138689183988937637950) (lf 828760191729549348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 6862945479326081286160) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 8855301946572114755638) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890928797) (lf 1004413780866187334) (lf 123709890928797) (lf 123709890928797)) (node (lf 3522845) (lf 990893079265738800) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730837) (lf 8855139800492854706200) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 8855401042256591503444) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 846751502105542664) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 891816085815869500) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79790579942186610048679940) (lf 963877532842246168) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 8855220867485170778140) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1004406080929234964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 81369229557780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26940249612297) (lf 1135014321366990912) (lf 26940249612297) (lf 26940249612297)) (node (lf 16308953267) (lf 9150512894450206359592) (lf 16308953267) (lf 16308953267)) (node (lf 5839167513) (lf 122608834625584) (lf 5839167513) (lf 5839167513)) (node (lf 2105473) (lf 990895278289027108) (lf 2105473) (lf 2105473))) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 16711622825) (lf 9150512904345811009594) (lf 16711622825) (lf 16711622825)) (node (lf 1827031) (lf 14965948496) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 111056043720752) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 7084333434206809341976) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 9298167939321234718810) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584210991) (lf 828739301008506892) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 990899676335702084) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 7822284261949826400280) (lf 6510092321) (lf 6510092321)) (node (lf 15503843527) (lf 860288693024784392) (lf 15503843527) (lf 15503843527)) (node (lf 2105585) (lf 1098955282677366796) (lf 2105585) (lf 2105585))) (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 8265096193911231774748) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 105015708942372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 1117012567442522202) (lf 5570256915) (lf 5570256915)) (node (lf 134152768077972) (lf 7822257252446690033710) (lf 134152768077972) (lf 134152768077972)) (node (lf 1126021967331803290) (lf 1004411580903374904) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17248821441) (lf 9002812839971183280166) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361555) (lf 7896134284241535614992) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 8855392024062220468288) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 9002677715489687502856) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 909824986767245362) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 1315073083908046852) (lf 9150539907251877609496) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129206509461643) (lf 105012755988492) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681428) (lf 7453367388276404027404) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887580933094851559428) (lf 1116999921649516590) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 6862972514117985091624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 134153237332004) (lf 7852433477) (lf 7852433477)) (node (lf 16980599005) (lf 93461709930532) (lf 16980599005) (lf 16980599005))) (node (node (lf 117108525670547) (lf 7895891089861657165840) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 909834889686761540) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457297) (lf 6936804527508742930474) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 9298239956233342550032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 8855392031758801862734) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 828737101985349640) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 101160573337656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 1080971122617221136) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689613) (lf 1098983321835044876) (lf 6241689613) (lf 6241689613)) (node (lf 8121147479) (lf 846758097832935444) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 1080971125435793466) (lf 9731956871) (lf 9731956871)) (node (lf 62125695639569) (lf 8855274917277769089064) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653250196) (lf 122606687240230) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105567) (lf 97861903990820) (lf 2105567) (lf 2105567))) (node (node (lf 10268893319) (lf 7895963147455695224848) (lf 10268893319) (lf 10268893319)) (node (lf 12416639145) (lf 8265096208204882935862) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 1004423676470984774) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473695) (lf 909830483788398640) (lf 3473695) (lf 3473695))) (node (node (lf 8117414157133615939724) (lf 6715371531134182948888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 9150593983432754987092) (lf 1564855) (lf 1564855)) (node (lf 1925323) (lf 909801896888844296) (lf 1925323) (lf 1925323)) (node (lf 3293523) (lf 103359596593212) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740061028098951421956) (lf 1008913529116033048) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339370061833) (lf 7822257242551085383708) (lf 31339370061833) (lf 31339370061833)) (node (lf 999912930287337614) (lf 1004411578487455764) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259515448) (lf 801722102901522452) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907429028706310520840) (lf 1080977173353726030) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133602945163411) (lf 9150539916047970631720) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967253) (lf 14965932080) (lf 8120967253) (lf 8120967253)) (node (lf 8658067521) (lf 107757508788260) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715094462613) (lf 8264961079325340647440) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 9150539925943575281722) (lf 136902151184537) (lf 136902151184537)) (node (lf 106390194929471084095471648) (lf 120959097602130) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244331) (lf 120952453726256) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 8264925054926368129048) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 105012756471820) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 909804095509135372) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 9003002007648207601732) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 8855301930079440338968) (lf 15100813469) (lf 15100813469)) (node (lf 15503777927) (lf 1004410478170505224) (lf 15503777927) (lf 15503777927)) (node (lf 7852679219) (lf 9002812825677532119052) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 927848736896958504) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 8265105201110486532124) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933445) (lf 107764957872164) (lf 5704933445) (lf 5704933445)) (node (lf 16846250171) (lf 909808494092828692) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 7822284274044454305838) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 105015709155384) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 828753596270444582) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 7896161305839299887120) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114716) (lf 8855401031261475225664) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 133056612319426) (lf 846751500763168776) (lf 133056612319426) (lf 133056612319426)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 860285394758287372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028083) (lf 891789697402585100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537279629) (lf 954870335600754742) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 122606686961702) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549821) (lf 103358119936036) (lf 16980549821) (lf 16980549821))) (node (node (lf 117108525703317) (lf 9297843639466133225488) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 107757643006015) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 882803388063301680) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 9150548944137946316878) (lf 139101174472861) (lf 139101174472861)) (node (lf 1974503) (lf 74772159791112) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 1098979471933456440) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 8264898035527627112476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1495245659191148556) (lf 1004393986301149204) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16712130791) (lf 1098959680723779604) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 954868679756505152) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 7822284270745919422504) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7986667591) (lf 882810541734133802) (lf 7986667591) (lf 7986667591)) (node (lf 2056415) (lf 891813885987192868) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 9297915697060171284496) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 9150666024534118629430) (lf 106115288719513) (lf 106115288719513)) (node (lf 1135030266232471708) (lf 122609103142986) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195173) (lf 1098981670956531760) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 7822176175558769311768) (lf 270351) (lf 270351)) (node (lf 70922862567473) (lf 8855419057754612645974) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846250187) (lf 666609713080860684) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 1098981670956711996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10268778631) (lf 1135014318682636312) (lf 10268778631) (lf 10268778631)) (node (lf 12416524455) (lf 7600923335263932383260) (lf 12416524455) (lf 12416524455)) (node (lf 6510223439) (lf 122605479264276) (lf 6510223439) (lf 6510223439)) (node (lf 17249018101) (lf 7453313349478921994260) (lf 17249018101) (lf 17249018101))) (node (node (lf 79724190736521) (lf 981901280086278228) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416606357) (lf 9298122875837170237480) (lf 12416606357) (lf 12416606357)) (node (lf 1549291054145634328) (lf 122610311200816) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657969249) (lf 108857154650148) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715094446217) (lf 7822257235954015617040) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 1098999268176199772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 7231952437086679138354) (lf 3244337) (lf 3244337))) (node (node (lf 1826959) (lf 7822239225953552613400) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 12818571346) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 1098955282677268492) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 990902974870585418) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 12953329809) (lf 7896134288639582126104) (lf 12953329809) (lf 12953329809)) (node (lf 1630345) (lf 105012487913480) (lf 1630345) (lf 1630345)) (node (lf 16443662515) (lf 9002839847275296391180) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1116999921246863400) (lf 11476787339) (lf 11476787339)) (node (lf 1400973) (lf 9298140883638609985564) (lf 1400973) (lf 1400973)) (node (lf 64327672045651) (lf 111063492804644) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727732084797) (lf 1098959680724156436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1220629) (lf 5756068777307456864272) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9150449847353957941294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 882810542942093372) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 882796791798988838) (lf 3482023) (lf 3482023))) (node (node (lf 14698373275) (lf 8043744265628499492880) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 8855446067257749012544) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449927751) (lf 747672308155727880) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 7305793459875714990136) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 878301992559493136) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 9298140881439586730008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787979) (lf 909804095509356556) (lf 6241787979) (lf 6241787979)) (node (lf 16980549875) (lf 76971317526540) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 1116999922186387510) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622121) (lf 7600878305864728363048) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 860290894061338662) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056891) (lf 5369102372) (lf 1056891) (lf 1056891))) (node (node (lf 14295474325) (lf 7822122127965194256400) (lf 14295474325) (lf 14295474325)) (node (lf 31339772715033) (lf 7822257256844736544822) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 1004423676336767044) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 882806686598234160) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 7822122132363240767512) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091037) (lf 9150666037728258162766) (lf 16980091037) (lf 16980091037)) (node (lf 2040049) (lf 828737103596027912) (lf 2040049) (lf 2040049)) (node (lf 3490125) (lf 882808886561112124) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 878304192119652376) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 7084333436405832597532) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435743043599) (lf 1004400583371014164) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1008913531800387648) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9150449844055423057960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135254830145686) (lf 105015708942384) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023615) (lf 990893079265738788) (lf 2023615) (lf 2023615))) (node (node (lf 7896026202252887867526) (lf 7600842263873569800208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526441) (lf 8855301948771138011194) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 990899676335603760) (lf 3326245) (lf 3326245))) (node (node (lf 1319063) (lf 8855193843688383250456) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288176160) (lf 9298167937122211463254) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2072817) (lf 7453151215494289850380) (lf 2072817) (lf 2072817)) (node (lf 3490139) (lf 909834882237677636) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907717) (lf 878307490923020316) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1098983322371915796) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315284664) (lf 9002839851673342902292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 79724123619464) (lf 1135023667417153620) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443138197) (lf 9150593959243499175976) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961290) (lf 882810542271004722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050865) (lf 5503582244) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278484) (lf 7600923328666862616592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 9298239979323086733370) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 6789032397843495747592) (lf 942181) (lf 942181)) (node (lf 3309875) (lf 7231970451485188653106) (lf 3309875) (lf 3309875))) (node (node (lf 2214830097) (lf 7084387477402337886232) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 105012487553032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 747674509326467084) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 1098999263142838352) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 9150422813661565763608) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 105012487651336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323012656) (lf 76971183046668) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11342651529) (lf 1008913529384468508) (lf 11342651529) (lf 11342651529)) (node (lf 10994736881380117200906) (lf 9150512887853136592924) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 12818186276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599027) (lf 7305793440084505690132) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 103366442500244) (lf 7822239238048180518958) (lf 103366442500244) (lf 103366442500244)) (node (lf 999920078253801626) (lf 882810542673657912) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018049) (lf 882796790993518630) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959660571) (lf 9150449830861283524624) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 9298086860234290741312) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 666607514862911496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 9002893911361545863218) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 7896161310237346398232) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 1098983321566609416) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867093) (lf 846753701263015948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 963877534318641198) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 9298239962830412316700) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241820741) (lf 14965948452) (lf 6241820741) (lf 6241820741)) (node (lf 14020088513050675216444) (lf 882796790993436708) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86321931657363) (lf 7084234350616960499728) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 9298086850338686091310) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 990896933999181884) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293453) (lf 882798990016774186) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 8855446040869469945872) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 9298276011418640646208) (lf 16980091067) (lf 16980091067)) (node (lf 1892519) (lf 765686706665242632) (lf 1892519) (lf 1892519)) (node (lf 3195205) (lf 9002893914660080746552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 963877532305375248) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 9298239960631389061144) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241787973) (lf 122604942409740) (lf 6241787973) (lf 6241787973)) (node (lf 16980549845) (lf 9003001976861882023948) (lf 16980549845) (lf 16980549845))) (node (node (lf 5301723143) (lf 963877535123947578) (lf 5301723143) (lf 5301723143)) (node (lf 62125695688721) (lf 7084387486198430908456) (lf 62125695688721) (lf 62125695688721)) (node (lf 134155184283796) (lf 105014501179430) (lf 134155184283796) (lf 134155184283796)) (node (lf 2105595) (lf 882803388063301668) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 7084306408210998558736) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 9150449851752004452406) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 108864469598278) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359007) (lf 1098979471933243440) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730829) (lf 9150287705672744402968) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 9150548947436481200212) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 8117414143935113560072) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 909830484191166524) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9739988966106397196292) (lf 981891931351760920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339370061861) (lf 7084369465202851627036) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532717255) (lf 882810540257738772) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 990873288056373268) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 954876383787122766) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550824083) (lf 7896161319033439420456) (lf 12550824083) (lf 12550824083)) (node (lf 8120967255) (lf 111063492804656) (lf 8120967255) (lf 8120967255)) (node (lf 8658067577) (lf 1098981670956531748) (lf 8658067577) (lf 8658067577))) (node (node (lf 3825410069) (lf 9150368766067990708240) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 9298086856935755857978) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 120959097602128) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 990902974870536240) (lf 3424553) (lf 3424553))) (node (node (lf 1269903) (lf 7600842268271616311320) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151776) (lf 9150666047623862812768) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960527) (lf 846753699786424332) (lf 7449960527) (lf 7449960527)) (node (lf 3440993) (lf 1098986069003206724) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 7896071238244798824472) (lf 10805813401) (lf 10805813401)) (node (lf 13893165191) (lf 1004403881100640264) (lf 13893165191) (lf 13893165191)) (node (lf 1990771) (lf 6789203536828359393292) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 878301994170105896) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 8855392004271011168284) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 122607894986788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1135026965952036954) (lf 5570453523) (lf 5570453523)) (node (lf 134153036513428) (lf 8264979110216524578862) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 909832140437930040) (lf 1810525) (lf 1810525)) (node (lf 9482761497348356702400) (lf 6936804525309719674918) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10537361547) (lf 8265069165716397735952) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 9150539929242110165056) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 747672307484622856) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 9002920932959310135346) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069458231330) (lf 9298113859841822457880) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 129207314768011) (lf 860278797688422412) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724918087124272316500) (lf 882782498147827724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940491) (lf 878304194132918326) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 7084333443002902364200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704818709) (lf 134155384815652) (lf 5704818709) (lf 5704818709)) (node (lf 17249050869) (lf 93463857414180) (lf 17249050869) (lf 17249050869))) (node (node (lf 14295408787) (lf 8264825971336519286800) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1004413780731969604) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 828755795293700138) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 9298275985030361579536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 9150539936938691559502) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 846751500763267080) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 990893079265935416) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 7084306414808068325404) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495245659191197764) (lf 105013292859412) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 8121147447) (lf 891794094777729044) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 1116999922454822970) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446929) (lf 9150422822457658785832) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 990896932522786854) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 97862038208548) (lf 2105535) (lf 2105535))) (node (node (lf 12282175639) (lf 8264898028930557345808) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 9150539923744552026166) (lf 12416639129) (lf 12416639129)) (node (lf 9298167940976811344028) (lf 1098987173548294214) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490079) (lf 103359462211632) (lf 3490079) (lf 3490079))) (node (node (lf 8117414155484147122316) (lf 6862945483724127797272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 9298167936022699835476) (lf 1564847) (lf 1564847)) (node (lf 1925291) (lf 990866690986868744) (lf 1925291) (lf 1925291)) (node (lf 3342675) (lf 990895278289190972) (lf 3342675) (lf 3342675)))) (node (node (node (lf 84122371432583) (lf 1080971123154092056) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920724719606218145828) (lf 8264979100320919928860) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1071978770998050958) (lf 909832138022010900) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130805) (lf 801722103035740180) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429036952849072140) (lf 1117005970372755534) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213598867) (lf 9298113868637915480104) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510256153) (lf 12818464816) (lf 6510256153) (lf 6510256153)) (node (lf 8658034801) (lf 107757643005988) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094462601) (lf 8855256889685120040976) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150449853405433495704) (lf 9298113878533520130106) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 140752589668572) (lf 122610311200850) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260715) (lf 134148203872304) (lf 3260715) (lf 3260715))) (node (node (lf 1564823) (lf 8855220865286147522584) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 14965792804) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 76971182948364) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 1098987168514834502) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 9150449835259330035736) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 1004411577682149384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 7231952416195958210572) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 954870334661230632) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 8855401011470265925660) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852433491) (lf 122608700391460) (lf 7852433491) (lf 7852433491)) (node (lf 16846119099) (lf 81369364037652) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 1117024662070427760) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 7896071250339426730030) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 122607895199800) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 7231970444888118886438) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 8265096187314162008080) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465884) (lf 9150548936441364922432) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852564549) (lf 882780298319003656) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 7305757431078695960632) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 878287698908119056) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 9298122867041077215256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 860288693293219852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641320661) (lf 909804095912099852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 8855220874082240544808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 860285396503117862) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664395965) (lf 107756703318052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268876933) (lf 6198808649475800924176) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 9150666020136072118318) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890978005) (lf 107764957986884) (lf 123709890978005) (lf 123709890978005)) (node (lf 3277077) (lf 97861903990832) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 6862891440528599253016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548445) (lf 9298122896727891165262) (lf 1548445) (lf 1548445)) (node (lf 2040039) (lf 990866690986606600) (lf 2040039) (lf 2040039)) (node (lf 3375437) (lf 7305793462074738245692) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 8855193845887406506012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 860280997248581652) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 747678905225494548) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 954870336271843392) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161333628944) (lf 7896071247040891846696) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5839052823) (lf 1004410480452206634) (lf 5839052823) (lf 5839052823)) (node (lf 2056383) (lf 909828284765110308) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 6715398548333900709904) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 7600923351756606799930) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 111063492870218) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 909834881834975280) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 7895963151853741735960) (lf 221199) (lf 221199)) (node (lf 96716463925156082222497824) (lf 9298140915524447191126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772246187) (lf 666609713886167052) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 7453376426261984362564) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342520455) (lf 878294296783290396) (lf 11342520455) (lf 11342520455)) (node (lf 11342766217) (lf 7822284264148849655836) (lf 11342766217) (lf 11342766217)) (node (lf 7583965263) (lf 105013293236244) (lf 7583965263) (lf 7583965263)) (node (lf 141303956283577) (lf 828743700665794580) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88520417976457) (lf 1008922877850550356) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187379) (lf 8265123222106065813544) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248285167640) (lf 134153237332016) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8657969217) (lf 111056043720740) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715631349897) (lf 7896044212248988041232) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 8855446063959214129210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 5460866824533992112136) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326257) (lf 7305739413381651562546) (lf 3326257) (lf 3326257))) (node (node (lf 8191210140627507527822) (lf 8264961083723387158552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 860264503768612872) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 747674507178983436) (lf 16040911023) (lf 16040911023)) (node (lf 3375473) (lf 1098989367538090058) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 8265069170114444247064) (lf 15100813457) (lf 15100813457)) (node (lf 1613961) (lf 105012487929864) (lf 1613961) (lf 1613961)) (node (lf 16577880243) (lf 7231970430594467725324) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 878301994572759086) (lf 11476885643) (lf 11476885643)) (node (lf 1548429) (lf 8855446047466539712540) (lf 1548429) (lf 1548429)) (node (lf 51132995624981) (lf 122609103093796) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329235005) (lf 9003001981259928535060) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46731190542357) (lf 6198790635077291409424) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 9298023799943902789678) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1004410481660166204) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 9002893904764476096550) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 8265105194513416765456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548475) (lf 9150593972437638709312) (lf 1548475) (lf 1548475)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 7453367412465659838520) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 878304191582781456) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8855446045267516456984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436432397) (lf 909832137485139980) (lf 5436432397) (lf 5436432397)) (node (lf 16443662549) (lf 990868890010124300) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301739535) (lf 1135014320695902262) (lf 5301739535) (lf 5301739535)) (node (lf 26941189333009) (lf 7822239234749645635624) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206549) (lf 882810541465698342) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056879) (lf 5503320100) (lf 1056879) (lf 1056879))) (node (node (lf 14295408773) (lf 9150287701274697891856) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 9150422830154240180278) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 1098986074036666436) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391773) (lf 909828284765110320) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 7895909108658213191704) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 9298239990318203011150) (lf 1564735) (lf 1564735)) (node (lf 1974441) (lf 8117396129536604045320) (lf 1974441) (lf 1974441)) (node (lf 3359055) (lf 8117450201319434911804) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 878307490654584856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 7600842270470639566876) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 860288693830090772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781975) (lf 828743699055116308) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 1080971125838446656) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 9298023796645367906344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 105015977410608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 882808885621522468) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 7822203192758487072784) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 9150449853951027707962) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 1098989372571549770) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 1098986069003108400) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 9150341748868272947224) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268019740704) (lf 9150666042126304673878) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16913400042) (lf 9002677717688710758412) (lf 16913400042) (lf 16913400042)) (node (lf 3539291) (lf 909834882371895364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10268778629) (lf 927848736091652124) (lf 10268778629) (lf 10268778629)) (node (lf 32438747488267) (lf 9150449837458353291292) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434513) (lf 1099000914557960212) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 87970662170764) (lf 981902379597906006) (lf 87970662170764) (lf 87970662170764)) (node (lf 12685090965) (lf 9150666016837537234984) (lf 12685090965) (lf 12685090965)) (node (lf 104575551798932480008470554) (lf 1004410480989077554) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050849) (lf 120952453726244) (lf 17249050849) (lf 17249050849))) (node (node (lf 828746454143238280) (lf 7822284257551779889168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 9298276008120105762874) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 6936606350433440595976) (lf 827459) (lf 827459)) (node (lf 3326259) (lf 846774591983943730) (lf 3326259) (lf 3326259))) (node (node (lf 4362346525) (lf 7822257240352062128152) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 122604673597448) (lf 14295801989) (lf 14295801989)) (node (lf 1657395039200723024) (lf 828739301008605196) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3482023) (lf 1098999263142838354) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 9297996766251510611992) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 860285394489851912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657395039200477232) (lf 76971317264396) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 6198790635083801870468) (lf 1080971123422527516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550791339) (lf 7896161312436369653788) (lf 12550791339) (lf 12550791339)) (node (lf 50033618231379) (lf 105015306240036) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599019) (lf 882786896194338836) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 1008926176385433690) (lf 5570207763) (lf 5570207763)) (node (lf 134153036562610) (lf 8855256906177794457646) (lf 134153036562610) (lf 134153036562610)) (node (lf 1126021967399051418) (lf 1004410481391730744) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 17248952545) (lf 91264834207782) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107144219) (lf 9298023783451228373008) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 7896161332227578953792) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 6789068426640514777096) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 7453376416366379712562) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1099000913752653832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329300565) (lf 8117414146134136815628) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1140957189) (lf 1008913530592428078) (lf 1140957189) (lf 1140957189)) (node (lf 25841409253391) (lf 9298275991627431346204) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499029) (lf 120959097602084) (lf 7852499029) (lf 7852499029)) (node (lf 14020102025498824769596) (lf 91264834125860) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10268876947) (lf 7600743184681767469072) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 8855392014166615818286) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 891820491177246788) (lf 8389402717) (lf 8389402717)) (node (lf 3375377) (lf 93463857463338) (lf 3375377) (lf 3375377))) (node (node (lf 51129237020685) (lf 9150593946049359642640) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 7896161339924160348238) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 765686708812726280) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 8117459206319666413624) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 981891930814890000) (lf 4764803079) (lf 4764803079)) (node (lf 127005875314855) (lf 9298275989428408090648) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383245) (lf 990896930777956364) (lf 5436383245) (lf 5436383245)) (node (lf 1135043461982863572) (lf 81367081975828) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301985295) (lf 981891933633462330) (lf 5301985295) (lf 5301985295)) (node (lf 35737416572945) (lf 7822257249148155150376) (lf 35737416572945) (lf 35737416572945)) (node (lf 134154714382484) (lf 122606687223846) (lf 134154714382484) (lf 134154714382484)) (node (lf 2105591) (lf 891810587452260388) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 7600815242275805528080) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 9298023804341949300790) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 122608834707526) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408159) (lf 882808885621522480) (lf 3408159) (lf 3408159))) (node (node (lf 6936696433977169445004) (lf 9297861658262689251352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 8265123246295321624660) (lf 1581247) (lf 1581247)) (node (lf 1958123) (lf 882780299124572168) (lf 1958123) (lf 1958123)) (node (lf 3162451) (lf 909830484325384252) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061023700435124228) (lf 1008889885857439768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 7822239228152575868956) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813078204559) (lf 1004410478975811604) (lf 113813078204559) (lf 113813078204559)) (node (lf 8658034805) (lf 1098959680723877908) (lf 8658034805) (lf 8658034805))) (node (node (lf 82208726765350394861289480) (lf 963883583041880142) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308986035) (lf 8265096200508301541416) (lf 16308986035) (lf 16308986035)) (node (lf 6510272537) (lf 122609103093808) (lf 6510272537) (lf 6510272537)) (node (lf 8658067569) (lf 891820483057057828) (lf 8658067569) (lf 8658067569))) (node (node (lf 3825410057) (lf 9297942718657935556624) (lf 3825410057) (lf 3825410057)) (node (lf 106115288604825) (lf 8265096210403906191418) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 122610311200848) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1098989367538040880) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 7822203197156533583896) (lf 1564827) (lf 1564827)) (node (lf 1153027620231119008) (lf 9298276029010826690656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 882782497342259212) (lf 7449731119) (lf 7449731119)) (node (lf 3473761) (lf 990899676335718468) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 8043645190834743672856) (lf 10805813393) (lf 10805813393)) (node (lf 15503909063) (lf 860290892048072712) (lf 15503909063) (lf 15503909063)) (node (lf 7986913395) (lf 7231925394598193938444) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 878304193193394216) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 9150539909450900865052) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 105015977410596) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 1080987068958376032) (lf 10134659219) (lf 10134659219)) (node (lf 134153036562580) (lf 9297996778346138517550) (lf 134153036562580) (lf 134153036562580)) (node (lf 53332555817045) (lf 105015709139000) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 7231952430489609371686) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 8855364976076177129488) (lf 12550643867) (lf 12550643867)) (node (lf 1423172670715281436) (lf 9298113881832055013440) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925315) (lf 74770012209160) (lf 1925315) (lf 1925315)) (node (lf 3277117) (lf 97862038454322) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 8265105198911463276568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 860280996711710732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724936101522781798484) (lf 882782498282045452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246859) (lf 878307492667850806) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 7822203205952626606120) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 860280998456541222) (lf 7852433429) (lf 7852433429)) (node (lf 17249050845) (lf 97859890708516) (lf 17249050845) (lf 17249050845))) (node (node (lf 86321931657349) (lf 8855121781696298680336) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 8855446057362144362542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 107764957970500) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 882798990822244394) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 6198808653873847435288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 8265105228598277226574) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 882780298319101960) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 1098979471933440056) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 7895963154052764991516) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12249052440094292082700) (lf 122605478903828) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986667575) (lf 81369229459476) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 1135014320964337722) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132681310224) (lf 9297996775047603634216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839151175) (lf 1098983323579875366) (lf 5839151175) (lf 5839151175)) (node (lf 2056439) (lf 1098976173398310948) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 8855193839290336739344) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 9298113876334496874550) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 1099000917913403462) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522847) (lf 103359596429360) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615890572) (lf 7084306412609045069848) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 1098953083654373384) (lf 16040943819) (lf 16040943819)) (node (lf 3178841) (lf 1098981670956695612) (lf 3178841) (lf 3178841)))) (node (node (node (lf 92918464454791) (lf 1116976278524944408) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 8855274910680699322396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1071978770998018190) (lf 1004413777510744084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775554745) (lf 7231952420594004721684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072136) (lf 1135020368882270286) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376620322962) (lf 8265105207707556298792) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120868889) (lf 14965948464) (lf 8120868889) (lf 8120868889)) (node (lf 8658034785) (lf 1098986069003108388) (lf 8658034785) (lf 8658034785))) (node (node (lf 88520954912905) (lf 9150404794865009737744) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 8855401027962940342330) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709958095008) (lf 134153237332050) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 134148203888688) (lf 3309867) (lf 3309867))) (node (node (lf 1826967) (lf 9150368770466037219352) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 12818571300) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 76971317166092) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 990900775847346246) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 12953329817) (lf 9298023787849274884120) (lf 12953329817) (lf 12953329817)) (node (lf 1630405) (lf 909832137216704520) (lf 1630405) (lf 1630405)) (node (lf 16577896691) (lf 7453313345080875483148) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 963877533915988008) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 9150548916650155622428) (lf 12684976269) (lf 12684976269)) (node (lf 5704933397) (lf 108864469516324) (lf 5704933397) (lf 5704933397)) (node (lf 9298289549712696230074) (lf 1098959680724140052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 1135039060579942512) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 990896933730746424) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 846767994779959334) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 8855391997673941401616) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 9150566950839874437184) (lf 12953559227) (lf 12953559227)) (node (lf 7852564517) (lf 74772159692808) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 7453331383668640809016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 8265123213309972791320) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 882810539720867852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 909804096046317580) (lf 16712114419) (lf 16712114419))) (node (node (lf 702640716170477700) (lf 1008913531129298998) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 9150368779262130241576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 860288695038050342) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980353213) (lf 108856349163556) (lf 16980353213) (lf 16980353213))) (node (node (lf 14295441557) (lf 6862891436130552741904) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558553) (lf 9298239972726016966702) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 122608700506180) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293461) (lf 97862038208560) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 7084252369413516525592) (lf 121506572230797) (lf 121506572230797)) (node (lf 2072765) (lf 8855446074954330406990) (lf 2072765) (lf 2072765)) (node (lf 16711999657) (lf 1098953083654111240) (lf 16711999657) (lf 16711999657)) (node (lf 3391821) (lf 7453367414664683094076) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 878297595049787416) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 105013292957716) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 9002758786880050085908) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 963877535526600768) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 135254830145734) (lf 105015306240048) (lf 135254830145734) (lf 135254830145734)) (node (lf 2023663) (lf 101160438923300) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 6862972500923845558288) (lf 14429642887) (lf 14429642887)) (node (lf 101717107875993) (lf 7822284280641524072506) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 122609103159370) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 107757508788272) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614215221262) (lf 8043537104443686584344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241712) (lf 8855446079352376918102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1974507) (lf 6789068428839538032652) (lf 1974507) (lf 1974507)) (node (lf 3440987) (lf 891820483862380612) (lf 3440987) (lf 3440987)))) (node (node (node (lf 84122371432581) (lf 878301993364799516) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416524425) (lf 8043645193033766928412) (lf 12416524425) (lf 12416524425)) (node (lf 5436465169) (lf 122605479280660) (lf 5436465169) (lf 5436465169)) (node (lf 16712114361) (lf 828743700800012308) (lf 16712114361) (lf 16712114361))) (node (node (lf 720655664502898824) (lf 1080980471888609364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041813) (lf 9150566937645734903848) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 134155384815664) (lf 1794139) (lf 1794139)) (node (lf 8657838145) (lf 111056177938468) (lf 8657838145) (lf 8657838145))) (node (node (lf 6789122479188201341064) (lf 9150422809263519252496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 9298167921729048674362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 630578717038575624) (lf 843877) (lf 843877)) (node (lf 3162419) (lf 7453313365971596410930) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 8855256894083166552088) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 6789149493632830849036) (lf 16040714415) (lf 16040714415)) (node (lf 3408241) (lf 1098989367538106442) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 873778601320824964) (lf 3473789) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15101075617) (lf 8855364980474223640600) (lf 15101075617) (lf 15101075617)) (node (lf 13289160840) (lf 122604673974280) (lf 13289160840) (lf 13289160840)) (node (lf 16846315699) (lf 7305757406889440149516) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 878307492130979886) (lf 13624369291) (lf 13624369291)) (node (lf 12617859212) (lf 9150593952646429409308) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158341) (lf 12818448420) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227619420) (lf 91262686642212) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182981044251920580612) (lf 6420151563962208682000) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669491) (lf 8265069182209072152622) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 105015977574460) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 891803991053746214) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 8855401004873196158992) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9298167925027583557696) (lf 12685107357) (lf 12685107357)) (node (lf 1958119) (lf 747672310303211528) (lf 1958119) (lf 1958119)) (node (lf 3522881) (lf 882806687403638840) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 9150593950447406153752) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241738821) (lf 105012756348940) (lf 6241738821) (lf 6241738821)) (node (lf 139104933028053) (lf 1098955282677628940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154239499) (lf 878307492936286266) (lf 3154239499) (lf 3154239499)) (node (lf 62125695688745) (lf 8264961092519480180776) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1004410480183771174) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007727) (lf 120952453464100) (lf 1007727) (lf 1007727))) (node (node (lf 7822122132367603810436) (lf 9297861653864642740240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 7822284278442500816950) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 1099000917779185732) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473693) (lf 101160438923312) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 8043483061248158040088) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 9298276019115222040654) (lf 532543) (lf 532543)) (node (lf 2039977) (lf 7231970428395444469768) (lf 2039977) (lf 2039977)) (node (lf 3408207) (lf 9002893916859104002108) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 927848735823216664) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 7822203199355556839452) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 1004403881905946644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 846758097833033748) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 1116999922857476160) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 8265069178910537269288) (lf 12550856883) (lf 12550856883)) (node (lf 6510272597) (lf 107764957872176) (lf 6510272597) (lf 6510272597)) (node (lf 1958079) (lf 909830483788398628) (lf 1958079) (lf 1958079))) (node (node (lf 18143619751945) (lf 7895990169053459496976) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 1099000918181838922) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 108857020432432) (lf 3211559) (lf 3211559))) (node (node (lf 1564833) (lf 9297915701458217795608) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 9298239994716249522262) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1957999) (lf 76969035464716) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 8117477227315245695044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520453) (lf 954870333855924252) (lf 11342520453) (lf 11342520453)) (node (lf 10994520702000933650442) (lf 9298023790048298139676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7584096337) (lf 105014500835364) (lf 7584096337) (lf 7584096337)) (node (lf 8389615707) (lf 7453331363877431509012) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170760) (lf 1008923977362178134) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443220153) (lf 9298275998224501112872) (lf 16443220153) (lf 16443220153)) (node (lf 104576584825608357357961242) (lf 1004411580500721714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050817) (lf 134148203872292) (lf 17249050817) (lf 17249050817))) (node (node (lf 828750302635278472) (lf 7896071233846752313360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 8265069192104676802624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 7305793456577180106802) (lf 3359031) (lf 3359031))) (node (node (lf 6509830173) (lf 7896044216647034552344) (lf 6509830173) (lf 6509830173)) (node (lf 116561454579844) (lf 860278797419986952) (lf 116561454579844) (lf 116561454579844)) (node (lf 1657395039200722992) (lf 846753699786522636) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p30022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf21bdc3c906f513762b184dc89b7158c26d432d87960cb2808c0d1202110561fa841488670fdc219443587ee10d226bc56309ad13662b184d887c30f1c1f043e3878e0f8a1efc3c707bd142e2b0850a8a0f158428345058ac21412284c5610a11402e1fb900a8adf157c2b7456d8abe15b22b9c55f0ae5442e1fa910aa20f0d6488350a38422428a81fc563207d41261e590488ed300fc3b4511981fe015412851179c8e058c6c742b7849a094c2d482b6901f169412947478e8e075a39ec1210e7a0fea3b2c80f0ec91e064078780a22b085407f51138c5a201e1fd87a9100d444610883e4a21f085c1f2510d833240c2885c05b0b5e1052342c68b0d0a0bba884c0d501a2007a1fdc3eb07f5441e1e58657029a0cb22b8c5410ae1401e0cb9006a20b125425784ab1d11440e344853f0d7144061e680cd206543fe0fe8387030a06b287ec4a31fcd43ee0ff87ed035a1d0e3d08742a1f30624341848709fd43de04090f5842a05da879c68b06f943c627584e115dd43be27784eb09c228ba406c80f10192ae68778ab9139e0ce44e54ab9868a0cfc55c50ef868e0cf41a189f0a1db16942e050eb80a200dc04350e99d1a125c7f450e79d3a3fac2508ffc95870fac018811f0e7a0fea4fccac313f143961f984c6831b063405781c6881f158c32e840f09b9438e0548930a1c328541c38a04a1bf157c10c86fd0ae10dfe1e4837ea1bb08642b84ac3a1ba0d0419b8ac2a1bb2b6c19d8b4493f327e44ee83351429436e0088017010d436686990d4a1af005404350d580a2094a869c5ad0b521b8216dc22905b543461e889851742433e1628b1a96d72a3c5b5838717194336345837ea1971bfc1f147218fbe1c82864cf611ece115c7b650c78b4a093a3d9c3c7042e0eb41f147718f661dc2156c0bb05590e061e48380a18b0f243458380a187063c0e550c1841e02cc07e42b9879a0ae285fc3c704220f7a85ec2b50be317d42f8859289eb133c27a45758e0e15d21f3c70b07cd3f7e2248447087a3f7a85dd0bb1b56037c6fe50bb81c203946bd50b99cba058c6d550b7829e136a85ac1d903c605e2859c227011e0a123d4c7df0f5142c60ec81e302fd415e083802f094641043f4d03b023d1cde3ef87368e7b1eac39cc7930e710c2637b838703fa06241e087e10fc61fa4413881d0fd61e1c39e879d20ae06b47ff82d702360ccc18450198b5e4062857c3c70e16087c1f150ad890a1bcc2f19012a1571c2c854c21f07c90aae2f183c5058a02ec15550a78dce19fc28d86a30c06206c40e87f6a14b033407e50a38766428637f83e4a13f1bac1ec509d8aae1bcc242856aa137086c1f25001816602bc8008055003d42663b38750a12f184c2578105023e0b6c84ac1010e61424e34386f90dc141d610e9074a1131c2c84450918ce219e4370508f82c612bc08f4777811e0a0a080c8150eed03ee08081dd01f542360b18e60a1170afc1648958a113157c10f85749d4b099c1308ea483033ad412e8f0482fb05f40ed8180a10f04dc265431787860c5a3d2c71d0f49015e1fa805701b21052842c31d20310bae00f815105d60cb2841c099086142060c8818d086141fe4138770a0fb077c0f880f8a0f7155c2b581ab20f31f8c83bc81d0e791a1e34386850b2541d606680fea0e73aec783825d1b6541c604c8432a0df174c217868d0b2541b61e383e6a0d719dc2e05069830e1402302c5e3057e1812833c5e3046a0ab2236c56501b211b2832c0990869418e3468506a0c3033407d50598aae082c82c856b20bf1e7482ec7eb0fd1416e1e1833520b3082c1ee50578d0606241ba45e987921a4c2f486e0a0ab157c2a18570839f18fc35c41cd839a07640e750538b3a012c203505184ba413e117904d80ce412e3a9871d902e1c7239ac19f024108c611182308e2b1e9c38a87350241412633081590659411e0b7816903e9411630586090dc1410e2518107024141062cb8230a07f19840ac84daa07b048481dc75720731fcc39a50378cda19cc370503583ba076c15c86d7065d40ce2f682b8a0631a24283502f8abe15d2816c0990b9610cc2b2846f0d921b4430486b90bb940a61fb9028a0571694139832100b2094a814c5d5014210ca088c69306f9043e088810f03e911b62fb846ca04f0f342fb82b8a04b0f3415b50238aca17dc2385001836a06e405781f5021e02dc00f81b5037240023fac56508d91ec63ef87b08f67209c3fa47ad902a1eca388c7110f591ee63fe87b88ed30fcc3b44767902a1d9a3e4c7150f911da625f83fe85670f34159475f8ebe205c3b4475d902a1d72810c7790ed7202c3b5501f81e240763f3872b8ffa1caa0abc15302ae007a0a8c15502a2007a0a4c14b0292007a1f2c3c707c9406e34481910a0d406602d8252a02f1e1c413881887b70efc1ed50158bc611fc3798559041215ac809c7e70e371c6c3fd860280df01bc03c801ea0231b343648289056d403e27684eb09be28ca806c999132a13944c9500b831a064421a5009896212647d9422f844608ba803c6cd0d8a0a341c050059152237441f82c5113d22a680288a90582212a802c2c3059a20e2801c055200301640fa4dd385860b344b24d83807a0ffa6bbc493094a3a626bacd771aea00840128dd29aeb35dc6c1802b1ae935de0118029005e35da7ffc20b07b1) (ReplayFast.packedGroup 6 0x1d043c5515d830a1a048ae81ae8e371f9c35f871aa3cb0b2c030908ea3c70a2481251e187821e1c38c837502820b5c19651bb847e0ad415986d72375477e11f91dd857246ee0f5832e87330e648dd50e981b243a28c1c2132305476e1098574a34b0f248d251d9806e013400f51d7809a021a8eac1e501fd474e10e8574a3a3064429c81caa39f032407e51cd83360dfa8e5c21d23931bf481751c7881a11ba8c6c407203a46328e2c7d50fc5470e1ed91c1835e46fe3a0879ca2f745ec1fd51bd83ba40ba8ddd189050e0f940ec81dd230946e6384909a80df01bc0c5810f038d44e637e9138a36f0a1c86251b584f60dde0c28376a367053c26e437787160dda850c21b21411d263958748a3631f543df51af8b46164a8d6ce091c0210fc70151ab8cb21b828d4c423234f179c23051a58d1e0dfc8d1c61d0dc14686108919f8e120f928cec6c90571466e8cd844b08863d528cdcf5b08823d928ccc6930701465e05d85e320b54656143916303ca43128c9c185070e06ba8c8c38d0dd60f6a8c7c1fb231645b61c5916ca31b02ec16080eca31714ac3748406a3130a1c36286c90702461e0f29162a15b0b148565185a2c61b441c043778d020dda8c1c7070ae5460637583db22ff1a8c097c8050f2d04960978125003d450637a9140a2fb075489e517b8eb61eaa8bcc6830846140203cc079016203ea8bbc151065d45d604180faa2e71a542855171853a03ea8b7c0b1015a007a8b6c1850a5607fc3f19077015206ba899c485059a44ca8b5c14d065945a601d80b6a27b0f6c89e80ec87071a3c1c15167819603fa1c1c19305da0e0a8b2c0cd22c70a1c8125141a28245868958602a2bf1b9c29981870cfe108c35191450a014576351915b8e86208a8acc0cf01fd039e12e80e6a2af0334860515583ba07ac0bc5153829a0cba8a8c05104a1425e84b8406a29f1694128514d842640ba8a5c1910a1145260ea91478bc2118207cc1e501f145163c98820a287102423786d709b9181e1bb827b2049180630386bd0c0145060fe913f8dea0f6a89ec72d0f3944ee0669024a273151489251378bbe11c289ac0cd21f144ce37b83db20bf417c2035131829a05ea891c6f7224544be7ad84471c1144b60d79079080d44ae3cf8800a25308648175127843a40ba892c2130ae5448e1a087a0a243061c33f848709fd447e82e87fea227033414390f98bda4092874c5f720491cbe39780eea17b1104775509f83d605fa84bc6a3100a1f8a847d01d01dd0f9e1e383e68e971ea43a5508b8e321f8283dc21120d90136026804f03e941be2d185c0a0d3085c836501f890a407c84e506783ae1d3a82dc0ed0e5f180c3978800a0b317ac23750578026021a828c5952225410620484dca06b19fc3f550159d6a165476050018bda0ad27ffc78d0fd93a9601d90008613145418442eb87960baa55cc511202927e61e690bc905f08a484b482d83fe41ea415c02520a120a688290e883033a940c048278046423a412c2bf20cd20761df90588ae3157c2b8481b8ab243e2156c3c50559205e55c89f8902b0b2c845480b877e427a3fec22320ad1dde2e287768fd7156483447df83be40d23edc02f208115ae2cb82308aaf1bdc82d442787ee41ba0e7c6f9039d08ae111822a87bb0efc1ee4281844e0a02142c22705090a0e113828287df0fbc21344078aae15aa1f6c3ed080d0c661e18318847b089411e423b844a08ea18dc3c3063508b6111822c84ff089c13f42dd84520b723d0c3bf1ffd0f661df83d887af0efc1eb43d5877e0f52245c3f10915100e1f68402880b0fb4202448987e2122227ec55909f914062ac850088c3157423044fb8ab213ea3a2c7a10e8902463d080908f3f1e843cf478d8f421e323c2c7a10f091cbe3d0872e83af1fac0eb47418fd61d023ddc7eb0f751f0e3f587c28f271fac3ed472d8fd61cb2004c79300111e463c987908eeb1e4c3ba475b8f261d6a3bec7930ef91c5e3ef87168e4b1f7c39247cb8fbe1f2a3fdc7fd0ff51f063fe87c0900b207440d47d5903a1f523dbc81d0f6d1e2640e87888e9b209c3a64719904e1c623e9c8270fa51ef641387bc8f0f209c3c3477f904e1dfa3f9c7f310091e3e3f9878e8ee7202c3b947d1902e1f42387c8150e1d1f1e40a87c68d8720ac36147f1905e1b0a3f7c8290d851d3e41686c28e9b209436145858fe216123a5c7ef0b09075e3a681d68e931d2c0eb47458e9e075a391c74903ad1c663a281d681231c8c04840098e32002238bc71700111c4e38980088e1f1c3c004511d807e12ec1ff437587820dd21bbc3c106ed13fe2ac84fe88bf157422f445d8aba1172231c55d08c512361f8848c9aef12b46bb510d8ac24432879c3c921e540c62b090308aeb157c2ba50cb878e432a1f3c21f07cd43762af90dc9b070fcc6c150b78ac642da866c3c921991ece1ae87b2a10b16bc842509d84124272859c5c52165429610d90a4a1030fdc840508387ee420a832c3f720c941561099054a0e30fdc838505387da414a831c56120c540ce1e6903282230f24088501b8a7e406a15ac3cd056911c62b28470a2370fdc6c145038ac2140a1ffc3f307fd10de1fb843688630fdc218442f87ee10ba235c56508d511a62b2846888df1594237432b87960caa197c3cb065d0cc61e5833087070f241c1437d8792)) (q (ReplayFast.packedGroup 6 0x112421d8c2d19860b5604c85cb0a0e10d2142c013016d02fe63f9285197a166401982310ea21f1c662828518a202fc2238439185a330c2e59065053a13dc65d8cb119920f4465b830105e6333c65a82d5093e04342465285850a44746284bff82ce01a25afd17b04610a16951828491c31d6439b88d2850b4a6c470875102021d5c3f98c7f005e1d6439b8121023e2d7c5ff8285199d2ffe05f81fd05aa18bc316838d0dd60d1465d83d9196e1e641788781196a48e416d428598fe00bc94d88e10eb21cdc08f81210ea2040405f8165196e0bfc17a8cbb196a0e1c1424bf18c1a0b725afcc7f005e4a6c47087590e6e047c2cc8cbd083a4a62470cc7f005e08c42cc8cbd083a2ffc63f928524f11fa63f4823091a7059408f4629896e0fea142c2dd0c2a33220d3c7570fe618a2061c3cb079a0f1c581833f13c502fe142929b18fe00bc08d83c7017e15ec2cc8597197a333c95280c302421cc481c87c70eae49e40d388e114ea191446948e198fe077c0f381c905fe4a8465b48d3999a1b340ef83c714fe15cc6648a790a2612320d3c1df03ce0f1c94f84b914ea0ed40e340c3a54a31fc05f8597199e166465e82850d9a0f1c0cf80c3034e333494f84b9185a154c054912712f9069e0d381a9185a0a7465d40c398fe165c66786b10d6633340d48cba817f31fc142802f04621d6494b8ccf253a4a9439b929b18fe00bc1118bf107920ef41e583cd078e047c09081f901862e3c5ab8b13167e234c320818502862e3405f923881871cdc63f802f2536048408f81f904462fc41e483bd07960f341e386430c8a2e944708b5f168e2c7491c8185028602fe3c181d7018602fc38b529da53a4a9614292a3892e3322950c269083a2ffa94ed297199e31fc142802f04621d6439b929b023e048494e92a1185a069465d82ff02ca32da950cc7f04621d643d4929f07f632f294fc4b91b054a762998ccca537041c664529982c62ffa94bcc7f050a00bc11887570fe61d443e382d51992128c3fe8107252718b48d7c4e909150e462e585dc85ab1844664428598a20e4414282f7196a0c0c667861318fe165c11887570fe60b54316849519910b561428303199e0bf43348cb6850b31fc1e483cb050a32d417982fb022632dc66782ef0b2e183416a839104621d5c3f98caf8cd218b21c8cc7f004a00cc94c8bfe85ab332417d8495199d0a161e483cd050a0a6c2e68c2d052a0284661844308824a4c666428599760b5463f83c903e20f1c657836f117e0a7c94b841d197a166401982310ea21d5c3b381010f1e42cc14283911986001c34c85cb20e20b742ee860d235e416294bc36f18fe15e42c19297046200cc94cc41d19794a5e3a8810105ba043466442d585aa32c294acba1067e2d0a16acc7f17fe009465d8bf1079207c41de81df07960f341e3826704561d543b99295185a03dc06e894512e225a44ac82d504f20dc42f1836106c624944c2864d24721bb43c2529598fe2ffc012826704561d5c3c787510ece32ec0f881df00760a6c657836f071e42cc0cf8cc3013203fc05b5293a23a32f2948c08502fd4a3e017903b823e40ec117528d8c2a0434245528b8d9a1b6c33d5289846218b4943c7f30ead4a161338cb0a5070f2c1e6928180a209328fec5e323f949fe1e086810e9944f637a8207059a44f28d1c61f234549f634086a2a4f70ba408c51e3803e44248f15279805e08aa55cc2c5157149de05481fb035d49d631c85f08487409415c828b0486164a939c6c709b949c681781dd0fe9469e06391a6a4df41743c9840703a21402936c21707bd49ae01282690b2e49a60349267a09608ba932c6f90c7e19ea931c7030cf5498606480cb003d497e3819124a4bb01dc036801e86eb06143408374a4b70e9486252598cbe0cc292bc6e90a26101a92ac511084611cc7f95253875e0f92922c64f028e0c62913c21b06d24912852c21b019a42949139024a4a307e4927c53322b9429614d90a4a49b291c8ae8a048d8717f43fd86c2a497086c91b52498b320fea923c35f248b1c14836515d87164572921c3a9237149063409096a47f054400f82e10659489e3649226a47b0b941bf523b82ae137291cc33f0286193418c523787520f7a91ac4e909de2f02919c513138d48c61c59096a45f19fc84b4a9b8a4e14a42888a9aa45b149c29489c6a45704ec0e352298a4e14a42908a90a44f0ea41f24b718d0219fc5b85225875a4282911c18f073e071a910c2130a8615ba90fd21f134e11cc4c8521f890211dc5dc521d8a7215ca8e3c0d70bd6471a90dc18f0701486634786930b25485e5d6847b133148562fb80d908dd47be0a391ee8f131e243cb5213a426269c23f89a8a42712042418be4a423081c15586f520fe1e541ee471b8a661b9c0ff847f23161c6c84b520f83f61b9c0549196a41702a40fd84812415483605e81fb08f6482e8c59209a03a03b28dbc18f236d481e0a3864f03ae1e0c18b520581aa092415c47498e9203b28f8c5f723e1480e0f58330a4031c2c2b951ff8cfe1a8a8fec2c50c0547ee8f381ac953f149c2998a9ea3f31f043f351f78746430a3f8c15909b91e163c287f0a12f1ba484b51f5a2120ae28f9c3f70a0947c606c82b8a3df193c18b51ed8e8a1f125b9c6810cfe2dca8f5c35120da477e36386c923bd47a68ad81aea3cf) (ReplayFast.packedGroup 6 0xe3c6428cab05f6321c1818c8f07a20c5403380db016e070416a406787960f3486382750b4a09540058303191e2fec009804304ae019c38f878f06e2077c1e583cd218e09d42d28255002a002c13981ed01660b5425e8d0885ab1b540f38ca7087e0b5464d4371878e02dc0cf81c102760e54653852d12f90c5664283d117f62fbc1e481f1077a077c1e583cd078e03dc9548c2b12d225644b883150b7a16fc1b8844721a2260c37685e30d850e3e2cc83cb079a169412a8043218e095c13a822f0eb21c841c78bff18090e3e2cc83cb079a431c12b822f0eae1e3c3ac87a90e420f2c1e685a504aa010c8638257180601a43ab878f0eb21ea41e583cd218e09cc13a81ed03be3094181817f071d300e1e583cd218e09d40ae8167184a0c0c1c7c3cb079a431c13a82fb180e169412a80150026002c60783d1181e0f241e683fb091e04fc0cf838f06de4a6c6014c6998a20f2c1e690c704ae09d463c8d271926304401292af045505863c88c5107960f342d282550086431c12b827518d2324c6088c65004a058403487538e3a1d4c11552a5820e4a9a634c3cb079a431c13a85a504aa0054021825718f24a942cc803325562fdc634822f255f1d6439092ad82ce333a955c0330b3208bc3ac87370e4212b40b2811f020a041c9538069180d4a9e1e483cb05de186c6b752a587960f34863827504ae31e464b8bfb189a009c0b08ccf0e3e40e495084ad023d4a860838ca28f2331441e583cd0b4a095402190c704ae09d463c8791254216549528c9717f631340138161096e333c3d283faa54b4a940b3816517ed4a962ca8033045e1d643d4872100d218a45fb52a19926304463281610ffa34d23c8cc5107960f342d282550026010c00590c704ae09d43c88c931822337c2cb8025045e1d6439092a52542036c06e8c37038202da952c5971822009411787570f1e1d643908cdf0026010c0058d39254e059c03180db016e067c0df92a51a354a9e2cb8c11004a08bc3ac872119be010c61b80dd2543059c0314ccd811602346698cc51a551e461e583cd0b4a095400980430016431c12b8275199a1e44258849f1ad51e462ca92a1004e0fec95187ab01b61d6c3c892a7045e4aa664280dd18554a9e05b819f037e08bc6478c85194e4a961e8869d07294a862ca92a4999b16541e583cd0b4a095400a80130086002c863825704e609d466692a1038202dc06d92a3254b345c5fd52a3804e4a8a950c595254232145fd8c2b004e0374951c3fb0f4a019a950c5951a2f00cc60d4ccd8b2a127c68b8ca3006608bc3ac8721199a307294ec29f2537173414a4ccd988633346764d17891e07b40ef81c11a1305fc09f4c5187960f342d282550026010c00590c704ae09cc13a8c79191634146058599006608bc3ac872100ce342406d80b707960f34863827304ea302c645803304ae31e42cc822f0eb21c843d483fb1a1231440e084a51a2d31461e583cd218e09cc13a8c0b191600cc2cc85a504aa010c12b8c5d18a21d64117529982ba2b0a684cd0919b630d40238ccc8e471e0439152978b0e1772942c3b70bb935ce1878d55060d2d7e0198b5e9abb191c6acc58d0bb935561e483cb1a9b044c17742ad858a47f43b882ac9a930b341628b129a830cd45a64d0f8b9641c2686c6b10c8d33962568c4c999f011c0344ccd81ba019a60dd17b045d1d2e3a583fa849b0f241e583cd049a093c00a8c1a9993025c14a4cc587920f34658c5d501420a52610cc75099e31a260dc58905dd2f6e05f8bdb184232c420e8c1a87db0fb42c0848a99871f243d74cb79472144451f4c71826e05e261fc597045d306e1e583cd218e30fc1fe825718f2351460d804703e2077c1e583cd0b4a09cc07f8c9f04aa343c012801302ce01a405b871d02761d4c93c8c70996302fc5ed8c790daa1b7c0f881e7196e44742838cb0997b13a4278899c9977268449884e7134d32de05f8bdb014a07b40ef83cb079a0f1c863841d0b7a31c460d907d02f233a40b180dd124a247c161892e996b157406381d69243248419c8924996311bc6b28cb108863542628c72102c601a2610c3cb079a30825edc3cb079a2f6c610c3ff001609342dc8254982f1c5c3ac4bdb87920f2c1e68c5117b6305c6588c21218e1694139825500260054219858d187b0bbc1854c218daa079c25c8506982f2f6c36681df187a15cc610843b182d31e61e583cd18db16bc02d8254982f31b40f681f103be10740bc8c1701fe33942b4816301ca24b261ecbdb18a207b40f886cd03be0f2c36d83cd097240bc26d910b218e107413985bf02f203fc90f8c3d0cd2344c6058d0d1a123174267816308ae286a61ec1df03e203fc67a8d6f1aba353461280e5099e115c4c54c219ab231e462881ed03e2077c20e841702f230846a480ff19e2058c22b80e5124d2f6e62881ed0daa1b340ef81e70db61da488e85730a0e136c8858cb117b635ac6a48d59099e115c5d7847f176230f42dd8bb2987b0f2c1e68cb504e6431a5edc44908762f6c61e4cb59ae619a468b4cb187960f3421784310b0e31fe009825498a31b7c0f883cb079a11bc205840d04a92f6e21d81ed0db6136c0f386d50a0e1b340ef85730dbe07c46168d550fea15a48858d41099e2f4428e851b15262f6c0df86b8985b172c83240bf8daa079c05f8ccd198a))) (q (q (ReplayFast.packedGroup 6 0x434653850705b630b43bd8c9b0f9613e42464581820a00c408f909505b515f61b88c8300ce0c4c1e483cb078e0d142be8b3882c30dc464181610afb0dbc14e8c8e82c30f241e58b3d0c862cea061cc8700ce0c4c61583c907960f1c0618c4d0afa05740b08b3f16760d145a68581060619046478389169d16066438067062600ec1998cab060e184c31681bf100604fc080810305b5058664380c3189a16046558ca30c26019c189810d02c116062c08c9e8afb15f42dbc10d194515f662680670626327c2be8cab0b02048a2bec067062615f22c0c4bd088a329a091c3c907960f1c091457d8c26058616d8101100632ba091cb3f13e62cec1818131191e0e1c53340c39856046c199829d0609023e0918161192630ac651808f19560bec17a82f9189a322c6478c0709420dc464180c3190a019c1e483cd078e0a8c1e88b091626296c1c586451639030e6268031033e1cf2047c12302c230ac649808f1aaa31341e483cb05de040c651849f0c22030c31680310afa1e9c1fd457d806240e43e482d1a35e047a061c031093e201a047cca3093e18442c68bdb1906030c2be862f10061f1c24684f720ca326c04785c505a115f6651849f0b1a2f6c64182e90b22019c1e483cd190a0a741518c8f0d3a329c2be808f193630b42c08389071a2c2c29e8a588b030f241e683c716122c4c1c5853d14b515f603382a307d608941e483cd078e15f4584838b14b6070405780b5189a007c018812100861c3c398457d80ce0a8c1e88389071a322c13f82f30ede313439b80310241030e00392a1189a0bcc17b8c8b191e16345ed8c831946127c308857d0c5a030c642457d90121dd4401803b17b6320c03386d503ce0b442e28c9b013230b428381c1016e036c642825f17dd0b463b38bdb1906019c14182a319090a963ae823a82c3048c0b085951925058609183c90796324c655861b05de0bec0818ca3189a1284018857b0afa019c11282f51856322c1b88c8311a61cc43e3848d09ee30b464d808f0e1e01140258bfb0836325a091c067024616642cb8d351a7a0bd417d8d0518ca096c0178c0724f21d6439b815f892e234a091c06702c20b4401986290246310c61484a102be312c17a89591869057e16881610c52048c6148c4300662fd403382591861048e5fb806702461994152858104b2057c17a8cf48b0312b468b42a580660f241e584b70b6e08bc3ac87570e6e1fcc316860d05de040c39a81a08247048c24784a1096612dc6b78d6b0c363432091c12302be345a0d0c00f003202da0afc79100cd048e01983cb078e048c603815f06da05743f4415f980e0bd4019825704ee30940b1903a82470ccc01982d700ce0f241de83cb0246160430686110c1e0bbc5f9810305e2348460d825704ee08bc6768c1d0ea21d64022875d0e6e08f411d811f0242050c18b82a502be06843914c1b87960f1c94c836c824700cc03383cb078e306c1b6815d05e2048c12c87fd19d9048e1e483c7045e2fd43ac87571a421cdc3f981230c5e0e2c1c68ac4983700cc12b8c1a97ef31d45fb8c5d05ea31ec24f8c570066019c12c8c1a97ef019c12d8033045e1d643d48c7509260fea314c2d102c22fdc3148c2918420a74199830e9843019c12d80db00660be41178c610eaa1dcc62b8bef11c30dc462a462980ce2fdc12d82d1006608bc3ac87a90c5212b460380670066096c470822e980f040c9524bf785a2058460380db00662fdc6108c7918d212dc60d4c6985ea036c0338d6f18d2309263cc0671a26302c634c4a118d130865fb80331842344c2508c1a98430bd40f686cd03be1b6c13b84db098e40bc6104bf597ea08ba610c4ad15ca2b9c273808113a52fde0f686db18ea317417a8c7b093e31e45fb827709b6131c572841b184131e663a82f518f6127c06d806718d301149514c0780ce096462b806704b216dc67a82f519b516de0338259006608c45fa8cec85a305840338c371a6a319401782d10b6e2fd41178c0384b2337a5fac6110946041c3a887590eae1f1c39b87f30916047c274862c8b6f036c01780671a7a0bd417c8d051a36096c11787550ee6337c5f7837119a50b460178d35020e019c1e483cb19be096411787590e6e0b44669809717b61634177800f016e067c24b812085a3019c66f8259005e34d411787570fe61d443e38767020e089415187771a560b44251861125261ff2168c09907ee337c36a83c903ce0f2c1e683c71a7a0be430d82f51a360bbc6828c2d0b96003c1e885070b2602dc55686b10b6e14f4323416180ce0bec6aa858d05e60bdc0b08c371a0a00ec12d822d0ea21d543b3877317b6334c68d806705a2036c66f8bef85460f4416742d199be2f6c6698d1b00ce089436682a307a21ddc1688d2b0bf630b404c85dd220602da3c8c25904b6336a0b0c2f305f60b5c3c88161006645ec2b540c380ce0f341e383d10546030c09b8b1282c300cc033895902c10b4615182d097b70f241e68cc892b3096c60d47918956124c6b746c38eb21ea41cac4ad07f50e3e1518cde86e30f241e685cd199100861b88027004230da1b8cc11005a2fd218ac2c5059a278a16ac107023d058668c82fb19f102fe1e483cd2539019e05f83cb079a2f6c863827518a21e440b08c6900ce00cc0138bfa80cf0f2c1e685a504aa004c00590c704ea) (ReplayFast.packedGroup 6 0x32f62558cbc9aff167c64b4bd9a1de2f62630c20918c1311628a8c449adf00bc1174cb5878a32d26b5c2cd2421355606391a89a9f06248bc4d39841244ca69ac519224120961e288249a431c248364c8782aa321a13ec03304f9346632c84dc86eb0e2c1ba4d13874a46da685c2132439342610991d099f307fc8c547778dfa15c2113c2270eed1e8637b87a099cb033c82c47b38dfe1eca668c561203533260ec81e501f932f62ca83fa997716440ab801f0822137265cc59f0b421b82657c21124a532ae326831699470a1c38b4097812e024c8124463880e47e42314c9f8322141a64dc2130add325e2e38592990f0914197445f817a11ec22f4c83869e0d8c1274c7b80ce097412c8c0498f3159406781f490c7218c2c94c7583fa081c101891a98d3082c1018a3e97b3403c51f900f09c62f622eac5d5014214fc21a4c658bde164a630c2c501761214904909c903b1bdc40e4c5d817a11f42f0846298b3087c900460f8e0a183a62ac21d01f9313610883e2989717843bc4607830607943034c47892e12b469b4c45830e30d2621c1ff035930d60ff81ae986707f48c94c2f86720cdc51f4c2b8c260b6a614c7c709153096267928c8d83041c0828d0289ff13fc360871898432b942728ae681df0b2c0774c1d97562f2423d89968fb7088c3ed90990eed306e23a8ade980f071c2a6476b8ac615943b54b3d8ac6159459e4a678abe15945338bcb1456020490b415f820e057a601c4a30c593006943822e97ef00bc08f4bf58382152a5f9c5630aca30548858c0097e3158c2b28d0b221632e25f7c04524d12fae104901e905701144154bdb88ae2d7e2678a1a900f070c2af8561097a201a5a7c313197d1dae640910b19311ad62af856109721ad43b54b47a3da118259eccbf221634a259dc5630aca33448858d4e967300fc1ff4b0f8ac215948414b058abe1584358854e94cf299c2af8563178a139c5e54a678abe158c52cc4f124691dae94f855f03c207a42b087690ed51ad635a8548880b012c2ce8404947713c45d947138f921c4a3f8c19f0fe125663b4817891c31ac42af8561097a1522469c1310a9910de2b085650142175421b48078d6a15323f8c6990a9d116e22d845920cd1fa623f8a1e8f971af420347a9818203143874791865a0cbc17182470b2517162e28791146e14ac51d47918a2a147c520478fa026101a3bec55f0ac615943be899d08e6262a3bec4810abe158c2b28477175d1de63798485202642723bac2cd15a901ae933806a8edf124c622476b838e152a3b0c5610aca1cf62e5842e8e6b14cc24180a903f61b9c1c682cd22fa470a38bc69503360e02361c38d071627ea314d19b2359183e10b836b20d90e861d090cc8b8b26fc91989c081f3076407c45c3997a32ea168c7370f960b422dbc04b047516162d282a68b03048424687c70e610ef63e5877a872b1a242814393834a40f4118438f8b9610ca1b9c2230fb50dc62ea843485b315240c8855285a7064428542a7863a094a140c6610fe109f601580251afd089611d82d30ee61d820d4c259045d05861c5862e8093030c0b08049091e15f20b0c0490186023c61b829d19f6019c632816106263414082802f1a3606a411885790af60dc4669836f24f20b7411a87790ed60a020d4ccfb18ca0414017848f0eb21cdc08f815d0352058c13b8c1083530f2c1e3836d0c860c320b0c067180600bc11581050ea2040416d86151a6901260b08049053a30da024c16101860a74614808f1866012414c8c2e809304145f5859900660fac2568049186a0bfc0d48c4a8093019c11283c9077a0f2c1e683c70626096c59d8b05167e08bc1b982a3054e09f41da83b70eb21c5c5338b4f009207f48c887190f2908e60fe91c2835316640198067044a45ec3ed4161818605840d48d1a846f32d43a741a998c200cc2cc86c300ce08bc12c8cdc82c3030c0478161186e30cc61480330b32041411887510eb21d5c3ad81010e6e1e3c182830d046e0b7430686771a1a191c623869903520e4a11bc105046e12b4090423786de30bc08283eb07960f341e381a907160e1c62386b1168e2c7416c8067044a0f241e68239046e161438785c301120a520b0c0c3011e05846328cfb060a0c341c7837119a60dbc66f810500ce0f241e68259054649e4555875106c604045f88646871f319403383c903be079c1e683710d62334c69c81c906de06a41c78a5882c300cc2cc82310eb21ea40b0839518b10586019859904621d4408087670afa12b4470836f02c20a0413f8583000f001c16e416182c2019a2bec59916bd05861518c568187023c6498c2b01860584643857d189a16041b88c828b03322c1808cab0956323c2db836f0c260b743bd87790f961dac8598c9b185a13dc2468ca28afb323c643811b061a15f40cf8031020a12b40908731207204043d3837119060dbc16e857b07f515f6256857d0c2a328a2becc8f020a0dc4641836f05ba1df46518c8f0f9a12342be84f70d6230b465384f9193515f603383c9079a0f1c1b88c83190a0dbc1518b0f14b20e345844161853a30aa091c8070c5d030e61580c319ca321c09184ab1955048e1b88c8300ce0c4c1e483cb078e0c0c6478c8506de0f4459c40c3990e019c1898c2b0daa079c061857b0b2a32ac0b0857d0b0231340918ca3097a)) (q (ReplayFast.packedGroup 6 0x3ea2904c5a724114c0649b8986966f1b7c36e85d1052a4c0404d81f492df2cdc166896ea25b1204104912ca66313944af51458dd60e246a7914524f94cbe2398840a25b02a4294912ca65b386406e8dbaa65702a49275329884638d2993c0a908ee388a11ec04b0479463e23d918ea64b14cc0d951e1a3c21f824b8c13b03991d062998741030a0e2c93b493989d2257a49bc93712720e2c4b852e5a5ca0dda991c5410d71269631d830c92ab26944aa53218da218ec36b82e70c414c7e174830ca62b1bc498a493787120e3449b4d4988ee2eda593cd49164e2e2a971c20303f224e259bc96f05822cda593c2c1164d433e4be8997058625726e9c5c70bb930f61ce8380960713c4419496792ce261a4d2cb03059a26925a1c4f1062903a6074840696072c0c5a14ba387524b8a59ac2f702f92cae1ce8c3c963b0ed4098830e960f0b1452d496f97460b1458e496d923e0c544b4c4f112c125564b4895512d924864b78921068a0cfc4b4496f930a24c419b896e96070b1458144638dd2118a4d5c1d90ae526961608b0692ab0b0c4aa496792ce0b0c4d5495f934a374c4af4961965625824d2c9a5058a0b045c94b2b966a0b3499149a5962a0b34595496192c226926e9c97f0586267a59acb9b05822cba48fc91f1ba62e841608b349ba7374c867491fa63e26a218ad321062a2494161891ea6470b1458b5321942624bc16089ec92c325841618980a63f374c4c24b2d89ce2cb2970c4f125c1170e0ae85c2a63b103402e531b85c61882142c00b05094c661da8129038d481e079920722dd26ce4db833913654c5e96a833910b14c563728b9ea627237c19b88ba844b012c112531184f60a7a987c63b05c60c1a903c6df0dba04549035301813a4c0a97fc6f107b14afe1fa92bea5f329e45ac838b173d2d961c38b64a3db1b44285502d819e171c95f902d08d5474636886c90a76191435c502d985a107c1ff85dd0a7619148164be5a3da2f948e88a3c97cb13c42748bd696534be45f28b2925fe47462728a3097cb4be45f291d126014be697c8b2925fe139450682c313d12ca627884e916514be65f2930109ce4be295fc3f7257e4c36067846aa617166441553098196017294ac025209d27de4fb833914252d4e5a99294a09b0094826822aa5e30fd436b8279260a016c9785307841607fc10289b6a60b321c91f53038ba20a528bcc1db22f14c069808a4296b72e8c53d838b16b54c0650a82c313dd4bfe51e8a11058627aa175cc8705d548ee3ef923aa58f076c96352fd942207e453c461b8c36131a97ccb2d05862e52594d2f91651466e8cd847f08ea2dfa95fc58b257d4bc636f86d10dba1b2497852fb8b9e10ca5f2cbe5173a0b0c59852f997ae0b0c5c852f78dbe1b7497ac095012607d2979c48108e6251a978d0d304a905de0a48177003d4bbe2728a24a3ab07648ea52ed85be0e840f1832ca5d70fcc26052e991b611cc46852e7803204fa96fc4f125bd4b160ed92c4a5cb405c93e52e386b60f82970c4e916512c4623c8b10a5bf13bc5c452dd875a42aa96dd0a5142944ce1cf82e722654b662728ad4a5af18ec31052d590ba0cfc45752d385c60552922c23524894b4604291ea82ef049c0bb52cf8b1216342fc52cd875642aa965c1db0ae91fbe2ae8d4f0d061fba964c53b20c5473617391cc82ab0cb4195815504a14b1e0f580fea58b07ac07e52c383b20f928f5c36123d52046408866aa583190433d52bf8b1e17e295ec2df06fd34d62ad8d350cfe1fbe3ea87eea3f7167c2e04c6586ea0e2c0c291fa8be717cc63252bb85ce0dfa95cc39f06fd41d60419074a56f063c1d052b5807604fa8f5c13702f91f7e1fa84d686a30d448f5823f0fbd4ace1ad83ad07c14ac61a6916aa55f0b8c19652ab8a8a1ae2954c3650cf54a9e10c8574a54b020407d4da384b2099c6d152a19a9e46c46aa515b8cfe061c350914ba2b606b288cd151223114fe29f914aa537256c2398960963f120423b8b1ea533087c2ba529382b20cc2941c3ab2341483e040920ea4d314a40548e3ca1f743ec203526789ce2bc2929c7630b6d1e161e1864f0f0a49125a9c345066e2d4a91ac43f1c5948ce16f83a103c60cc282fc14319551e8637b905f0f4148be29b8508a43b139c5e15211821e056a907c0cf222901ae012806aa41310242fc5207822e07d2900c159065d4076019822e854b0a943a840e9a03a03a22dbc59d0b6d47e60ed902e83a307f41c6880a8367061c8f491fe836306c40e881b2a0f314ac67c90790365015e8858057056547b65f28a4323a3139c5ee51c38102205a8dbc94f128e46be23c894ca35b2b842398af8a3530d1c5094ac193b62b6419b8ac09b1b09ac12f8d8ca317462c5218bcf09da2f928cdcb9b08e62e028cbca15173a13b45c6519380b609428c8c98f08e626928c5d18b147a13ac514518b89e213bc5e4517b808a45ea8bec051009e0cc23afd019083d08ee3af823a8ec71d8c3d89052a2f703949514811a1b220428bcc1eb01ed41b610d906ca267063c1bf5121819a0aca881c7e721b31fec2fe50d1856217e284cc0cd212b083c07f5067841e071a81ec031096e184c82842438be2090a81dc55b240d407e162919685d716441754cbb8cb232ea1c9c02b0725406e289922e855b178c15650138906483a807d28321b1) (ReplayFast.packedGroup 6 0x198490045af8b5e464a5a3c55d168d0b4608382d0849f176c03c824f25aa47ea881cf451d623cec5e5c4ab0af9093e2ed824e978b2f145e54a5994b24bba868c44508763d526e0d35d095612b47334da5a68617c2127d225049d2f4e57d8aef09d227625d6c479175a13c450c424f8d920ccc12780790da21b746d2850d0d62167c20d91fb069e403c86891ed076e1b24893824f0102171c03c85df0dae17e48e8915722421f7c5bb828721e6370488188dd17a6243a881ca9d0592236a6e0cdc1113143ce879919aa1a301e4368824f0d921b748fd834f201e107420d859f1b4a0ccc8f686b1049e1b2489380810b8e177c2fc91d122ae44845bb829b1992440c24790d1240f3aec2be8f56a1a3466c2ff90d0a3db17dc98692bf23d943ce8798c1aa3db033c35883b7049e01ec0389207266a028414f51d1819a17d41db824f00f601c49039335235b0a2414f510589d22ee26d2c3b70d9201e43688da50d7120a64149105095a124c74d4b9b97362f22318d2870c6144fe0289364978f10fc71a4b0b8a3a14a45e34a5f96162c4c1c38a5ea25737b421c8deaa233065c61e5103876e0a7c81491ed0a9543ce16490d191d611cc48750c98892112c7ab4c1ba35a11fc60d5085a10a399c2588e60a10b12d42598f5c96430aec590502d868628fa55ec33915793dbe06680f697a72e6c3d086f723a23dbc20384e70fc22f4c3e98bb11a9e2dba7b7c9c31ec30e1c50145ff8bfe4d5a5cdcb9b145228c626f8a30973713b490e433b96820cec5084b2f97360aec1648b2e9e53372c76fd3531739372e379878e9b832a7456c8acb0f4136de98b8ad69b4f276c4e782c313912f865f089dd09ca27525f0c4f124cd180e301935696eb0b7c8794af589c62bba54ec6f32206101a50fcacb15b116a62d490d08bff44ac2ff4785a27e180e89586028edb125c2548ffc849f093c07d475f84360eb4865424f8bb601e46d2824f00f218ae36486d70cf647ea127c29b015a02c42e392c70ebe0fcc12791211b6e16d499a85f901964c72127c3b700f21d7c6c186450da21b2435c911d061a1b5c3b692c709b614348e88c2d224e123c1f983f90536475492d83330166171c91280a50d32036c2ef82330b52446498d831d210a164c0fb82150086093c1b692df0c1a0a84332862b0f0a287c57a8d96943f466c1648a1f176e2a745f08b7508460e1c6e04af59b9e36246e587db1b4d18ae63c87850c56466c1648a1f176e2a745f08b7508460e1c76f4a1f88e6287c564c4e7176118ae77f8ef50c563ab23c2c78515b22b8457c8acb08e61e823c2cf2915be2bd456b8aef15922afc2ae86f50d061e12794c6f308fe114c3fbc7f70bf931e6133904c8ebf01e43af8c7903ba4b1c14d9121257e4d8498e80ad016236dc2da93348ebf16a43af85c08edb176c3b64eb984d2366a561c10709422b0a3b6c0790eda369632091fa8edb02b405885c705361db489092bf1b6e16d42fc80cf258e4d525afc30f205a0c1a3b6c6d10d920edc14d86b9016602b4058922500f21a6436f86dd0dae16a49b383f31b06447464b9335091e14ec187830d0c1a4c8400a80cb00b2016c26b8c2d033a0c740fa824f042a0a842fb836d0cca2d7c75c8eab1d8218ae113862b0fe61db25afcda5004a3ca42cb8e6721923d847b7816316bd3ca611887510eae1d9c3f9862d1ece089c79453678d9201e436b8db70cf61d7e1a7875e9b6f01e48fd4db1861e0c741864da59b6e36946d887db1b094c6e36886d70b52094c9b2931b0be1446607f80cd22314d962d48250a6c7009c8284c798dbe475496380ff18f2033495f9361a59e35fa80ad0150b2e16647ae535f8c2241429aecf5d095e3982317c6110c5d4d6e1808178a6b30afc4f14b9b97360afc58b4acb95960e1c52a531795f20b0c559530788723ae2534c38714d14bf656b8a53070e2b2296fc5ef20ca4c3296ac6c90dae4b0278fc031096e4142617c047008a3c7a5bbcb77185d29a60c28238936726cc5345197a32e4b7c98b4c2fa60e4bf24d9c34513652d466178b51068a27d25bed2d516f93a6674c849f1d154bc632284c0a5af1b4436b92d6a0c322dc47488851192241c326851d0fdd01e603c92f1010641829abc6f507b94d4e5c884e914214c5e9a98a10a5e301e42fa80b1015a0a6c890824125e24cd296ad317068a4b52978c0832699180e37a860280f3176c03c47f78f6e1fda88fd11f0c0140b6089813e80f34afc2e383b700f2020c96380fb0b3e02b42fc80cf26ae4bc4816535784e64d5698e9334a6a713ac50545ff8dea17fa5e2cbc509ce28aa9a8c6f50bfe44ac89f50ef94b243bc977d2ef144d1e461a58790a69f4d3c222843b1f6d4d3e7e484391f79481e36f86dd22de03d4903810f06194d361fa83f3083d2dde983820303fa2702536cb7707120e345364b7796ee0e1c550534b83d60aca9a4c287031e0e8c1c053478a3645129a2c681030a452a9a1c3b7050e0b9c879514ba2961a8a534ca69066e27129a0c20303fa271299fc2ef06194cf66a78b96a67717d431d8c96a67303340419094a66f020c13c53358da21b5c00f8c970c760ba43104fff99f23ffc1bb4b51985e2d42989c1950a1508962ce822496fb4c4c4384a7196fa0e241c68a7096fb2a9c1c38b7c969b28ac19b8b4c96572cac18753338882)))) (q (q (q (ReplayFast.packedGroup 6 0x349c514919f1a3607741a489fd13ce0af467949fd945230dc494846313760e6481989fd203245b482c8d049a4f118c4dd852b199a274c61b8929059627ca68dc70907c1341650c8cfb88f633e2679c0bb2415337e34792ba999b0d6c61b892908c626ec1f38a270dde32a4516852b17461c24514909d0fc6201466689fd19a70e2c93e4ccd986e24a41cc90ad13cd32a61d8936e986f086c91b835b186e490c5144c3793a642944f382bf186e42245134c37a14a279c2f19225145a30dc23189bb08fe1e3a649c70920d931261a483de986f118c29989ba88c7118c9908a2a93e7121488f909c88c70ebc8558211075e118c49480b310c2419c07e4463944e08441d7919f1452428c5168caf07be1b1c3648c3706b6118c1a489f288c7121410484e5144a0c444308c49017207940f58f7101b213740e48a19080214342f084629893409415c8289203248ec26e80b50272078c0e34c3784220ebc8cf8a2913ce0b142f18a27214628b429387788ee313c449489f313a6279c24287709847096c12e8daa98233ae47804c018da21b743648cb920d52c267ae8e0b088e3db216dc10d05b52c0658090bd1de92c0621e84471dd115e615d8578955748440fa4957888e11046a847738ee6385470c84391c2d1dce3b98f9f087a3e723b9c44726651d5624984ab1c851c9613f85dc859f0d0c8d4428394860d045d0427f8b0e170211dc58b0b8103de2c785dc815740fc80c40218cae0cb2003ccdf000e300414d8c37079a0f246008cb11a5610f4697400799be019c649825900420f241e683c7000e334c658829b1a5630dc046802b01ee34141e880ab161103de61b8cdf00ce096407b806704b200ac055c22b18461d543b987590e4a0b3c1c380aa81ef30dc66f83c903e2077c1e68aab04ee304407b80dd12ad001e66f8067192609641c283c907960f3413d829f014a023c0248cfb06de2c041898d05060234f42cb8613045a1d443b38101000e09fa010ccdf00ce346c14c8cd3180208ec608804504c20a7461b80210506324a11dccdf1a360a646008cd300ce0a7461b8c93047600ac12c8d2b044e1d9c3a8822a98470384697423b998a324c0158ccd00ce337c11d804b0836349a11dccd300ce300412c823a9803019c1518cd28aff080c103892c8af30cd411a8f008aef32a42bc8d3b0aee359c2bf8b0f1ab6105c6a584571802133c6b64c018abe158c2b28baf08fe2ec22bfc5791a7607cc2b181e1083a105c2de8c231ace33cc07f8d6d1a96099c07284cf129515e62b285770ac215e48418d5a8af310e46b3457798921d846ad843d1acd128e2cb8c010c5d123623f936a854b041c251861109190a0e045823b854a15e42bb823b05050a9611782a50ea215fc3b38282854b0a9411746358c6a164a9cbc3cd0bea1b829cac20f0166072a9c9c30305fe05ea9c8d0672181412617c904883331bf429b856c832b06640ca538f8caa135a8f4d1e90d414e3610e856ea5ff1a8409792fea71707642b7446788d2119c3fa538983be40ba64fc619193d4e1e0cd869506fd0dae1b5821707c54e164a6848315f1185e615861703da136a4c4c483131145fe3648468832b065400f442da3da135c26c86cf0cba078c0ab8593085a142a233c1e508ce142a1ecd17f07b14e0e8df83d8a6371bf498d44358b9610d2917c6890a1545ce0cd917293571bf429b89ab245d1a4634686910b254e06067846e813f027c21a52e7801a4b9a9bfc5a10cb2164a9bec03d013202da9bdc5c90b96140a9bcc015027d4dde29c8c9aa6eb024c04c87f4a6e71c1c2b6537181ca20aa16dc61505b54dbe37f83e0835316640d4504f804a02dc06d904ea6db1c0c86e536b8de6101a3d0c20b0f414da61e586570dc10c6632486d7063208cc15c53678bae164a1b8c0a106e14d8610c856ea007400c12a535d8cba1372191c25306461b828f3c18506ee479c93b52898b2e4a2206ac0d504a54d561299032a6a70e3c81480d1204930ae30c86170dc10ef6309810d18560ef42454f71825204e48844653a26a0a6c7b846518ca619442c953358bb2164a990c70506be41ea98dc5410ad94c5e1669356904b16d434347718dda02ec30287711049433e32a84dc9ee3033462a4ab58e0615b24a0c941156a253c1608ad8964f3dc42528f5c955b2c9c86747538bc21d4a2d5c5ab0dc1250655682cd05862502556caad058a251298ac7030ae54be600f910900a20ae2977cadb12a20b3457e5085a10a3d6c7b884b71cc944f623e913ca0cf07740f280b320ce4c6409c9260989b0eac1ae8c4ca5c708648b0c703205d1d4e37a916107ad018e06e875300c54b562c385c92122170260bc22304ba011460b822a94ab1b9c93e478f8de607fc3c741d588461784373851b0cfe17f43ff87930f8614040ea84609493292452a82c314994afe08381051f05292e1c48a4a970b0284658923d003d27d61a0833513e92d565398b5507162e1289fca4d15ba0e2c5624aa587122a92536ca6d25f136de158913e96230afc5884b2f965e36da88cc4b70af9404e16290128ba30a3488c45a98ba216a2959c6ef26294abe10092e2a4cf196426d522f8d1248ba90ec6ff2565480632d92aea0bf0cfc82f51cd8d2a47328f6c65909ad15c610c8570997b009c65e51d18e06449a899c68f226514fe344853ea327) (ReplayFast.packedGroup 6 0xae24c1c2bd0576260a4b1c963058e2c62695c3a924d9349e23b8ade9a2f0eac85f4cf38afa33ca685c0cf019210ca682c15309b533ce6f184471dad33364a684f1123932de09480b6994702bc9734a0b8752346a0acc15914150b4624b82d0885710ac3fa4c9f892615f264bc26518d3166468b4c5d8d62177261bc0cd05712ffe32a84da969b07fc28a840683ab11d40ea4add890647f2330c6612525296614589f89487011452140ab8156442a521c26317fd28b62678f7e945712547c24a2784a6431c02a9024938b18449444357843205341ab92908e47050c391905e86cf0d9c936460183f602a480f4581830a0e2c0d7436b8e0a0daa107c20f12a60b3456e420f85920b2c4c341b183924a7c0e3407987620f92037c58100f218041078a4300de428450a82c913ba45940d890e1138906c6037820f148618048508a1500f2033415c82c913ba08fc83a8a3f036211fc3d08529138b4ce44e24601841e290c5a6806e8b030edc03743af8ac646aa107c5db00df291c0378a3f041e28541d789310c022714295838d144e0364510847b19f21f8c83b90e30b01289e2958079204a458c13d91e7140918061078a15075e24c40378a470c020ebc498806f147e0364510847b041e28546348a27148d18066348a3f00f2458c5028681071212042939096875f0ebc8ab89c4875f291c1078a15071a01bc51f852b00f20334812827b0dd245949728a04841f083c8528930841f291c0378a3f0dd20e64502820f0fc620141d78cb71389083e1cc806f147e083c1d789c4841f082452386e90a5633e4070924c8367468c177406f80de24c4523860114864a6450a86eb040e28ac51689c5041e0e3487181b3249a328c51c4a2d945a24c2515d29923b624c450a8207148e1bac4e290e3041e0e749264601859a1802037c55f148e01e41e68871019a0874812827b0ca6290c52c90ab142a0b244ee9165051228141c48a2b016601bc84a4a59870a01e4066902504f6459450283b51457291c4e2820f06ee405c52a43b38dce416a03cc079147e0ecc300d08914290ece1d983850bda290c2fb8a210bbe180449882070f091806300824f148d18065158601138928ae03c8a3f0bee288436886c9269228146858a588c030ecc2f68a430bee288429984750c020e7450246018bda290c37a83b3070a177c93e90d9103d0ece2f68a430bee28841d98a150dea18045238a2b138a4d041c6853322be28e46518a05249a49f405288190f0e46d414f4785859a11f43c24a2b8bee28842f68a4300f228fc1d98a150c02291c36885df269228141c4847514560b3449880b31a1229669a38a389457429c3c28a39040e14e40c893951261180603c8a3f0da21b2443886010a8a4cec35c46018bee28842f68a4308ea0ecc50a89c50bea21c464b860126864382300c9c50bbe4504166824f12610ece03c90ab147d01e61d98a4700f2149c300407980f2159c1c28a5907522852300c0790bda290c2fb8a2108f21b242ef8dcb03fe082c4e2911114290ece03c85ed148617dc51084790bbe0ecc3008dcb0412082c49890a11429074e21186830312353c23187d903a61f042304601876618044e286d10d9221c428686b924ea17c45158c9f0a1e28e21d9c601138a01e42b383850766296450a460183fe01e42f68a430bee288423c85df0a52372a03cc079186e291a03cc5ed14861b2403c8931059a0b2c50a8ba313b901e62f68a4300f2277416492da80f317b452185f7144211e403c89c518ba448467c87ed0f3e1f8c40290770a5607fc379823f196e28141cc8a15071a202c300839d053d32de2958cd298bb09ec1438fff140901e62f68a430bee288423c85670da21b246579349142a281463480790712490261bc5ed1486093c5a6c931059a0b2c50a921d13b901e62f68a43059a24c416489dd147e149c03c8a4694b328fc2fb8a210bda290c23c85df18d21e12513ca27147e28b69668a15059a476c5214a278a4e1ba420387e3100a289c50a83af84220ebc85f919f14860b2c1ad89dc944f1ba429382c113de21c45138a05071249f2513d349050e486434785a513f1083e5238533138906c623f8a150416083c9b587e70ff61f8c83b81b08c03285405280b3136616066198c45140a28e41ce8ca28363205c0418a1516fa0ccc30083d10586475407d92c713de029405980cd04f226cc12081b1048645bc08d927a841f159c50a850d0a42149c2948cb7169a291c4d9819102760ee410781c887272d4c52140f1820e0e4c2bd858081d703ac0e980f093fb0f0c0a1874493cf11fc80d47e997922ea423e89948f871f0c51e847514391f0e23987e88f6f019c5fd826119091e3e0ef81ed02f108e637581870a3e08e23b8c5110846118a302c65b05c60cc2231c407238a1402227c35f1a350da6382836908430ea41f0415987520564515870508030d7c1f0415993fa28b40ac85db145105664fe8a2d0dfe0ea466689d308c626ec61b892903f61bb416590ab144e12140ac83e107ca0ccc0ee84e5144a14a4625878f080e28642ef87e50fc6409c3b287b7046609b461b892908c626ec2048471084202a42be844e82b330dc4948a27090a274c37689e70c0a29643b887ff0cc2056414087c32082100462e8a1893fb0ea44fe90ab144d27f61d48ccd13a630dc49484631376)) (q (ReplayFast.packedGroup 6 0xc8e07b83a90e1217b41cc83cd0b22005c2c7858b233e346c0ec81dd03c247cc81986970645147e240847711d101e628f807901ee148e3848ba280f303641fb86ff076201e485581d923e6176c487890924aa23aa28fc5fb243a03da27dc3f710fa221492a888288c31bfc1cd92c32199114648388c90716456a226c44d0a3e14ac483444d910a144c44141d583aa14c429588f483ab21fc2918884814f029c2f681d48747451c8d887ea814f0364468883f07ee11dc22688bf22e6236421180a708c202a443d83a30ae1029e06c88d103aa029c46d844d117e11441fb917311b2108c41f8477003600441fa80b722c6150c9a481eb11aa1b3c26e88d7090e3fc2230c3f71c6911461fb917311b2108c41f847708a238d400d8011230602da228c0a5015221ec10991f6889b029c46d883f01b2234423b844d236a238a226c44d014e236c41f80d911a2075400d801107ee1a048c1887b016e07ec05485330716166c71c873b08461e1c30391f311b1113605388db107e036446881d508c2238c226820108a1118641f84772369113628683c101b2234405e855d07ea0fdc340844d10f606141c5859b0e761e1c3e987191a9e050446c86070a161b3c26e88d7028a1146953885c889b1a0428680d911a211dc05e85390a86236446a84231a9e1f643e987b90f82206423086bd0899029e41f80d911a211dc1fb82091356143405388d922e622fc22888e30dd21a0420387e320ee201427d88df0b3621ec29e88d50c4a1a7a2cdc0a90b0113ee2dd81d488bf0fd4326864b115e0a0446b445187ee029c46c9173117e15844d5850d107e082406c88d108ee075405e83cd0df63344344853b10f61b8428588d5015206140ec81e308a2237c37780e9105a017c08d811d02f22172228c65509be235a226c3f7089a1a7c24f8ff0814f26ac286883f0412159c06c88d108ee075405e883107d213dc21187b508a2113405385db11c6152437492570cfe123c3f087e30f7a1f4c402845f08c213ec34f859b0bca18442ca874a8f6b1ed43dc87bd0fce1f2c23049ab81b2234441f8477003600441fb925511b2064443d80b724d115c6143829e83ab237441f80d911a2178423e81d511b61bcc2b880f701b223446688d1311b222fc28881d28ae320fc10485e108fa21ec2948a9c83ab20fc46888dd003600441fb81d501ee44e443d80b70ae226ac46c4571907e02a42f0847d017a0fd41fb8423030e15c461d8b4710ba05040a291c589b2235a8dac83f003600441fb9139135621ec05b88d901524ca20eac1fb10f644e447181d511b214e629c81908ae320fc00d83f300220fdc37e857121be23542a280b710f6108c0548e37092638aa8d5c63f25d503662fb83f507ee036423851a983c6076c0e4519d8caa1f7a8b6c3f5227b053c26c51378bd611a20c8c19123e53f2643f8fc911ea44dc2ed919ca26f3f2447a9131a27203da7e4d13d039a44c40c888f30ab2063c46183c103ca07640c1916d108608248118fc911aa428c47d85130262467c43088f721c2422c84e4fc9a26207948b68843227a0644479818f11861a0c0c18fc911f61bdc10483f507ee176c47b851109060b343b88dcb226e23928b6d13d22620644479818f11861a0c0f2818307ea0fdc288916d11aa082c37b8fc911f6176c47b847f0ee2239423885df0bee372c16188a29f930e247e4516da372489407b513da262079489e88f5032223cc1fa83f708d64954472513d816644c4052818f1186079442190ab11aa408c1fa83f72272460c23588fb11ee23941c4913ca0470fd41fb80bb017a408a898d13111ea45b48ced18301ed45b6898913911e9450627884e7228223e432a88f0a1c30fd40a1814521c1450627387df11e144c688f886107ea44c447c84e7271e23c2898d11f09e2218288fc20d02620722871c2df00413f261f983f70a26389c7de84411f914386459828111e1408e472902311450d561aa83e086b30d6489850d988fe372a85ec3a90692346a856d01923e1429e35786ab0dc12ace55982c115ad42860e3818f2539420e16f83309dd307fc28a90fa951314442948521151137ae29581ff212d00b68418deb005a3ba2841c02b006638aa200c70507521002836c5c70b921b82833cb1907c9416e0ed81eb233a0f92820c29f0b9a17724a3c48308ea251a6b3cd6705960b244925027923a13a44a5501b81524c9280bc2c912f93e762f885930b9a40925adc4eb16b535b66b689da9ee30bf414f4f018cae499270cc5c70b9a44ea5bdc9d915f613bc5734b5b93a613c457540ab88da02aa552c47f090611d44c64a6f96b62a94537838d16f52a961c38aa49937070464d4af9a3e24bec70c4ae195c211ec57c4eb982520ed4186495f92be247c721c4e90629386681482b497bb138c5ee4bc389d22f0a70bc703229938562768bd69bc712b46344d6d925e0b1c5094d67923a273c16689da9ab7054c5ff4b8599620e745c2442b81a610aa319c6330b2535469778d5105960b244c24d5193520b1c5d04d4b83ba05ea69dc9971a762ba269ed1f1205134ee1638b8a97c30b2c1668ad297a72f845e94af189d6137c5784d2b9f4212547d24b1386ba34aa4aec95d057a0aec4be495d96260b1c4ae4d2f898e154a52cd3130a9d260e23b8b7e92c7163452c4815902a260c4b14b1983ba) (ReplayFast.packedGroup 6 0x48ba1a8c0ef0bb6238a077c0ef11b60d4446e81d30b76237a1aac131038d0d4634c85fb01ed0b2e03c889f0bc617ec41f90050ef103be077887b042615d434c80f68403050442341d389ca13c446b916d10b903be34c80f703a603bc8e9883e81df0fdc0e9869901ee029c46880ef22e622fc03c889f018e14cc0fd80a908ee166c39f872b01da0af42de889083a71a6407b83f507ee44dc46d81ff0dd214cc03c889f07ee234497484070fc21f8c3de88051aaa23648b98cd3117d03be46c853300f2227c21190350fb21f046aa847708ea20fc8e988dc814f0fd41fb913680f3036403c80a701de4294468887b11c615740e988dd0bc21b9c10082cb117e1a042998a5508ea20646f5927f11b6117c8e888de859708040778079014e429447181d311ba0364468887b07ee45cc8af88d88403074c03c80a701de4294471887b071622fc6e9916483a7029c03c80ef214a21ec32988db226a09ec47181d31ffe444c45f41d380f2429432980d925d1060e226852b111503be03c90a501de23641ca868907ee142c0ec853b0d6e1ac40538079019a007400b858b0022093c15c913b05363dbc041808104a604fc6d840ef81de176c46e40ef81b223440c192e9014e21ec46d851500f2178437981d301de22fa0c1d1cb00f1050e29b839481df093c8b240a7a2ae01e6053807902860d4418880170b1603bc94c9283110a148c129903303060774429835d1a41060e27885bb111103be188818306aa036416580ef10fa222c44386e704021cbc43a420186b60f9c44284f106d22222077c3550a1a0eac990820102ba0c4406c80170b160fd485590bf22221f2c1ad86c70d92094c82d82b909ba02e43da85e5080e1f9c39580ef09e22452077c0ef112e0dde272889a81df080403080ee85970d5428680d908b20eac303885f10da178485590bf10d60d6c42a82cb0ef1060e3d983772146060c4294377875a1bfc00b858b07ca48740ee935483070d5428680d9075a1bfc1f2921d03050d460a180a700f20d54286844f0e761bfc1d6837706a203641a490bd03060f8a39dc3f50e760a041a88349217a1e2c4438901264213a448a478b81b21e2c43e88e7264213a4476478b8f161cbc68b88748e5f0804030872e8f171b8c373907b1115060e1008211043e21f443a8885110e02f403085e50de6060c203473b8402036443b88b1117a084499083ab11761b9485f835b111a0184397919f11711cbe05e847d0bc20b2c397444f814e050c227887710b2181e1d5835d217d113e0538143089e11665898852889f20c40534377a14621da0a1c0a700f20d5422c878d02860fd48448377117a244c14084e712090dde1d4815d01b20ddc1c5844f11620d4485e90db112623ac03082cb1b59113e1bb8185078242240fd855d017a463c45b860706a242f438c8899121e1c9c030847d01dd0dde844839903f6036446088ad119202f41a890bd08f6223c46591e519f1060e165908e82871e341cc835503f6143406c80170b160fdc18883c302860ea4844844f06ee2304464855d017a11ec67c87e10e32060c0c388c70a161b143688ba307ca094c58c43778a1a03641bb88e90b0313c427388ed233a239a1bbc18502860f0c0fd855d017a1c640eb873b0f1616041bb80a52621113e1d481fb11de233c489855d017a06144fe87ed213a13c448b844f12311e361aa80d90f1a02f4589885e8f1b036441e839906aa07ec286878d162621cc42c885b0d020e2c0c283a9211242f41a483e110d621b436391e121391e3606c883d07321e340c28b1310b520f61fa855b0aba217c89e88e68f1b03643c687ed1626217c439908919f621aa3c6c3c306220e640fd8591002e163c2c583f50f1a1d140a08147107a094c4258b1310b6218c1bb84dd04f61b5c15a484b90e645b4482484787ea136241ec5910b1e162c1fa8b1310c613743638ba2906b067c2a746bd80c235e222cc5db033e006c00880b7014e116403c460787ea050c0a288b7050223fa22cc6ff07620f940ec839925ba0d5428680d907ea0fdc28f80a91c6638d470286ab0a16116447588c111d20b2c303889288b307ec211845912122a74483435586aa422442443558a1a1af441a835510960e6441e8847121a26aa581c4e5109926ae0ff85db2462213a486c0d9265d0d5635e883503fe0364420850d0bc21bcc23c840720ba2434426870501b221042ae83f5073220f41e088470e9e19241d4835507ca20ec0ed864f09ba2112486c6f30a1a1af441a81ff01b2210423c840720ba17842ae83f5073220f41e088470e9e1934325883b05022112423c3f70cfa1a04341884f108e1bfc1d892c30a151af699086bd109920c610883ab189101e605380791061220e2728848906320c462c88490c1e20cc2768697108520c64268c5910921af6272884522da2c0a03cc0a70d7a01e23e5c7cb12221bcc48a47cb8dda1bbc48747b5922221ac27488fe8e970fcc37dc13b09851af6851928301ed01e6053801b002202dc03c452b8a56244a34bc3f30c861302303c185073200742c8835105de1a5c1c28607105a046c1ad83048d2f06140fd8c3520ee1f8c20386078dc62e8a2f2c47b090a23aa295c515121913ee1af90ae8647139c429407980f203641f983f706460e541d890ab0a3e13ec0548e35246a38f21cac3f70729))) (q (q (ReplayFast.packedGroup 6 0x7fc184831b03fe061c239850101de118c1b580c712051406239842303fe061c37b84070fc21f4c28087bd08b914061f989030c7e14aa231c07901de0dac455445d8a0213f435f84cf08b90c6e2c8858f0b16218c2118473018e215c03c86f7080e118c3f086bf0f7a1f4c22e84cf09f9031e21183c51aaa179c06387bf168e1f5426884fc861307fc0c3855907e6139c481863f08e6131c08d830900f203bc452835f1aaa031c78087c513fa22d2184c473084607fc0c386f7080e20b43f0830901521ef44628845234e093c8b288a48557005c28683f507ee0a043ef84d9233a45b432486c70d9e1b5c0a081e303b607ac285847108be1c8c18b87830efe1e5418d8871121623b43a4888903f2061c65a88ab00f2074448c86531222108c23982aa8e9346741fa84d903d60fdc3ef86d708e223b40f186cf0a16242c8b688710c92050439183170f0641740ed86c7040a40bc488420589da08148a08547123211cc92b431b802e0fd48b684d903b6078c397874909e213ac430831b2456214a18dc50d033e0c6a3a4c0170e5e0fd48b684d903b6078c286886b09de23d4915831a8ca71504329472f8fbe1b1c1fa91f909b11c8e1fa84d903b61f7c363916d233a0a0442c88bb09de13c445988b70aea449c82a8541117220ec43b88bd0e6a404c03c889c88bf0ccc22f42aba0ba1e4c155431b86360fd426c81eb07ee1f7c36b847103c61b3c285828109e2221445b890711d207e40c383c320be15643918783017a031c3c98849114e353c8b288c886370fd426c81eb07ee1f7c36b847103c61b3c28581410c9245b48ce8281099a219442c887110be214c435847303fe061c3778423080e1dc43f287e10d7e1e043de8cab0636355422e833d24a5194e1fa84d90fbe076c363916d233a194c394887109d640bc435472987ea13640f583f70fbe1b5c23881e30d9e142c363916d233a007400884ef09da242c47689112272449c09f8889109a047405484231bb5194e1fa84d903c60fdc3ef86cf0a1607ac363916d233a0a0445988f910c223cc1e191410ab223d489c912710fe210c0fc818720461c8a0d6c3f721fe06b4303c8c522e623f20d6c1fd030e06b22f2c86509ce241a1cbc79f03a105361fa8f91099e3e2200bc3f307ee194c0a682f7002e3e3470984411f09005e329814d0386179439782fd002e0e1408d87290b1e162c09b859110c622041cb82f707e6181c7628e0f1f061cfe01589c48c0f165430386110c5a4144401800318510e5e0fc850d09e223fc29a854111fa24140c3867f0dca452a00bc14d0bca194c0e187290a1a04dc17e82f702360fcc1fa83f70502467400b888910a621dc19f8f731c1a11047bb4017a33a0fd41408749002e15f47614017802e162c5be83cf072e0eb403c82550e7e19a47678f0b04b631a23a4d19d07ea0a041f98f731f0a2df43348397075a1cfe4388919119a07e4632472f85ee1cba39dcfd707ea15f477944ff8fa6156c26784d509fd1cbe17e86f307ea181c2678ec71eea3e24019866926bd1ca600e801107ea04fc17b916d11e21bcc39484cf0afa3b32394c57d1d8d1bce1f983f5145a3e0a0a6c6530bca0e14872814d06160ccc1da83b7073a0ea443f88fb118603bc0fe880b0f120dd21cfc4e911f1053687285e50de621841db82f1070a164400e83f7073e14341fa8281029a23c40bd82150432085c42188f501de34e427288f70b7623e2379c5e5076e164400e83f507ee1bcc47c84e911e20a041cfc2ef22e60e7c2a846f3a28223d41788591003a498c32b839d05dd194e2f2830305fe0be41f986530de6133c3948ec51c1e39a47b9802b257e057c0b287310f8e122c2bd928f04ca3cca394c3f70afa37842208ec88de70fcc1fa83f71f0e3dfc2208e108ca70fcc7c186079d9a3de464b8f368bcb179424984ad0c0e0c0c17c8e6c8c0f1794255849307e620a417b8f908bcb0fcc2f2882905ee0fcc5158f828bcb0fcc18182f91cd2125c7c1459d8b3240722cdc10d06de0b7481090b28a5704dc263452386660d0c50580ee88bf0f8c5be445987e61132227c3f711e60e548f981910a0623ec0ec86c50ae60752226c13709850e9e382909a86d3183c07743518e0a0f82165c595254508f636786c50cf5080637c92c0828f167411e40ef828e03bc0e9c3f507ee4c32077c20111b203bc471836903c60e5429d88d503a6236c1fa84df238908060e992e911a2236c0a380ef11c601e444f85110846355495087bf0f7a22fc3ea87e1055621ec1d3818f272a151c10088d485571fac35d8b4c84030fcc1fb8fdb09263fc20e9c14701de472c471414781de238c0e988db028e006c00881afa27202da0a3c83f01de238c0e988db028e06bc2a282ca835f01e41a8900507e60fdc314414781de238c0e988db0286236403c8351200a0fdc0a38e0309f2381a0a3c1d311b6051c03c8351200a38220a3c0ef11c6050c46c855900f20d4480288dd113e20fc05d83c50a1a15142a0887b11aa120c0fd818701da1d243938729040241fc3e9907711ae0aac0d7881b028e09ec1c288bf16ea22ba0e9c35111ba20fc03c889f03a61434630883f01de238c22688d919a20b2a226c079113e0d4446e8ab9107d0b2e054887a83a70d4446e80ef11c60fcc1ca88d90596143c0e988d5098218fc46f436987ee) (ReplayFast.packedGroup 6 0x23948a4845c8e8f03bc10588f7091a1f9c3fd86f70e8d1d7e21188e50e8f03640e988a315ba210a350c88509be1394273887f11120534429469b8d361a843a386fd227244a442947478d361a843a388fb10e6138497189188e8f1a6c3a384e110fe084c2ba80f68e8f1a6c350859107e61d1c44488f90c8e21c409888288e8f085c34d86a107ee385c429855106d645cc077838910f11cfe430836b01de0e2446186f38262488a350c4e309d221fc70b88f88d37150c2a0860110a613a44448583a3a21dc20a6c3f30c8614aa063c14d002e031c10b41d7883e021411d40c783ae031c0a684e909c20f6c05485830a8218044398833071a449c38580ee8c034a9c07b458387e60fd4430875f1085075e063814d09ca13a4270886b07b602a42688848829b031c15580170b22163c2c5814d11fe13c427586ef10c6075c4784375962603ba0ebc8ff03fe067c28683f709fe24142a79173118a31941c583750d02075a27fc46309f72114268c0812699118e29d88fd030e14340548481105a046c32290e4829b16442c7858b029a241437e854111e213bc8948862829b1a640a68845043f474c07b414d829a24048098735034701e4452414d829a0e3484480ee829b029c99388e6818f0aac00b83f7018e05344818703034623c42a08535120a23f410f831711ce108c8af8e21120202a48e98844862f036489380a7114a21148098900843f0e3423141a38346087c23141a387e6068c2c18fbb1ef639f424a82fb1f7d087e2478703033e00741f98011071a24143208829225204fa0a6c0c7033e005c268821f09f603bc0fe838d029a03bc1c6819f003a004418b813f061e13fc300864111f50c5e10c92e3062d18c61f983f71fee11047f4431781de0e348e48918829b00740088317027e0c041798365029a1bcc25588f8862f03bc1f98317123223e43588828862f0ccc1b2834f06c6180447d8861112a22cc2ed90e10c9e0c5c47b877f05921e549ab460187e6138c414864110e513ee27d90ae89ff21c427188f889f70d7c47c835d09c621c210fc4d1018e005c2a084fb00f203bc857870b043e13fc1af88ab233e426c48a9013109913fe1af891889f7123c1c689190e060f6c89380a9109d134600b821688c713ec07740c78556005c06384d10ae2085e231821709fd160e0d1849309563df474182fb1fa515c60cf83f70b0623e447a914110c20dac07783870ae2230a2c1c19f07ee137c271891110d60dac07783870ae22322268c19f0a1a16442c7858b07ee23c448188ff09da218c1b580ef09a20e1c4628571a2e6152a268c58f0b161644276886306d603bc37b835311ce068c26888fd030e3ba426ac4790b762402268c1ff07ee45cc462818508e643ea0d1c3f3092e12b47dd40c7855614341fb80c7034623fc47e81ff22e614ec46289050d020dd4374838b18ca075e3c3811b1032439431186a08347031c247801703ae068c1edc3f307b6133c6f7857d1c5d0f6e1f983f51c5215f46f441a3891e0fcc1fa83f707b6068c1f7857d08b73f742678fd487df0fd41fb8ef1099e3bda0d1c1a5091e0fcc1fa81a3099e0fbc25e8e4d0afa3a121f7c4cf091e0fcc1fa84411dce1cfc7ec41a3891e0fcc1fa84d1097a068c779857d1fad068e0d181ff0ab6134c26a85710dd2110404683f31dda34cc7f4802b0d3615ac94487510b061eb422d83ee8ae30fcc2208eed1fd200ac2cb86310ad513460d283f31d1215f472843db88c6085e22081ab87e60fd40d541d787e60fd41fb890722e614ec46489130716118c27f844103573eec2678fb4818f0aac00b850d07ea0fdc0c380c70356244447f88e901b2229c1e2878906d603bc0fe821709fe134448786f505860f6c0eb80b908d513461fa8ce50152212210bc0d9114e0e3448985db121e1bd40e98849090618020d5c0c7030e13dc15580170a1a07fc10b81ab11ce03644528353071a24142ed89010bc60b0c86c435387ea0fdc1a9930d10890d4e69c80a7120106ae00b82ab09ee061c063821709ce0d4c0d584d109fe15c442f88a10152210410a80811edd15c606c81d3015220e2268c3f30ae218fc263873b01b204dc42b41ab89ce0fcc0d584d10ae218fc263873b0e8e033c3a4c13710651d1e1fa83f708d51cee09b885e89a3139c1f983f507ee134405c846b10be1d7c42044ff87ea387c2678e2489a3134423186f7077e07fc0c385590e8e1c6483b87e1188a10f45a644d187ea134426a8fc283af15641fa879d0f2a075c27f84d11f8506ae27b819f0176153c1df81ff030e1564247850d07e618fc263811b0e761d1c83b80a903551cee1f983f509a2135439d43538dee07fc28688ed03a6036442688ab015212048c6421783fe067c03c80ef0f16139c3c68871115623b40e98217078a1d2405d83532196153a1a9c33306a640ec45d478d86d61e2442f478b81de240c473836b0f13074c3b84779815231823b8c3f307ea107c2df90da8ebf020420f465388f211ec32984e70e9246e448a836b10d91d26426836b1065194e48091b9108915c61c6891910e6190c09b8365061d031e0c384f7033e0aac00b850d0a9e0c2448888ff0a0201e407788a706d621ac0fc835f0ebe031c23b88488a03108c231818703fa0e1c46485db121e11d40638571114d118e1fa83f71f82133c7e34309830e)) (q (ReplayFast.packedGroup 6 0x178454e402da28223d2004c3f5018e1f7c36b83f709b207ac23881e30d9e142c39183c3028245b48ce8281002e14341f483f3018203143e58143031e07ec0cf81f90a9e070c488890b11da245423f8b4d08461f8401687d30011070e0cf83f70a160b5c27888e9121e17841d0906082870fd426c81e307ee1f7c367850b22da46740e140c58e5e031a060c3f5018e13640ed8575002e031c0a1819f07ea1f7c36b83f709b207ac23881e30d9e142c39183c3028245b48ce850d07d20fcc2a5848f03f607e40608911121623b42398423005a00243ec87d30f821f848d3840711561bdc03c40c182820fcc1fb84f1120e23a4211802d018211dc96288488183061c2ac81f907860fa400487d70fb21f743c087c10e8a48e48d380bd0466229c88088488013061c11487eb09fa1afc086928d168e1f3406080c5001107ee11483e907e60fdc435887110ca217c41e86ef03fe061c2398423169a00b43f087d30e3213f406080c5021a1c4c946414387ea13640f183f70fbe1b3c285916d233a050c0c781c3891e1524394886b034713ac438418f87ea1f7c36b83f709b207ac23881e30d9e142c39183c3028219248b6919d0a1a063c435885310c221c4432885f107a1bbc2a38473084621cc33f926f0f061d3c2f3885700f20ce418c418f87ea136416b818f09e2221447a81db03c60ed4915418f87ea1f7c36b83f709b207ac23881e30d9e142c8ce850d1222222448588ed040a1f843e98d4f257223320a1c3f525961362063c18f11fe031c440821301db15d489840c7831e23fc06388f10b22163c2c580ed10c613bc2c1890281db063c47f83f507ee4a9c48084d1108a03b4473917f225103b623e814303f602a40764143859a0b140d140ed8bc202f41d980ed120a1c9c0a187bd11fa108c8a3418f818e23c400b82d70a1a16442c7858b09da13ac4318903220e22d40c78881035a0da41a988e7269a02040428845112e11ec19a87a0835b0e141b580ef071a24143208365060d063e06388f109d6240c00b82d70b1e162c2c884ed10c604c41b283b50609031e28685910b1e162c06383850d6e24140c789030dca06b447f84f110c6087c44081c30a7a439447e86230cfe0eac96880ef112e082c1a192fe843f23fc48286e507ee20d48b988c5030a44b427d41ad920a1b941c285430a6a220447e821f108a07ec80d418f818e1adc48283850a1a063c47f85430e0614d444088fd062e061c473842322be40d448087dd23a61d0c93b8844831f031c1c2850d0b22163c1f9858b075203bc321877f098e220408d8137035a218c83b8797224616fc44b40c7818e03bc0c78903002e0b5c2c8858f0b160aac43184f1211223fa155c13706ba0c12063c0c71102063c48186f1055624141c681fd002e14341fb82d911fa45cc29a88c511fe1a041a988e708e6425a16cc38d03fa1bc416b82d903a20ccc334915b02360c1216cc38d05b21e5a1aac38d0de21434278834511fe074429a879711fa0b6640291fe8557063c48180c7110216442c7858b0a8223fc27884ff10c5063e0638881002e14341fa83f70cca063c07782ab120a150429d88ff11fa0c2437b88e708c62114067824f08e10aae16b838d07e6190c263830702360ccc0d691bf03a1063e06388810cca0f3c15589052622063a155c50d0a8214ec47f88fd06121e2a0c7c18f215623fa0c7c699079e199444083f70ace1e2c3298fff118a45cc2a740c78a1a1e4c2a1853d120a23f433f877f120a23fc37485910b1e162c0c740178a1a16442c7858b002e0aac063853f11021e4c48282d90a8614f447f88fd0dd219fc1aa818f920613c4431820d0266071c87281e3216a063c311817b01022314199835d108a03bc104838925fd0d563bf82d98f2624142c8858f0b1623c416c8539264203bc1c488c506aa18c4431453991e216442c7858b120613bc27588630c0223fa16cc8f10f2624142c883f305b2240c32386251fa6124c7df42d991e216442c7858b06aa218c1b582d901dd0d562768e1711fd0b6647883550f26241428682d90a721c0c47e867f0846239c06c9127014e2114454820723010d561f983f70f590b66106879305b20d523c9c5470f2623c23d6cfc709263eda3c9c58f0b16164489c88ff09da218c098913911fe13ac48183f30f1b19044144323864622123a3c4e112211cfe37988f509ce2182379c4df09c621aa34dc91309be23ea318c20d0de514fe00b80c70d360fdc10b853f0e7e123c26f84e309c21524488891310d645cc1b5863111911cfe29f8017018e1a6c10b86a10ebe1e1c273874711f623e4430820d0e7d1d1e00b80c70d36085c350853f0ebe1e1c273878d10e22464099820d038e078c0c7817b0e8e23323c6c017018e1a6c3bf86a08f0f244447a877f8276190c872475f89d2139443588f5122604cc10681c703c6063c0bd88c90e8f0d74318c38901dd14fe00b80c70d361a842a3853f09c2139447a453f87ee005c063869b0d4214fc2a3850d091a137c2718911120e21ac243836b01de16ec4878631084623a406c81d3200a2124241820707ee14fc483842311d2036445385e30c060ccc3588b1c8c630fcc1fb8f8b1fba38dc25684ab1d260bec318448d91f223d447984e710c20dac2dd845d81de1bdc10588f7091a11fc3f087e70f7a1f4c3fd875f0e8e) (ReplayFast.packedGroup 6 0x314184886d0e6a20ca00dc00900361d2c03c886109c221c203cc4e3073d006e004925f043d005e00480c7002e1a5c18c40178012031c2c8858f0b16218c2788697120500260d780ed002e0024053807901d6243c00d83f307ea075a00dc01b002216fc44c84d1109202dc0ae8665031e03640e1855b07ee07140db82ab06d622dc077864f0dea081c19a83dd0f321e543c0874d23de19f416b82d306fe241c34188c881d701e405380ed002e137c27280eb11ee053448a40eb80f2002423f823b01d605042df84d1014a143400d8011016e07140e082ab06d603bc105881d26d60ccc3f6817d0f3e017c5f588370aae20ea075c0ed002e139403c815d031e0c5c07585bf0c1e20dc16480ee862f01e400481410b7e183c07782c9016621d20a0c0ed002e01e40538140847701e4004801b0022067c26880b6828308ec968820480f3029c0d780ed002e00240a084e7063221b43b881d3062e0c6c03c80ef10ae489c42a82bf01660e9c9128323070a1c6c439431b81da005c273886d08f21434105936b0fc641dc0d78009014a0fdc05983231866216c8b985e5030e0c6a0a0c0ed002e06bc37980090036004443584e902821e1c05b4141835e029c48781d3062e06bc43580ed002e0024059832303f21cfc052850d07ee05048b9853b1192244c373915c828306bc07680170de6179421181410afa0fba053c1af01da005c05385bb06320ce643584e912210c6627284e710e10c5e474858110bd03ae0d780ed06a6005a053c4d1035e03b400b80090036004405b8317038a06f48cf854701de4d3402f80850672029c2dd80eb0a3e220c90f40eb835e03b400b8009014a143418c80eb06a72c0c42440eb858e03aa19cc6f70dd6244a18cc1af01da005c1bb889881d7081c075872b0fce1e6c20383dd11320d0c4884317835e03b400b831711ea16ec1024317835e03b400b84df09c216ec48841af835e031695380c4835f06bc004801b00220c2489880b686130fcc1fa841f010608ea0d7ce17062d03b68ce916d01da0fd426c81db05021f7c3638009038a117c0f586d707e60fdc20f80b321b609dc13a85bd07ca0ae48028f3b1e7e10e479e40ed8fbe1b3c1fb83f509b2078c28580090036004405b80ed0a9e46741fa84d9258e020c2ed823a81db00243ef86c7003600440d74017802e03bc18483b1002e03bc18486ff01da002400d8011213602da184c0ed0612002405288ff120a1ba444081ff0a1a0fdc2a7917322ba2312184c0ed002e03bc004801b00221c2c0d7d127016d03b60768009037a07040e2801700f2229407780a50a1a16442c7858b11fe06bc8728309120613c44318c4d06ba1c240be89010102318442243098e0a19dc1f141af81ee0dac0634017835e005c184877f018e23fc06291308613005c0d7801d07e6004418c8905061223fc2a088f1027e1e32184c319120a220400b8665035e0024286801b0022031c29d80b711fa0edc0e9830911cd0c6644080170b1e162c2c881af10c6080c00480a50a1a0fcc1c6831911fe031c1a9864311ce131c08d84d520f10c6600b83178012006c00891d1016d005e2c7858b0b2206bc431890309de13c447888ff0a82150c00b8904855707040de8358835f0024052850d055606bc09b814d0a8214d487285431206241447e862311021bc40c3867f03fa0e348f441af8556002400d8011062e13440d78538862f4b8c155c00907e623fc15580f711e216fc1b28897062e0804320865705b20cd445a431786ca23fc052850d0b2200741fb8905062e22040e281c1037a0c141ac82ef22e6152218bc5bf112e0e341a9934d11ce020442282c724190aae47f86f70416002428683f7026e053487289030c4619149688905112e0d0c1558881071a4bfc340867f0c0d0aae1a1850d0166211424082aa81db00240de80ec85b334ac25584931f6508a630a859a834713b40d14217a2822182102c4df09ca23e207bc8f109d6240a063c5670b22163c2c5873f11e213b443140178b22163c2c5886311020d54481400987e600240638205002e1cfc47a84e1122203dc35886b71052085c2b881311109005e1028009018e0fcc11484c7002e2444274813710d5005e1f98229098e081400480c7002e0b5c28680f70d6e151c29d8907026e22143c4830711d20d7c28080ee81ef16ec07b4229840a0024063850d0d6208a443584e90c862442114c0f70c46123c32192d112222264291837512261b9411482170d4e0ed44118397110908a64898385071a1d7c44242058012139426f80c70a1a163c10285dd0d6e0b64350854704510b66004858f040a177435b82170d62139c27284df018e133428683f30ae214ec26382d90e9202a41ed42d983a61cec184813710c90aae163881c84533344246421f8efe1cfa102c00909ce139426f80c70a1a16ec305887111f24a94053884d243e23b410280a91112151c29e8133041a32bc48c890b244603bc8a288cc840b0fd471d84cf1c6507ee1c2838d06d603ba0e1c3bf078a01e445340d98bc2178c47480d9114d063e16682c500f203bc42b860f1155031e00480c7254e03dc00480c7028708648e4414187e60fd41fb845a818f05042c180c68283138427488610a8203dc062c3f307ea0312063c3f307ea21c427188f90a8203dc062d1d3083e16f486d40c188f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a43bc44d1829205e2266d0ef17b22f12256c5b506d1066e0cd8695073a4af2254c6390981129606b801e892307841f2448d88fa46ba000c001000a047a243c5a50b46017400f4471877607320a3c763028d118e2d385aa801300245c2445f80123e7222ec0090c65116e00491f488b3002499d44518012258a227c0090c6911360049334885b0024348442b801210b2210c00926fd0656004819487ef002497c43f5801220921f9c0090ca10fbe004917687d300249b343db80121e421e7c009260905de0048176878700242f943c1801235fa1dfc00923c50ee600492608487002412143b3801248fa092c00902490e9e00485f08747002490c439f801247621cbc00922dd0e5600489f886ef002475243758012424a1b5c0090d0d05460048150829300240a441578012055a00fc009003d0da60048592825f0e340e8812f03890d6601786132511061e253818686ab0e948ca4239871a08e21a9c25918450ce636f8c00866b158c30b41a9806606a2191c34f21c50c6e63d87b68417082c2bf43198bde10aa18bc00922110c261c5934481d3082407442eba5be4e02169c3cf13650aae32d82ea847714bc585418b83164c6211bc0d72639015e8748056843f031c74f8eb104c6363a10bc0cf0fe908160128c1683ff0aec0fe918083f709746d64079840e01e20fcc4230745075e23f87a083ab04dc18541d383a6124c24b8e6e83a739dc2568fa08197002410a80cb00da49748b791ce8197002407d9115019645ba0e2c6a70d761a920e1c0091b4906be0049390835b25444a584e5129906ae2d2827521a9026604c9168834743c461041919ed23db473187fd1d75063e0c790d11eca10e47ad418f9ec63dac21f8f56830f12ac24a8fe68307129c25284911fd1053640a89408283142c28286890aa503c60d280f0826734ec5f09017129103de6b38d6c81df120c23a892681db19042a440eb826204dc2a540d98e0a1082063cc231821031636886b8814f195c197402d8d9e1ae200dc3c10dda006a00ec34504064c5a00dc5e10fdd005e3e3928c8023179c11b400987e60fd41fb800900220a043ef84d9233a45b436386cf03b615cc28180170036085c26084c3003a191418183010306117c7d1857d1db5007600483f3002e00448b6801b0df6085a00dc017002245b48ce81a2802f0fd400884d903b600243ef86c70ae645b48ce83f310d62444277802d0982005c3228912802f00241f9801122da0fd426c81db0fbe1b1c2b9886b233a2444277802d0982130c17d811b0c460fdc367850303c61a64372874b0306221418181f906fe1142008c011014e05340048011014e4db400e801711ea006c48981d501d6243c06c80c70dce076406291f3120d03ae2dd80a6803700740048011014e4db447a8017110a006c1f98395120e121c28c8fe7095619047fe40c780120044053936d003a036447a8017110a006c1fb81d503f61b9c1b280c5120e47cc28181e3047a4e4c0d584931fa1031600e80090022029c9b681c3002e221400d83f5090e34d42698fee814f004400493610022029c00e801b0e8e23d2053c00908b1007600d801100120fcc26f84e5003a113447c401d8036137c00b8011003a053443f401d8036137c2b38011001200741c281fb06d603bc1c380c50df2029c46186410d161ae2062c01b0022053434d401d803a00241f980c70982188c261811b01d614540c38c4320ee1f8c06281ff01da16ec48b40eda6d6427423c884f03a623ba075c51503fe1ba48ad40c7803a145406281ff0036137c2b3869b0b76279c47b40c58036137c008800907ea029c2df889506ca08043d9865701de22cc19a8fb1099e3e9a053c0092355007600e801b09be004400483f307ee1304479850306ca08f200ec01b09be159c008800907ea0fdc0a6836511e6113c8f985030b7e07640f181e521621b449c980810b7611c41b5884311ee239462590f31f99006e008800907e6006c22688f08037005c4408011001216441fb848f003623fc62c82190ae603bc98a86e30d8a1bf40fe89030a06241432388fd071a14c4312876d22b5006e24780171102004400483f301ee149400d801d1fce12ac7fe830305f606b47e8401d802e123c4408525003603dc008800907e6124c24a8feb06060bec0d68fbc803700241f980c4802f004400483f30322006c00b925f003a23f447888ff0a1e029c062cd771d16125c7f340a78262004200ec1310012497c0c883f3003a137c6bb8907090e3a242548fe6803b002400d819f1f920ee42dd801b00120644479925f11ea1a6c289845d0e0a313200bc0110036002400b8205026200749b088f480f317843c2401d840a00242c883f309c220a448890df0c8d006e00483f30266130a00bc011001203dc47f90df0c01004600485910b1e162c00b801b10c623fc008925f0e96240c27788f08023002400b801b11fe3164077858f0b16164443183f307ee220400884c109861a5c481864506020c0c1a28905071a3e4c7cb843f1f31004600b801b1102163c2c5859110c6002400e83f3002223c409f811d1aee3a2c2488e888037002400d8697156a1cfa00dc01b00120fcc19c80a700f221c427092f110c101e600483f325e201e2053c00918b203bc05384e9123222240628309122a1cd442640a780123164077887310a6) (ReplayFast.packedGroup 6 0x2874434864b0da607a42c78027195a313c32282ff05ea1b042c982d5148232441bf8c89008a1cc439986e514020dbc38787a90e3a062433584250bce024440940278abe158c0348bd304ba15f401341f3835a15dc18084bb1ae232b426784f2802f03ac0d685770abe158c00b8a2f02c607cc080c301097604020f9c1ad0aee05866278c7d097215f4633401781d606b42bb85630aca13c450d8017097204362398d68802f03ac086858f02c232b417a8ca505aa322400b873082c31b4c365856303c207a4263864505fe0bd451a837f13fe05841c483e51419058668e8d2318c61664561410d86020406656857d1a7d03ae0f781e118e1009e69b84cf1679000603281ad0aee157c2b0800101d6019400082f305fa150414981ad0aee157c2b18bd9099a12ec09d81f3194a322464a8c91021a009c65e90510b2a1e8c3d381010f8e1fcc16e928d02c213a427289c083e700042b1855f052613340d6857709760bf4179806917a6099c248855f0ac62f641b685630aca1b640f7833122160c4466c8ce3075a33ba034c55f0ac62f6436e81f304ae0d6c13985bd18d218cc670400185261b740f981ef0abe158c0f0817900020d6c13985bd01fe0ae42aa84f4800315042af82930ac607bc0f0817917b2188c26684c705ae00042b28bd300d20db41d5825d086e10bc20b8cc1198e314c02384cf07da058c18ec47314350b5e6278ca50046058c08382d50e621f1c24584cf0be101a614981ef03c205e431185630abe1334263800117b201a46278ca51912008c0b1831d05aa320439887110ad217c2034c2930a8207bc0f081790c46158c2af84cd098e00045ec825d086e105c0348107104e1cc43e3848b099e13e418e8cc080d3316c18e85708003157c2b18bd90c460b5c1868613075600040b18c77082e31ac2c084cf18a60ef4139831106d90006012855f0ac62f64327836d04ae30fc3ac87370e42333c03480430002162c635464f85ae07bc2b186d90aca0c44198882f221631dc63583ad899e0ef21d5c1ad0aee157c2b083ab075a153a309cc4f194a008c0b182d50e621f1c61285f1882e32622a0c29303de07842bd85590c2618442a0817918ee058c31b84379a06332c178831d085f1b2c0f0827307ca0db2149c6d303d20d3c1b1842f086e15ec30685590c2618442da854118ee058c31b8d0319960bc41538c83095a005414982ee8a830bcc681442f8cca06b42bb864f085e15041808cad223a17c2217c6770b7610bc6b4464f835a15dc3278301223a18d2327c541092e19dc6b845418cee31f221bc6650b76150421b8495095e169c63b4437882e16d421b8ca10b4e10bc62744378cca1b740f980250b2e18b440188090e221d6c117826704ba338c6758cb3008e320c812843719ce115c20184cf19dd1506311863526c6325401285970c5a20243ad8541045d17c601285f11a7d18d631a8d3f092635c231ac4ab092a34da2f8cc690a83099c67b85f10c2233ba032c635181a32342a0802500ca1c7c81c8d15020e125c08f4065804a08245f8804700ca036c688877d099e345231ac63518bd18de012825d17dd18d668a8c8d0b4e327c683463385722ca230bc1ef0abe158c0f08616893f309c60f849f182518c6098854a8c2f05fc26646158ac21594521871f2072057c639873d0c0f10e463746018e3e40e40af45f39826414461345f199c2414467b410b99fa042c65f44f39a7e309c59d802509e649222c2c085099915562af85650f86484c274877c89eb2ca467544f38f4a0822203c49318d10826012804504ba01a2085c2730b0904265f68611035a15543b58593008e13d4245840309e601943338109021602f423d82092116101a2f3c04500ca037c65045e5835a1ad42bb45ab925a24ac27289308b4f06b488e85768b372bc457d429385260e022c9cca5099e1daa16dcd0703de1b641968cfd03562d3c16d4591804a09a4251458f8b1e00c40138bf88b1f319c0118c1285ab329416a8c4e8b17158c2b285838b4610522c0c4cf0aff15a4661928c89231b2c248457198a609745fc4569899e414a2b3c02b2511156e696843719a915663088ca48aaf0d0c6a0454182c6059460644f99a06133c67f41cf83de078433b817a835b1d840e78559039e1d840d6855f0ac6159420b8d431aa615a46ab84cf175e11d45eb41cf887e10ec0e7841d1a61073e21f843b1a62110c21d8c41082e351c2a081ad0a1a1b740f98ceb204a073c21d85d909f2358a0e7cd830da607bc365855f0ac607842ee829d07ca073c35c895916511506221843b05363102217c1ef0abe07842b2811b02c605e43e141ad8aae15942b08541085e06b42accd2d088a354a0d6cce703e6157c2b181e1083a30642de85bb1aa603fc0728c9d04ce06b22abc43f087634c420b8d471ac6176c27c45418b0e16341f444f98abe158c2b084f9099e2f542938bd08a7f184469b453d932a449449d45398a3219ea29ac6c3136a0e244db452585fe4122291c4750ea5147e01a91d68a3318dc1b441af876a06ba28acb7b16b62bac27689dc8a2716bc14044ff89fe16ec287c5011442139450d450189ce28ea27fcbaf143a16ec88243ed899e058c08384f30f9e1c443e383ec89fb041c250848a82471664019849f024513ee17782f10e2d039e6ef80e71be91356381927089a7)) (q (ReplayFast.packedGroup 6 0x2762013c3f30cf500161d086468003000400284470002009c3b78029000a00045878607035a15dc2b0855f091e2fd2013c02700c900a63b080010052001401884391abd00c603481070002128401881ad0aee2c14032819f0e2a4922034c00500d20002014c005000200a4034c4390ec2355a014c0010b2a00c425b83fb0f461f1c3088ac3005213f2032c005000210e42b085650e7a3272014c4e91e3d009e2be80008047014413a914e800b0004002857d1941001600084931ac50006000841d0009005e2428ade800b008c00b80050a55008e01380050c6a34fc29f800100be1b2c2af85630db215940118baf143a13a45dc867b0b7616fc1a7835f0666106c5db8adf03562dfc6948cbf0dea080c16483dd080a1e643d787650fe609c42cb862c804734c400080231a52014c2c54027804e34c423980010d96001436c841b1a5219ec33286351a7e14fc1a781ab197e10143d787f30c5a165c64a40278002157c2b2841b1a5234c401380810efa139490f40279a62008c2b185650a1d005e6988001083634a40028635002e008e22b87611a59005e00086cb0abe158c36c8565174e2ea427384e514324aa45334005835a15dc0f7855f03c215842f280051872005c011817b097a2fd2011c5e50002005c0b98c67188e32540ae8d37020e2fdc39887c7083634a461282f519f9005e2f2800518722c3c6968d370002157c2b18565002e106c0118d291a62133c22b8501175d005e33b85e51a0e06b42bb855f0ac6005c26684bd18ce0594011c5e5000a30e45878d2d1a6e00042b18565083634a45ed8d30802f06b42bb855f0ac2190c0764005802e190c0028017035a15dc25e85e51a6e000420d8d29099e008c17f8c67014a157c2b181e103d2071c68e81a5137a2a5c2788a928047005c0d685770bca34dc2b28001083634a426785630abe001469884bd18ce341c0b2831d145d00160d685770bca34dc00b84bd18ce041c014848f000a0fc40f781e102ba05ec08f8731192a1f1c111870f0086123c2f28d370002106c6948c250096042a00bc5e51a6e00040f7855f0ac61b6400b8c67083634a401184cd05f605cc16d832d0ef606ac3d88569197d008e2f281ad0aee34dc000841b1a52133c4038d1d0cee341c01181ad0aee157c2b0864111a5008e36581e1035a15dc403867707c61b4c2b181e90046009c50682fb0c820dfc51a838913fd009e2af856309da2e441a085bf15dd008e36581e1035a15dc40383e303de158c36c8b87144a0bec19b832d1691005e2f28d370002158c08d8c47083634a426780170cee073c68381651449005e2b181ad0aee046c05281ef0abe07840f48561099a4e4c00b4005811a022c2ad4001800a00040138c128003001400083f90046309c33480648047008c0198005000201a412d8bf3183e124c92487a30f561f1c39c8c2502be302417d8bf880d3001401181ad0aee009c0348c12804f06b42bb86b5000a000419981ef03c205fc365855f0ac61b64613867b004e1332034cde318d22fe4470863480cb00146138c1f093e1844075400580020ccc03281ef03c205fc0118269035a15dc2af85630aca0404247816718d2001469f84bb00d228bc0868a1a800b00040118269091e31a40d685770b2e49ac31b8005008e4a3c59e8417097631aa080c6d900020ccc36580650cf6185a048c611024501960d685770002008c13480250202024424784b918d20192048c001066607bc0f0817f035a15dc2af85630db2158404840659a6e01943008c668203000419981ef03c205fc0d685770abe158c36c85610201019652192ad1679008e0008333035a15dc0f7855f0ac6078436c856102fe008c6278065020312f4048c4cd04021522032c023189e2ff4000833303de07840bf81ad0aee1b2c2af85630db219ec65684cd17b2156433484bb26c63252011cbfd0002059c0328c47192a008c08d8ca505aa041c56186150e6215ec2c98c2880cb2ff4011800102ce0ccc0f781e102fe06b42bb8563194a125c0af87310e661c443e3871d0fa2290c0848593195a12e451240178d62301a000c0650002024461380170cee07bc2af856303c24d6c2664091802e2ff40f7855f0ac607840488bf902f212bc01790ef0202184460f4101a5122ff2048c623002e307c30884950122169c075cbfd182600cc2f94091835a15dc60f861117fa157c2b1856121de04c42a6869902464474609401797fa123c00b80270afa304a013cbfd0b2e123c0d6857709762fe460f802f0c22041c013848b099e105c60a4027891e06b42bb855f0ac21f343e387391006410c3f8862e802f123c0d68577184e12e4609857d17f900060328293002e123c0004017835a15dc0f7855f0ac607842b084cd0c6205e2000c065000206b42bb801702020a4c07581ad0aee158c0138a3302c60582013c29301d606b4369855f03d215842b280690b1e009c6568c4f192a191417f82f502c61b041f5859305aa291c648837f1912288451c8a3f10de011439887330dd22dcc502836f0e1e1ea438e81890d3e10942f38091104501a60d68577097235c46568c7d020e133c01281630411005e0328001035a15dc00b84e903e601a425c8d71195a31f408384cf004a082608f8b3b0e661c74104406980ca0004149801709d207cc2af80eb09ca219c2b08a370aca) (ReplayFast.packedGroup 6 0x175c01192c504bf1554197406d8b7a01b2112cb510a0108565758abd15a505be24c845d251501b62ed806d04be0a6c89a406d8c1201b20a4c2ed070101b62dd825f016202b405286c319260a740368817042a032c0a48015024e18bc18280f3083a023c08bc117011501b6361825f00da0a7414d90c7016202b4059860b0b660fa42188c930bf6036c1128071070605ea036c25f0b7602c405686c3192601b440b80cb0292049c87b406d8d86097c86385d7016202b41a980f501e6106c6728d0f19ca0d4c20e816f0cba0494148806d09fe10e42b18f1104b23cf2218c4fd0861097e37a80fa84b7019c12d825f1909197632e80668a7316c430585d707e614e237ac0fd258a10742eb81ab0d86324c95285b30b76106c8e18ce50dea1dcc213810108422f4a37ac16f0d0e2f64679416f82de3cea03bc071072d01b60368076844b3cac7868f39044a106c7ca46f3801a4a720bdc6f50de501de03b817a8deb44fc1c68387159d1bce52b8a4b14991ba629785331799074637486e103a207f429991c08de307f48ae46ef85ce0df2375c1fd07b31bac1ec46e985762cca370ca610576294a008c68100211b76024849e85db0a3c176837e8d8716f436146bb8d7642da36ccb5d267a2e0a369c09d05291b0e361864f842a0204963864f019517962f28db51e12097475f44b7a1ce12dc87e83748d9718f41f446c38b76490c1b646a78a4e14a453f458b8d4e3f7c2c546c1847e4402112c2a304490ebe1d7808c8d7f3b2c77d8ef51d5a08a47704353818e3ac46c882611d4107ee75981fb1e05031e063835304ce09946ce46bb8d9e0eba32eccdb04b2322a0b7ced104b23c3a092c16f024a19722f2c5e51b4209646cc46b58d120232008c1850021098e03386b504c6096c5fd46b580ce302c12e8c8a8cc301244ab80068247019c09145138a261982353cfe31fbe38c2352c25d1e051a8622b8f4a8a2314442948a508cdf19bc28c469f8796054400f808b022e0cc204fc195013d19fe580867f1bcd146613885188d37276456b8337157d170e2e18ad68893112421d84451c551a5e3788a688d2b07cc32346918896111c6b246879a324d741b4415382a6136233fcb012255199e6fe8f3f088e3cea32fcebb1eae398c6f1865d9d763c1c12d8f3e847326bc4ef89cf0472275a329c0eb098d19460a8814906d9193e093817882f7052400f80eb02f518d61e583690aaa06240aa4633a05a28422bcc579169518c62d086628c5f08540bb90f48c5b14d44e346178c3e0c1a30ac189060d184e1cf84470872380a303c16502ce3612300c555065917ce2aa916a8be307ac6a545ef83d640ac15c45e9a40640ca2f3c555066107be0f782788bcb099c1308ea88ba7341465d45c3939e139c56a45ad835a41aa2d5c07122cd169e4f592e1166107be2d281ee82ef04d40bb459b83e6131a1c1c383003d158636b86c90cf503b61e4808d01da15822c9c6db03da13722c7c12d003d162e21c8e388347004c28f4069834601a22bdc12303dd15de2aa808c80ab0f3415a902500aa1592279c01309e515c619782f10661094e1e6808d057215542d682528ad337b46348e2c8acb048c129432184420db4190808a8ac73b5c76984571da912ce2598374896f0dd425b90e68ac31a3c1b444f3801613ca1d7c3af0cba0da22afc03109db05645c384e7171100c601884ed09c62e42280cb410a022e722adc42d0c4115664cc84f11329155632f865b06d115362e185aa8a9310b40ca85088a8311fc24091908a7f022c1d7815a8a5717341b4451f8032056a280c33f142113f60ef81f101fd071e10681c689f3388c07080dd1b8513d6119806703120c9c1388368887f4d3c21f8fb889e700541fb41c983ca07740e444b1a5b22b6a24fc1f303120c3224dc709221d10fe9a7843e85db0bb41b4443f9f9a10fc7e2449987e6042a248c6ad03e5118e08685c0885f16cc3848609085d10de96783c087470e8c1c04431831207cc183442f82be0da2212c2e5003d1016089801e87f707940f5811887e30f2417281f5003d0fb61f983eb849e042a07ec1df03e203f21c9cb5313ee0e4a1f1c5971add0f7673b84bb1f610f3e943862e877b055c26c43ad889e009a0b7ced71e7e0964789416985822ac2092c25f04ca3a9a026c03b02d205bc0fa8125016e06d402643ab8ade15b40ed927287433e7c0b28e86873f38047ab843d1ea90e6e0938135062d0a46210923a832f0a440cb9184824b07d401d8125016d071631285310389016602c805501150dde0f29081201617bc237437586ea0ddc74d84b11d110dde24c849b1d190dd674c8e9c86df1a2c1cd86b8863b18f422f42dd86960f3a16dc4330862174c28342d785624c0a000c00123ad0b56000851e852700042314271800241b2111c001214d08260008aaa836700040d9420180024e5a0fac00125e907ce0008c2a83df000480141e980024b520f0c00126d1073e0009046835b000465c41898002468a0b0c001073d057e00091a4809b000402641238002434a08fc001201d043e0008376821b0004848410b80020dd2084c001206d0406000904481db00042f440eb8002043a046c0010dc1022e00081f480d3166c575406583fa0e1c9c190fe8063284426f8a0c805300a40188ae709ce2b92018c4ed15e900a64e989d509be))) (q (q (ReplayFast.packedGroup 6 0xe661cf85cb009e4a12198c359073e1a9c1c7411f95f21c72078c0f106be013c08f92250e49047e078834906be1b841d48359078e013c2e0872523f6168437f811f07320232078c0f105e60bf402783310dea19c42da829f0b9a12b42ee866186d61882078c04f066203c434386f5061a198433886790b1a186c30f85dd10521ae409980fd0e551a1e02783310c26198625681e90b961982213c427011903c619880f105e60bf41a7829f073e40a405083710cba1a1a078c04f06621bd43948dc1053e0e7c1bf83711cc213dc0784729809e1bd43328dc105e207442be8e471d5e40f47604687a70e4a7232ed0ad242913ce343865d059229221bdcb2f1836466c27984731641014e0298dfb08823c82198c37b0836013c39483308e57093c111472986da0a041e585ef8e3209fc2e085dd078216842d28223186e4e345944459a0821ab435484590aed0cc6027837b029a0db41e5827f0e3217042ee83c10b42169411185ef0b8e0cc417a8829099604ca1bfc57d1bbe111c75d437b86f60db4394829f009e17042d2837f01420e7a1bdc359009e0dec394839f086a06648204729809e0edc392437b86da0dec1ac839f071e10d40cd929d0d4f106c90a437b85fe0bf41db83b5098e0dea1d9c3c902f50b3e32b83b285070a0c4ed86a715b10a0e167828289db00c4276428ba27630dc14581ab240212b2393c7c323360d0460d4031891e00c401482c90e471c8c5188a3c8e47138c70a44ed973613b416480288e3f3d4c2578e5e8e3b0dc49c38cb08d0f1a1c53d47198b12170219bc2c315520cdc4e4471593a22aec19b8ad0871327341c489de8e272b1c569838915d919d633a8b268e1f05341d383f786b218041fb814c8e0b093c6e946fb9ea6129c7a846f7851a007a37ac64105fe410233ac4ab094e3d6a337ca6b15220e2453a450f9e0e3d7c79a85811ed1123633a866e88f311e42874017a36e2b848db848d002d047e1d486ff023e419a374c3c308dd1b961d382b887331a2c94e411f8dfe0ea430083c721d64a046db811f073206cc354830c8dc30ea414f46c39c3244ec12785dc8d4f0d1457e46a1a40a0efa347c01f05c20cc2343ca490576298a32eca49057e296a1bfccc9258a18141bf929d0c970e9c61b437f85be0dfc36790828c6b161c94246138b1a4a12300c00f21ad0cae0c4832a8b8f43ac2e340f19c023ad47a380f11eb117c67ae8f670882382a163c2c7057a17c22fdc3a906d917c658d8b1509d2278a2f4c2df06f9171e1ac8037010e0fbc179917c80c7099c03144378c1210da254c53b0951096e34786ee832f096c32e40d181a2065a1b7c6ff06dd13fe03f8075003d048e119812283ff0e340ff4063804a018a279c2c9162103c601780f083d3171c0f440539e363c6421e8df8809f16ec0274051837a17a2027c01109e600d40438051009e0d6405b928300a60db430282ec80a7175c008835909e600d404391c700a2014c05b860b0522453400884ff17a6153423b81248bd306dc16a4527814a0c3c18381b9036a023c16a44f38b76175c008835909e60f1c3848527233e076430485b3085e0fa494e81f320ce43ac6d881aa8a4f0ea4279414588ee120490f8145143913ce279836d0a4e175c008855507960d6430586090b6604041f480ed0c3e127c94e90eb0bd1149e2eb84f306da155414c85270aea076c0ee857121f2008a293c01109e60db42eb855505e245f4043803905fa0f2c20d82810c1618242d9852707d117ae1bd882900d90dee2a9837b210a155e91486e9151513ce20e8a0b002216ec2eb83590aae10cc2798772873f184c1cf8f6308823812279c5d70022205c2aa83cb0c1618242d981010c6a13cc1f48619010e187c01b830a8aaf16ec00891c7010e00dc2f585d70c1616cc20d83e920b207740f581f10aea1a1c293c59b099910c691686a70a52149c1a08a56868f0d1c4c2437b961239947ad91191d7d0d6600690568327135c26641498326052219ec557167e0cf45c642538e1241a2123c39b0be101b64ae806d15a507467ae8f331d6a0d64730406d92920b045574011a3a616ec03680110862175c325401180da094c05880ad0d8605448dc86e1016602942188247079647542ed85d705361554300913506f60cc419985130b5e2f4c67285b3071e13fc080842d0aba153c2fd801114da07447a486a11e9917ee3178a9b0bf500465cf8b9d0dca00422fdcf6b1b9a099c77e432d82a20cb22b1c5fb0ac51b8612980ad016210c4123806d01ea03cc2eb829b0aaa44d48be914f0d3d1b0e14e82528c97155495843c5977205162748bae80232ddc5088b91162e2e745ac8b7f14f22e7c3258145078a00422c5c4491fe638f42208fe2889311242c544b3893e0fa2129c0fb254a094c2eb92c5086201b48ab84b284a7175c962843100da094c259c0230bcd094e30582470c12106c2eb85db258a1074036920522020334125825306d218642168d190a9e1304266449d893a12cc7f441d185760744370818516191b066dd82671dad18ce26283fe84a3004c128462f88e6143a2fdc63306820d1c5ce456395ae2bec1a289d88a033b5c6348f9e886301b41c1c3cb0c12182c0c482ed8b660fa2123c06d0696091a064d29d01924252123c06d0bae0bb405880ad05560fa42aa824707dd0bb603686c101f6) (ReplayFast.packedGroup 6 0xaee19882bb25350996132826b1b2d18b601d8097016e04ac1df46078b1614022c7cdbb04c23c4a26fcf3b1b720984787447b88f6163c27584df1765180627584df1341163e90b847b09ca2e9a2c5d2f31a4e25322bfca6d0a6a13c403845358a6a18b450b8387140d01c653880708acf13a4543453da16e01a2293c5550496454a28cc1df03da05fa134c1dd213d087e75d8db304d23cfa063c21f06a6031c6c644eda1764cb479f44b584be205a24ec91d12a20d144a24479a3320da222cc607217106762d28a2680b3004c0ce8058889704f42c74449878611a2221cdd303650e2e5458b89070e2d9a038c07116ba0e2c5d2437786ee19bc5c7838b16ad051e267814687ef120c6a443778cde0e341c38b6c86b3264c49484e913310cc6198848108e625ea198c983130105160a2854c806311242c5803108850b565e18bce852311d44c442719c5a3f942b38eea847709c42ee421184762a2a0e8c1d1042213842748158842328542718b8c83a32e5450684ef170d06ee5c98ba109d2284a0cfcdd9087a39fa07acb5514e203d431684e9150103d61c68b6481e7178c2f08a5c81d7264c4ca84e71251021e7df84ab092a3eea03bcfb71f7210f470e407194e229f2028c6ad0d5201ea027c5dd0e1a09c2018c44b178d002650684e51429000600480a5083a106c0278001078e0f3436d81df0d9a07c436f81ed00ce023c817846f09ba014403882c9165e00c41bd84e71a0235142bf8d6080e3001c1e38ce90e4e336c33b8cf51796030a028c3cb079a0f1c1b68b29096d00d61078ce880030024000805101ea03cc07580768003002402880f501e601dc000841d006a19dc3534035801201dc07980f500e20cc4027841d006a09fc2e090ed0b421a7c22c836d0d4d014602880010cda19cc2da851880a300040048331006a106c027827f05221c640438051009e09fc32285dc80a3191c1429139099900060048035000203d404383f700a2002401a800101ea021c027841d0dea0842028c41d001215dc01a8051000203d420d81db219e021c37a8dc1009e0a1407a819f1c2e06f40dd85270d0e19e4241847f0a79000602880090836107416a800100ee194c9c781d122c2013c92384ec83a3107400482d5000201dc075805108364e3c329811522c2199402788290aee0744343847f0afa2f0475b84cf1d7900060048035010e12d40288009006a021c027841d06b200041428829264204ca000c41b001200d40438001083a0a140db8377031d0d660048035010e107423c4051801200d402880f5010e0d641fbc1b905090d66004803500a203d4043804f083a1ad41ac8211905204cc108828486b3002401a80f5010e013c20e8359093a13321accdc103ba076c8a18577093a30745d687e880a30024198803505aa01440758077096a007a028c00905aa013c13f841b006a1ad40288359211240bc2b786c50d921bf423783f720e218021acc6b500120cc420d8035077a1332198c0ad06b1014600482d50d6a013c13f841b006a0cc4817856f0d8a1b2437e846f20e20144300c071016615440ca850a80a300242b7803500a2021a198c00905aa1ad420d8035099a0cc405683bc8663002402787190836107401a83590c02055c8a183308d6b002401a86b501ea021c25a8009006a03d4043841d0deb132c0de82848d6b002420e803505aa194c03b808700021ad40da82848d6b002401a841d05aa194c03b808708f3132c028c05105090cc62bb847905022cac19885fb07ca0c3436386c505de174491d42d583ca03cc16a40ab815616ba23ccbe50f860f1623c847507891a9e052829d0092045418242c99b4e0b244f682bb1425045e00f8115822a045a25bc3cb102e336a25ac285006a06d40dc8000893b084c1424375896e0dd425a849c85930b249ac4379a53a0de414f46878e462e6a31aceb318d23d1a309c6ff0d69109e97d84268bdf123c63445cb9fea110471f44439c5a110c7ed45c7a70a120423f894e8aef3d5c75d8f6d2232398a0f0c1e10ac9116691285dc8733044c263437f88d611a490a81dd03d62cda19bc3cb0cae09c2198c36d1655083e3e18aa52322083c6a4428b8a9a120c5f24009883a0022107c4731591066e7028f6308863daa078c54312e1036637c86b880130024078804f19520364392416fa316465c1648514814f164c1d7407b879615da004c19b009e106c038807b1992029c2e58009250a0a7a004d029270248543688008814f066c962816f009e106c078867f0ee6099410791d10b6a433c38285c30516454405383371581083e0788773009e05bc0cd80fd0836470c14085ee82df066c02780f1073e172c10785b50bba1c140b7420f8336013c078839f0b96342c8608c550cce4b1403d91c30506158c900847f1c0a3d5c864837f1ed6123c2a98d0d076e2d7a0cdc35901e2013c0cd841b029a48541c7867f0ee6083c14f85cd06620e6432083a18df2009a1ccc04f0bb90cc614f85cd009e05341e68817066211641874331806e171c36b83f6841f03c41ac841b009e053490a838f0ee609941e680f70c6a184c1db839d076a083c25683c10e1e117c2e4803703ba04248b08829002e15f41d0420f81ee4abc6a882830dda0d141078945158a4cac526419b86b203c41cf86670b9610d41988399253a066c8e684ad102d)) (q (ReplayFast.packedGroup 6 0x101c33b836507ea16d4256841f0442036426992b50a3e20a41fb84090d0e120c07544d3876e134a28fd2b50aee13ae414813288730edc0eb85d90d320a7c20386650cee0d941fa84ad083e0884275860d0716014c2e383f706361974204840d021a4a7428f8b3680a70e7c0a691f100a619fc12c827d034e10e47f244eb8666431c62882b102190e2e69e8cb083af0edc0eb420992c2247c2758aac83af0d2c2dc844d06d6176431d81d705360e2c10485d90b7211340eb829b07160d8411084d389a61cfc4d2453f9ec2284a165cc791dd60b2c77f44d38d5e0a140d0844d0c760dac1799169012a024c33092d70db614fa1c5c1a10c760d842df827304ae0ccc95a89a50c3a156406286f5056a2ab431a877f0f060e2c39c8a5f0552120439d84d32315156605281a1256a01242df8223083e133426d934b24110826016874483af075c1b082210b721134139873f053e113431d85d9134a04b409e866125ae1b6c210845b253a1b4c009809b0411075e2dc844d0c76075c062829f04e6156402089a505d2116c4148cb1155a18a22acc5b9089a18ec1b0827325ce4a748f8876083af16e422685d90a96143414f863b06c216fc139825706661e3441481d70ab247c41fb86510aed156665886d30281075e2ac81d68f1b0d842dc827305e61c9c973929d23e2107c20a84210ab5075e496891b124624bc492838703ad1e2e2748a928f130c5c15947879d0239647358e9104523a52120c241003d1e16173929c813b027414f47839d3e15f4782477f9e4a31a4755477d9ed638f406e8dcc8ef7139427889e88d0702bc05a84d0892b1ac486f4441888217c424a8f5887370e6c8aa41f98d0602f40fc4159945224a416681588ef32fa45d282cd13591dc6277874e8edf26645c682cd179d1db60e0813b0cea1c4a3b5cf471ea612ac31a41cb8396430c36947639c96058c6c9475f86ee18d2043c441010d0d569808937127e01944bc41c383860d52028c05106d91d263a48c6c8e030a6c07d45b18e561abc2d846518ebe1d2a157caaf15a62ba46b58948822f08cc03382af04820a2408b448da52e12346ae45e78ca2179c1b645178d521ab431d8700821f08cc033810e84232a2428b82108a8331a47ad40d788d611a406b936487ef15041fb46618cc211323b0c0c526a600c23afc0dd0ad11d566ef8c691c011af605486bc88e3151c2384445888a44bc7b54445a19238042228e048ea724b41668a108e9f288c4998a1700f229123a6c2cd1329188615a839505661b5c3688317022618822f0c3172049006e326801a81e717842f18b5501e60e3459245e98bd23bba3a5cd970afa371a3a4d03f22151d1e7438c691c9d0fde1fb898d08ea4642252c0d309491d1639f86208e873f8c6348efc818b1b24062473f85e6186a016c6c700591cf692c836c8e5f31d430147018246113235dc5b109b511063aa8493095611047fb4407a0de107a138ce251bca101c70e40778a1a1cbc29b873d0cfe09f42be928900ee09c438086bb0e711cbe5bb872f0a72372c40e8b8a8e772a3453a82070c051ce64be893b070e25ca39ac3c906ee1cd233dc52d0d7e31a433d4735800e31a464741578146055a2e5d29707220cf221cc5cb128e111c21c8a1f1c41069e2cb81a7046117a62f48df28d13037c415452f835a1702281c36b0d710e3e7dc8c691dc108de344910d2062140c0a88195046e0e3a296cee10afa3ee20c3c52f0a5a295a0c1c183030d0ebe49b89a284232a24108414f829e136c36383ae8e670db481f84cc8e633b8c2be8fbc830f061c7f584931ff9145e28b852f15311cbe5c4838b1792148c5d4472780164de2380ceef1b92097478e43af8d9e1b5c1d746f585e60dd22b3c567151d1aee2418ae88d3f1c5c2a8467b9e5e3e047ed82291fc1199e1b280008bd3110477c41e983d217722d8c6cf0dae1b6c1d74435886a152c01845398522307227cc977070e24f2212c6930bd105a6212870102d216c430485d707d20fcc33d851903e50cf6216850a842b0cf410a415f82be1a7c1d144df89f203840728d7c893b37fc7a680df1b5911e62aa9152884b09e40638169084a04dc2eb860b0c124a9c28c86bb00d110960be81688747057c23c435398ea4602195cfaf1c36111c7d241698b7a14e40b4842507ce182438385b3102e0f2c2eb83e90aaa0caa0b4c5bb02d213b421280110aea175c0ed83470cce137c37a4169884a0d4c2d983e70e0e00442ba829d229a176c2eb829b03b2076c1d1817b20020d1c0b48f3886870d0c24e46178c2e19ca303c3c7096d163e666895089bf137c30384470b1d181e6bd82611bed047e050811e867f07048b442d385a629944db833f14f90ece1d98694884b16ec21285bd018e1c9a212c5bd0022107c1a98bd30a2a1024247860686fb1744212837c870317441be82e507021ca600f81e303ca0172393cbd32326282c40b46398c720da2391c9450f42253238ecd0505dd1c3e05a80af07dd19be11081f583ea02da329c66f123905a637a866f0ca613a40b48ad4868f108426d434386860d041a34343924a0d0c4984239935e02a411c46f5a04e2542300d00d0c02267427089a68d6b039463c428f851e30f2353c37714da13ac038469f851e0da2339c3071a9a0c3a337c9cf05822722087c129021d194e56d82c1156d) (ReplayFast.packedGroup 6 0x32403292dd0dfa17641ac84ad07ea1b4c9918181029a453c1af827b1b821ce416a857684f70d9495a4181830246f41594181869e203a03bca1f09c61dd44a54053876e0324032835907ea19dc96e829f01b214dc1b8851f06b219c406486fd00ca0fd419992dd0cee4c8c14f827b055e02342ef80d90a6e0dc42ec84ad0c1a199434c85f7050e0ac4894805304fa1a641548181026601da154c2a90be109f64a3839f143e137c4a74181873612ac13e81808737069c2558180855f0f34003831b029a0e6c157435980ca101a043c6fd079a1b9411180bc80cb032437e91270b72021c14e844d0536032496e85d900c90a461488359132d01960d085b906d609cc12b86fd06660d8431d825b0b4e4c8c95a8065093d0d6623b8baa85ab120c5468b69070e2e2a032c5df0b7e20a481781db0d7607442208c7504e20d7c2ff806484e30d640ac82cd05a9021e06492dd01f60d840434185884246ca05ec1dd0ae5021e1db829f019216e4226863b06d61bf435c853706e24c8c2df82570bb240bc0ec81db19be0d1c0434065870e2da200dc20900ca006c0378b5d14fa2d145c186d9255e06142ae80bd13fa1f7200dc4ef1412283c20889fb003627c2032c3d3059a10442778b7900ca2a8a104c209124a13bc4c2420989f213bc48d83871245021e0e8808706b2110405482710eaa08245b544418ace26ea104c159059a2f0a043c441010e0824166841109de2f72208c53f1385082627c84ef09c224aa064c0c909a2032494b820908220d942e042098192082424692970166029420885c103d20c6c02485a7025a356c0144411819216fc3868209091a0e442ee85c905360d2c8ea84fd187a118c28580b30a9e0a7420f8411072e150409684c28a83153c6ae821103060ddc398448d8b5a0324268848d04120a7414d80c90bba172490d8dd3014a150433b867906c60d3c0868055000e0c6c02480c3029a07043b686fb18d115060648209091a177405a80af014a1c94139834b08a21c3420f85b1091e04ec02485408b63357426684110812007c1fb812912da15da246c48d0b5b03241b083650e491236064848d09a30f1c268448d841203242ee8dd303421724246810d0636169a246c2090342032439282570b4e177414e827308a20d2c386829b0b5a1234247841f0a8313ac4b69206891b06842d392b5091a20a455685570a823afa2d6c72504ae154c2a7848f0e2e15fc4b686348b4f02940038049018617bc95a455f8a3a2f8a275c46308120fda269c5a709a61dec4f744d38b4e4b84596420984120f1c06484d186b607a224ec4df093909866e782611e4512a613082591b2d118e6ac8631047510e621c839b895633d21afceb31b5a1a943b54209841203241af907d03d10d7e1af8677041203241cd82fd08c6370421c81e888c705341d2c3cd03d10e6e10480c903d217741c883cd03ce07c41e485cd01464a721afc20901921c92165c39b0571082616582ff01f616fc06482cb04e60ed417e85dd072211442638553041218a2165c0c9208107363fa81e501a6057c14a40c981921bfc1e381cd05961aa42d642cb81920b2c37f83b109a6140a165c1cd01921bfc1e386ab035a0d7c2e0418183023652154cda30bd1075e4a68a9d129d07361ad80c8819702cc07d40c98196073414e80c9080e19dc075c3f501b1032e07580c90195033e2cb904e8197093c35786ab09fa06b423140c981d6032406583a50536475486240cb81920e9407580f90b72337c22640c981d6032c1dd909901660322065c1d70b72073413980eb0b7e176406586390981032e20f84fd053a113414d9121016202b42ec80cf0bf2124401685d3082a005406584cc819f4b1c90780cf0551075e2dc81cd089a16fc07585d903ae343c6858c2d241e12a496382a9a28613320ebc1d7083d082e0038c690185075e2dc81cd053a113413980eb053616fc2ec84fd0d5e448412b833306c2093c24f85b116ee062410b84150e4e123c33d8b2917ca18bc8cd87830efe17fc15485a6839b03ec075c5d903ae0eec075868b24364adc14d820b039a0b9c25641cda56e0f242e091fb0b42088c17981cc841703ac0eb85b9226611320f0c437044503ae16581d70776176419984070cee19c41fa85b5095a03642a381e1014a0a6c05780b5037a07042e9804909a2088c2ef8651029a3704343855f01d6120c105860283c3075c1dd82cb080e0fd433b80d90cf217642568333053e175420f81e109d6147e0a6839e89d7075c1dd829f0baa151c33f84eb073d078662885af00b60ac40f042cb83ae0b2c2dc844d0b7e02d405786ef1976147a377c63b05d23ae2328c41f0ba6015a165c1d70b7211342df827307760a7c1c582cb06c225b41cf42cb87760a7c1c5828923e20fdc12b863b073e19fc020830d05d2007c41480430ca20b2c3a5467f825204e417992d708b5147e1dd83610c76147c186873f0999147e09d84cc88cb2584998891e83af075c28f867f0bb212b436983a50d160f2408685b5053e0a1c20f814d0bf211941cf46d38d160e9414d86ee8cff101c28fc36303ae0e942dc844d0a3e075c1d285b9089a0a7c143867f239a0dc41cf467f923e25841b08b428ab31fd41fb451f8536096a21cc007063631a464241d783ae10e41a7840689a7168c20f4439876e075c2ec84390342)))) (q (q (q (ReplayFast.packedGroup 6 0xe740c88083075e08260cc819f09d207460e8848308ee2eea0e8c9a908ea26420cfc19f090611dc5d8419f933e11d44c541998e9e03bc50189c30a66284c3408352823b014c028801b0bba17346ac841707221124139841d01a60ccc6c1829f070a06441e98291023a12bc3138d851baa391c3448e548323398c7b68db31d763c1c2cb81630c6d022e1a5830d07020bba029c01b0bba09cc228831500a217741398451123e105c02983af1271014e2ee845112d2247a00dc5b900a2105c139841d01a6113400d819107fa4c6c8f6834b00a613142a38221016e4df404a8093034611ac1ac808a80a70dac1db8053053e0e2c1bf81450195064600d80510b72113420b841d01a6360c1ff800d06660edc18680bf0c3a0b9c13884d7242a133489c86fd205e127c0fb85df03a217fc06582910e3e0824208847709de2eea065ce631b66058c0c8401b80a2105c2dc844d003647b498d83fd06d609cc20e80d3076e014c18682e9098a14342a380cb05361e240a440cb96ee0a7c1c5837f07ee119422d85df17ca153454e82cd1dbd006e2dc844d00a2105c20e80d31b060ffc006834b04e60ccc1db830d04e2187417384d7242a2be426691390dfa06642b6850d0196074400d8439033e125c2578fd288733a0424b8fca8037082400d82cd092e12bc20881631ba10fd628e853317310f4e7b3843d1c150ebe26b84d90d8e47e21d2c0b7034202541cdc2ef0d0a30f21acc3f719d10ce628d8a7686130fdc7938e631eda3aec3ed8f62838b2ddc1fb8411153a1d4a031cd9f1d4e37ec6178062825f36d406f8e0880df0ce41ac853100dd04763a784ef177e2e942918be880df0ce41ac812f00de4abc08e80790d020c2437586e7174101e65b18b5d16f201e44bb412f89de18940e2812f104224943a089fa86b3047c27789b7123626e403c89c286731dc43bc411f927a29f455180791509034e1d2813b074a04dc17982fd00a2447408f8ab501a6000420b85b506b207a404180f51a3d047e0698051074a00fc88e82fd05e6047c14d937d050a02dc04f8093029a43b48fd84170e4a0ce498d8228823f01441d280d3025a0bcc17e803f223a3dc42e090ed23f60e6c94b845b023e07ac98d814d06bd0e9659c805087371704876873c8733165c31b42298fea0fdc79a8f631ed208a4793435f8fea0fdc0cd4355877e0952069c05106c60d8417e82f304e6034c2dc841706a90ce637d833886ab00fc88e83ff091e04ec1ac83910bba35642e6811108920d52069c27300a20bcc17e836106c616e420b911d06b2177422880d286b300b433043558a1e0fdc1d5806506733d247818f4f0b023cc20c0c4110dda0ab44f189e1070e26c2069c95f075625b204fc2fd00a200fc88e83ff030218b40628dd2810735641c8844907ed01460288277000205cc16285c101061c9435886a90d5a06b400386910091020e0288277058a09fc942805104ee000416291fb21da01f4040835d02e60c344148339240e1c940288277058a17042d0871923f609fc000807d00e6020420d808302860fda041d2150dd211240f281f101a61294111809f01050ce60a681330732116a16ac9b9136a26dc9a389be858b0d8c33342af894a11ba154c939062909f67318f6909423d5a138c2f10f0906560ca833c83030bf48d6844a8293134c2a682c517c904fe77f8c691fc9046e03f8cb709fd032e13881d081074a74345923c8103020c0408000813f30b404f9030819325bc4b340558f12188498f405399be17440a4872880a3014c0658053076a01442ee85cd0b92374c064811b0e0619dc2df810d066e0154157411b80a601442ee85cd01920e44392827308a2046c9108d5c823709cc12b811b0a8604ec264411b853e4b3408d8aad0f06326c80a813f055215da08dc8290382060a029c053019208740289127252e0e446e986c7258e085c2d5841f09b61052029c05305fe046c06490ab00a2014c33b872504ae0bd431183330bba35742e68111091e47ac1a58301083e09f431a8535030231a488b427d923e0c544aa864d04fa0b54634876285ab39f40b18dbe84fb247c4af840904fa29bc37680f31021046e02880530cee1c9413984510bb9014e02880530b7e046c0f482af878e001c0a68438823716fc02883a481eb0f2418d817a80cb14d4537807101ea13a423e83ae80a70324029829d21560a6c028872504e6095c2ee83910b92114408d8065099620a4556875f271630f2032d0ab031e45a404a91990342019424782570666247c18c834b12aa1934157843f04fb29bc241847504f90abe1c7874314de03cc37685fd0ff22034335869d12de25e449f8387130d046e06480510e4a014c14d829d0bba0e441398451023606846ac834b061a13ec2638550855331a4983427d92b6263c161897a84f71d2c0b18746827f3ad46d7908d0c6d046e0d08065091e45a404a919902361434855827304ae0ccc179867b04f60d7c537813f00e109ee48f827b04fa31a47728d931d4616548bd427d9dba3efc6df8f150b2e4dc213dca6f027f1bb4241835480cb00ec1b0813e80a70144392835b00a21c9413985dd08a20e44029806505fa131c556839e830342346d7406585fa20a2029d04100a3032489c80c90dfa449c06485d925ba0194029867706721254028405380a60a140d0829d0536) (ReplayFast.packedGroup 6 0xe940d1841723d9024614580a0806f00a40a08091053e01d4014830f006e04f424780d1060e044c04c9103028613fc144896c828709e42dc811d089a31b48f6895e8133095c1128921015212042b4409180520c3c01b813d01a20c1c089825722d202640488141a61e04ce2dc844c8123025414d90c50b4e01d4337848f00520c1c34281a3074a142c32c84d709821024286822307ee177c1c79207038a140411282d307a213c4099403780ea03442ec869900520c3c1838113256a00dc06a86af0306024488181590ede13c48cb874d2315024611282d3015214a46f88e311c8a024472040d180ea00a404290b1061e04d496880850bb20c1c08982790b72113417182e701a20a7c08e8c7f05290476144824081a30a1404c83550282152c0624075a15601d204fc30f16be00ec820407580ea00a41874075813e01d439240bd8226205c1779103029a03441439169053d01d6014814b017a01fc03a8b5f083a130203ad11d017a01d403f802902960c1c5af81130896052c03f802916be123c183807504ae027c6ac85dd07820e4413a841b01160efc2e485cd075e174414f82ef014a0c440a381430a6a4abc08e414392be1daa08ec15b00e214d45378143068a1bb480f84e9162902a649080a905a502f60bf81510d921b1c01483070296027c6ac92970bba0e442e6817705be321c0ca83f9167200fc20b856f017a0eac225854903b2077480880a3014a007600e810d821a247c0e88f4c821b04340cf8e4309d20662086c2a91e9900760ad8a6f00e214d40798143021a1ffc40087bb0f3e114c00e811c832b0c1c16f811304ae15bc0ee82430fea0a7c95a848f00ab01549a7852c80ab056c537818f028625bc02a85330e8505fe0a886c90d8a1b1c014809f1ab24a5c88e841f0bba0e442e68177190e40fc20a831908ce112c2a84177860e19cc8039189233245a41bc415180520c1c089809f1ab235cc94b83c1205e07640af844309ea09e20a3c1510afa3b6475081471da505467cd8f0f028e3e820a5c09f0e4a08640a5870b07c9052e04f8d5900520864042817f029605f41ab92d10ce605dc803828d0d3e437204fc6fd21521bf4894809e813b01cc02681cf013a007a099cb5d17422e5c5c181f91309043637685fc813f4c6c08685d90052027c014830f1672440c16c8132821b1764014809f2636205c06ac5d90aaa4bb4187930f16be4b9c226803b253a17d412591dc813f1bf418783070226027c01bc307061e044c5af92e7256a00dc05f829f04f216e41b482e705ae062204fc7772646076c36783db0d0901768dd823f051209e4197807f02a1005601492dd013e0054014834900a21bfc281858906de03541864015813e0c34355802906920d6c37f83c707ca077402e8019002a0ba40d082e50aca1b9494e405d80521bfc1f281db03ba07641ae835b0002043404f830d0d56065492d828d05ce007c2268413024601720cac02906b6027c1868349078e47ec0d9410d80520d7437f85d900a20ff41f281db0d76133204fc051167204ec01483a9013d02de299855e813f0144014803f032a0a6c14280b726fa024c1ad835d05e6027c392911d18b2176401680c50dfe19841f2810d03b60fdc35d81c902923d320e4c149045106560288029223a31641e3835b06ba1b842e685dd005a031437f861307ca0dc40ed81dd0d760d7c87682b90291056e980893712f20e1c49f40bd88d211ac36480bc8287120c23b8bbd15060e345c0400f801e00fc99f40d39d02370c0b180d2823b0fd419c8a7e821b102c23440d585de003c31940d39dc2370c7e783991e2d02865bb8be509a6178c3978f28812f025c81281c9016d01de14281950a9d01561668b06805300a400d836300a202841db805100360d8c01480a10cf2015403b40a183d2077c20b9161010633a202ac01b0ce200a4162834f06ca0d8c069805100aa360c01e931b0a8e105c11084d726fa0a140d080b7101e056c049819125ee156202ac0d3061a1aac00d86710cf200a4162834f06ca0d8c028829f00aa03541e0843704e20b9c20b80a106fd035608681df03e207b46628ce922c21fd45ff820e80ab1aac1e681c30cba023420b84d7056206441fb931b01aa385c02a40d58e3e0a4202ac19f0522138c07784108053014400d8363069e053404385d907e60edc1e680d301aa088c014859f0782360c14d803d0a8e0c3402a8285054d03561db80ea80ef16d4281402980a2006c1b1834f029a021c1e685d907e60edc06982c506ca143411183c1082e183414f85df029a070c1db86990cba03dc33282b109ae00a470b931b026601dc271819e80ef35d408e8077087100a66ba869907ee047406a8471005104762548261034e3a9a06ac0f7255e075c2e1849d059a2b2a043c5dd252e356422880d508bd006e028841d04fe047400d80d300a21c948fd841702864554165846f029a021a13fd0ed023b0d8400d40d788da16bc06b408b894a0f0c3fa40539eda1a747b5401b81a6014400d836d04fe43b48fd87190e4a0edc1e585552466088c81f84c500a5021e1fb819080a7360c1ff829f001a13340438294803709cc028841d01a6105c00d85dd1ab217242e68053023a0ff418a829d0322020c91081a101150c5602980510036105c139841d01a617742e6829f070a0e446ac8449076a)) (q (ReplayFast.packedGroup 6 0xf2c28981610642153426982bd03f5051614d809321f2175c1e3919f0692076c15b814517a6103c93383e8828b18249ba8347028a15340a884d2821f00ec1799283021e02bc2f3401382be04ac029801306da40fc399854d027605620b0d03f17a5004e14f85d7233e46841a4870903b2076c0ee85b30c120d1c5e9854d00260e2c81981cd09a605140a8c2bd20e5004e26685b3101e406400991c7083e10cc25d833d00f701ec0a880b70b8a2a6c3c5415f861a04ac029815f07060db20afc12b078e1c242d986090965003e186850d098a08442ab85071052187c00783fe82b71e8425841598afe12720abcaf715b62bfc5719347159905561838169049a13d40d94151953e2a9c2948be68297114c35187b9103d027e04f8f5080f701ec2a64141963e0b04198412f8ab6153a03dc77d00f604ba04fc09f1b8904ae0298014813f03747134053813e16ec02985d90df2050408d40538b6a16fc6ac85dd0a56052c014805324c6458432b81d9233219ca029c5bf029616d46ac852b0722374c04f812b083a105c041805282970f1c0f4835080a7027c1fe85bf00520c3c24784bb00a6053409685e080a73cfc7a68f6d1b663aec7b480530b2104ae14f805106a20c3c247803b029604ac0d0414b8bc2022c0a683f7240d027e2dd809f02831004014409f813e17641d0409f861e050455a85610b7616fc1a883070226052c01d8d83053617840a68675240e14e404f93750809052e2dd9040828f195c0aa832d003217820a0c5bb06a2356494b814124c61c0c2df85610cae0e4426a80870a5605340a392e3229a00042a884590e2e14d40cc8f4c828f050438185bf24c60e442b084d50caa2ce4971914d0e4e00040a1c583083d05061878553252e35640e0852b053d04e64c28977135a259449e868103fd04ce59c83ff00fa05f2094c5d9093104866e983a3088504764fa833a823716d41d640918122136208bc4b91a19041e21090b6816f14a405b40f180221c12072c34f059d038637e932281ab1a4c14740a18b720da204fc40d055d02460f181eb02ad01ee07280e11b0100960b281671b11005600a802500520d6c8518724804b005458e8015013e42bc06a8025102e01ec14d80b5061e04ec0948b39021e07043c4814d1d623cec7a190090af901ee04f90af01aa009440b8015061e01ec33986171ab21bf4955407b853e42bc109828721860534048402581aa027c8578015004a0a6c05a830f060e000409d81291672043c0e082df0f12031c387814d0ed600b43b64025802a027c109830f060e04e414f85cd004a151403d81ca804b027c00a8d0901aa0c3c14f837101e22ce409c821303164a5c01281070512028435041079a120dc4857851e804b035c14f830705c60b7c19285a9064e1a8401240d5802a027c18780d522724102068c317074e409204fc015061e04ec04f8001006e145204fc307013e0c3c00a813b025204e4099858905c644cc30e80d5053e0344144811d09fe09e206ac10f015e046c13c40d1a53a004c12a82790836064a05ed2050492028636b83ee813f00541878d591ae64104094810f037202bc0da816104f21c9204dc6bf0f0e00bc93c87590e6e048408381051f1d024688e910280eb0634850402381360a7a00ac023002a1c92012c673253a09441974015804a00546544023804a0d6c01283e10d8e0c3c9b78367013e04f418380d105ba0f7c0ed805d0dc601d419782330bba008c247831907ee481c20b84d70141008e643832f00460c64048841709ae0522048c41f09b6160a03dc2e105c6051a012c029004a0c3a01bd0ed018d009601b807500520c1c089807b05c60b7c06a80bd022e00fc81f8147029a000479c8eb11e8a02447a08dab17a62f942a6869d0c22009412e8061090606040d3411781aa00dc014814100ea00dc03d80d5017a00a418382e30226051c09e8142817b00a418382e3026e2ce439280bd0281035603a802900f600dc08b856305060d0c0a5814d0002035488e803f0e4a43b44f980c7046e144206ac0370296053408b834300ea158c141848500f6035424792068297045c014830700f60b8c08980d5027a051e1d386a081ab00a401b80d50e49045e014807b006e1c942ec90ed08f102f62ec8527089901ee01b802900f6045c05e814d00023ac47a28dab22061c942cb802516721a64118848f079e3d0205ec029006e02f488e8087007e0c1c08980c521da116a05ec117006e00a418387190179050e0b79102822f01ec01b8029026e2ce408b8141829a440a08bc0370e4a00a401b811680f701d40148037102e04dc59c82150282053433a85530d5e1aac03d83c90a5d050601b8817026e085459c80750052045c2a98182822f070c03dc7190ce5017602e91bb23be1b3c36b85cd00f5026688e841e806f01d401b870d005235646b9830f060e044c04c809f027a034408b866f2081045e194823a81a341046ac811305de45a414d80952332177204ccd59252e021404c8279078213d42214099810a42c41e0815e806f026401b40a189a62f94156854c813300a40a0807500520c3c59c81370442123c88e80c5007e1a64183811304ae1a1435c86cd01320a7c05080d112da3ac47a28dfd1e8200ac25140d1822e116a050c22512420b4c24080a90a5238f204ccb39026e00fc8b4829b0cde) (ReplayFast.packedGroup 6 0x382c34b81a6804711dc53986bd1411007609c803112660f6449240198002153c03d400f9b9e38fc06e8f6c801b01440028001053a0a6417e82f1008200342f690f907f61782006c0510b76003400282ff05fa0ed41d48051053a17ec007837500da1112007c5d70aaa0f2c2ed855105da1a34080400d800a0bfc17e84c6800b003c00c8023001e00642ec86a90d5a0014006845d07e60802006c019000a0f3400786ad0d52176c2974005801e0064011801d000a00340998019003a1ecc2ed814d000a003c24a86ad0d521ac431d844d035a079c1e48007032e321466e8cf1223e4bf42908c68801b003c3228018800b00741b28019003a003c2ed80510ed20bd4322863b1b060ffc0068039253a42d4002401d801e00642ec801d0b6a117200ec019001e008c00c801d26de003c35686a90bb60534303852e803b003c00c86410032003c00e80238bb218ec050401d8032176c028800f0bb2008c2aa86450a2e48cc00e40238bb601441b682f50c8a118400ecd830de60ffa00cc01d0032003c6ae85bf003a003c00c8d59252e14ac0278023053e00ec2ee82fb0222357420085c91ba601cc0a38087029a014c0988055009a065c0bd8cdc80ab14640844053801e0064039801d1aba10046ac92970a56013c0118dd3053e00ec17d8147010e05341c88ca3067e063a027cd83053d008e00e8019001e35742ee85c91ab24a5c2958dd3053e02940248108803b003c31e848f00324a5c6e983910bba14ac0298257003a1da425e82fb027a04ec096867b0222178404583f72156015200ec05325a2003c31e8019252e14ac14f80a50bba17241c88dd30c86008c1fc84b907fa4dec04b804f215648842b7856d03420a140ed86c701160df426d801c809f003c31e8019252e14ac14f80230972374c1fe80970bba4dec039830500a64b442e483910c86013c68b91a90e1a10746e9929704f2105c11984f509b2019c231404f83420a1400a808b06fa0fdc1778f6b207e0522011c00f0c7a006494b852b053e008c9108285034242ac039830500a64b4412b85dd0b920e446e98643091e013c03f808b0bc20df4177903f04ea017c4af80650c69017e4af865e809f003c31e8019252e14ac14f802324420a140d090ab014a0124039830500a64b4412b85dd1ba6190c20f8279012a1b1c027805d23121c7402b404f891e0954212903f0125008e261800f0c7a006494b852b053e02940248073060a014c96882570c86123c28680750e1a013c03b80af016a06f404c805f09fe0b8408a866301720ef420483f70a5a008c3a3850107a20e4c0b282251242285437680e88133003c31e8019252e14ac14f805300e60c1405280490c8601d43868077037a06dc28692d104ae17742e48dd3091e107c13c84f50af613ac874852d004614043a5827b07a20e4c112892101c603045044077853e00641c88dd3252e01cc0d0828500ee025403f82788127257c0498634812b13d40d98121230e0952049c4590a6901d668b83df0a9e07642e54073803201440398d83208101ce00782f5060200640288391091e12e41fe86430c7a4a5c6e985dd0a56044414f809700a6095c1b0835b04e6105c224807324420ebc4af850f00ca0432039c5dd26f6020c04d896d016e3daa029c019001e190c392403189d200c44bf4019801e006402985bd0b76182c30486470d2a077c19a8575032e01a2029c00f0b661b2a011c27d240d00662de800f0602003c33b85b30c1618241f481f30c3218f41e383cd0796079c0ef836d254e006403a81b1014a1b7200cc06703ce0f1c2a98507002a34946538cf104b20eca00ac0b715362a8428d8a98801f014c00785db0029003e09585bd001e04ac0298001254e01f40398019060e0c3c0898405026e008c36d81970a79008e03e804d0046027200cc00f000201cc03e817502e605b4186801907e20b9437b829e8033003c0008173061a05d4039807d0256126c95385b3083a18241f482e9003e0efc0c68018806325d44cd89a3268e262a00cc829098e01b42ab83770aa63d42009c1410575003e09585bd0256003c9b9870700260c1c187911d02d2107c2d9860909ea4062009c12b001e15d40ee81db0e0e453495390ab00a60db4009829f21f20a142d9914f0c0a0fa2009c5d721564a9c1b685550aea077c0ed93730e0e16cc304810107d21a34302849f06e202ac04c400f825616f400783070256014c00c830f060e044c0098137167216cc305860902a9004e18783070226175c2d9860b0c120fa40aa861f0312105c13180a717a5003e095800f00260a6c12d82ec8027004c007812b053e0a3401882f3026e04c49c38b39086900c6186801985ce0bb2009c12b0b7a003c09585d700a6004c2aa85b30c16182407640138bae0db48cf81d9085d003e095801309360d841a6800f003205c401d813702d604c41ff855303ea0c6c07a8d25030e1cd200cc30d0f1e0064106868280330684177861f0c3a0402007c013069a0d8414f800f026e04c42a98b39083e40641c58030801f04ac24d85d700a642d43c79155038e003c0a780190aa61804353809e803304ac186829f098a153c00c901920b216cc814833c80330a7c1c590330a164a7436286d1003206ca009c12b0b7a04ac2eb805302be0bcc009829b021e45a41428095012643e40a2836d0afe))) (q (q (ReplayFast.packedGroup 6 0x42ac2dc80a504e6095c327801101b60c3417282e906d24e3428680510bb20fe420b83af224e1b8c01d8191009a14d47818f491b5a3acc7a9804b003d013602684e900e23d242678f4e8077193c008805500a6016401d89c3148a1bc4501405988ea282416189e480ab034c2298a6f01e61fda029c011009a13a402a803b15462fa40298b7880ab11d459182c317050136008804d08ea00ec54a8bdf16de014e101924e809b2a045b092511769010610e91588077193c00881ba8073193c0088b2880630044028402b8bf2042a014c36b01b1008e2a784c0803f165c94a401b89e614a45974019802a153c2f2401385b61412007c1730001003600283b7001616fc005800d001e00640078005076a0e741d4801b082e00341c88013053a0a641c28d591aba00a408b83fd012208240cd401b800a004c006801e8027002c009800f001a00669688d5c8027003c00282f906060ea40098417001a0e4414e82991ab24a5c6ae83fd0122257c18e83fb01a1004e00c800f002600341c880050752002c14e877300460174292895e803300141da83a9001e004c006800b04ae0a746ae8391091e1dcc2b480390151003e009800d0016095c002829d00360e4420b800f003200ac042817d04d24474235936107ed00ae00283b5073a0ea414e800b04ae004c00d8417001e006400683850052020c0cc81d1083a116488e83ab09d2067a00ccebb1c0a3db479f8f5f0b2e00ac11787590e424ab420e8db2801f004c00d800f00164b44099400f800a0ea400580130036105c0068019001e008c02e828112bd003e00c800d00360014005841700520fe412b829d006219a420e8eff1b9e3fb40078047209900c600283b5073a0ea4009800d00160e143bc891f023e01e402e85330d0202a41c986e702950066006801b000a004c20b83a9072200c40418019075e257a00cc00d003600140058013082e00a41c8803103a2020c6e992971ab20ed41ce83a905320e1402e845f072a01bc0f281dd05220cf42b780190a1a067c274874f01de0b545b886eb142500c67d780050752002c12b82991e5a3b5c7d48597045a1d443b38227054225b44af8417075d006e00d800d000a007e14e8391073d006e009800d0016001414e8299003602140be90b104d209e420f8127026a016c00f83910145006e00283a900260034005829d003600c419580230073017481f895e8063006c00283a900260034005829d0062008c02e8669123d00c61c887728037002c12b801b1fca04fc2498ff8803700141da839d0752004c006800b053a0a641c28031003643a402e806f015212ac7164031800a0ed41d4800b04ae0a7428085690cd202a402e891e805335641c8844880470e4c241892080370324312891e802700340098004803308cc03383fd0856054c02c835480270ea417f801a801b16f4005c005076e0034002829d0016000420e80130b7616d430783911ab20e7c0a6824708bd004e005800100264a9c39240138016106c002800100fa107400682990e4a175c2d9860b0c120da40c28013003218f4034401980d204dc30d81d4802700040c2836904a6065c0c481f30be606ac8008125076a0c2c0ea81270aa618041578183163e11ec2bc833080170034002800b07ce004c2dd829922c207743818ab500320acc0a680c70722077c971829d1ba608ec26a866d073e44740c8845901de276a00cc5bb0bba374c19b819c8017008c00985b50b76003400285dd0b9235642e38dd307220a7414c838507520e741da8019005206740058b35220d00a615a814d1d7636cc7028f07005608ac8258a42801708cc06b819d00ce0424014800b229e0a8422f81eb00420bdc184802501ed00a60ce814705ee0b842f0914f029a010c75d8db31eda11649354023802616ec00680c7003a0e4406b83f6803b087c13286c08027001414c800d00460ed41ce801307ce0a741c28725003a00641768575102e076c9004013801a001414c8013003b05f409b87250266175c2d98609003a05a2009c0050532003401183a9001a001414e8012804700dc06385d70b66182400ec369003a196c0ce401d803a067481281eb2401007696990c6803313b449a8953128625140fe85330d02008a009c0010b1e13b40b08816801b00141da80050032003417f801c801b001417f85b307d21824305800d0bae001400c829d05320bf42dd92a706660e141d4834d05e206748008013005210742f540298aa61e3c85a814f00d21794831801480274a9c0838013083a34bc84340138b7616cc953815d1aea1e3c8aa859b082e131482c850d025e192400980cb0b16487c19892b307ae1e643ce8781101a1cb43358029163e02ec018820701be039a018cda91b36361411a882e80534a6c014896b248a2672014c47309ca262a009c0130b1600a2009c0130952018a00cc5db003100a6391815b1565007601483c703d100661d886b300510036002800d07520bfc014400d8b76175c2ed800d000a0ccc14e8299070a17ec1e58555076a16cc30586090202105c1f480ed085a19f4140860d0c3200649b985752112143488e81f703b607742b890f920b208cc00e8157004600c42748653047100c65278ad50dd62bca011c94507b2254a00ec0011aea0064844801d058e032c01183d507b21e643b2826d04de018406f8a07138e) (ReplayFast.packedGroup 6 0x1ee21485b5089e1312023c0771bae000c6168e72801701e422a80771bae016c73780031ce6105c738841d1b0e011c88d848f007a143494f83dd0016133c30884030f5e1f24244848b09ee040c83285cf055d01e603b8dd70006343c739406ba71a4ddc9be400380b639bc03b8dd7087610746c18e7907ba361c20b848f253e39c4005804708ae133c308840300d61ebc3a887c90916000c2b58e4880ef0294021405b9c920fe472e805b1b0e01dc0e98c68807f1ab401f407784ce09ac72440758b4a13d2037c11d0d3501a631f801a80cf045c3588d58809b0c7c193827880133b7c00484e709e22e5201bc04d06d1007600d8d828003095c327800106660072003c007006d00e6003803880c3001c0f7405d800e08ea02ac00707d5014e0038426809b001c0f94049800e06b2022c007021100fe003808c806b087410d870c805f004402940298c861582007c0070d6231743928dd300c1001e007804b0092105c02e800703da1b6c1e683c7083a16fc27e84dd12bd003e0f881df00aa0032003c00f19ea001c62b804d19b601240f683c903be079c1e382ff19ba06c420e8c0502f2058c29a86451b06001c0f381df001e33d402481b118ae013466d82f519ae04146428067186202fc037808910a20812007cc85000e315c2cb8029001e0f8a014c049083a0c6a007c02f19d9001e642800f009a336c0038c310092019c01a867719ea165c20e8c0519d201140144035809a336c01a803f04ee301201fc0071862013466d8067008a0c0467a8597005233a201ac049007e013466d81ed07961b6c1e3841706da137417e8301026e04c401a8068809b013403a8333251501d6199804900ce0f241e583c7009a065c03a841d180a14640b389cb139e1904189838919ae0be466e4075866601240338233083a09e2026c3330092019c119841d04f21464026406f80de315a024c0770092029403a4077800e01d607e800c80e7004432789da80df069466e406d82c60b22035c7110f8e100c211848880cb0a943e6875b06e500be3ab87f30eb200bc30882d100c9017e008805e80571ac4015405f8d86015e04087008087016400640398b6a0fb201bc3b70bb2003432780f1016602c4050849100362d7a019c0cd0485002e025800b00a239ec0198e8d1ca6166400680db0102362c0b3806a8067394c73382670065002e20b8e8f0016362c72980471d2e1ad473340339b16002e7298081001610747468e6704ea395c0d487510eba095c0198ddd0536396c15185b708363a3a019c41d1d1a111c74b402981be4a5200bcb290c9e1192003c29d000e005c02580a5011e017a007c2570636003c0cb4017802e193c01480330d9a44a201ac6d507920f1c66e817b01c20ffa014c131002f005c01481f103be0152014c029002e012c00386d507921b341e683c7029a000467a8033038206fc6788cdd0d72129c18d813b0e2500ce02583cd078e005c0a686df22d24dd41ac40298d9a4e2200bc5bf00961b7c0f886cd03be0f341e380170102021420c902f0b2611bc4b68034802f13f40064007806e0f2c1e380170c9e001c33b836c800f005c040864f01b600dc03380a504c602cc3b48007018600cc2ce87590e424c2c605804d0606019c1e483c7148619040bd8c0e802f00dc1e582fb00ce0f341e380290cee005c13185190b76053466d8cd7180a0c4c0b389ca802f00a433b80370836010c36f81f1079a0f1c0cb92e308de16ec0a6801719d100a601b80a50072106c2c98301032e1b340ef902f005201a2021c037000100e601b83010d9a077c1318519007212fc94f85730a2900e60338233079a0f1c28c8169029a12da01bc301014a095c0148067046607b436681df04f216fc20d84d9205e1612014c48f097e082a00fc587001a00442ee401b8056016414e80eb0056016405680b1053a007c14d80c52276193c00285d9244a0204008931b258e006c12b85b9014209e4155805704aa47b40218029044a0e4c169847f0a523fec6e680cf1df900a604080db00723ac48268daa80370204963801100de01b401b938118363cfc00d8fac803f00b42ec92250102193c0088051082e13f4963801f0052113425685a506da4c2434740298b1200a438c406d8c9e004487684b4805700ac03986b70d5e01b2039c23300ce1aac357801104e614bc338872a80db08cc03386ab024601b4226405798da499c02b406d849e1852015c6ab0d5e01cc01585d90236020400884fd0a5d00ae039806d0d5e14ec35580810bb2004407d84fd05d60a6c29781ad224219c40154073810201c499b406d810201b413c806d00df00442d1862b0b824a2c094406d8d561abc35b806f052600c425d806d089901c627e801e80df020427e406d849e127a029c053183501963088c0280c70cf42a740618b92042202fc051060d0176327800c80b702040064005835e0eec00240598c9e45d400080fa80ab193c00080fe80a7193c00887c30682466a026c3c70796205a025c011001900ee327801117a6134c15f8be4803f03ec01d801f04e60a6c9638011015a014402784172612112a01dc2fd003f0d8c07d82730b72007c00880b30162014414d84171b0644848ea92c726120e5c01d844d2592046431982eb0c3a078201dc0110bba0e442e48a590c65007e8b8821d0b560e5c05990750082)) (q (ReplayFast.packedGroup 5 0x19dc0028725000a000433b808100220d2c1ad8007082e0024963870d1ab2017426c8630800f00c400040058d5a1aa431d804908990006040805700220004005824f000a17641db8039001e004c18783070226001c38c90ed002a45e407c825f073500563278014801f1b1c2d080370059000600880431ba60e4410b808122e2003c8ea85dd0b92142402f92c7016602c4925864f0012005c000802316bd005e00485dd0b9235646e9801f008a1704386827900ba1d2420f876909b20c1403a8630801f002400c800f001200441c88081061e447420f85a30102005a00cc011072202042dc8017835e4754031400f8096003a00ac01b2569004e354803e80171abc35885d9004e0044040802b0d6e002c2038007800e0162005c057009d0026004804b0d8e1c0c37e800d006a1c940058081008203ec96385ab053a136c0a1911d00ce01c4187400ba71a0032004d1270019000e02c80019b060034056841d258e004420b803d000201c40048003025a112c1dc9309090e43b402f8c82801300448e591d10e49000e006841d000201c402d80ad008e475432780110016000c3e18c1b0012004c1e28be4802710742da86710cf2320c02a8053067a0062004c00b001a10740008071015a011c8ea80090b6a19c433c805500a60cf42a784c48007003402f80028013004438c90ed0c95000e006841d000201c402d8011000643b401d81908007003400080110b6a19c433c805500b9000600680ad008e107496391d50c9e0044005803d249600242df91d1002e3c04010832301ca02f400080130006005479f806d1b7500563e1837b08b1004e88e80130039000692580ad23aa00bc000817b0052009488e82f7002600547e640298c9e004403989df135e0b2438d89d8802f011c006864f249600248e88b77047a16fc20e91d50022002c00b802f000201bc38a8ac100520c3c1db8431018100a68e8864f00de2ddc88e850700d200540604017801200a411e800d23a216fc023841d23aa00440058017223a141c034801d802a3eb476d8f431b7a099c60d4017801a011c008800b083a000c18783b7052e067426280c70a9e306c27b8fab1dae01947d74009801a02b420e92c70022105c00490ed2612112c14e830e8013016c00680ad083a00f413c801700120b74122804d08960c2a00bc00d0142004400e8d588013492c8ea864f0022163406a80330ce601841c281f7043a00242698be5002e178c9a8405b801a02b420b803d0779011e059800c8017003420b80f12701000e73a805b1cde01dc6eb80031ce6002c023806b00f210a420b9215223600f4215807b0096177465480171cb9) (ReplayFast.packedGroup 0 0x680010022014400180010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30022 : (runProg 6 (evenMask 217) (s30022,get4 s30022 0) p30022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h81 h82 h86 h88 h90 h100 h102 h104 h105 h108 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4998,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R (R Z2882 u52 52) u54 54),(R Z6949 u88 88),(R (R Z2882 u52 52) u54 54),(R (R Z2882 u52 52) u54 54)⟩⟩,⟨⟨(R u100 Z185 100),Z4168,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1045 u22 22),Z5166,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z2045 38),(R Z6172 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3128 63),(R Z7121 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4684,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),Z5431,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2319,(R Z6422 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3295 127),(R Z7308 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4855,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1497,Z5729,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6727,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,(R Z7590 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z5034,Z810,Z810⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R Z2961 u105 105),Z6984,(R Z2961 u105 105),(R Z2961 u105 105)⟩⟩,⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨Z2145,(R (R Z6208 u82 82) u104 104),Z2145,Z2145⟩,⟨Z3200,(R Z7176 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z484 u26 26),Z4738,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1375,Z5485,Z1375,Z1375⟩,⟨(R u38 Z2359 38),(R Z6510 u105 105),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3357,(R Z7370 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z677,Z4892,Z677,Z677⟩,⟨(R u90 Z1533 90),Z5750,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6775,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3620,(R Z7646 u105 105),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4020,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z949,Z5053,Z949,Z949⟩,⟨(R u38 Z1931 38),(R Z6076 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u90 Z3004 90),(R Z7023 u105 105),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4484,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1190,Z5244,Z1190,Z1190⟩,⟨(R (R Z2183 u105 105) u108 108),Z6260,(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨(R u63 Z3240 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨Z1411,Z5604,Z1411,Z1411⟩,⟨Z2386,Z6570,Z2386,Z2386⟩,⟨Z3456,(R (R Z7506 u88 88) u105 105),Z3456,Z3456⟩⟩,⟨⟨Z715,Z4917,Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5839,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2695 u114 114) 116),Z6831,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3684,Z7697,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,⟨Z976,Z5098,Z976,Z976⟩,⟨Z2001,Z6126,Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z7085 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z369,Z4551,Z369,Z369⟩,⟨(R u90 Z1264 90),Z5289,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2245 44),(R Z6364 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3263 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z579,Z4809,Z579,Z579⟩,⟨(R u90 Z1434 90),Z5681,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6630 u104 104) u105 105),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3501,(R Z7538 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z746 79),Z4954,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),Z5863,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2814 63),(R Z6904 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,(R (R Z7748 u104 104) u105 105),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z5004,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1796 100),Z5980,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u118 (R u116 Z2886 116) 118),(R Z6955 u88 88),(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩⟩,⟨⟨Z194,Z4184,Z194,Z194⟩,⟨(R u86 Z1052 86),Z5173,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2104,(R Z6184 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3153 127),(R Z7131 u105 105),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4700,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1337 90),Z5443,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2345,Z6458,Z2345,Z2345⟩,⟨(R u127 Z3299 127),(R Z7316 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4876,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5734,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6741 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5039,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6030,Z1911,Z1911⟩,⟨(R Z2987 u26 26),Z6992,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u38 Z262 38),Z4360,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1142,Z5209,Z1142,Z1142⟩,⟨(R u44 Z2149 44),(R Z6220 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u118 Z3208 118),(R Z7184 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u90 Z491 90),Z4744,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1383,Z5495,Z1383,Z1383⟩,⟨(R u38 Z2363 38),Z6536,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3393,(R Z7410 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5819,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2633 113),(R Z6793 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R Z7660 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,Z5058,Z960,Z960⟩,⟨(R u38 Z1939 38),Z6088,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3018,(R Z7041 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4500,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1200,Z5254,Z1200,Z1200⟩,⟨(R Z2187 u105 105),(R Z6270 u105 105),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨(R u127 Z3250 127),(R Z7219 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4777,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1421 90),Z5632,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2395 u102 102),Z6586,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3463,(R Z7513 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z720,Z4922,Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5847,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6847,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3703,Z7708,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4107,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z984,Z5125,Z984,Z984⟩,⟨(R Z2024 u104 104),Z6134,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u44 Z3087 44),Z7097,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z375,Z4636,Z375,Z375⟩,⟨(R u90 Z1271 90),Z5295,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2252 44),(R (R Z6374 u88 88) u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3267 63),(R Z7249 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨Z1438,Z5690,Z1438,Z1438⟩,⟨(R u44 Z2465 44),(R Z6652 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3519,(R (R (R Z7546 u88 88) u104 104) u105 105),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z750 79),Z4960,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,Z5872,Z1659,Z1659⟩,⟨(R u127 Z2834 127),(R Z6908 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,(R Z7758 u105 105),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z5008,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1800 100),Z5990,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2920 49),Z6962,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z218,Z4212,Z218,Z218⟩,⟨Z1063,Z5177,Z1063,Z1063⟩,⟨(R u44 Z2137 44),(R Z6192 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3164 127),(R Z7145 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z6468 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3318,Z7335,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4881,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5739,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6752 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3604,(R Z7622 u105 105),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5044,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1919 u102 102),(R Z6046 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2991 u26 26),Z6997,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u86 Z285 86),Z4440,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1168,Z5216,Z1168,Z1168⟩,⟨Z2153,(R Z6238 u88 88),Z2153,Z2153⟩,⟨(R u118 Z3220 118),(R (R Z7203 u82 82) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u90 Z497 90),Z4749,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,Z5504,Z1393,Z1393⟩,⟨Z2367,(R Z6544 u104 104),Z2367,Z2367⟩,⟨Z3412,(R Z7490 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z696,Z4906,Z696,Z696⟩,⟨(R u86 Z1541 86),Z5825,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u116 Z2678 116),(R Z6798 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3649,(R Z7674 u105 105),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z966 u81 81),Z5068,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6106,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z3045 127),(R (R Z7047 u82 82) u105 105),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4524,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1204 u22 22),Z5260,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2193 44),Z6292,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3254 127),(R Z7228 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4782,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,Z5648,Z1425,Z1425⟩,⟨(R Z2399 u102 102),(R Z6602 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3488,(R Z7518 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),Z4929,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1617,Z5853,Z1617,Z1617⟩,⟨(R u113 Z2739 113),(R Z6873 u105 105),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3726,(R Z7719 u105 105),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4116,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z996 u52 52),Z5136,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2029,(R Z6142 u104 104),Z2029,Z2029⟩,⟨(R u116 Z3106 116),Z7109,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z379,Z4652,Z379,Z379⟩,⟨(R u90 Z1315 90),Z5301,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2261 44),(R Z6386 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3271 63),(R Z7257 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z603,Z4838,Z603,Z603⟩,⟨Z1454,Z5699,Z1454,Z1454⟩,⟨(R Z2503 u108 108),(R Z6672 u105 105),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3536,(R Z7563 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),Z4980,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5891,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6913 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,(R (R Z7797 u104 104) u105 105),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z5029,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1848 100),Z6000,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2943 113),(R Z6975 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5183,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2141,(R Z6200 u82 82),Z2141,Z2141⟩,⟨Z3177,(R Z7159 u105 105),Z3177,Z3177⟩⟩,⟨⟨(R Z455 u105 105),Z4732,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1366,Z5461,Z1366,Z1366⟩,⟨Z2355,Z6490,Z2355,Z2355⟩,⟨Z3327,Z7354,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4887,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1528 86),Z5746,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2551 49),(R Z6760 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,Z7639,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨(R u38 Z1925 38),Z6064,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2997,Z7012,Z2997,Z2997⟩⟩,⟨⟨Z300,Z4460,Z300,Z300⟩,⟨(R Z1180 u88 88),Z5236,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2179,Z6248,Z2179,Z2179⟩,⟨Z3226,(R (R Z7207 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u90 Z502 90),Z4757,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1401,Z5587,Z1401,Z1401⟩,⟨Z2378,Z6554,Z2378,Z2378⟩,⟨Z3420,(R Z7501 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z708,Z4913,Z708,Z708⟩,⟨(R u90 Z1545 90),Z5833,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6819,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3675,(R Z7690 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z971,Z5090,Z971,Z971⟩,⟨Z1989,Z6118,Z1989,Z1989⟩,⟨(R u127 Z3056 127),(R Z7075 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4536,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,Z5265,Z1248,Z1248⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z6352 u88 88),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨(R u127 Z3258 127),(R (R Z7232 u82 82) u105 105),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1430,Z5659,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6614,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,(R (R Z7525 u88 88) u105 105),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z742 79),Z4933,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5858,Z1629,Z1629⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6890,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3738,Z7740,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z179,Z4144,Z179,Z179⟩,⟨(R (R Z1017 u82 82) u88 88),Z5144,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2038,Z6154,Z2038,Z2038⟩,⟨(R u116 Z3115 116),Z7114,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z401 u104 104),Z4668,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1321 90),Z5307,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u127 Z3291 127),(R Z7271 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4848,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1490,Z5705,Z1490,Z1490⟩,⟨(R u49 Z2510 49),(R Z6717 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3557,(R Z7572 u105 105),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),Z4989,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨Z2855,Z6922,Z2855,Z2855⟩,⟨Z3828,(R (R Z7822 u104 104) u105 105),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4999,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),Z5970,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2883 u54 54),(R Z6951 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u100 Z186 100),Z4172,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1046 u22 22),Z5169,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2046 38),(R Z6174 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3140 63),(R Z7122 u105 105),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4688,Z406,Z406⟩,⟨(R u90 Z1333 90),Z5432,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2342 u105 105),(R Z6428 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u127 Z3296 127),(R Z7309 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨Z1499,Z5730,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6731 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,(R Z7591 u105 105),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5035,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),Z6016,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,(R Z6985 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z244,Z4344,Z244,Z244⟩,⟨Z1130,Z5190,Z1130,Z1130⟩,⟨Z2146,(R (R Z6210 u82 82) u105 105),Z2146,Z2146⟩,⟨(R Z3201 u54 54),(R Z7177 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z485 u26 26),Z4739,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1376,Z5486,Z1376,Z1376⟩,⟨Z2360,(R Z6512 u105 105),Z2360,Z2360⟩,⟨Z3370,(R Z7382 u104 104),Z3370,Z3370⟩⟩,⟨⟨Z679,Z4893,Z679,Z679⟩,⟨(R u86 Z1534 86),Z5751,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6778,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3632,Z7648,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,⟨Z950,Z5054,Z950,Z950⟩,⟨(R u38 Z1933 38),(R Z6078 u105 105),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u90 Z3007 90),(R Z7026 u105 105),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z317 15),Z4488,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1191,Z5245,Z1191,Z1191⟩,⟨(R (R Z2184 u105 105) u108 108),Z6262,(R (R Z2184 u105 105) u108 108),(R (R Z2184 u105 105) u108 108)⟩,⟨(R u63 Z3247 63),(R Z7215 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4772,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,Z5605,Z1412,Z1412⟩,⟨Z2387,Z6572,Z2387,Z2387⟩,⟨Z3458,(R Z7508 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z716,Z4918,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5840,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R Z6832 u104 104),Z2700,Z2700⟩,⟨Z3686,(R Z7699 u105 105),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z162,Z4100,Z162,Z162⟩,⟨Z978,Z5099,Z978,Z978⟩,⟨Z2002,Z6128,Z2002,Z2002⟩,⟨Z3068,(R (R Z7088 u88 88) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z370,Z4552,Z370,Z370⟩,⟨(R u90 Z1265 90),Z5290,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2246 44),(R Z6368 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3264,(R Z7244 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u44 Z580 44),Z4810,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1435 90),Z5685,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6632 u104 104) u105 105),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3505,(R (R Z7539 u88 88) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z4955,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,Z5865,Z1655,Z1655⟩,⟨(R u63 Z2815 63),(R Z6905 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,(R Z7750 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z5005,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),Z5982,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u116 Z2896 116) 118),(R Z6958 u88 88),(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4188,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z5174,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,(R Z6186 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4704,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5447,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2347 u105 105),Z6460,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3300 127),Z7331,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4877,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z5735,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6747,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,(R Z7606 u105 105),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5040,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1913,(R Z6034 u82 82),Z1913,Z1913⟩,⟨(R Z2988 u26 26),Z6993,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z268 u22 22),Z4364,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1153,Z5210,Z1153,Z1153⟩,⟨(R u44 Z2150 44),(R Z6230 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u118 Z3211 118),(R (R Z7188 u82 82) u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z492,Z4745,Z492,Z492⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨Z2364,Z6538,Z2364,Z2364⟩,⟨Z3395,Z7423,Z3395,Z3395⟩⟩,⟨⟨Z693,Z4902,Z693,Z693⟩,⟨(R u90 Z1538 90),Z5820,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2634 113),(R Z6794 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R (R Z7667 u104 104) u105 105),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,Z5061,Z961,Z961⟩,⟨(R u38 Z1942 38),Z6098,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3024 63),(R Z7042 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4504,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1201,Z5255,Z1201,Z1201⟩,⟨(R Z2188 u108 108),(R Z6272 u105 105),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4778,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1422 90),Z5634,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2396 u102 102),Z6588,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3464,(R Z7514 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z721,Z4924,Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5848,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6856 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3704,(R (R Z7712 u104 104) u105 105),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4108,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z987,Z5131,Z987,Z987⟩,⟨(R Z2025 u104 104),Z6136,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3093 u52 52),(R Z7100 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z376,Z4640,Z376,Z376⟩,⟨Z1277,Z5296,Z1277,Z1277⟩,⟨(R u44 Z2254 44),(R (R Z6376 u88 88) u104 104),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3268 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z594,Z4834,Z594,Z594⟩,⟨Z1439,Z5691,Z1439,Z1439⟩,⟨Z2478,(R Z6658 u105 105),Z2478,Z2478⟩,⟨Z3521,(R (R Z7548 u88 88) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),Z4962,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5879,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6909 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7765,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z5009,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1801 100),Z5992,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2921 49),Z6970,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,Z5179,Z1064,Z1064⟩,⟨(R u44 Z2138 44),(R Z6194 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3165 127),(R Z7146 u105 105),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4720,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5457,Z1343,Z1343⟩,⟨Z2351,(R Z6470 u105 105),Z2351,Z2351⟩,⟨Z3323,(R Z7336 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),Z4883,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5740,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6753 u82 82),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨(R Z1920 u102 102),Z6050,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2992,(R Z7002 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z287 86),Z4444,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1176 u88 88),Z5218,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R Z6240 u88 88),Z2154,Z2154⟩,⟨(R u118 Z3221 118),(R (R Z7204 u82 82) u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z498,Z4750,Z498,Z498⟩,⟨Z1394,Z5505,Z1394,Z1394⟩,⟨(R u38 Z2368 38),(R Z6545 u105 105),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3413,(R Z7491 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z697,Z4908,Z697,Z697⟩,⟨Z1542,Z5826,Z1542,Z1542⟩,⟨(R u116 (R u100 Z2679 100) 116),(R (R Z6799 u88 88) u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3661,(R Z7677 u105 105),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z967 u81 81),Z5069,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6108,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u127 Z3049 127),(R Z7052 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4527,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),Z5261,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2197 44),Z6310,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3255 127),(R Z7229 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4783,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1426,Z5650,Z1426,Z1426⟩,⟨(R Z2400 u102 102),(R Z6604 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3489,(R Z7521 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z4930,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1621,Z5854,Z1621,Z1621⟩,⟨(R u113 Z2743 113),(R Z6884 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,(R Z7722 u105 105),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4120,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u116 Z1005 116),Z5140,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z2032 38),(R Z6144 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u116 Z3108 116),Z7110,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z380,Z4656,Z380,Z380⟩,⟨(R u90 Z1317 90),Z5302,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6388 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3272 63),(R (R Z7259 u82 82) u105 105),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z605,Z4842,Z605,Z605⟩,⟨Z1464,Z5700,Z1464,Z1464⟩,⟨(R Z2504 u104 104),Z6698,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3547,Z7568,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z755 79),Z4984,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5931 u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),(R Z6916 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3823,(R Z7799 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z5030,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6002 u104 104),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2947 113),Z6981,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5186,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2142,(R Z6202 u82 82),Z2142,Z2142⟩,⟨Z3184,(R Z7162 u105 105),Z3184,Z3184⟩⟩,⟨⟨Z459,Z4733,Z459,Z459⟩,⟨Z1367,Z5462,Z1367,Z1367⟩,⟨(R u38 Z2356 38),Z6494,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3335,(R Z7355 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z660 79),Z4889,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,Z5747,Z1530,Z1530⟩,⟨(R u49 Z2606 49),(R Z6765 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3617,Z7643,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,Z5050,Z940,Z940⟩,⟨(R u38 Z1926 38),Z6069,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u90 Z2998 90),(R (R Z7016 u104 104) u105 105),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4464,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1187,Z5239,Z1187,Z1187⟩,⟨Z2180,Z6250,Z2180,Z2180⟩,⟨(R u63 Z3232 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4761,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1402,Z5591,Z1402,Z1402⟩,⟨Z2380,Z6556,Z2380,Z2380⟩,⟨Z3451,(R Z7502 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z711,Z4914,Z711,Z711⟩,⟨(R u86 Z1546 86),Z5835,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6822 u104 104),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3677,(R Z7691 u105 105),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,Z5091,Z972,Z972⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨(R u127 Z3057 127),Z7081,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4540,Z353,Z353⟩,⟨(R Z1259 u26 26),Z5266,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6354 u88 88),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨(R u127 Z3259 127),(R Z7234 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z562,Z4805,Z562,Z562⟩,⟨(R u90 Z1431 90),Z5660,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,(R Z7527 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z743 79),Z4934,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1630,Z5859,Z1630,Z1630⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6893,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3739,(R Z7741 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4148,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1023,Z5145,Z1023,Z1023⟩,⟨Z2039,Z6166,Z2039,Z2039⟩,⟨(R Z3120 u108 108),Z7117,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4672,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5308,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨(R u127 Z3292 127),(R (R (R Z7272 u82 82) u104 104) u105 105),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4851,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1494,Z5706,Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6719,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3560,Z7578,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z760 15),Z4991,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u36 36),(R Z5962 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2859,(R Z6925 u104 104),Z2859,Z2859⟩,⟨Z3829,(R Z7829 u104 104),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z5000,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),(R Z5974 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2884 u52 52),(R (R Z6952 u88 88) u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u100 Z187 100),Z4176,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1048 u22 22),Z5170,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,(R (R Z6178 u82 82) u88 88),Z2050,Z2050⟩,⟨(R u127 Z3151 127),Z7128,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5436,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2343 u105 105),Z6454,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u127 Z3297 127),(R Z7310 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4857,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z5731,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6734 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,Z7596,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5036,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z6026,Z1886,Z1886⟩,⟨Z2977,(R Z6986 u105 105),Z2977,Z2977⟩⟩,⟨⟨Z247,Z4348,Z247,Z247⟩,⟨Z1135,Z5191,Z1135,Z1135⟩,⟨(R u44 Z2147 44),(R (R Z6212 u82 82) u105 105),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3202 u54 54),(R Z7178 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z486,Z4740,Z486,Z486⟩,⟨Z1381,Z5487,Z1381,Z1381⟩,⟨Z2361,Z6518,Z2361,Z2361⟩,⟨Z3378,(R Z7401 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z688,Z4898,Z688,Z688⟩,⟨(R u86 Z1535 86),Z5752,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6779 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3633,Z7651,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z951,Z5055,Z951,Z951⟩,⟨(R u38 Z1935 38),(R Z6080 u105 105),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u90 Z3010 90),Z7033,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4492,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1192,Z5247,Z1192,Z1192⟩,⟨(R (R Z2185 u105 105) u108 108),(R Z6266 u104 104),(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,⟨(R u127 Z3248 127),(R Z7217 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4773,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z5606,Z1413,Z1413⟩,⟨Z2390,(R Z6574 u104 104),Z2390,Z2390⟩,⟨Z3460,(R Z7511 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z717,Z4919,Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5841,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6835,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,(R Z7705 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4104,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,Z5116,Z981,Z981⟩,⟨Z2015,Z6130,Z2015,Z2015⟩,⟨Z3071,(R Z7091 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z372,Z4624,Z372,Z372⟩,⟨(R u90 Z1267 90),Z5292,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2248 44),(R Z6370 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3265 63),(R Z7247 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4811,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1436 90),Z5686,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6638 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3510,(R Z7542 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z748 79),Z4958,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z5869,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2820 63),(R Z6906 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3760,(R Z7753 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z5006,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1798 100),Z5984,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2912,Z6959,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4204,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z5175,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,(R Z6188 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4708,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5450,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3316,Z7332,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z646 79),Z4879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z5736,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6748 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,Z7611,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z5041,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1917,Z6038,Z1917,Z1917⟩,⟨(R Z2989 u26 26),(R Z6994 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u86 Z276 86),Z4424,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1154,Z5211,Z1154,Z1154⟩,⟨(R u44 Z2151 44),(R Z6232 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u118 Z3214 118),(R (R Z7195 u82 82) u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u90 Z495 90),Z4747,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u38 Z2365 38),Z6540,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3397,(R Z7427 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z694,Z4903,Z694,Z694⟩,⟨(R u90 Z1539 90),Z5821,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2635 113),(R Z6795 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z7669 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z964 u81 81),Z5062,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z6102 u82 82),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u63 Z3025 63),(R Z7044 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4508,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1202,Z5256,Z1202,Z1202⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u127 Z3252 127),(R (R Z7221 u82 82) u105 105),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4780,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1423 90),Z5636,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2397,Z6598,Z2397,Z2397⟩,⟨Z3465,(R (R Z7515 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z722,Z4925,Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5849,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6865 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3706,(R Z7714 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,⟨(R Z992 u52 52),Z5134,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2027 u104 104),Z6138,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 Z3099 116),(R Z7101 u105 105),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z377,Z4644,Z377,Z377⟩,⟨Z1280,Z5297,Z1280,Z1280⟩,⟨(R u44 Z2255 44),(R (R Z6378 u88 88) u105 105),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3269 63),(R (R Z7251 u82 82) u105 105),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z599,Z4835,Z599,Z599⟩,⟨Z1445,Z5692,Z1445,Z1445⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6660 u105 105),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3522,(R (R Z7551 u88 88) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z752 79),Z4963,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5886 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7781 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z5010,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1817,Z5996,Z1817,Z1817⟩,⟨(R u49 Z2932 49),Z6972,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4228,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5180,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2139 44),(R Z6196 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3166 127),(R (R Z7152 u104 104) u105 105),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4724,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5458,Z1345,Z1345⟩,⟨Z2352,(R Z6472 u105 105),Z2352,Z2352⟩,⟨Z3324,Z7343,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),Z4885,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5741,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),(R Z6754 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,Z7634,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5046,Z922,Z922⟩,⟨(R Z1922 u102 102),Z6054,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2994,(R Z7009 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u86 Z290 86),Z4448,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1177 u88 88),Z5219,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,Z6242,Z2155,Z2155⟩,⟨Z3222,(R (R Z7205 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u90 Z499 90),Z4751,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1399,Z5506,Z1399,Z1399⟩,⟨Z2375,(R Z6546 u105 105),Z2375,Z2375⟩,⟨Z3417,(R (R Z7494 u88 88) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z702,Z4909,Z702,Z702⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5827,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6802 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3671,Z7688,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z969 u81 81),Z5070,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7054 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4528,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1208 u22 22),Z5262,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2198 44),Z6312,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3256 127),(R Z7230 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4800,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5655,Z1427,Z1427⟩,⟨Z2401,(R Z6606 u105 105),Z2401,Z2401⟩,⟨Z3491,(R Z7523 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),Z4931,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1627,Z5856,Z1627,Z1627⟩,⟨(R u113 Z2745 113),(R Z6887 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,Z7733,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4124,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u116 Z1006 116),Z5141,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z2033 38),(R Z6146 u105 105),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3110,(R Z7111 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z390,Z4660,Z390,Z390⟩,⟨(R u90 Z1318 90),Z5303,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6398 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3273 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z608,Z4843,Z608,Z608⟩,⟨Z1470,Z5702,Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),Z6713,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3551,Z7569,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z757 79),Z4987,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6918 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3826,(R Z7802 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z5032,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6006 u105 105),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2953 113),Z6982,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4320,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5187,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2143,(R Z6204 u82 82),Z2143,Z2143⟩,⟨Z3196,Z7169,Z3196,Z3196⟩⟩,⟨⟨Z472,Z4734,Z472,Z472⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z6496,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3352,Z7361,Z3352,Z3352⟩⟩,⟨⟨Z669,Z4890,Z669,Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5748,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2610 49),Z6767,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,Z7644,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z5051,Z941,Z941⟩,⟨(R u38 Z1928 38),Z6070,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u90 Z3001 90),(R Z7018 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4468,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1188,Z5240,Z1188,Z1188⟩,⟨Z2181,Z6254,Z2181,Z2181⟩,⟨(R u63 Z3234 63),(R (R (R Z7209 u82 82) u88 88) u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4766,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1403,Z5596,Z1403,Z1403⟩,⟨Z2381,Z6566,Z2381,Z2381⟩,⟨Z3452,(R Z7504 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z712,Z4915,Z712,Z712⟩,⟨Z1553,Z5836,Z1553,Z1553⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6825,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3680,Z7693,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,⟨Z973,Z5094,Z973,Z973⟩,⟨Z1998,Z6122,Z1998,Z1998⟩,⟨(R u127 Z3061 127),(R Z7083 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z365,Z4544,Z365,Z365⟩,⟨(R Z1260 u26 26),Z5267,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),(R Z6358 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7238 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,Z4806,Z565,Z565⟩,⟨(R u90 Z1432 90),Z5661,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6626,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R Z7530 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),Z4935,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1631,Z5860,Z1631,Z1631⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6900,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3741,(R Z7742 u105 105),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4160,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1037,Z5146,Z1037,Z1037⟩,⟨Z2040,Z6168,Z2040,Z2040⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4676,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1326 90),Z5310,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2317,Z6412,Z2317,Z2317⟩,⟨(R u127 Z3293 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4852,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1495,Z5707,Z1495,Z1495⟩,⟨(R u49 Z2512 49),Z6720,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3561,(R Z7582 u105 105),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z761 15),Z4995,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1753 100),(R Z5964 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2880 u52 52) u54 54),(R Z6947 u88 88),(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩,⟨Z3830,(R Z7839 u105 105),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z5001,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2885 u52 52) u54 54),(R (R Z6953 u88 88) u105 105),(R (R Z2885 u52 52) u54 54),(R (R Z2885 u52 52) u54 54)⟩⟩,⟨⟨Z188,Z4180,Z188,Z188⟩,⟨(R u86 Z1051 86),Z5172,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2084,(R Z6182 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3152 127),(R Z7130 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5440,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2344 u105 105),Z6456,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u127 Z3298 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4858,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5732,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6736,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,Z7597,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5038,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z6028,Z1897,Z1897⟩,⟨Z2982,Z6988,Z2982,Z2982⟩⟩,⟨⟨(R u38 Z260 38),Z4356,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨(R u44 Z2148 44),(R Z6218 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3203 u54 54),(R (R Z7181 u82 82) u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u90 Z488 90),Z4743,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1382,Z5491,Z1382,Z1382⟩,⟨(R u38 Z2362 38),Z6534,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3392,(R (R Z7404 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z689,Z4899,Z689,Z689⟩,⟨Z1536,Z5817,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R Z6786 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7656,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z952,Z5056,Z952,Z952⟩,⟨(R u38 Z1937 38),Z6086,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z3012 u114 114),(R (R Z7039 u82 82) u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u15 Z320 15),Z4496,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1199,Z5251,Z1199,Z1199⟩,⟨(R (R Z2186 u105 105) u108 108),(R Z6268 u104 104),(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,⟨(R u127 Z3249 127),(R Z7218 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4776,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,Z5607,Z1414,Z1414⟩,⟨Z2393,(R Z6576 u104 104),Z2393,Z2393⟩,⟨Z3462,(R Z7512 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z718,Z4920,Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5843,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6841 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3697,(R Z7706 u105 105),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4105,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z982,Z5120,Z982,Z982⟩,⟨Z2016,Z6132,Z2016,Z2016⟩,⟨(R u44 Z3083 44),(R Z7094 u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z374,Z4628,Z374,Z374⟩,⟨(R u90 Z1268 90),Z5294,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2249 44),(R Z6372 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3266 63),(R Z7248 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4812,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1437,Z5689,Z1437,Z1437⟩,⟨Z2454,(R Z6640 u104 104),Z2454,Z2454⟩,⟨Z3517,(R Z7545 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),Z4959,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),Z5871,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2826 63),(R Z6907 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3761,(R Z7755 u105 105),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z5007,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1799 100),Z5986,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2914 49),Z6961,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4208,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z5176,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,(R Z6190 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5453,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2349,(R Z6466 u104 104),Z2349,Z2349⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5737,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3602,(R (R Z7612 u104 104) u105 105),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),Z5043,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1918 u102 102),Z6042,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2990 u26 26),(R Z6995 u105 105),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u86 Z281 86),Z4428,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1167,Z5215,Z1167,Z1167⟩,⟨(R u44 Z2152 44),Z6234,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u118 Z3217 118),(R (R Z7202 u82 82) u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z496,Z4748,Z496,Z496⟩,⟨Z1392,Z5503,Z1392,Z1392⟩,⟨(R u38 Z2366 38),(R Z6542 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3399,(R Z7446 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u86 Z1540 86),Z5824,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2636 113),(R Z6796 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R Z7672 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z965 u81 81),Z5067,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1946 38),(R Z6104 u82 82),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z3037 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4512,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1203 u22 22),Z5257,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2191 44),Z6290,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3253 127),(R Z7226 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4781,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1424 90),Z5637,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2398 u102 102),Z6600,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3467,(R (R Z7516 u88 88) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z723,Z4926,Z723,Z723⟩,⟨Z1606,Z5850,Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R Z6868 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3725,(R Z7717 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z173,Z4113,Z173,Z173⟩,⟨(R Z995 u52 52),Z5135,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2028 u104 104),Z6140,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3101,Z7108,Z3101,Z3101⟩⟩,⟨⟨Z378,Z4648,Z378,Z378⟩,⟨(R Z1287 u81 81),Z5299,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2258 44),(R (R Z6380 u88 88) u105 105),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3270 63),(R Z7256 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z602,Z4836,Z602,Z602⟩,⟨Z1452,Z5695,Z1452,Z1452⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6670 u105 105),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3524,(R (R Z7556 u88 88) u105 105),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z753 79),Z4964,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5887 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),(R (R Z6911 u82 82) u105 105),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R Z7783 u105 105),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z5011,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5998,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2940 113),Z6974,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4232,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z5181,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2140 44),(R Z6198 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3175,(R Z7157 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),Z4728,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,Z5460,Z1364,Z1364⟩,⟨(R u38 Z2353 38),Z6478,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3325,(R Z7346 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),Z4886,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1527 90),Z5745,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2550 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,Z7635,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5047,Z934,Z934⟩,⟨Z1923,Z6062,Z1923,Z1923⟩,⟨(R u90 Z2995 90),(R Z7010 u105 105),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z295 u102 102),Z4456,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),Z5220,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z6246,Z2156,Z2156⟩,⟨(R u118 Z3223 118),(R (R Z7206 u82 82) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u90 Z501 90),Z4756,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1400,Z5507,Z1400,Z1400⟩,⟨Z2377,(R Z6548 u105 105),Z2377,Z2377⟩,⟨Z3418,(R (R Z7495 u88 88) u105 105),Z3418,Z3418⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5832,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u116 Z2682 116),(R Z6805 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3672,Z7689,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z5072,Z970,Z970⟩,⟨Z1978,(R Z6114 u88 88),Z1978,Z1978⟩,⟨(R u127 Z3051 127),Z7067,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4532,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z5264,Z1235,Z1235⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6350 u88 88),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4801,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1428,Z5656,Z1428,Z1428⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6608 u105 105),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3493,(R (R Z7524 u88 88) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z741 15),Z4932,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1628,Z5857,Z1628,Z1628⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6889,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3737,(R Z7735 u105 105),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,⟨(R u116 Z1016 116),Z5143,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z2034 38),(R Z6148 u105 105),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u116 Z3112 116),(R Z7112 u105 105),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z400 u88 88),Z4664,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),Z5305,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,(R Z6400 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3274 63),(R (R Z7266 u82 82) u105 105),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z612,Z4847,Z612,Z612⟩,⟨Z1471,Z5704,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6714 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3553,Z7570,Z3553,Z3553⟩⟩,⟨⟨Z758,Z4988,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),Z6920,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3827,(R Z7807 u105 105),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3877,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z794 79),Z5033,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6008 u105 105),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2956 113),Z6983,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4328,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5188,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2144,(R (R Z6206 u82 82) u104 104),Z2144,Z2144⟩,⟨(R Z3198 u54 54),(R (R Z7174 u82 82) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z483 u26 26),Z4736,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1371,Z5484,Z1371,Z1371⟩,⟨Z2358,(R Z6506 u104 104),Z2358,Z2358⟩,⟨Z3355,(R Z7363 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z671,Z4891,Z671,Z671⟩,⟨(R u90 Z1532 90),Z5749,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6772 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3619,(R Z7645 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,Z5052,Z948,Z948⟩,⟨(R u38 Z1929 38),(R Z6074 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3003,(R Z7021 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z314 15),Z4472,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1189,Z5243,Z1189,Z1189⟩,⟨Z2182,Z6256,Z2182,Z2182⟩,⟨(R u63 Z3238 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z507,Z4767,Z507,Z507⟩,⟨Z1404,Z5601,Z1404,Z1404⟩,⟨Z2384,Z6568,Z2384,Z2384⟩,⟨Z3455,(R (R Z7505 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z714,Z4916,Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5837,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6829,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3682,Z7696,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z975,Z5095,Z975,Z975⟩,⟨Z1999,Z6124,Z1999,Z1999⟩,⟨(R u127 Z3062 127),(R Z7084 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,Z4548,Z366,Z366⟩,⟨(R u90 Z1262 90),Z5288,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2243 44),(R Z6362 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3261 127),(R Z7240 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z576,Z4807,Z576,Z576⟩,⟨(R u90 Z1433 90),Z5662,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6628,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3500,(R (R Z7532 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z745 79),Z4936,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),Z5861,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2806,(R (R Z6903 u82 82) u88 88),Z2806,Z2806⟩,⟨Z3756,Z7744,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4164,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1044 u22 22),Z5147,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2044 38),(R Z6170 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3127 63),Z7120,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4680,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1327 90),Z5312,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2318,Z6416,Z2318,Z2318⟩,⟨(R u127 Z3294 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4853,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1496,Z5728,Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z762 15),Z4996,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5966,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2881 u52 52) u54 54),(R Z6948 u88 88),(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30022 ok30022)
