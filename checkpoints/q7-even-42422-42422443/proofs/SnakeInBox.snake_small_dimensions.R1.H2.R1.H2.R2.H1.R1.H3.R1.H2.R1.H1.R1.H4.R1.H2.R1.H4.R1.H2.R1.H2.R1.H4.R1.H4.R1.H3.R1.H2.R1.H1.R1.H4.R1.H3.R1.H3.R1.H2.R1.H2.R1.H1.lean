import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s18398 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136355548954736) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 6051198665889813790732) (lf 26941189349415) (lf 26941189349415)) (lf 7047274567) (lf 3490127)) (node (node (lf 1171471) (lf 122604942131212) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 801722104512135188) (lf 4362543129) (lf 4362543129)) (lf 8255332435) (lf 85771570872336)) (node (node (lf 14429642899) (lf 1098983323445657636) (lf 14429642899) (lf 14429642899)) (node (lf 1486246156383641610) (lf 101159767932984) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16846119099) (lf 102264782405656)) (node (node (lf 1269903) (lf 14965850180) (lf 1269903) (lf 1269903)) (lf 9224371956933029675162) (lf 3211529) (lf 9150548926545760272430))) (node (node (node (lf 2483134469) (lf 9150593984532266614870) (lf 2483134469) (lf 2483134469)) (node (lf 4362477585) (lf 6272640659568023879692) (lf 4362477585) (lf 4362477585)) (lf 7181262891) (lf 3440993)) (node (node (lf 9346855575561) (lf 1098983321835044876) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909018) (lf 801730896981262372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 139104933028083) (lf 100065222246416)) (node (node (lf 12416393367) (lf 105014769516586) (lf 12416393367) (lf 12416393367)) (lf 1974479) (lf 139104664527069) (lf 8855401009271242670104)) (node (node (lf 4362346513) (lf 129757338239046) (lf 4362346513) (lf 4362346513)) (lf 138553499295900) (lf 3490073) (lf 123157516910646))) (node (node (node (lf 11208351879) (lf 122605478772744) (lf 11208351879) (lf 11208351879)) (node (lf 3422855189) (lf 1098955282677366796) (lf 3422855189) (lf 3422855189)) (lf 1135039063399416036) (lf 3482023)) (node (node (lf 5570453523) (lf 1004413777510744084) (lf 5570453523) (lf 5570453523)) (node (lf 16913006748) (lf 1098968476817358884) (lf 16913006748) (lf 16913006748)) (lf 16577781975) (lf 123154966773776)) (node (node (lf 8043618171440365453450) (lf 122609103093808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 133055538446547) (lf 2056383) (lf 136349911810076)) (node (node (lf 1324114369164140550) (lf 129757338239080) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 2105569) (lf 3408175) (lf 9150666026733141884986))) (node (node (node (lf 11476787339) (lf 122609640030216) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 738671707447132180) (lf 135802102669491) (lf 135802102669491)) (lf 16040714415) (lf 3441021)) (node (node (lf 86321931657363) (lf 860288694903832612) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526433) (lf 1098976173398310960) (lf 12953526433) (lf 12953526433)) (lf 1153058410315284664) (lf 85772107743256)) (node (node (lf 121506572181645) (lf 1062972119552196658) (lf 121506572181645) (lf 121506572181645)) (lf 15101255833) (lf 8657838145) (lf 8855274920576303972398)) (node (node (lf 102266259726474) (lf 1062930883167813640) (lf 102266259726474) (lf 102266259726474)) (lf 7852597349) (lf 3522881) (lf 138552290541646)))) (node (node (node (node (lf 1138821) (lf 123159127523406) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 666609715228344332) (lf 131403384971431) (lf 131403384971431)) (lf 135255904018598) (lf 3227987)) (node (node (lf 5301723147) (lf 1004403881369075724) (lf 5301723147) (lf 5301723147)) (node (lf 12953526455) (lf 1062930883168223252) (lf 12953526455) (lf 12953526455)) (lf 16846332147) (lf 9150287701274697891856)) (node (node (lf 7896026202252887867526) (lf 860288695038050342) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128656686538890) (lf 1062950674377801784) (lf 128656686538890) (lf 128656686538890)) (lf 70926889558109) (lf 9150449835259330035736)) (node (node (lf 1564823) (lf 12818645060) (lf 1564823) (lf 1564823)) (lf 68725987057755) (lf 3326217) (lf 9298239972726016966702))) (node (node (node (lf 4630814725) (lf 122605479125012) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 6789167508031340363788) (lf 1466419) (lf 1466419)) (lf 15906726059) (lf 3539297)) (node (node (lf 26939175837705) (lf 860278798225293332) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845856947) (lf 90166933192740) (lf 16845856947) (lf 16845856947)) (lf 136355885498596) (lf 9150404794865009737744)) (node (node (lf 828750302635278484) (lf 1004423674591936554) (lf 828750302635278484) (lf 828750302635278484)) (lf 1974497) (lf 9445872513900345131228) (lf 95667980976156)) (node (node (lf 10805813393) (lf 1004423676739420234) (lf 10805813393) (lf 10805813393)) (lf 778319) (lf 3440925) (lf 9150593966940080570422))) (node (node (node (lf 1188963496369373188) (lf 105014769303560) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7852204069) (lf 828739304229896204) (lf 7852204069) (lf 7852204069)) (lf 138554371817700) (lf 3252619)) (node (node (lf 14161191059) (lf 122605479460884) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 93463052156970) (lf 516151) (lf 516151)) (lf 2039929) (lf 8265069165716397735952)) (node (node (lf 51129237020685) (lf 129755190755376) (lf 51129237020685) (lf 51129237020685)) (lf 1089990970954113170) (lf 1958111) (lf 117658213859356)) (node (node (lf 12282290311) (lf 1099008059235991647) (lf 12282290311) (lf 12282290311)) (lf 942183) (lf 3424567) (lf 131954281152576))) (node (node (node (lf 1155085) (lf 129755190755336) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 8707610881700160389140) (lf 135801968418983) (lf 135801968418983)) (lf 70926084186217) (lf 3441023)) (node (node (lf 83572884127876) (lf 105014366879780) (lf 83572884127876) (lf 83572884127876)) (node (lf 21743837188) (lf 129749620391984) (lf 21743837188) (lf 21743837188)) (lf 8255332411) (lf 9297861658262689251352)) (node (node (lf 270359) (lf 122607895085112) (lf 270359) (lf 270359)) (lf 1843353) (lf 17249050817) (lf 8855301942174068244526)) (node (node (lf 1053944579064422538) (lf 801730896981164040) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 7315693637) (lf 3227973) (lf 1966192)))) (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 6272631652368769122316) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1621361843598311524) (lf 3490135)) (node (node (lf 9731956871) (lf 122604942311436) (lf 9731956871) (lf 9731956871)) (node (lf 16711622839) (lf 9003074038853966594068) (lf 16711622839) (lf 16711622839)) (lf 16577880243) (lf 95667175669776)) (node (node (lf 18143619751945) (lf 122606687420454) (lf 18143619751945) (lf 18143619751945)) (node (lf 43435743043599) (lf 1099008059235991620) (lf 43435743043599) (lf 43435743043599)) (lf 14020102025499227553884) (lf 131951596797976)) (node (node (lf 8191210140627507527822) (lf 134153237332036) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1567320846287716380) (lf 3457297) (lf 8855301946572114755638))) (node (node (node (lf 90169886736517) (lf 14965850175) (lf 90169886736517) (lf 90169886736517)) (node (lf 102266796662930) (lf 8707628891700623392780) (lf 102266796662930) (lf 102266796662930)) (lf 16846250155) (lf 3178857)) (node (node (lf 10805715085) (lf 122605479002132) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 801730898323456036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121147479) (lf 8264979093723850162192)) (node (node (lf 6107389979) (lf 105015306240048) (lf 6107389979) (lf 6107389979)) (lf 1728595) (lf 2105595) (lf 100066027552796)) (node (node (lf 12953329809) (lf 1004423677276291154) (lf 12953329809) (lf 12953329809)) (lf 1827023) (lf 3440927) (lf 123157785346106))) (node (node (node (lf 5033271307) (lf 122607492284424) (lf 5033271307) (lf 5033271307)) (node (lf 1387172460662915092) (lf 1098955282677530636) (lf 1387172460662915092) (lf 1387172460662915092)) (lf 7584210991) (lf 3449251)) (node (node (lf 14161240211) (lf 1099000914557960212) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 8707664936990316838954) (lf 1564855) (lf 1564855)) (lf 13872528070710259515448) (lf 8855419019271705673744)) (node (node (lf 10478164982626875768844) (lf 105015306387506) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12618104422856248672326) (lf 8658067577) (lf 8265123215508996046876)) (node (node (lf 12349391012) (lf 765688905285599240) (lf 12349391012) (lf 12349391012)) (lf 1925349) (lf 3391803) (lf 123158187999296))) (node (node (node (lf 86321394720907) (lf 860268902083624972) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651826838) (lf 801722100888240148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13577380161132323242032) (lf 6420151563962208682000)) (node (node (lf 3691192343) (lf 945860936114782244) (lf 3691192343) (lf 3691192343)) (node (lf 56630687948871) (lf 1062970465587003440) (lf 56630687948871) (lf 56630687948871)) (lf 16980599027) (lf 95667712540696)) (node (node (lf 188431) (lf 1004418177973239864) (lf 188431) (lf 188431)) (lf 67626206978123) (lf 17248821441) (lf 131953073193006)) (node (node (lf 2885984269) (lf 1062942977795899400) (lf 2885984269) (lf 2885984269)) (lf 6778560549) (lf 3162439) (lf 123159664394326)))) (node (node (node (node (lf 1409359877) (lf 131956025983066) (lf 1409359877) (lf 1409359877)) (node (lf 3288719377) (lf 738667309400621068) (lf 3288719377) (lf 3288719377)) (lf 7315742795) (lf 3277149)) (node (node (lf 11745222791) (lf 105012756545548) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184537) (lf 765702101304426532) (lf 136902151184537) (lf 136902151184537)) (lf 9224480056519836713138) (lf 9297942718657935556624)) (node (node (lf 10330428900450345598996) (lf 105014769352746) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 13893197967) (lf 16980599021) (lf 8855364980474223640600)) (node (node (lf 6509830173) (lf 122610311200838) (lf 6509830173) (lf 6509830173)) (lf 138553499295962) (lf 3326229) (lf 123157516910646))) (node (node (node (lf 2617319431) (lf 14966128703) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322962) (lf 76970511958028) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8389533805) (lf 3244397)) (node (node (lf 3422724115) (lf 105013293121556) (lf 3422724115) (lf 3422724115)) (node (lf 16980123805) (lf 1098968476817063972) (lf 16980123805) (lf 16980123805)) (lf 16712130791) (lf 8265006115321614434320)) (node (node (lf 12550643867) (lf 12818350128) (lf 12550643867) (lf 12550643867)) (lf 1522279351986053138) (lf 2105535) (lf 1277980)) (node (node (lf 15369281669) (lf 122610311299164) (lf 15369281669) (lf 15369281669)) (lf 12987084341976450695200) (lf 3162407) (lf 123157785346106))) (node (node (node (lf 9597722763) (lf 14965833736) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 9003074034455920082956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16175194319) (lf 3219847)) (node (node (lf 1677893651) (lf 1004396186398179364) (lf 1677893651) (lf 1677893651)) (node (lf 11806492703664705568816) (lf 1062942977796112426) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 17249018101) (lf 9150666003643397701648)) (node (node (lf 10805813397) (lf 1004418177570586674) (lf 10805813397) (lf 10805813397)) (lf 14430134423) (lf 8658034785) (lf 7084369475098456277038)) (node (node (lf 1400875) (lf 738671705165299720) (lf 1400875) (lf 1400875)) (lf 1990891) (lf 3350935) (lf 9298276011418640646208))) (node (node (node (lf 79174300680324) (lf 860278797688422412) (lf 79174300680324) (lf 79174300680324)) (node (lf 3825655833) (lf 990873288056373268) (lf 3825655833) (lf 3825655833)) (lf 1990771) (lf 8855121781696298680336)) (node (node (lf 10268893331) (lf 105014367158308) (lf 10268893331) (lf 10268893331)) (node (lf 1468229559387742214) (lf 1098976173398458418) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16846315739) (lf 7084369463003828371480)) (node (node (lf 1319055) (lf 1062972119954849848) (lf 1319055) (lf 1319055)) (lf 104576584825608357357895706) (lf 3227907) (lf 119858445107246)) (node (node (lf 7315267621) (lf 1098976173398310920) (lf 7315267621) (lf 7315267621)) (lf 134156258156708) (lf 3260747) (lf 138553095848026))))) (node (node (node (node (node (lf 155659) (lf 138554572243056) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 6124985642184786214924) (lf 26941189316623) (lf 26941189316623)) (lf 7047274535) (lf 3539279)) (node (node (lf 1140973579) (lf 860285394758287372) (lf 1140973579) (lf 1140973579)) (node (lf 8120705081) (lf 8707691946493453205524) (lf 8120705081) (lf 8120705081)) (lf 8255332403) (lf 85771570872336)) (node (node (lf 12282159239) (lf 1099000915631702052) (lf 12282159239) (lf 12282159239)) (node (lf 1486246157188947978) (lf 101162049634360) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 9298289549712696230074) (lf 105563317338136)) (node (node (lf 1564827) (lf 122609103093828) (lf 1564827) (lf 1564827)) (lf 9224371956933029609626) (lf 3227913) (lf 9298140893534214635566))) (node (node (node (lf 4630618117) (lf 9298239996915272777818) (lf 4630618117) (lf 4630618117)) (node (lf 7583834161) (lf 8707610877302113878028) (lf 7583834161) (lf 7583834161)) (lf 16040960235) (lf 3473761)) (node (node (lf 26939175854093) (lf 1099000914021089292) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957843482) (lf 828752495148138532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 139104933028069) (lf 7896026197850478526480)) (node (node (lf 10805780629) (lf 122606955561002) (lf 10805780629) (lf 10805780629)) (lf 1695889) (lf 16980549869) (lf 8855419023669752184856)) (node (node (lf 6509830161) (lf 134153237332038) (lf 6509830161) (lf 6509830161)) (lf 1826911) (lf 3244315) (lf 131953610063926))) (node (node (node (lf 11208417415) (lf 105014366601224) (lf 11208417415) (lf 11208417415)) (node (lf 7852154917) (lf 9002812825677532119052) (lf 7852154917) (lf 7852154917)) (lf 1135039063399416036) (lf 3506545)) (node (node (lf 10134659219) (lf 1004418175557320724) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9003074047650059616292) (lf 1564735) (lf 1564735)) (lf 16577781943) (lf 131951059927056)) (node (node (lf 1286173) (lf 122609640030256) (lf 1286173) (lf 1286173)) (lf 119861130453138) (lf 2023663) (lf 138548935098396)) (node (node (lf 12282355879) (lf 134153237332072) (lf 12282355879) (lf 12282355879)) (lf 1843361) (lf 3391797) (lf 1572928))) (node (node (node (lf 13624270987) (lf 122610311200776) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 738671709728833556) (lf 101717107859607) (lf 101717107859607)) (lf 8855513644349823500462) (lf 3359103)) (node (node (lf 86321931657349) (lf 1004403882979688484) (lf 86321931657349) (lf 86321931657349)) (node (lf 17248559289) (lf 1062950674377408560) (lf 17248559289) (lf 17248559289)) (lf 2056315) (lf 8043483061248158040088)) (node (node (lf 14832345237) (lf 1098983324385181746) (lf 14832345237) (lf 14832345237)) (lf 2040023) (lf 17249050873) (lf 9150422825756193669166)) (node (node (lf 128655344124075) (lf 1098959680723648520) (lf 128655344124075) (lf 128655344124075)) (lf 7047258181) (lf 3547567) (lf 1753174)))) (node (node (node (node (lf 1204357) (lf 131955220676686) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 666609717644263436) (lf 131403384971407) (lf 131403384971407)) (lf 66528037642343) (lf 3277139)) (node (node (lf 5301723143) (lf 105012756250636) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719513) (lf 1098959680724058132) (lf 106115288719513) (lf 106115288719513)) (lf 16443662547) (lf 6715398548333900709904)) (node (node (lf 1253401) (lf 122606687125542) (lf 1253401) (lf 1253401)) (node (lf 128657491845258) (lf 9003074058645175894072) (lf 128657491845258) (lf 128657491845258)) (lf 68727329366109) (lf 1245208)) (node (node (lf 1826967) (lf 14966128708) (lf 1826967) (lf 1826967)) (lf 53332555816989) (lf 3244301) (lf 9298276001523035996206))) (node (node (node (lf 10000375941) (lf 122606552866852) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 765688907030675468) (lf 3959873587) (lf 3959873587)) (lf 16040943819) (lf 3162467)) (node (node (lf 26940249612297) (lf 860280997248581652) (lf 26940249612297) (lf 26940249612297)) (node (lf 12550758555) (lf 1062939679261065252) (lf 12550758555) (lf 12550758555)) (lf 138554908754148) (lf 9297978747454954586128)) (node (node (lf 3959660571) (lf 122606955855914) (lf 3959660571) (lf 3959660571)) (lf 1843345) (lf 1007735) (lf 8855220867485170778140)) (node (node (lf 12953329821) (lf 122609103339594) (lf 12953329821) (lf 12953329821)) (lf 1843423) (lf 3490077) (lf 9150666024534118629430))) (node (node (node (lf 1188963496839159812) (lf 12818186248) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7852204053) (lf 8707691942095406694412) (lf 7852204053) (lf 7852204053)) (lf 138554573168868) (lf 3375481)) (node (node (lf 12013723795) (lf 1062954525352886292) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 93463186374698) (lf 516143) (lf 516143)) (lf 66528440393833) (lf 131951059927056)) (node (node (lf 10477894764999764770828) (lf 134153237332016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1761367) (lf 1958079) (lf 123155772080156)) (node (node (lf 15503646887) (lf 1099008066416705644) (lf 15503646887) (lf 15503646887)) (lf 942187) (lf 3506487) (lf 136352327729216))) (node (node (node (lf 1140957195) (lf 129757338238984) (lf 1140957195) (lf 1140957195)) (node (lf 135801968320663) (lf 6789167512429386874900) (lf 135801968320663) (lf 135801968320663)) (lf 62129722695729) (lf 3473791)) (node (node (lf 85771907383428) (lf 122606552924196) (lf 85771907383428) (lf 85771907383428)) (node (lf 178127595151364) (lf 134148203774000) (lf 178127595151364) (lf 178127595151364)) (lf 8255266907) (lf 6715398552731947221016)) (node (node (lf 270351) (lf 105015709057080) (lf 270351) (lf 270351)) (lf 2039961) (lf 17249018097) (lf 9150449847353957941294)) (node (node (lf 3288686629) (lf 1062939679260966920) (lf 3288686629) (lf 3288686629)) (lf 7315693605) (lf 3260741) (lf 2031736)))) (node (node (node (node (lf 80273610948740) (lf 131955757547606) (lf 80273610948740) (lf 80273610948740)) (node (lf 1071961176664260750) (lf 738667307924226060) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1621361844068098150) (lf 3539287)) (node (node (lf 11745239183) (lf 1004413776973873164) (lf 11745239183) (lf 11745239183)) (node (lf 136901614297241) (lf 765702099828031524) (lf 136901614297241) (lf 136901614297241)) (lf 16846315731) (lf 8264925050528321617936)) (node (node (lf 31337759285257) (lf 1062954526560845862) (lf 31337759285257) (lf 31337759285257)) (node (lf 12322920488879339945998) (lf 1099008059235991656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 14020102025498824900700) (lf 136349643374616)) (node (node (lf 2214830105) (lf 134155384815684) (lf 2214830105) (lf 2214830105)) (lf 1567320846489067548) (lf 3490065) (lf 9150449851752004452406))) (node (node (node (lf 1105927) (lf 122609103093823) (lf 1105927) (lf 1105927)) (node (lf 133053390700723) (lf 9002776796880513089548) (lf 133053390700723) (lf 133053390700723)) (lf 15772246187) (lf 3211625)) (node (node (lf 87970662170764) (lf 860285395295158292) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953542813) (lf 801730900605157412) (lf 12953542813) (lf 12953542813)) (lf 8121147447) (lf 8855274904083629555728)) (node (node (lf 85232590957988797898440714) (lf 122607492284464) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 63228026216531) (lf 2105591) (lf 8264961085922410414108)) (node (node (lf 15101075617) (lf 122609640210514) (lf 15101075617) (lf 15101075617)) (lf 1843297) (lf 3473695) (lf 131953878499386))) (node (node (node (lf 2885804043) (lf 105015708942344) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 1062926485121712140) (lf 1499191) (lf 1499191)) (lf 7449960527) (lf 3506553)) (node (node (lf 14161436819) (lf 860278799299035172) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 9002812842170206535722) (lf 1564847) (lf 1564847)) (lf 16712130805) (lf 8855446040869469945872)) (node (node (lf 10537361557) (lf 122607492431922) (lf 10537361557) (lf 10537361557)) (lf 12618104422856248672278) (lf 8658067569) (lf 9150593952646429409308)) (node (node (lf 1360036) (lf 828739301008310280) (lf 1360036) (lf 1360036)) (lf 1990885) (lf 3440955) (lf 131954281152576))) (node (node (node (lf 86321394720901) (lf 1004384090159480844) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 828743699055116308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194349) (lf 6715299469142098378768)) (node (node (lf 5838675991) (lf 1004418176631062564) (lf 5838675991) (lf 5838675991)) (node (lf 47834057990151) (lf 129749620686896) (lf 47834057990151) (lf 47834057990151)) (lf 16980599019) (lf 8855220865286147522584)) (node (node (lf 86441664369572614215221262) (lf 1004423675531460664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 67626072694859) (lf 3162371) (lf 136351119769646)) (node (node (lf 7315218469) (lf 97859890708488) (lf 7315218469) (lf 7315218469)) (lf 16443613413) (lf 3342663) (lf 138552827412566)))) (node (node (node (node (lf 2483101701) (lf 131956428636256) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 738667311682322444) (lf 7583703087) (lf 7583703087)) (lf 7315742763) (lf 3318163)) (node (node (lf 13892968591) (lf 122604942589964) (lf 13892968591) (lf 13892968591)) (node (lf 16711622809) (lf 765702103586127908) (lf 16711622809) (lf 16711622809)) (lf 2007157) (lf 6863008529720864587792)) (node (node (lf 10330428900450345598984) (lf 122606955397162) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16040714383) (lf 141304224719085) (lf 119856968712216)) (node (node (lf 2214797329) (lf 12818645062) (lf 2214797329) (lf 2214797329)) (lf 123160135155868) (lf 3375385) (lf 131953610063926))) (node (node (node (lf 4764803079) (lf 105012755791880) (lf 4764803079) (lf 4764803079)) (node (lf 3825623077) (lf 990868890009862156) (lf 3825623077) (lf 3825623077)) (lf 13429788193594314408036) (lf 3285391)) (node (node (lf 5570207763) (lf 122605479165972) (lf 5570207763) (lf 5570207763)) (node (lf 12886425756) (lf 1062939679261245476) (lf 12886425756) (lf 12886425756)) (lf 16712130743) (lf 8855301925681393827856)) (node (node (lf 14698127515) (lf 14965833776) (lf 14698127515) (lf 14698127515)) (lf 1522279352254488594) (lf 2056439) (lf 119857237147676)) (node (node (lf 15302172804) (lf 1062972122370768988) (lf 15302172804) (lf 15302172804)) (lf 1585337444088922144) (lf 3309863) (lf 131953878499386))) (node (node (node (lf 10403029131) (lf 12818366472) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 6272631656766815633428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16175194287) (lf 3375485)) (node (node (lf 1946361877) (lf 105014366699556) (lf 1946361877) (lf 1946361877)) (node (lf 11806492703664705568800) (lf 1062942977796128810) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 141303956283577) (lf 9298239956233342550032)) (node (node (lf 10805813389) (lf 1004423675128807474) (lf 10805813389) (lf 10805813389)) (lf 16577650839) (lf 8658034753) (lf 100067235512366)) (node (node (lf 3959808043) (lf 765693303332175880) (lf 3959808043) (lf 3959808043)) (lf 133056612319460) (lf 3375425) (lf 1687630))) (node (node (node (lf 85771571798154) (lf 860280996711710732) (lf 85771571798154) (lf 85771571798154)) (node (lf 8120639543) (lf 1098959680723877908) (lf 8120639543) (lf 8120639543)) (lf 7852679251) (lf 9150269686876188377104)) (node (node (lf 10268893319) (lf 122606553202724) (lf 10268893319) (lf 10268893319)) (node (lf 1663051) (lf 1098976173398474802) (lf 1663051) (lf 1663051)) (lf 16846315707) (lf 100065759117336)) (node (node (lf 1564833) (lf 1098983324787834936) (lf 1564833) (lf 1564833)) (lf 138003542139083) (lf 3285391) (lf 123156980039726)) (node (node (lf 7315267597) (lf 101159633616904) (lf 7315267597) (lf 7315267597)) (lf 1892455) (lf 3293515) (lf 131956428636256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138555109113976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 91277957943850287122169870) (lf 666609713886167052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16040911015) (lf 3162451)) (node (node (lf 3154255887) (lf 1004400582834143244) (lf 3154255887) (lf 3154255887)) (node (lf 8120639513) (lf 1062930883168206868) (lf 8120639513) (lf 8120639513)) (lf 7718199347) (lf 8264843985735028801552)) (node (node (lf 14429642887) (lf 105014500917286) (lf 14429642887) (lf 14429642887)) (node (lf 128657491869899) (lf 1062950674377506872) (lf 128657491869899) (lf 128657491869899)) (lf 2072701) (lf 105563317338136)) (node (node (lf 1826971) (lf 122609640030276) (lf 1826971) (lf 1826971)) (lf 9224371956382669815962) (lf 3260681) (lf 8855446057362144362542))) (node (node (node (lf 2483200005) (lf 9298276029010826690656) (lf 2483200005) (lf 2483200005)) (node (lf 7583703057) (lf 9002758782482003574796) (lf 7583703057) (lf 7583703057)) (lf 16846266603) (lf 3490145)) (node (node (lf 26939175854089) (lf 860277698713649172) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824107) (lf 90164517273636) (lf 12550824107) (lf 12550824107)) (lf 1135043461982863588) (lf 8264961079325340647440)) (node (node (lf 12416393365) (lf 122606955577386) (lf 12416393365) (lf 12416393365)) (lf 16175079631) (lf 16980549853) (lf 9150666008041444212760)) (node (node (lf 6510092321) (lf 134155384815686) (lf 6510092321) (lf 6510092321)) (lf 794719) (lf 3375389) (lf 8855401025763917086774))) (node (node (node (lf 13745036271623) (lf 122606552645640) (lf 13745036271623) (lf 13745036271623)) (node (lf 7852154901) (lf 828739301813977100) (lf 7852154901) (lf 7852154901)) (lf 131957302051044) (lf 3539313)) (node (node (lf 10403094675) (lf 1004423673115541524) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 8707628905994274553894) (lf 532543) (lf 532543)) (lf 16577650871) (lf 136349106503696)) (node (node (lf 51129237069837) (lf 122610311200816) (lf 51129237069837) (lf 51129237069837)) (lf 133055269986450) (lf 2023647) (lf 7896134290838605381660)) (node (node (lf 11745419399) (lf 134155384815720) (lf 11745419399) (lf 11745419399)) (lf 843877) (lf 3359031) (lf 119859653066816))) (node (node (node (lf 11476885643) (lf 12818645000) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 8707601874500905631764) (lf 135802102669479) (lf 135802102669479)) (lf 1974385) (lf 3383707)) (node (node (lf 702645114753925252) (lf 105014366863396) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620231119008) (lf 1098979471933243440) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8389615707) (lf 8264843990133075312664)) (node (node (lf 14832345229) (lf 1099000916571226162) (lf 14832345229) (lf 14832345229)) (lf 1761433) (lf 17249050865) (lf 105564793733166)) (node (node (lf 128654538793098) (lf 765702099425329160) (lf 128654538793098) (lf 128654538793098)) (lf 7047258149) (lf 3178821) (lf 1785946)))) (node (node (node (node (lf 1138823) (lf 8265105228598277226574) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 8707529812508821061644) (lf 131403384938639) (lf 131403384938639)) (lf 13282196226605860044900) (lf 3359063)) (node (node (lf 5301985295) (lf 122604942295052) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 1062930883168501780) (lf 136902151184567) (lf 136902151184567)) (lf 16443662515) (lf 6862972500923845558288)) (node (node (lf 13745439023113) (lf 122606687141926) (lf 13745439023113) (lf 13745439023113)) (node (lf 1053962173398212746) (lf 129749620686916) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 14020102025499227619436) (lf 119856968712216)) (node (node (lf 1564815) (lf 129755190755396) (lf 1564815) (lf 1564815)) (lf 68725718605853) (lf 3326221) (lf 8855274924974350483510))) (node (node (node (lf 11074117765) (lf 105014367084580) (lf 11074117765) (lf 11074117765)) (node (lf 102816619585683) (lf 765688907164893196) (lf 102816619585683) (lf 102816619585683)) (lf 16040943787) (lf 3228003)) (node (node (lf 10035244966473436872716) (lf 1004396185324437524) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16845856939) (lf 1098968476816900132) (lf 16845856939) (lf 16845856939)) (lf 138555110105316) (lf 102264245534736)) (node (node (lf 6107144219) (lf 1062972119015325738) (lf 6107144219) (lf 6107144219)) (lf 1974417) (lf 1007727) (lf 9150368772665060474908)) (node (node (lf 10805780625) (lf 1062972121162809418) (lf 10805780625) (lf 10805780625)) (lf 1827035) (lf 3359007) (lf 9298239977124063477814))) (node (node (node (lf 1138699) (lf 14965669896) (lf 1138699) (lf 1138699)) (node (lf 7852040213) (lf 9002839847275296391180) (lf 7852040213) (lf 7852040213)) (lf 1957999) (lf 3408249)) (node (node (lf 14161207443) (lf 1062972117538930708) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 990885382684278826) (lf 1581247) (lf 1581247)) (lf 70926621122665) (lf 136349106503696)) (node (node (lf 10478164982626875818004) (lf 134155384815664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 65426781003847) (lf 1827007) (lf 131951865233436)) (node (node (lf 1035927981531652230) (lf 666609712007053320) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1594336947366314084) (lf 3522871) (lf 138551351017536))) (node (node (node (lf 1946296333) (lf 134153237331976) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651925158) (lf 8707628896098669903892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 70926084153393) (lf 3506559)) (node (node (lf 85772108734596) (lf 909832139095752740) (lf 85772108734596) (lf 85772108734596)) (node (lf 178127595151364) (lf 129749620408368) (lf 178127595151364) (lf 178127595151364)) (lf 8255266875) (lf 6862972505321892069400)) (node (node (lf 221207) (lf 122607895101496) (lf 221207) (lf 221207)) (lf 136354475983000) (lf 17249018049) (lf 1425454)) (node (node (lf 3288686605) (lf 1098968476816801800) (lf 3288686605) (lf 3288686605)) (lf 7852564549) (lf 3293509) (lf 2064508)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 6789140486433576091660) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1621361844068098148) (lf 3391835)) (node (node (lf 13892722831) (lf 1004418175020449804) (lf 13892722831) (lf 13892722831)) (node (lf 12953526425) (lf 6789167521225479897124) (lf 12953526425) (lf 12953526425)) (lf 16846315699) (lf 8855220860888101011472)) (node (node (lf 84626873552489231146975240) (lf 1098983323579875366) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12322920488879339913230) (lf 139105067245805) (lf 138548666662936)) (node (node (lf 2214830097) (lf 122609103093830) (lf 2214830097) (lf 2214830097)) (lf 139103053766813) (lf 3522833) (lf 1490998))) (node (node (node (lf 1006706695) (lf 122609640030271) (lf 1006706695) (lf 1006706695)) (node (lf 133053122240658) (lf 828739301008605196) (lf 133053122240658) (lf 133053122240658)) (lf 9224444023324234301610) (lf 3309929)) (node (node (lf 1204243) (lf 1004400583371014164) (lf 1204243) (lf 1204243)) (node (lf 16980123835) (lf 90166933356580) (lf 16980123835) (lf 16980123835)) (lf 7986667575) (lf 105562780467216)) (node (node (lf 10537361555) (lf 105015708942384) (lf 10537361555) (lf 10537361555)) (lf 50033618214931) (lf 2105583) (lf 8855256896282189807644)) (node (node (lf 8265006124671490523280) (lf 1062972121699680338) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1585337444088922204) (lf 3490079) (lf 138550948364346))) (node (node (node (lf 5033287691) (lf 122607894986760) (lf 5033287691) (lf 5033287691)) (node (lf 93694038668630720082395158) (lf 1062926485121990668) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16175194347) (lf 3539321)) (node (node (lf 7748434236364146507923) (lf 1004393987374891044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 8707691958588081111082) (lf 1581121) (lf 1581121)) (lf 136905775554745) (lf 9150593946049359642640)) (node (node (lf 10537361549) (lf 122607492448306) (lf 10537361549) (lf 10537361549)) (lf 12618104422856248573974) (lf 8658067553) (lf 9298167905236374257692)) (node (node (lf 1507494) (lf 1062926485121237000) (lf 1507494) (lf 1507494)) (lf 1925351) (lf 3506491) (lf 8855446067257749012544))) (node (node (node (lf 702640716170477700) (lf 860277698176778252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 909808493555744788) (lf 1515577) (lf 1515577)) (lf 17248952557) (lf 83572547584016)) (node (node (lf 5838659603) (lf 990896932388569124) (lf 5838659603) (lf 5838659603)) (node (lf 56630687883271) (lf 134148204068912) (lf 56630687883271) (lf 56630687883271)) (lf 16980599003) (lf 9150368770466037219352)) (node (node (lf 1319067) (lf 105015709335608) (lf 1319067) (lf 1319067)) (lf 50033349713947) (lf 3187075) (lf 138550143057966)) (node (node (lf 7315218445) (lf 129749620228104) (lf 7315218445) (lf 7315218445)) (lf 15906676901) (lf 3162443) (lf 123159932829786)))) (node (node (node (node (lf 4630585349) (lf 136355548954736) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446959) (lf 8707601870102859120652) (lf 62126769446959) (lf 62126769446959)) (lf 7449960523) (lf 3375457)) (node (node (lf 7600842263877932630150) (lf 1062954524816015372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116998273120780440) (lf 8707628904894762926116) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8389599349) (lf 100065222246416)) (node (node (lf 10330428900450345582600) (lf 860285396771553322) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1071978770998050958) (lf 17249050861) (lf 123155503644696)) (node (node (lf 4362346521) (lf 14966128710) (lf 4362346521) (lf 4362346521)) (lf 1135030266232520860) (lf 3408153) (lf 136351656640566))) (node (node (node (lf 4764852231) (lf 122604941836296) (lf 4764852231) (lf 4764852231)) (node (lf 3825623061) (lf 76972793659404) (lf 3825623061) (lf 3825623061)) (lf 139104396091627) (lf 3375473)) (node (node (lf 5570224147) (lf 105013293137940) (lf 5570224147) (lf 5570224147)) (node (lf 16913006778) (lf 1098968476817080356) (lf 16913006778) (lf 16913006778)) (lf 16577880279) (lf 1179664)) (node (node (lf 12550627467) (lf 12818366512) (lf 12550627467) (lf 12550627467)) (lf 133605361377491) (lf 2056431) (lf 123155772080156)) (node (node (lf 1368103) (lf 1099000919389798492) (lf 1368103) (lf 1368103)) (lf 1843421) (lf 3440941) (lf 9150548933142830039098))) (node (node (node (lf 11476770955) (lf 14965850120) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 738671705970737172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16040943791) (lf 3391869)) (node (node (lf 1677893637) (lf 860285396368900132) (lf 1677893637) (lf 1677893637)) (node (lf 11806492703664705503264) (lf 1062942977796407338) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16712114361) (lf 6715317487938654404632)) (node (node (lf 14832378013) (lf 122607492726834) (lf 14832378013) (lf 14832378013)) (lf 1108007568553951382) (lf 8657969249) (lf 8855256906177794457646)) (node (node (lf 102816082649227) (lf 81367081844744) (lf 102816082649227) (lf 102816082649227)) (lf 1876069) (lf 3440961) (lf 119860592590926))) (node (node (node (lf 85771370446980) (lf 1004396184787566604) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524816023607) (lf 801722102096216084) (lf 66524816023607) (lf 66524816023607)) (lf 7852679219) (lf 6420169578360718196752)) (node (node (lf 12282175639) (lf 1062954526426628132) (lf 12282175639) (lf 12282175639)) (node (lf 58829979639883) (lf 1098976173398753330) (lf 58829979639883) (lf 58829979639883)) (lf 16846250203) (lf 8855256894083166552088)) (node (node (lf 1826977) (lf 1099000916973879352) (lf 1826977) (lf 1826977)) (lf 9224371956933029675210) (lf 3318163) (lf 136351119769646)) (node (node (lf 7315169293) (lf 1062950674377408520) (lf 7315169293) (lf 7315169293)) (lf 7449944167) (lf 3359055) (lf 136354475212896))))) (node (node (node (node (node (lf 1106053) (lf 117661569302606) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 6789068428839538032652) (lf 96218744414351) (lf 96218744414351)) (lf 16577781927) (lf 3195219)) (node (node (lf 5301739535) (lf 860288693293219852) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 1098959680724041748) (lf 66524816023577) (lf 66524816023577)) (lf 16577896691) (lf 8855139796094808195088)) (node (node (lf 14429905047) (lf 860285396503117862) (lf 14429905047) (lf 14429905047)) (node (lf 119860593516682) (lf 1062950674377523256) (lf 119860593516682) (lf 119860593516682)) (lf 68727732084829) (lf 8855301930079440338968)) (node (node (lf 1237135) (lf 122610311200836) (lf 1237135) (lf 1237135)) (lf 1810525) (lf 3293449) (lf 9150666020136072118318))) (node (node (node (lf 4630683653) (lf 9298276037806919712880) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446929) (lf 765688905688498188) (lf 62126769446929) (lf 62126769446929)) (lf 15906726091) (lf 3514795)) (node (node (lf 18143082815497) (lf 1004392886789505044) (lf 18143082815497) (lf 18143082815497)) (node (lf 12550824091) (lf 90164651491364) (lf 12550824091) (lf 12550824091)) (lf 138555110105330) (lf 8855256889685120040976)) (node (node (lf 12416458905) (lf 1004413778987139114) (lf 12416458905) (lf 12416458905)) (lf 15101190289) (lf 16980484317) (lf 95667980976156)) (node (node (lf 10805813401) (lf 1004418179181199434) (lf 10805813401) (lf 10805813401)) (lf 778327) (lf 3391773) (lf 8855446061760190873654))) (node (node (node (lf 1188959098322862084) (lf 122606686879752) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825508373) (lf 828739301948194828) (lf 3825508373) (lf 3825508373)) (lf 138554573168874) (lf 3277173)) (node (node (lf 12013707411) (lf 105013293416468) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 9003074048749571244070) (lf 516155) (lf 516155)) (lf 9150697582724241866934) (lf 138548129792016)) (node (node (lf 51129505521677) (lf 12818645040) (lf 51129505521677) (lf 51129505521677)) (lf 133055538421906) (lf 2023615) (lf 8265069172313467502620)) (node (node (lf 15503581351) (lf 1099008064269221996) (lf 15503581351) (lf 15503581351)) (lf 876647) (lf 3408183) (lf 123158187999296))) (node (node (node (lf 13624500363) (lf 14966128648) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 9002749779680795328532) (lf 100617327796375) (lf 100617327796375)) (lf 62129856946281) (lf 3408255)) (node (node (lf 85772108734610) (lf 122606552907812) (lf 85772108734610) (lf 85772108734610)) (node (lf 21744091205) (lf 6979878960) (lf 21744091205) (lf 21744091205)) (lf 8389615675) (lf 8855139800492854706200)) (node (node (lf 8117288054694580748428) (lf 105015709040696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 2040033) (lf 17249050849) (lf 8265006131814288850990)) (node (node (lf 128655344099466) (lf 90163174998024) (lf 128655344099466) (lf 128655344099466)) (lf 7852630117) (lf 3195205) (lf 1835104)))) (node (node (node (node (lf 1204359) (lf 8265123242996786741326) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 9002677717688710758412) (lf 855780147877691534) (lf 855780147877691534)) (lf 1621357445551800420) (lf 3424599)) (node (node (lf 9731956875) (lf 105012756267020) (lf 9731956875) (lf 9731956875)) (node (lf 12416639129) (lf 1098959680724336660) (lf 12416639129) (lf 12416639129)) (lf 16577880275) (lf 7084333429808762830864)) (node (node (lf 31337759301641) (lf 1004423674323501094) (lf 31337759301641) (lf 31337759301641)) (node (lf 61028197556295) (lf 134148204068932) (lf 61028197556295) (lf 61028197556295)) (lf 14020102025499227619420) (lf 123155503644696)) (node (node (lf 1826959) (lf 129757338239044) (lf 1826959) (lf 1826959)) (lf 68725987057693) (lf 3375377) (lf 105565330604086))) (node (node (node (lf 11074183301) (lf 14965833791) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 765688909446594572) (lf 133603213631667) (lf 133603213631667)) (lf 16846250187) (lf 3309923)) (node (node (lf 9731956877) (lf 105013292957716) (lf 9731956877) (lf 9731956877)) (node (lf 16845856923) (lf 801730898189238308) (lf 16845856923) (lf 16845856923)) (lf 2023543) (lf 102264245534736)) (node (node (lf 6107127819) (lf 1098983323848310826) (lf 6107127819) (lf 6107127819)) (lf 131956429406352) (lf 115457138689183988937637950) (lf 100066027552796)) (node (node (lf 12953329817) (lf 1099000918181838922) (lf 12953329817) (lf 12953329817)) (lf 1827031) (lf 3408159) (lf 1523770))) (node (node (node (lf 2885787659) (lf 105015306240008) (lf 2885787659) (lf 2885787659)) (node (lf 1387139474911428628) (lf 1062926485121695756) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 7584211023) (lf 3424633)) (node (node (lf 12013756563) (lf 1098983322371915796) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1062942977795948586) (lf 1564859) (lf 1564859)) (lf 66528306077753) (lf 138548129792016)) (node (node (lf 10478164982626875817996) (lf 1004403883919212594) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 47834326425623) (lf 9445859000902036996286) (lf 136349911810076)) (node (node (lf 12416508069) (lf 738667307118723080) (lf 12416508069) (lf 12416508069)) (lf 1892581) (lf 3359035) (lf 113262583201856))) (node (node (node (lf 9887580933094851559428) (lf 134155384815624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 9002776801278559600660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13577380161132323242088) (lf 3539327)) (node (node (lf 1237015) (lf 1004413778584485924) (lf 1237015) (lf 1237015)) (node (lf 178127595151364) (lf 134148203790384) (lf 178127595151364) (lf 178127595151364)) (lf 8255135803) (lf 7084333434206809341976)) (node (node (lf 221199) (lf 1004413779926663224) (lf 221199) (lf 221199)) (lf 51133398278219) (lf 17248952513) (lf 123156980039726)) (node (node (lf 7315267627) (lf 93461709930504) (lf 7315267627) (lf 7315267627)) (lf 7852564517) (lf 3342661) (lf 119861129461846)))) (node (node (node (node (lf 872488965) (lf 123159932829786) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 738667309266403340) (lf 4362477615) (lf 4362477615)) (lf 1925227) (lf 3178845)) (node (node (lf 11745222795) (lf 1004423672578670604) (lf 11745222795) (lf 11745222795)) (node (lf 16711688377) (lf 765702101170208804) (lf 16711688377) (lf 16711688377)) (lf 16309182643) (lf 9150368766067990708240)) (node (node (lf 10330320810210796666888) (lf 1099000915765919782) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16040714443) (lf 16980599029) (lf 113259898847256)) (node (node (lf 4362346525) (lf 122609640030278) (lf 4362346525) (lf 4362346525)) (lf 139103322218653) (lf 3277077) (lf 117659958689846))) (node (node (node (lf 1543577607) (lf 122610311200831) (lf 1543577607) (lf 1543577607)) (node (lf 133053390676114) (lf 76970377740300) (lf 133053390676114) (lf 133053390676114)) (lf 1941613) (lf 3342697)) (node (node (lf 1812111379) (lf 1004403881905946644) (lf 1812111379) (lf 1812111379)) (node (lf 16980074653) (lf 1062939679261229092) (lf 16980074653) (lf 16980074653)) (lf 16712130803) (lf 105562780467216)) (node (node (lf 10537361547) (lf 122607894986800) (lf 10537361547) (lf 10537361547)) (lf 1522279352254513235) (lf 2105567) (lf 105563585773596)) (node (node (lf 1351717) (lf 1099000918718709842) (lf 1351717) (lf 1351717)) (lf 1585320401457348640) (lf 3522847) (lf 119859250413626))) (node (node (node (lf 5033385995) (lf 12818350088) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407855654) (lf 1098955282677825548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16175194343) (lf 3187075)) (node (node (lf 1220629) (lf 860280998322323492) (lf 1220629) (lf 1220629)) (node (lf 11806208975238511067168) (lf 9002839863767970807850) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16712130745) (lf 9298167898639304491024)) (node (node (lf 14832345243) (lf 1004413779524010034) (lf 14832345243) (lf 14832345243)) (lf 16577650899) (lf 8658034801) (lf 9150666010240467468316)) (node (node (lf 1507492) (lf 1098955282677071880) (lf 1507492) (lf 1507492)) (lf 1990887) (lf 3522875) (lf 9150666030031676768320))) (node (node (node (lf 702640716170477700) (lf 1004392886252634124) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362543159) (lf 945837291111579668) (lf 4362543159) (lf 4362543159)) (lf 140753663541484) (lf 83572547584016)) (node (node (lf 5838921751) (lf 1004423674189283364) (lf 5838921751) (lf 5838921751)) (node (lf 1468229558850871302) (lf 1099008059235991600) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16980598971) (lf 9297942723055982067736)) (node (node (lf 1319063) (lf 122607895380024) (lf 1319063) (lf 1319063)) (lf 67626072694811) (lf 3219847) (lf 9150512897748741242926)) (node (node (lf 3288637453) (lf 134148203610120) (lf 3288637453) (lf 3288637453)) (lf 16443547813) (lf 3244363) (lf 131956025983066)))) (node (node (node (node (lf 1409392645) (lf 138554572243056) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688721) (lf 9002749775282748817420) (lf 62125695688721) (lf 62125695688721)) (lf 8255266891) (lf 3408225)) (node (node (lf 1187857) (lf 1062972117002059788) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 9002776810074652622884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 13724936103172250681444) (lf 7600878292670588829712)) (node (node (lf 10268893333) (lf 1004403883382341674) (lf 10268893333) (lf 10268893333)) (lf 1843407) (lf 17249050845) (lf 131951596797976)) (node (node (lf 6509830169) (lf 129755190755398) (lf 6509830169) (lf 6509830169)) (lf 1135030266232520860) (lf 3424537) (lf 138550679928886))) (node (node (node (lf 4764917767) (lf 105013292728328) (lf 4764917767) (lf 4764917767)) (node (lf 7852204083) (lf 1062926485121531916) (lf 7852204083) (lf 7852204083)) (lf 139104396091621) (lf 3457393)) (node (node (lf 5570256915) (lf 122605479182356) (lf 5570256915) (lf 5570256915)) (node (lf 16912957596) (lf 1062939679261524004) (lf 16912957596) (lf 16912957596)) (lf 16577880247) (lf 119856431841296)) (node (node (lf 14698373275) (lf 14965850160) (lf 14698373275) (lf 14698373275)) (lf 133605092909203) (lf 2056415) (lf 131951865233436)) (node (node (lf 1324114368627269638) (lf 129755190755432) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 15101304993) (lf 3359023) (lf 9150593969139103825978))) (node (node (node (lf 13624254603) (lf 122609103093768) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 738671707312914452) (lf 101717107957927) (lf 101717107957927)) (lf 16040911023) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 1004400584444756004) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96718788228421268019740704) (lf 828760191729549360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 17249018041) (lf 6862891440528599253016)) (node (node (lf 10537312397) (lf 1062954527366152242) (lf 10537312397) (lf 10537312397)) (lf 1843415) (lf 8657969217) (lf 9150404811357684154414)) (node (node (lf 129205167055019) (lf 801722100888010760) (lf 129205167055019) (lf 129205167055019)) (lf 7315726437) (lf 3506497) (lf 123159127523406))) (node (node (node (lf 85771571798148) (lf 105012756086796) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524279136281) (lf 801722102230433812) (lf 66524279136281) (lf 66524279136281)) (lf 7986896947) (lf 6715317483540607893520)) (node (node (lf 12282159251) (lf 1062972118612672548) (lf 12282159251) (lf 12282159251)) (node (lf 50033081278475) (lf 9003074055346641010738) (lf 50033081278475) (lf 50033081278475)) (lf 16846250171) (lf 9150404799263056248856)) (node (node (lf 1269911) (lf 12818366532) (lf 1269911) (lf 1269911)) (lf 8191345281055680184474) (lf 3178761) (lf 138550143057966)) (node (node (lf 1351139264657915916) (lf 1099008059235991560) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 7986815079) (lf 3457359) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p18398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d409b801284cf099c11a45918b2216c208ec3bb171a04722dfc451010a187431185bf0b2218fc5a88bbb01592ef625e854e892312442a74bbb83ea11c25dcc02f03752ede2be85b2976b00bc0944bb38852078a5d8c0e301c2004a5d7c1db05452e6e315860f06a905be040816f1735163e036858e975b083c10a845d03cd163e112808503b602b45a885bf0b1d2eae0d68ba31753061c0944ba78a020e125d2c1af052a2ce21d0c3a107052e8e0d680b29727002c11a42dd85ba2e4c0564ba18bc211c25cfc13109de0a8a5a7c0fd04e119be0f282b08a2314441dc463d82760e0a319cb4f08e10816273863308a2076c31e85bf0b9e19bc1024b9d827e14041c14b9b854607641094b8397062e662ef8b978c4a0eea5cac55f05b92e4e2c985de9723024c1094b838ac20b725c0cb41029d1916049866c8bc317843224b638b4e16725a7c64307752c562d085de8cdf05bc15146438c4a190a336c45b042519ae23082128a231444334c6470c3d0b9616682e48ccf177c3128b808ccb17b42d9465f8af2187232ec1730c59165605684710b2a191232bc555071e0ee2328c45b042119260698497046d19061698b828c2b0e9430a46338aa62d3a313c01d16c518060bd863285bf0b1416f42058596081212dc2c904b50976164825c84af0b2412b4255859209522f1c2c516290b6e16282da85b30b1416c42d7858a0b5a189c3a9062516b62f185ac8bc3178c2f045d78bc6175a2e6c5e30b9916562f1859482e7189c0b945ab8c4e16aa2ecc6270c01164e31385928b43189c2d0458d8bb216322c4c5d90b1118fe320863e8bff19042ff460f8ca2183a323c65f0cb9174632f85d08b87197c2e145b78cca16da2bcc6650af11836332860c8bfb19942fe45cf8cca173a2e2c6650b8918ee31d86468c3318ec30c41338c9204ca2fbc6490bed162e324858a8b6b195c2da45738cae15ca302c6570c0914be335852e8cc719bc297462f8cce14ba316c66d0a5d18ae334852e8b6f198c29743cd8c5a0f322dac62b079916ce31783cc82e716d40b945b18b6605ca2d6c5b702e5168e2d881728af316b40b941338b4604ca002c579000915ce2b98004853f0b1c14f42a1858e0a82151c2c705450d461d3835086a70e9c1a94355874e0d5218ac3a906290ee61d283b8876b0e941da43b7874a0eda5c0c1a5170103b61d680ec85cb06cc1724b338ac22cca5a4c49716912cbe1638b2e8dff0e5437f421185a6084218ec3b106390df61d6837c84db0b44136427185a209c2139c2d104e50ac616782b086bb0ebc1ae426f85a209ba1c2c3ad07090e061d6838086ff0eb41bf4383875a0e0a593c2d1164d2e3e08c8b8d8c42167e328859e8b5f16bc0b94b8b82a60642308c6270c21172632885c89713116c23b4b87880e13825c2c43d087e0f6a5c1c54f041a064204cc099012e004a5c0c3a50ac20ee2318c2d3012618c259ac1a516690eee1d283ba96ff115c22a83da96fb1884327c6510c9d2dee299853b0a512de624b80d306892cd61d2856107722cd416e4b7782ea05fc0944b7582fa062c0944b73875e0eac1b64b71875a0ebc1a04405880e10142a74b6f834e04a25b6c0c906892dae200803b0822012430dc6350b0f186c2c34b698866019c0f3450f8aa21274287421585a608525b3c3f703752d961f184108ae3117c22e83da85cb15c41724b6387c60bb25b0c1cf04de07325afc02f01c91fde3fb880307121fea5aec2cf091212341584b5b80462d322f6c61b0bd92d661fb84a496af00b40dd4b5587e6148c2524b538a4a129a2ccc5d90b31140e1e883d30a052d4622882cb043e02141024b4f88a210e42384b4d87d20baa2b1cb3f0ac6153a5a5c4390ffd2d26069834884b30b2412c45818b02179a599c2c516652d1e00e82ea968b017c1834b43875e04140098135032116fe33285be9683187c2d3c65f0b4d2cfe279807f89e20f6a03dc07b001201fa59ec05f06112cee166856d051a0b9259cc2cd05c92cde02f830a966b177c312c6270c492cce0d282de966300ac0618012965f13bc09882a089ff0b3c27f84550a9d2cb61d682cf0a02153a32cc093036202ca2c0c6590b012cae2f282ec9653149c22346398c9218e2593c4c5020e09ba567c3ed05df009c1774615833205cc1dc85ad0cca18722cbc63b0b2d0de61bc81730c2a197c2d74aab8b42189c329463382f205dc10a854304e118c622d821481db13d41c040e781da002c073460b80ba01d2062c43300ce0c22061c0c5018606422dcc60b0b71084e16982128beb04140c845f18cae17d22bac5750be1182e32b86308af715ec30545fb88020bda2bbc5770c65083e169820e8afb15f42fd4a938cae16e23c9c403082116463208590889706a40398166820b04040828012888f112c1e8844681ff040c07f80128e1303ec07c80128dff13d409d838085bb0b1416e44ad818e08d2253c4ad07a6129a37cc6ff0e120a1413d86f88e131bfc3c982790e111bfe141827705021bfa513ca31144e07f45674a3183f207dc0f58a309427284c55581f515252b0e5618aad03f6287a592c13702760c2a591c25f05392c861eb822f03992c7e0638012963b14e429b8b1b8082010c0c84b19805603aa58bcb171632005c00d8a0096332c5c4ec802113992c5e00c801f004a273a58ac1a505b5) (ReplayFast.packedGroup 6 0x1d6608582d3059a088410c87590ed520fe00e853905a2151c166893d12a2197e0858b6709c21be21fdc01d039e0b441698007005a06e40e683fb105a2624264865e905b25ac49a8887007623822fdc8530bf60fdc0dd802f107e20b411e884e8bf7214c43688e9133617ec32f4483890618d24cdc015004e20fc0dd83d3047208fc42746378b1218dc4ba8015003a17ec0e78b6711d22d924c4c18902f60b4416681bb176a1be2463c1cd000e06ea432c8bd1312219400e88c712eb16242f782ea918f266c432803b003a14e42a388c707ee073c02484e1021625d2463c99b10ca00ec00e81b7185201240898bb9118d30661ea844893870b3c16882d3137f078c60c81e0917b30944c483e9137e0fb445e89c2984b0f741f183e111f3073c4b381bb08ce00bc11e88b885870b0c47c83e507c6239247cc98907e223e2161c2c310f111061ea844090d30fcc4344c2387b2110211cc2cf05a2031c11c4c2181e62fb4555caab0231305e232840e9087109c59e42c390860b0a4d1c523094d25d616882cd0df20a744ba495180760122474c86d099e214a470c0a9008d21a6220884987b21292421c2cf059a20b44218849181e2642421c82d05a20b3443488e911ba25444708843003a00ec45e890108fa308c28282ed0bde17ac2c4863b0092127c4cfc10b182d254616782cd047e303c4804869859e0b344348c0f12a125ee003800f01d1254601489a313861004436803b12f522f616782cd181d21a64168243126207ac469891c90932394121895085870b0c424485b8076044c0244849859e0b4c41688dd12be21241ea81f31841212616782d105a6073400681f3184920b616782d105a611fe119823107ae003c0e64467859e0b444c88c1b12a10b0e16188f9137e07e44a342c38586119c434847f185e07cc42445fb8802216a23fc541059e152c16882d308fe0f5421a81cd001a0782241c5ed05d511fe16782d303f207cc0f1891888cf152c29c82d3059a23f423b88db08d61f2410b877085870b3c16682c311d2267c12081fd117a22a444742c3858630c4472882d11fa11fc23388ec88ff0074200803b08320bac2f285ef0bce15d42da85890bf5119e00e882d080200ec1618c2f11ae106c61986350b66103c2088485090611fc2ab84670c5a184417585e50bde15d42c482f917ee0122619c5ed168d30c6618898d059e0b3412088b9057607f40af888a98632d1c00d840100760b4416685ef0bce16242bb8049008e103c208810b04760894264829d126930be16782d30866019c0f4497b968e0b4416685ef0bce16242bb80490822042c14284c9053a25ea2fdc5770bf60be4242848308fe01242078411089e2fdc2ab8c2d8c2218b2615c41b0b692e5e5cb85ca985323e40e78974984f0ea40468172984b078448e4c2183c6247260cc3d5176700340e64b37884e2cda489c5cb0b4204623acc2d105a60b343ac827f0ddd242616782d101a6125c11c4905859e0b4c60c48d3859e0b4c5d948a982be0aea43cc909184222a44698c2310f215041678539059a2d5c15d83f702ca14a243cc9051842244c0fd887898470b3c16682bc98430b3c16682bd115230444694c1b891a08ca608c915059e05ec0c182cd0a4e306a48ac3f516ad242648482cf059a0aea484c909059e22a4469802f0a8214e416681bb07ea058c29482bc921322a44698907805e2d9a454cc11120e0904454823b1212090c48a8c1f85a20b3409284dd053930760b08b189837059c15d4c1980ba078260bc4c905393056200803b05f1304e2008b6498230b3c168823317a61234454824d1229303e29182bc981b0b1c27385b6981717142ed42dd8abe068411382dc867f0cfc1ae4c098ade2e9224ac56b08ed124624a849084af12cc115827b04ad301e299854308ed17fe0d180870bfe0eea174c039003a01242c082e8980b03cc2ac8c03833e2e365c68118980304fc280838097ff023c048801297fb12d407b825a97f706c45fac29717e92fe61598bac97ef03cc25883528c5f174431746698cd2144a5fac56d167118a61dd8bf30b9a18a2598c05d16612e060cc812d07162e041dc4bf384fe03c4259825a97e32fc40fe81fb15512fc651e81f914352bce55f8af303ee29525a5cb4b0ff52fbe083835c971b2e341dd4bed89621342068c0d1019a06425f5c715071e1b825f4c0f101e61e5a5f3c007001a01f25f2c2cf02720642133cb2104cd2f8e0f888da97c3076c5cf4bc782b2030a51dc1090321197e5e382ea8b5310a40f2459194f2057c51d41158b2202b2052c3a501e6197c1dd40a382560b1c0ca80a50296028c05485a30b3e0452052c5a90b4a167c2bc80a502292f7e1f984a4838300e40e04bdd84660f4c5ab4bdb8862079a5ecc5a10b952f5e10781dd01fd08b611680988bff0c4c2ff862297ab08ac59743a781ee0e9a5e9c0c704610e9e1d382c7096a08ac12c8bd18b9a198a2aac087010a1dda288c5550a212d4604c82148b83076c5a885c105452f3e2468b5496c72d8c0a545958aa6065421c806d0b29180e2d6860297930a2459c85330a6a2f222e0c5d10b812f362cf85a2979704940734bc9838608540c382708cd7026c3354bc788222f162bb85e6978706f40ea4bc187a20f642544bbf87ea06ea5ddc0870b292d0e306861d077516c60398b42826b)) (q (ReplayFast.packedGroup 6 0xf741f489c10a4624f4255404d8a4612aa01ec99b11fa26cc045810b007a02d405d80c111922574246823701d200ac017889b11f607c45dd403d98360bb42f2899d133623f44d9803d009a0dd4062404d81160bc40cf899b07560ebc085836d09ba25dc47e89b310720e8c026836f06220edc30e8867021e15e2026c08b033e18142ba899b11fa26cc41c83a30112013419c83c908f2121417c895d00a6120401f837880a7266c1d7838707120e2c40a874909460adc11b80c70fe50136199804c807b022c4cd83ab075e042c1b684dd12ee00f4464811310cd00f64cd88fd13660ec41d788070666022c07982ed0bca0bc44ce819f10720e8c1d680d700a600f401d82f5022e16d42cd84170af20dd42c5405381ae022c1d883af100e03cc17685e505e2067c4cd83ab02160db426e8839074615cc09780a5022e166c2bc805500a624ac4d540a587620ebc403808b033e20e429b817d0586020c052856116721f3a178c99b07560ebc47e89b3075a0ec440b881110120cd4199899d009b0eb41d882f305e215cc2da804d05fe105c18689aa9337262c4cd801d10cd266e4e283ed01160bb42f5863b18362e3c23d8bdd1336127c12680db11f62ed44e283ab13720e24285874b16e227025dac505176924ae608892a9337022c085899a97bb23245c78c1b17ba26e41b780c5818a26aa5eec1630116042c0734bb587560eb41cc4b8f938a0ebc1d689b31692257448e8bdc969b183c2d14b35971e0ee2045cb351366022c614487b891a031c43d4b35811626e45da898b075e0eb45a4895d123a232401380b9169a17bc2cc80df02920914120889b138a271c47d408b87560eb41cd808b075a0eac1cd8399070e2ed40fd82b90fce2cd43e14c2587560eb40b2839a98330f3c60c4bb5875e0eb461289b31692247447e8bb4984b270461288e9137130a661289b88a430eac1d68520984b03144d5836f18370eb43f24b61801a2d82608c3ad0762019c219830c981f14941cf4bef87560eb41cd434f869e0d34188830f0cb92f7612288c897a714141cc4bbb854a24aa5dac95d119209144e2408b82ca226a044c089011615ca5bec90711f52dc60be818513bf23d448a8166938f0fdc5ab499b89922dca4c8c3af075a2d224c4c2a5057525fe47a896b920e14a238ac3890e291fce0be81851192059c5ab87f2818b0eb41d88b45018a23c444d892b03ea27023f9c24711f51fbe1d783ad0fde0e243f94967875a0eac0b1839a92c7152429b84768b170c144d545838b16160a317c4ef0c5e2f524afc05d0852111c15a81e6920317bc2c48900927b0f64224490192022542497c0c906912386470889a8a4314841cc491d875e0eb41a14909818e2d7a47ec48b16e10d0e064834291f3058c1ce47b7881e1edc02348e191f20f8c17585e70aee23841d583af099217bc2c488fd06d924062f385770bde16242f28575080221e401d840f008e113c112819b177523f6085883d12a2224247cc029004e21dc43988f587ea2ee2478c3ad076223b6213830491d30eac1d68527073123866098890853306bc14c8b3891bb2df426848d7851e09c2467c2e711972f1420748bd81a20d123acc0510eb122e60f889f0916722cc121824513b122ce4ef824d13d122ae12f821491530cc41c3837d114b0dbc3f2489d8852112244cc4290889223e2138308910f049c09081909107100c01c81be90f70a9411b4879880200ec17b41c188060702438c4c517dd21b6008807c90cb220c11d8c1f110d215e0088078909315340f4884911060904438485389ba2d4a424c9051092247412088aa9093212442988b3049a258a429c849048609044674849859e0b3442481f3057a148c465484983e6090416782cd181e257a41dc0c1090a0cea416c3f309551ede10f81be8ed31374254454d83d2237443a82cf059a0af415d815f02ca22942a688fd0a461da22a6c5410a7210dc2a685288ed30914480454d859e0b3448282bd11ae148c47e81ef11b5119e1e8884888370b3c16688a883d31da420d887512120b3c16882d3059a08c4119801107b212340f488d7057a23c42a082cf0a9a14e416982cd0576059437f88f50a522cdc476836f0f6e076c3bc441b859e0b44118823307a60f64169801103d211e4416846708362d5c445441b96ae00cc43d841b1076226431384030cc920b6416889d059e0b445ee482d905a0b3c1668c110579119e3b4846707da0f9c472888b122a2632233c76908ce0fa441f8901114224544e34077802201da41fc2cf05a2306a233c22908cd20b616782d117a51da616782d117a61da416782d105a608c4119801107b207a445581eb115d1da616782d105a60934118823300220f6424681e9125e07ac4a5475986de0c0a32fc21904421da231bc401081d17ee245834487f7057c03e42c3803a0bb42c08046806721e41618865117a270c0e7803312ce25fc42b803b07f618d42c385fb002a00bc0248113117117ee490893903760fd40f7898c87f725fc20081cf12ce22f420884cf13220fdc47c4033839e0b4416986370bf600741fd803312d620b401d8047013e01e400681cd079e06ea019c637039e17ec1fd801d05a20b4c41f87590cbe0124025803301520734447884f879e2d5a32fc53905a2151c166865e8eb314e42a3803b12a2011c3ac8b6709c1) (ReplayFast.packedGroup 6 0x15dc21088ad07970f940458429182e11121e3c421115a01740f38243054a22d21bcc02905d50cce01088a703f222c2010c333184a00821a8c3af075a11ec23e88c3169222d20b0c021066605845f74333804200044398333066f058c5e54333817a0cca19ac87d1822224a199c889007a0bc429b854509c2228c2678b7302160cd2178c8e1111904be1ef8c2a804314fc29b82f1004225ac01082f1000204bc19983370a9214fc0c78537030a057c5ab81cf042a0b0415f83d107a62e941448b5f095a00443374337912e227c285890711450cce4838332866b227c446883d11220f7c00e8b6a86670ccc29b817d1146057c59c82c0866714dc0be8b39066a142c199889e866b225c199c15f05810c3e11a82b0825f0084178812e861b0a04181c119162a0b6a17ec991128504be2a4853708ee00bc01e854516ce04bc27082fd129a24dc267880485fb05f429b8b3905fa11ac4e58979099e088c3ec42fd85fa0eac1d687f685fb26ec4a289bd12e611ac2678826825f15240c781cf177208541ee83d107a60c3409789bb128a243c4c3886308d600e43c48219058504be0c78549042a0eac1d683b1060a04bc17e830108d61fda180c9ad06de26d217ec82304361e0a097c3ad128204bc4a1402185e2000401e853f0a6e0ebc1d683b110e6022c46688c507be0bf446885290a162d1446084190ff20dbc4618b49116a11f41e6863900410bf600089c710e50bc600088f5122a21ca097c36f0ff1000600088f1025d014e0008c11115a07d4029416b83ea2362097c053025e00020a3cbc516c904be60881f503f6246a029c001119a014c47f83ad07620c141e88bb8818b10044d040c180220392029c0011822014c05fc1fd03e224b2029c8f10003014c4b38000817b058c1d583ad181d029e21481e681431004475406f834a158433382de80a7000446088bb004600f41f182eb0bd218e42f7858d00a20eac1d683b107360e6447481430a0a23340378419025e10ea01fc3ab075a014a010c43b08d622c2000c03d0182000446088d1118a22ec034817d030a059c60d808b07c2008c17685eb0c7617942ba8829075e0e8c1d6836f06e2230c5a488b508fa008426584cd0b6a107417e862d0c2202841a88353007e0bda050c3ab075e0ec4406838b0e89022e20088be804311f41d5817d093e14141c4838d0ea62fd41604003824a2dca000c0c5018200f448e802107c6008c0008003134e26bc23d82ed0bca16d402ac4011329000e011803d07c624741d18051011620d44db80030c4e17942f785e70aea17c42c4857706060c041b88997080200ec187805505f1022e01182f10eb1000e48e8860800303140608021007a24741e38001134e26dc028841d083e218448e80030152250a02ac4110092132c2668c2d17ed000e001802307c60bb42f7858d014e179c2bb8835074601bc0a28b650586132c26680370cb9000e1f18035014100061e580c501820084011803d07c60e8c17685e50bde18142c68055106626bc42f816b0676000c00080bd017e022c22980a7028e028605082c2828f180c18940a78046051c053806e82d7008c1f182ed0bca15d40b58879132905ae41983a3022e114c275802307c60bb42f5863b07960e2424f84cb099a16dc316861d066605ac1dd43338bb20c4a08bc3ab0fcd015606280c10042008c01e83e305da179430283cb078e01441b783370676000408b886f0bce15dc2f7858900460f8c5b2840f00aa01242ab82851841045e1e580c1018a0084011803d07c60bb42f2860506de0cec19b80010bce15dc1e3811716c90c4600481e6822f0f8c17685ef0b12133c08b810b024a012442a4117899e0eac1d687f5180a1c32010c91d007a260c4c9898507c211ec08b80f506661064010831086672edc3ac40f588022602010c3a3105e107401e84cb099a107c297863f08320f1c010847b07c2216407a86070aee103c0fb847081eb10741d1841f0c5a1844312836f00a20eac1d683b1066e0cec00080f5017e0d5402a83bb069e203a02ac147014e01540374117932624744c2803d00a220bc1d1811712a6031c19988e7066a105c21089230a92063c1248969054a08c445581e2866b0dbc23d83e10eb217e42be863b0af616cc24f833706760ff41ff84010a0e142407a8b9a866701441f0836f08f620bc1d18335066e0cec07a83330eb217e42be863b0b66127c1fe83ff0802141c2848b9a866b18242fb83030667106447a898e822f0dbc08b86090bee0c0c20c82430623263c47a88e6861b0ebc1d6892e818b030406242f387560ec4161840f025f027c232832e818b03140118986818b26a402889bd007a24744d883e1075e0eb41798986818300f409780c50182261c011803d07c623f44d88051075e0eb4179c3b10fc61f943ed82ed066a17942b982f313310bc62f88b2a8183031429f830d07c622a447e80c105e226d2186c8fd0a7e22a44c242ff8852110a17ac64308e103164d480c5135a0bc61d583ad0fca1f9c1c485230fd904be46088c511fa230c29f88a8822f0dbc41d40c180460bb42f285f10181043e0638236818b07f448388ee818310643ac81fd120e23ca05ac3f30a462272052c3ad07622d12045c3ad07621f7202ac583008d00f601e898a80a714941cc403d9336014c01e802700522df446440539336))) (q (q (ReplayFast.packedGroup 6 0x17bc2f38a930b1215dc3db452f8412078a290c8fd117904760cf811c8a1308942df41e983d22192133c04304cd141e5f88af285df0f8c17744eb80460bb2266c2cb184d0de61f88378839315bc59c41038206072225ec0fd11ad0cfe25e833e8997066432b44ad8ac2178a0b0c0d702c112ae1d686fe86ab0d544884485857a12061608139056111a606180ea84b312cc12c445380ba0164109444b82fe05dc0b341c9839209c220ec3c915690f361e6824304822a2a1e6ca7f049a2bea1e4c3c915fa093454043c98486090454743c7892208da1c8c3b1012a0642179c17f05e50dde0ce8118869b1cdc06d870485f3066c0cf86d485e706a40b3844b00e21c2214cc05d03cd08ee29a853d0a5103162b682988117069c5d5807300e201ae3848128805315640cf8b4317ed007e126824511bd000e0018029131e0f1c0018029131e0fcc00f88e70a46091c120896912a6137424684a48053000c00f88e703f224ea00fc02107ee000c47e835500aa261405d88590032073c4b4811310b616142cb80df16ae22340a480c5130d000e00182f3003e00a4035800106660f1c43b889f047607cc442887b10f901ae00e805507c625d442d4029907a21141238000803f000c13a839105e601541f180350042009c05d82ed0bde179c2cc85890aee216c208883d09922d4c0458149050a037a001c2f3003e000c44481f7126d000e00f82f309ba000c1998241005220f40fe8851179e21aa014c01f00520f8c02a800306660bb401a85e70aee103c2f2839101760bcc01d82c30ae608940358880803f0bcc1aa801f10ee073c444401f85f200d41f18001003e0bb42f385770822132406b8b7516e50be602a803507c6000400f82ed0bce15dc208840f0aae17bc2c485e50c0a15d41c880bb09360e8c1e4882b108a00ec43c895105f20b0c227810d02220d345f680870c9619542d685b706ee120419d43c9839e0d521c8c2f300aa0f8c47e849b006a2254000801f05da17942f785e70aea16242bb83910822103c2ab88610076254417c8bf717da183432543918002007c02a83e305da17bc2c4801f10b62182179c05507220f2401388fd10c20f8c17685e70aee00d401d82f287930084199891d083a23ca1c8c3910792114c19983c7000623fc4bc823b079a2582229c391004e0f8c17685e70aee01a401a8411081e132423283fd00aa00d41f1802705da179c2bb8411081e155c480886a87fb0fcc5aa852318450f261c8805507c60d54010802705da17bc2c481cf122a21ac42d897887230ff40018333004e01541f182ed0bce15dc2f5861909ba01a401a8b530792103c2358945014a25041b7843907210f2621b85490a6e11dc01383e305da179c2bb85ef0b12036c229846b0791114e01a83ab075a103421dc81b10320ffe2ac8b8087fb01541f1803507fa008401382ed0bde179c2c48577081e11ac49b885b10990ff602a83e3006a0ff447182e70bde179c2c4857708220a14422801d12a10ff61f1803500520bb42f785e70b1215dc20881f909922dcc08583c992a221321aac05512160f8c1aa82ed0bde16241e4805512160d541f182ed0bce15dc0858b730992304a1e4c951108d0d56013802900422352062c0c507be14844c740f587ee1da2062c8590032035c5ba896916e6044c2648b6a8143240c1208964811725cc43180838032216a02ac98110ba189c2f38577006a0eac1d7805501060db202ac90d00aa23ac01080d7039e2dd2041c4c916c9015602a89a5127e07e44d08243049a09244aa843b12d9015602a80010666224400184ab12d9015602a824112a90156123896d091a243449f825f04660a940f58924806f031c07540358802217420084850116269401a800100420ccc44880a1024a00ac1218955018e114a01ac4010116269407a801d10620ffc1e283c90746091417685e50bde18142cc858912aa26444cb8035017600da01ac4010116269412289551322265c07a801d078a0bb42f286050792036419d8111080203d404589a501b200d4418810d07460ffc1e4801d078a0bb42f28605048a25544c8899706720d5430985ad0c1e179c2bb83fd06ea0ddc02a862b11e213340628469082900d600e83c505da179401a857301060b0a045c401090a000c04584dd01ea007441883ff078a0f241d583af074623f41b68997021602ec17685e50bde18142cc8589006f0ce419d80df025a012c0248195006e00d45a68354890b10044b684ad080225b406b8b750226100424289a501ea007441883c507560eb41d888fd16e6265c26480bb05da1c7438b871b0bca17bc2f380890b3216242bb80df00921054096838b006e157430a44ad88020004010833311220284255c23b079a2552242c24904960084050443b8666049421d4479952615fa21dc333018e10ec015845382be039221dc00105e110861ec83d30891107e02e81e4883b24740018971047625641e6c0c702be2c62001c4dd00050f1e199800105e2268c1b5815f01cd0d462c485f28667008401e88a7066623341e383508797097c11943c787ca22ec01482eb0bce15dc1f983cb115a07ac458435191a20d441d6800110e60ccc4668b37118200f401088a707ca022c45d8029079a0f4417685e5078e16d21e6c8a7005223441a883e505d60eb459b88c107ca022c2f285e70b6a) (ReplayFast.packedGroup 6 0x1e2638b800507ea075c13a832b03711e1e3c886110f4d1e0e078876b81b61daa314c19f0c5118fe1e48a62879b0f3431f476b83262d8c08c466794de07ac533458d8b1a1972002c0050cce1dac0fc81b703a607ac1048a310386024c05883d30a96152431c8ad1048229b4015815f08d11dae333858d87a20f3c2c6476997f201f23acc5850c6d039601580e487230f441e7846303620a242a5839088df157423783ba8e93075c13a86108dff2f3408c46ef819e0642333c005036e199c518867b87a20f3c0e981d7041219740f28289176519ce5ec8bf282a3036c0a84667800a19cc0db81d7052e06dc33346738d1e197400281eb03f206dc1ee81d304122b7433985e70aee18dc56d467386f22b6232dc1b71166278c12089f88b2f1cdc1c1414d82da0532297c65b0a1905461c784cb16820542187c673044a197a002c0050a6a0c3c2cb8b390c0e05dc0d781d50a6a150c0eb83f709c214bc306867b0cbe070c37982850d771e1c10c86d88cf7089410d867303861a5c14286708ce719ec142827b0ce519ee35482790cf514be1e883cf0a96150c10486ff0a5d165e0ea83d1079e152c29a854303ae0fdc27086bb0bc605dc0d681a905761bbc2cb860d0dff0a945b081e48ddf070c10486f90c191aee32e81c304121a3c30686bb044209dc35346bb8fae09ec3c8460d8c1a292c0f68ad48d1f088c11286b68cfb29340fd8b0a8c1b07ec0f78a28861f001429a830f1672181c306465f8cbe0a1413d86fc8cbf1eac13c8724861f00140ea83d307a20f3c0eb83f7005a0c3c23183230cbb197c111822504361a3a2cbc65d0446086c2cb465d8cba085c14187868cbb1c1c14287d68b2f165c14286ee8c8300ac32a45f78e2e1fa2189c3130bed18fe55e8a61048a2ac2316c78904321b6a301c05b0cb916de159860a827b1b6411087d6826f04dc09e82be88db1fa421c87ec800b11b400283d1079e0c8c23181d30412027c2db83dd0c5a07bc54b8603153118b61ee862c87230e442f145f3827e0ac22c0c581009511b6002846c8a0f298c2358a6488db11b436583f909ba11b413a83d1079e14d408d8ba50512141c231831f0cf9141e23683f909ba074c08d82090b6e02a43338a1103de2872236c27507a20f3c29a8223044a086c1fc84dd08da118c3478697063e2e9414486930ce217e4345446d83a6089411183dd0a6a08242db850700d21adc5d280770be62afc55b8abb14ca11b400e890105dd18b655b86031575141e283846b0bef2a740f68a1c8be711ac0f78a9a8bb3025c2f945b98806220c2dc840e8b6f27ac0f789e4862707ec0f78a1085e722cc4f6422d8ab606743204005800a17dc1e883cf045a0c8c23182f305c21964016862c845b0cac13a8bfb03731f4c308881a800b17dc189831f077a0f0c1b3836906be1b0c1fb823b07a20f3c2318275089a1fac0e781b9045a0a2438885a110261e8c4058005103d168607980f10f4908b6022829d045a0af2189c5f704ea14d418985a10da61b6430886bb174a0a2437f45a18bee0c4c13a8535065e118432f8ba5051219f2258c49d0b41001625882c90009168646e83ba862709d414b820f82361b4c099c6110d75046e11087d2816f127440f4045830218fc1074005893a154404383a903361344329864b0b4217640b98c0d0b6e046408d8313016e015c27280db01ba011409980048e6f04fc09d82be8de719e410c86f2845b08b40c38bd6845b152c2a48543032208b4139471b8bf21cd237fc6790d4e17e60cf85f88cfb08643c3875d0de619f43c2465f8cbe1aec10b86948cfb068c2fcc4b301e215643a445f787ee09d429a81cf03721c6c39b82e1174a0a242fb85f9044a1b14112821b0dfe0ef411d86ce8bf3086c11283f70a7a14d42fc86970ce21a2c34985570dfe03c40cf8699057214a433e838701b62cd23a4c3bb0c421d162cf85c90c9e096408c824509a11cde38d822504460f441e786b505e6163238dc2970e2f088c3e147058456096237fc439093a1bfc4ff8ac708f22c42179c1b9039e150c17946ff8872127458946d58aa21274268466f8ab2067c1dd4391839a001c02186550721199e03d82b9094e0fe232ec15500e901de01580768caf0ef4294465580b6055403e464386d20d9c14e464197e6302c16d463f855601945d646398a96152411a8233054e032c0c8462d839e17de2fb85e282c7058c07345f380ba083a179c2f30be5188e06d8b8c8c3704640b6814a8c270ae403d4611834a12b2306c1ab00f503962a5854902be030c07245e38bc618260c380b2895b15845cc84ac8b0b186c023430f8a7a14d40e182090b0a14a40b282bb061e01f2303c1b11671180e01d82c28bf31184197430f8022016c1874585841214f42a485350a860af4160813902b6161432045f787a20f3c2c683d10b5a0a6402e82b300f901de0af807701c917ce2d68093174602cc14e81770352262413942f387a215242d680930532017403e815f02ca056c5f280ff05e60a722c2c585056117c60b2807a8bd3070c25e45e387a20f3c2a5858b01660e4404984628b7f12cc5e845b38b022d1a2d6c093041d11be311863f08dd165e111821b0ed5163619184628b1705d40c080b28b0b032c11a4479803a00e44418479008d0c5e18b8b3c8b07232c175457d835202ca2bdc0390bca)) (q (ReplayFast.packedGroup 6 0x150c014869f17d904ce0cf80db171a05b40a580690cb1046e22d85350266083c08d813d167218040d587570db201b439287ab01e2068c09e83a5061e036c0a880a30bf9046e10781330ece116c230853d0a6a11342ac811b0ed219e437e8719044212cc3838b3902ea06ac373806d077617fc1ff862105f61c8c307838506620cf41a987208ed3046c10781330f1109fe353827f01b61da4372478988b619fc3d1411b841e116c08d867904421804383411b8c020a1408d420f844a1b3411286770f12116c187820f0f131804347413382661faa3b4c6a701e2127436d82b9056a1a1c3ee80db12251d1607884b30e8904ce3b4813308b61c7c13a845b0bf21e8a3b4c2250d9a089409982750cee083e112820e8267180413a868f0237116c099845b02351d9e00285708e6b04a45dc81d68777068c1dd471789521c061eb83d908c51b9607884b309d91b8e24d823a8d3f0cc434f467f8ab219fa36ec5510332143a2fac54b0a9202cc039815500e217d2221c42308851b0e29a86b4829b064c1dc86210c3e167c2d3814d0231143e1c7849d0a1e0ee235cc42308891ad614486068607067406d83028d53042c1b646a38126070c0e98b57037602cc0048177175a08bc139469f89361262349c64b09361342344cb5703a519a624b83da808b14d40d880930c022e942a585490cd20114003800b147518061448bc90386180233fcbc30c5119ee0de81d28cd316b432c805d0ed1195e00284448bb3176410c8766823b14d429e8656800b00141968669023a19ce10c82170d6919a6002832d000a047422d863d8d2218e611087648c3b171412c452b8ab21274295411d823a3024002452b876a143e310861f0c9e191c268852b0a1d183603081e48bc720142fc879e8b5f17442d7457f893a1f6208ec11d065a0012189ca31062504762bf811d000a116c35a82170d21176635c85b5842e1a4a2bfc11d000a116c11082190ec913a61ca863c88170d7c351411d881604743628005065213a2276caab09a113a608e8675023a14d427681ab16720a2427444ed850a0474002845b07a214d42a1807b09d20a2459c817704de13b415281e289db1f3c1fa860c89d31b04142820f8bf21a7208ec219000a116c378811d0432083a265c06d0e4d083e002845b06521dba08ec219000a0474265820f09d1132e22d81ab17ea1dca107c19b0432116c03681510996083c3b944e988b6102c39644cb88b6102c3c5411d8432001422d84cb04320472265c45b0a6a06ac59c8275051217e43ad411d823a1c9a20ec5590775102e3d3829707230fdc0eb411d850a156408e420f89461e9a055c10704e5012e2ac849d0839001629a820f174a02ac388800507e6083c3d38535174a02ac1fa83d307a20f74265860703620a240e985e3065606f41c8820d01ca0c5c223863905720ad429387130aae089429e844d07920bcc20585d90dca1b7436f83a5059212cc18a82570dc617241c1862b0caa13b427480150b6a15fc02545d98b421c721a9c0f706a516860cc83bb0c42172437d82570e01132e112820f0a6a2e940558674883b0e3c33484ca82e317645d640ab8c3a05c41b387eb000a083c0b887170cb60d7c17282890b4209d408580e7083a0fd40e9867b037a1e8c33980aa8cb7036c3a640ab8cb6046405581930d0d18760b88367083a1874317c2250d89187610780050e2e0894107817105ca0a2413a841d021600141fa83f307a6111c03d82b501ce08cc1e483cd03a62c5c1798351037a03cc341819301b604642cd86a10b8a2fca0b8c41d041e00141f987b702e21e9c30e86238d8608643b8461d8d161e443c4852f84f217e20b8c1710ff6083c00283f30f4e0014107841d0f6e05c4085865f0a5e1faa2fec7c1056a209a297c6c3086e14bc15982b90ab2067c2fc83bb0f1a1eb42fe861e8a5f15642fc811d0e6905c6230817088df113415982b90d621b5c2738c0d093a14ba0b8c171083a11ba0b8c005041e1c5c3db841d000a0fcc10787a70a6a10dc3f98225167209d40cf81708bfb191c24e84e70a1904760cf83bb0c3e169c06d8b8d023a05b4054814a88df08943604315859218ba0b8c55d089a05c434486230d5105c62ae85f90cfe1a7c1dd846f01b6187430f8b8d023a17f42d3817102da03cc18a814b002e0d423f9c00507ea075c170820e8c4703c431147b7841e00141fa874b8512075a398c28d09c1199e54f81ed143d10761958535041e06c4303809f021600141fa83f307a61e9c14481d30bc60e44104820d01ca18e420e465b93b207ac4ed441d883a0bca31fc74b0bf21cc220ec3dd079a00ec20e8667058629f41218a5e883b00ec08580dd058610741a8834b06d90f261e4863f0f6e2b021a8c03b182a0d4402342f38cb60bca382c7dd04321d7438287608fbb1a9c359870581e21c123ecc50d0a5613423e7c7cf142a07ac51447cf83ee07b454a47858da608643c2472b8d0e086439547b7848a093455947a78a6a150c14b84e08f23086c11286968d17086c112868a8f13089410d86928e2f0ae4223458d81b61d3a237c19f08dd08b60788258841f00141fa81d704ea1c5c3c4822d06ce083a116c58d000a0fd40e981c30e2e1e243c881bd03ae09d409e87a704421edc11683690cf11ede2c684610f120cba3d3c7170f911e4635382210f21) (q (ReplayFast.packedGroup 6 0x51417c81ff0e5a1a5c3bb806d01b615541d480a3039205dc15a8763058e04ac0a585a50af203cc07887810ebe2c9c324835c81471a5c22c877707520ae439680db04ea0a243af80f101460ad43b141ff81de053610c86c4828b00a410780ef06521aea077c119057203bc01482b5041e0b9419482750e560a240c980db0e0a172c2e385ab0ba2051410c86b30d4e076c095822b053d05163b08695025601b40a5411981de0ca407782e50512051410c8275041e00a436d86a70966046436a872b0c960acc2e28704828b00a4077820f06521dc208cc0db0326154424e86e481df03bc19680ec81df03b422c8315029e086401481190d920ea404682b904321a140c982cb050a036c15a80ef0d62076c095814505121a94078822b02e6175414f4145800a29ac03b8bb90f9d046607683150572053c10c81450d020a1410c81190d39051622b84550572086400285350a860a2459c817502ee09bc3348681050a156429e80db029a0e1c1c583810d7d03b618a814f0432083c01480ed056a14d4303827505721b0c13f4119833e15643a2862107720e1c2de80f109660e9416580db04a2046424d859b0476171421b8bf3045a080410182430b4605140ff427f8f461d3412787ba81db1e142ac82b90d0e064c29a8543050a036c0a68387071609fc3688289167205d40bb82b501da19241374315862e053c18a832d0679094606d819309a213b4329864d02da16ac2e1814b03ee094219ec2190d810c5e18a820f0ff50c5618a814f041e00a418b832d043214d4226833d06a609d414486cf04320b2c2ac819f074a1a8425987450c56139c3574353967206ac15f433d84320acc34143178ab20e941658535062e181c13a833d05661ad4401844d0f3615640cf83a509661d1431584e70f650cf630382750d6a1c6a18bc219059614d422686870db60a140d582b316721acc14484e70e0a16fc3534315829e0c5c18a4331871604b430a43178a6a181c13a8559033e143c3f64315850a08642ac819f0a1e1b3a17dca5b03de299212dc1ef145d083e10d814f80521db2077c42d03c50396112821b0d2100a6072832b01de00a410740e581de039422d814f04421b2a0a7c45b0f9104ce3ea82210da5046e2a8857e81df03bc01480e504460cac3e340ef8d1e039601480e501de0cac38e40ef88b603bc072871e81df0394112867681cb053c077814f00520394317832b012614d40d58b3904ea0acc15c844d104a1efc300855309ce1ea41d385f510410396072832b04b5039629a825b0c0e09d40a780290ea618043d482fb029e096c014875301b6001422d84430362024c002865902662d5c072811a85f70ad412787be84b708940a786cc849f04ac11580db01e2064c08c87830b3a07dc2e1824e829f053c22d87e884af07e40fb8a0c841f116c3fd414f8aae00a422e853d029e083c15c82b30d860cac32c831702ca165c230844d0f4220243dc881709660ea418a420f8a6a053c0d8860704ea024c014845b08ba001412b832b0cb22d5c07286b904b60ad414c820f01b618fa12dc00508b61ae41958b4b000a19645ab845d062e155c230853d089a04cc0de8209041e036c3aa87330e8e127416484b317e60ea42e385c90c8e18ac28984e5070e165c3a842578a6a1ad40a7c45b0c020c3c112802908c20014226814f05720acc2218257044a096c2598225094e1b1c2ab8439093a2724268864b181a1ab212dc5570d561a6c21c849d09ce1434330864f17da102a12bc2b90aae1b2435286d7075212cc21c846e829f116c300830f029e0894341822504ae0ad40c980f101b60464357859b0456187212bc1930aae089406d86e504ab1274367414f844a1a8209ec079062504ce3448658823708241074045805a182a014c0450052116c3884029808a116c014811b0fae067c14084ac823700a4022811b0ece00141d9845b027a197c14e867f0f0d00a6014804501df116c400402982361d9c0228029056a156422e8659053216b40de86290c0204ca014c5590a6a181c13a81b10126116c2a585490cb201a4300814f0e3601c40aa85f517f206440de81c5021218a406580290f49011607787130446011407787ca808b046c0d880ef0126116c22e80050cb22d5c07286b9008a0ae415a82990b1a083e283815183f207ac5364045823614d430380ef0d86196403481b104ea067c2ae8093029e1e74078874f056617d402281bd172e2ff412a822b0f79053e0cf81510bc503be11182fb0e060bec107855d02361d9c22d845d000a14d430382750cb22d5c35c80ef05720ad414c85ad037a1bec259814f0dbe095c2e585c50c4a192c1da84d1070e1b8a0a7c55d0b4103be32c80690a6a181c13a855d0df6053c25986590a6a06c430382750126152c29e85490a860cc42fa8155008a06440de81c501de042412d80cd01961714349849886632fac29586e8829f12cc2ae814303322fac1dc86210c3e17242d3814f02da19ec12d42fb8446083c17d829d0cfe1e3a099c5350572067c20e861f0b4e181c13a813285f7046c10785350c0e024c0d8865904ea15743b3854b0a920bec038815500e617d45fc8191037a07143148013019600a43cb42fb8a6a181c13a819f083a187c2d3855d0bf204ce099872e841f046c3b38005027b150c3514029833e1074310864f0a7a) (ReplayFast.packedGroup 6 0xa1c100448b89161482258c4b10575089e0d0822689a7134c26c854e88eb11cc23a84868ab30fc41f18aa885db0fb417641d1852e07421c0c56b09c10d461c083508aab0074272455386b6131a2a8c275167114ae1f182ef080219920dbc5690c0d068e0d181b6844f113c11345118802051a284c3e309cf189c5e2863687d30fa45a344e58b660122249c1ab17e910360d7828b01fa103413742f5889e0bd2146c28d097609bc0bb8b3a814b0f3c1eb80a48683124c1a044b3834e2f92251c1b11675125e28c844089130e3c0cc8510885f146422340df89ca037a20ec423084a153a206c53316710fee2b883db0852084a1efc42308522e421dcc4e905c6153a1d4c3b907522adc1ef8ab487d7128425183da877705e4109437b84f21d7a1bac095011e0c221b9c45300f90d4e0498214869f10a414c40ab898a02aa19dcae1048229ea0a3c1470c4d037e06f8ab8867306bc23840ed961603b452642f9885e0dec18542f783860852149c4bb05250bae1538b2685d3000c24342dd875e2ef2113c227081503ae1f984448187030c07480eb023e2e2a13ec08705b9028e2ac80a2843f091455641e9914e007c48141bf8a320be2076c1f515ad01860f0806101d906de2ae8509077504560ca858e81a7034c438411185060a04389410d83d221d206fc1b709ca122205cc3e907c60fb458940b587c60faa052cb7f08ed015e1a98ad9156e07c45274051927201444c68057120a07ec445405780a2263449c81ef1241014649c88d3124207ac472804f859e05ec0c182cd11ea0af415d8915092d00ae4318987007a0f8c01588f70042009c17585e5017202d402889a9182202944948897009e15ca028c0b5130e00f41f1802b11ee008401382eb0bce15dc2f28a93017200d441b83a301be000c17481bf0ae60b0c207810d022202140288057043e045206fc0b50bce15dc2f5863b0bde16642f286050aea261c01588f70042009c05c803d006a0f8c41b83ab075e26f4259827d048a037c4ad810b022226444d8833b06720dcc1ba836d09922664206849f05ee154c1a7427d805623dc01080b50bde16244c3802701b6012205dc0a9083902d601d8998805702ec13e80b5005609f649481eb128900ae4de824d118a25140fb889700ba00ac1fd40bb937607e44a240b9817602e413e44b388fa11ec13ec95b132226c20b6c27b045612cc273816d04f9144e2b7847682db17142e7816c8a1f148c22444fd827e2e9a27cc4f909fa0f6a03ac02d00e9011e1ea8444802f005c023450d8cce07dc0f58a328a0f002c42b44ed96360732272c4e5049a090c53e44e9855a2f6a272ca5f048a2aba268c491046512e61e984c6891f124c247854e896f1fb424e87ea89132a1c1208af8890f1224243854e896313dc15841a58ac20692256c4b9096e0f6a149c293169d0eee2ae83ba892f149c0b3447181fa04a2237c48b06811186237822108c111be35b82230d95118634787d288830f3c220442b885e0c1217cc53d0a6211da0d2c1a505f1000e001803c85b3157c5d082d8883b00ec23583df0eb1099e0658266840b086c10243bd862610721d4c3f107790cfe27a84e88203040419f434f87520d3a20eca13083a289c0f88a3e86a70d4c0fe81f5152d0d4e51581f3142d0c0e55f835314a90b7e0cb82de85b7157416d42df86060b7a20eca1303e6289a1c0c38103ea07f44f2440b972a0c0e2f0830287d70fb456043bd87d20f8c55f43b987ca0fac1f88b0c876f18443f343b594ea29e44528a76874f002c43643a593ea279c0f989ee80b7016c03e438193a207cc4e7435383e22b721a8c9d5117227aa08cc20902310d1e5a3801d0b01034e24b80d2867b2b240f98aa486632a9c0f98aca862f0e2c3f243158aba067c31942df8abe0b7a181c55f08e10be65cc8b3285eb157431942db85ea0eda165c1a50ac22e0a150c5590961096616384b304f608ac33185cd0bae05b612c816d05410a9e3248870853f075c13181d284ff0bcc1e48351079909f632586d484a308b400940d381a60d1a0c9c19301b6186a127c37d028108b62a5854901961bba10bc55b05b5083e14286dc840705dc304420181e60c0a0a5c54b0a7a152429a814a83ff10ac184414f891a2d620a6c05b00b206420a2c00700120272099c0cf054e08c208cc42d03c903b60328190805300a41b480ed0a6a00a45d281450cba150c2f481190442088c36c86a704fa088c3088132828b00a41b48144829710140e6414581da046411187fb023200a40a28093000a2e8c5ab8748828b0464111821701da1dc208cc0290a6a2e943e140ed80520cb422d80ed02320884348411988b614d45d2876481db14d45d28672814703dc1984029814600a408c86f104361c42051c20f0232051405182b9029e085c3e440a38232053c10b820f0fa6052c0a28119041e028c29a86070d6a03b413a82b50eae1eac12787c0829700a40a285350146001408c86b90a7a0c9c1de87170a51051608c814f042e083c3e48119041e051418a881c828b0cac051412b97ce0732060c02b018201f208cc32d0147028c08c82190ce9046601486f10147028c01480f10232053401480a301e20464014877281e319cc31e40a38052028c078863901e200a434840f1814619ca077c3e30585028e10780290a860ae407786bb08b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c982ef0bde162413a808900aa21ba046c083007e151413a853709c2062c0de827102c205f459c8b750df100fe00d803f0055020e05f8083011902fe0018275031615140de82710106006c015808d0a4a0eac1d6839d06660594123823d10ee237c246882d046623fc152816a811b0234481824b114d0236123824911a1020e00d89670055015600c804901060152044c97d11a2044c43740278112009c00e8840811322ec00c885880a702a449d404d88f611f4479899111bd007e26c874e80370eac1d6801b0fea0e1c1d783b1003e03645a480dd0112241c4e38b67009a002439e830700a60232044c3ad075e03645a4801f0756006c3fa83b1017e2d14180808903f20bf41b7894081bb007c1c3853f0a6e037206cc01f070e14fc29b80d901bb14a412c40d9875a0ebc2378387062e013400f83ab075a006c3fa80dd017f03640798c11017e05ac47f40f3860207f404440dd870e0c5c02683ab075a006c3fa83b1168a022406e836f12b2057c12088c281bb255c0af82411181036644f8877112a07cc1b78334811b224c1b7889480a70524029404d82fa061448389c702cd007e00d8387003e0fcc026808d16e203cc06c83d90a1d03661d580dd01b21e62079c53f030a0adc44e82b081bb062c2a2838d04e503661d587b1075a1fd41d787f1096a03dc5ea822b0ba617242918b5504ba0af40de81d0809b007c246804c811b007c2918348811323bc1b788f2803f09641d5801b022e05f400f8275011207243e3408984ea0eac2a2828307021ff200fc3ab00360eb43fa80d901121c3c08b818f003e05a406e82b9056e1f1c3d8808d09de176c2e78be105461dbc0ec866c81bb0eac00d83af0fe2007c07b879901121c3c08b843f087a063c0c5854518120bdc14784bd0206072c15d826f16420f6a00fc3ab00360eb43fa801f01b304b4098873d056e1ec200fc01b075602243878117031e007c06e87c701b206840cb86c10e7a2e8c0af833281bb302408b401f80360eac044870f022e007c60487c6803f035c00d83ab01121c3c1c38117075a0ec447687f5075e05f40c280d90342065c360873d16e20adc0b3801f0f620d3c5a486450b1a1dbc1b781db124d036616283ab07621f7c1d787f1031e0e8c04685dd0bbe172426681730ede021c3608631037a2ff417b8798811b0eac2a282170ffa0a6c1c04089870e14141d583ad00361fd41d887df075e1fc41d180f303d21cf45b882b9056e1f1c3d882c5033a0a042778131011a1dbc0b780dd01b2007c1148393165e185c2ea808902e505be1d583ad0fea04c4277819d058a0ebc3f880f30a920e8c1bb86ff02de166a0f4c3af0756006c3f880f3075a1fd406d812d00021dac14083710f8d006e00d8316811b0b1c04685af175d006e00d8117075a088c0f4838b04ea05f41d6828103920a4a0f4c22300360ae40f4811182221f2c142870283d3045c2a481e90929088e12c82b90c221f0a0f4c387075a0ec44768b710a4607a40af855083d30ebc1d685808037042c08b8465070e0eb418b850b04ee00f401a83890aba07a41f2840f0c6a161c2f6837910b2006c4a8804900ab00e402a41e9870e0c5c4b18551122a07a4111455d8a7e14dc1d683b111e20c145e0852883d30ebc1d6891d132211bc0f4455182fa06140b382f101ae00021c4c4c9053600f44b48855006a051a149c7c507121f3213bc2770572096213bc275022e15143e1828304ee1fac3ca838105260e360de80028487090c471425987560eb428587e6822f045c18b4223875a23cc45288ee822f096408b87e904461f0a12cc3ab071a096406b82b9088e2d2c0af8001113d0e361c683ab075a0ae43fb438d8aba0e32285c5990fd90e3612c853702fa2ce413a83ad05721fbc06b838d024a0e2a1c6c0f318050e2e38a870c86e314dc0be855084b30e1c0c2817d04b2059c18b434987560eb41a487ff0fea0e3439e434987161d0c1c4873a84b30ccc2bc83870756142c4c8859704b22d2c4b085a10482271c47f4259870e15e4285859711fa0eac1d687f70b3a1fe41d887e1089e0e2c3a1855d132214dc1d783a3003e2d5c1e98349007a141c2d0858f08d60dc416587cd05661ad45fd87b50f3e096440245a192c209144e5459d875a16661c487e48447088c165438b87160e3c3fc45978a7e14dc47e85288b1f0eb41d88b4507561fdc4a0846b0079142e2bc83ad0b1e22944da8597136a0e1c29f85370a5226dc28587ec8b2f0eb445289c711e607e44a1458f862e0eb41d88b4507561f943f387e907121fb415c87c3044625022bcc3ad07622d141d78579122a16060508b490b02163445289af049a23ba2c6c9b7049a23ca2c0c3ad1182229446140a1803e234445382431169007e00f80a0862f0eb408b83170e7115fe1ec83d3088915e629184468ae700e401d80548ac30f841f28902891f0b342b7848e815702ac14e443381b62812208c411133e012220aca7b14e2090c52e404d87e60132033c067086607920b7c5cf02dd03f629b8535037a00cc0c88b1d01fa1c2422981cc8827150c29a84e0878b10541e284128ab71e4435d41f783ee2b0a1f8c209062507de0fb81f914b1087e10f8aa085d300cc17442018ab6080217bc45b05ed0ce61f684ea816b0fc405a428b85160ce2290c05d09d11366142863e8403) (ReplayFast.packedGroup 6 0x9c622e81c50386071c16982c105760e9c1f5823b06c60e6c084813f0041095e12b8a0103f6299212ec09304ba2e8c2be8b9103a6070c0e381d700ca0b4c16082bb053a13dc0ef827107f2069a138c4d509b6009212ecb910a42074c0e181d701260b4c12e801b04e20aea12ecb910a420b4c12e426b903a10ec3a6413785ba04da0edc4c70049065e21483da826f0b4c1038277014e0084008810881370ba45aa406583ae0a4c14b802905c6076c0cb81d3038a070c0e382d31652019404d8137088e1464012857f098d077601282b100a6131a09bc35f065d02de05b86cd044a2072032c297052a0b8416982130852019413b80210212004416281e680cb10a417082e305a60b1c01881dd00ca04dc010851906b600920eec2d303ce0414135413785c204dc0ee8167057d0b1e1708bcb017e0acc12ac009014d02de12a8225016d0b1615a80c309720bfa149c1db03a6070c0eb829305a6135c26f80d1085e195c012429380520a741b4829285470aac15d42938506026c197428385a6084c05e827785560194053426b85560082129c35b0211076e0cb80930cb2162c1ef81d30386075c1698445088e001428c826a832f075c0cb82970052076c309844682e305c4112865b0e15076e4af8b90832f074c0e181c703ae0b4c0ed819704ee19ac222844707b2147419780d106be094a140c5190a3a009213bc20904ed076e0e981c50386075c16983d3000a076c13b866b088e146428e832f004a0da426b829c84ef114c0e182d30a42029c1038271855609ae05e825d853a096626b84df0049076e22982d301262e4429080a70556111c05882b70a3a00841d381db0049094e26b84c6848f14e42a5847680ff01fc2244243895a1382091c11f02460082115c409167d08a65c981ba844727c40c28ad883a3275452a8a23149e06160e8821b0309076622f81d8843f104c24a421787ea0bfa10ac56508ee00140148b7f0942104a0fcc1bd0066008407f808283e300145ab41e987ea065a0edc35b080e09ac084836b098d07662a18535000a00a4211844307d613820e8c185044a11e20e0c109004105ce21f856501de14540b941a7895a00aa0cbc3df088906460e6808302722f9a0c7c41f07aa01740f081d30512073400385b683170f8c2c141858072100c00e83e30b72103c10c858482fb00d40e64173806a0f6a0b5c16b043d05c633b80db0d0505be123824b155905ae126833a82d30cc4576416180222d420a6c053046904d609a814d14a607c456d414d83e607f4516414989f20e0a09aca19157607d454c401b8352024c00d80b2825f05e45d4412d85120752024c1a90091045e0d680930041010e02180410041040e1f0879281ef004407440f389761cc2000c001091d03be000847481bb000426940d980021342068c0010839030e00083b8817f000406140bd8002221a030c00100c1028600083c6811b00040a640898002121a041c00109d90156000846880a70004248404d80022f1a024c00117c900fe0008b30807b0004068403580021012015c0010ac5009e00084fe804b00042a740218002064200dc00100e601c438481a705a6024c0c884b3026a07140b840178aee18da001c3d70951000601280010042013401e801b07c6005c01a83f50376002c0b08027039e0d5402480550ae6189c00185ef0bce24cc2c4857704620acc208401b809a008400081cf031e152410a83f5037600242d4801b005601240b282f1127607b44914017803600ac02481650002008402682f1007a073c1aa8253004a15cc0e085bb0b0e17b400b862700a50096010804d07ea006c01585270892105c01e8161066600fc02a886f10ba009442c847b0a55013600d802b009205942a4818f0a6e0eac0be83b108ee02cc197404980362fbc0154025875e0eb44288b4910c10086000801b00560cdc01f80211206229c012803d0ac21324473804d003600ac1d583ad05de17ac31d8bd3093d009601088a7007e240c04188450076006401280490b1217bc17688e6804b0eac1d786a8804300841268332804300fc010803d11a20bbc2f785890bce15dc4378083006a00fc468802507560ebc5b2895109921aa2041c8eb007e22fc12689a4804300fc4c9824d1175000e2bd8626800300041d6801b00560eac1cc4001800600fc4be8055129e006c015802111c6093445b8001018e3074444402180060eb41d78055129e2d244b8803f12fa25a400d802b0a4e25e4010803d006a11ec5ab888916b61794097891f054a06ec004800b03ce0f6411b4021807e000c4be8055129e006c01580830a4e0fe400d802b0a4e25e41e8803d075a0ebc5a48971004225a41f0803508f60eb41d8830512de10643328ace81070f4400d802b01060fd40448165000622244b48979007e25f401e83e1006a0eb41d78055129e2d244b8847b07620c144b784eb08321992044c3ad003600ac1d5839e8107000c01f897d003600ac1d583ad11c6093447c88b680ab01540418003048a00fc4be408380aa035c114801b0056020c02a801b0056214c01e8245045221bc0e78917129a02245ab88a3132602a401c80ee811300d41ee83f50b42264c235840f0c6a17b41f4405580aa0cca041c8530141015600d802b017a000c0b08055048625f202ac01b066e00aa001c083007a0584010824b011a)) (q (ReplayFast.packedGroup 6 0x63c14b829500ee0b3417080d5039a11041e783d7094a005e06683a900f6141c1598231002d035600386030085030601881d30bee2fec01481d7052a0b8c16680d5075204ac15a82b9137e03645f380c1019a073401a8517002d04ae0e980af0656075c14a82e317f606c4166812b057e01c40398155004204141b6412b806200a416682b303220e9c06083cf07ae053425280a881ab035422340f98352059a076c0350105029e29380a681ab06f401980310a32147401a80bb039a04ac003800d012206a40aa81f8817706f40198265052200a401240b7938605e405b40b1816202bc01040b78c1a0f54041409980ca009202ac53b055209ba022c2bd045e120201fc1b306be0702018c2d3007e116c022866d0ca206040bc8187038e015460485130ade07240e780b701762e1415c800100a6039c06a80310131031615f839f0a020e8205dc03f008a116c02a866d0a2619440de856f02f22fd40e4809b039e02dc25b850c816f00fc22d8055008a19440de866d02f22fd40e481cf1812070c322807700f6141c15982310a2615bc04d80a8802f037c00b81eb048209345694017816e09144f68ac1002e2af205bc9e91562005c55940a98792037c1e682f307c6005a053c1790302277a04fc4fb07b5013616e84c107b5011601f845b008a015428983f5009a0ad412a81ba809b116c026851280ab00fc19686bd04421f0a026c3f5113900660da81e90cfa00640fd83ed00a901160eb81d3038a070c0e381bd007e116c16980451812144c2b7829705c2026c02681bf055a13a444e80d9001200441ee80e904a101ae36786cd0d4205b4357404d84ee0b4c10380210ade116c012804d056a04dc5c2404d913a0f4c2a9404583a6081c0eb81c3007e011414e845b009a15941418b88809b074c10381d7038600fc022829d05a60af415580bc808b071c22d82d3092a10a402282bd055a0962022c45b05a610fc0d3403f807e029c022804d013e02a43008151092606ac15c81d500520714109818100d602dc0b38b530052084c097815c816f00a41098097120e2ec405b830f01d901ae0148213012e00b44e3815f00d60c3c05b80b995ae07bc58540a9807e01140268461013f024c5c881f10af901d605d81fb03ed013602280a7007e0134300815103aa071c03a8bf502ea05e41098005082615c404f8b5d057d01d60548029042606040bc8097167201d42988569057e0ac405c812f006f00bc01b40b992120972054cb910a6a181a026c045058201340ea81c7013e2e44230409f805211741f58412809b00fc02281cf0b5a1182022c03f0bee011424982b3057202a404f81ab0c02029c32c80c503aa081c02640a987ee119c18881ba809b0b4c026815d021604a407c8231016e05840fd8b1113fe02e4054834682c309c433e415d861e02dc33e404d805e054c010811f009a03a2062c5f7007e0114159809f0cb2124c15c80a7039e058400481e708ce02dc0ae80c503f6095c58940c594a2295c0c289d6808b084402281d480ab2c1c58289fd002e2c22022c209007e17dc1088601014e0b4c10b804500aa241c1fb81bb001213a406e825d174a15a42534055807e17dc1048217014e09fc0fd805505261324062817103b10a4e0fd803f008a08442fb8601014e09745d28569057e02dc152867d15fe08f4548427f807e17dc1048217008a029c13f84c9018a05c40738a0f141628344e68a0907ce11ac00e8483078909fe02a803f0bee082410b804504221804053825d174a15a415f80b7054a2934138ca43047a283a12ec30f02e206d202ac03f0bee081c169802f01ce06bc02a42178cb200b41b942118bee0a5c014803f039e0d4c14a80a7042e07ec02280e702e207de0fb821113c206145424257958e2c440c289fe842f17dc14a803f039e0a5c0148353014e011407381710175077e1ea81de817707dc50589cd030a282200cc9fb16022c145818a45003202ea108ca0b03f62a320b0c1bb07a200140b081e6813f027c5ab41f7940607ec534403d807a0d120f4ca451492274c52380b9002d07664f08a8d1512144454241b5940e07ec541415d958e07ec51240c382ba0efc0da40a7818600fc1fa81bb0012029c223851d02a207641dd8b3882a3073c14b80290421029e10b82b5014d030e01f81e908c1019626184bf07b500fe0eb80c3052e00fc032815104ae0ae425380b703ed095e032815101860a5401f817101ce095a0a8c0c3052a0a5c1718601007e019403b815105660ae425382d3005203641d4825185e60f241e680df002f00ec31382c30bce089400b4151807e01ea066c15105f5030e230803f83a607140e181c703ae0b4c0668bfb0cb200a42298b91018600fc0d8809305a60acc2d8829903bf0f64263403f83a60714066865905a606c45fd80291722075c22980c3052a0b8c0e181c7037a019401f409f87a20a6201fc0291722024c169803f05d2131c1ad802105560a641e884a8807f00a4229807d002a0b4c1d3814d01262e4401f84e9013e0fe40ef829907b2131c1a5827e83bf0b4c0ef82ab07b6008416e8108819b074c032825d07e2075c01480050ae21174104853d038a071c04980b1019a047415e82c1090201cc0388250823b0fac08e40cd81620a6c29e8543038a024c169827102aa01cc038802104a2004c06684dd0931) (q (ReplayFast.packedGroup 6 0x32c03582328177039405d40ed94e62b941228ade81131c0404440e582de29741248a7a813f027c20a409985a2026206ac1ff05f20092018c3f30a3600c2023c3cf008d03460008168816f081c05b40cd80020b2a062c2d3022d00d60de8034818708942ca40c1833a0c3205dca731546093457240b9813a0082051c2c90fce1f8c39c87e501461faa054c0cf004101662b281bd00660162026c04d004902962b580a4813f035c0b54071845a08c2009c07100e6004a024c2c100920af204dc4b1058102366008b79001900d6019803480f30434424406f8a0201ba03bc235090901d6260840880df0d141c2406b859e0082032c1f303fa28ba02ac00100a9018650d81f51535017e000887f129207f446d405580aa2ba202dc001074901660e580588097234c0254059887a10fc59f809880ab000419e404b800224645f1887e808b1f9c03787c2807f06ac0e4403181a21112014c6410161009e013809e802f14ec00b4019970e138425d81cc802f10d4032400d8a0217ca002c08d00f900060228001002e159423b8029000a006422b845507d608ec08e8459042a09d4123803106c60dac2f88163001a06ec14b8291039e001c0058145007e030c08480750c2200840ab834c808b005c000801900620034025856b08ee001402a8b7f08aa14f4209848d03760754003800902960794146804480ab0a5c078400d802e000400c8031009615ac05284770a7a115400681d303ae02ec0e6400d800e00340f2813c809700c400c8017000200a428980f08003005c025856f059a00c402a85230a3210fc21e80790052009403280c5002e012c2b7801900aa10f421f852300f200a416682b50a32009403280310572149c1908c0905c201640e981bb000e0024005814504a6223c010814106fa00045c284c10689016621e843f0ade0b340128065006a03b45c281cd00020034007888f049d015600b804b0ade00c460c847300b2075c59c81d500be0fd40ba81ab113a015415f4059802e012c2b782cd08e600c4170828900b20094257829704ea0ca41908c090032016c1fa81bb000e002c0a2825300421cdc030813900d60864066819b0efa1dec150877e80d700640354061803200c435e82190996030202dc04b052e0a2400b8473183215bc60482cd0062074c0de81cd0136001c007814d01d202a202ccc19084a11241fa81d301060abc39b8502809700c400c80f0807f176411085b4806f05ec0c680b280330cb400bc0310bee005c01b81ab05660ae42238019167600fc02d855b05121d2c24e8b3901fe043c29980d5050a02e40a7890704de2d4c225403f8bee00dc15980190572111c00b82cd035600c41018061062603fc59d828905ca0bac1b640198bee00dc15c82b30062006403b805b0926156c0b6803f0d6608643b0403f844a086c34640198bee00dc15c8447002e0b340d580310566080c03083130b162fec025803f03aa03cc04581670cbe2d4c00c403f8bee00dc15c8447002e0b340d580310566080c030831300b2073c01f81fb03de274451581851441012e2fb8bfb006e0ae42238017059a06ac01882b30406018418980590b16086c235803f03aa03cc0458167019a2d4c00c812b06f500fe2fb80370572111c00b82cd035600c4159820300c20c4c0e785f7006e0ae4223801700b207440f68223158900de01880370c4600c40724037807e17dc01b85690d6900de2fb803f094600c4144874b05ca00dc02588030ff61cfc082820f0e21012e22382bf002e080c2fb803f05121ad4299826f054a128c02c82e50062086c235804a82570a1400c404b8eea1dcc3b7804b0e4d043e0f081e300120f440dd40778d1601da01fc031007e188c018803f01c9016e316822504361a6201fc0170bee00c408786070ad20afc3038531036202cc2c582cd007e075402d8082821f00c42fb8bfb020a17dc0188295065604ac10d810f0de104ae3fd87110a5e1e6a087c75b0a5e1dba082c7730436200207fc28b081a2ee41e9810e81e72ee40a983cf010503563798225043619c2062c1d5006a017a03cc297048500de1458037081901de35382190eb9017e0eb81d507ea231a02dc0b7079e0f5c11482b080b3016412d8a5480b307b40fd8adc807f06c405980910b160b340e981d7039a02dc17183bd092e00d200bc5f7059a005c01f82890e960b9401689c700b201ec03c81ab02be0234145810706d901561668b3902ee01540128269056101662b680f2807f005c2fb82cd006206c401f802d16ae195435a812d07a214c42b4841f00b201c407f80b080b3195403e82bf011a099c158403f8bee1d2c00bc017005a016c30180310bee0b3403d850700f206ac249800d00be01645ab8029079e020c0ea8295063a00fc197405b802e17dc062856916ae00145fd8ba5057200b403482cd00b62f9c1d3832b016204241ad802509ea01da062c5f70362005c01682cd006219541958323015e02c45ab8bfb079e0f441e9800501062cf40ea82e3018a0acc0388165020a131c0128503007a0dfa066c6f50dd61bdc0b686ec818b005c016865500d20afc0628b9d00ef00c403b40c18ef61ca43be83ff0ef101de3b6821b04d5005e2fb82cd006203040e981d7031e0b84171829500ee03540e68035019a146428b80168023004404e40cd8bee030401881d303ae) (ReplayFast.packedGroup 6 0x75a00ac017064a15fc0018319064a0ae400b83970056005416982390cba24c44a5823f007a24d200ac003002e109c59283c30246008400a84ab01ee0c2a00bc003002e0adc5b440178002057c00b89070779005e06b8397076614140af8143002e0e4c30c85eb0036007457481f5159100765ad833915ed006e5208a3707da0b9a00bcaf1159a07d42c8400386560d9c017812505720a74001801b053d000e1cb802f007a005c26e8003003a0ff40778b84803b00bc09280f7056e005c26e8bc103ce006c0af83a9093609d406b802500ae0d4409a8627003a00ec20085e50316139416181470aea155c0cd8052802f00bc092897b01ee0adc1cb801b007a0f0c2b380370a7a13cc05081e7001a0ae40a98021063e190c04e83f90386005a01bc3970ace00da01ec5670a82307c01bc00d0a5100be0eb801b872e00bc00d80ff01920d84074401b82a6159c1cb897f0a820f0c01780bf030e0adc48388f5047602845dc83cf16f60ae406b801b039e09cc321401b830e0e5c5bd823b0786159c1378477030e07540418043012e031c1ae87c30fd21c2c5f4801a8063141c0b3402d872a04ec27a833f0ace0f0c2948167063e210a015c42701d500a6136848d07b5007e1b380cc802f005c139401b8abe030200ac3590079003e195800f17f60332007c32b000a003c144870b0fd61e54009c52f0fcd003e19580cc800b0014009800f02be00da009c00f000a004c03480730036003c0c4818d059a001400a802a80372d9c424401580d224544244013806e003e007800503ae022c01780e1002a043407d8012802b001407080e300520432007c32b02420494002801b052a003c03986550161003e13a8005065a162c07c83870eda1f0c3f4821d008900161b581ad001e07540de8033008e075c01680af000a05fc00a8607109e03f200ac047001e075c01681ad03aa06f40198005023e02bc016807d00ba06b45ab83d30061003e0238121051e0a54007802d16ae0f4c0d680af00d600140c189050135003e09081ad008e074c0de8033052a0a3c09283650092031400280150546024c00081ad02160cb400f800f0afe01ac04f401f803e016c068805500761392024c1d3035a011c1478125015e2f9c0e683d7000601ac0a0404786d606b40598093006e0124306812d07aa0f441ec843100b20a3c02383610782076a02cc1ad04061cd2023c1ad01660124049860d07a20f64047806703c2020414780b703a606ec005836500de011a024c3690091013604480f480930d940d680b30126024404782030b1600dc024812903ae07540178bb9163e0f3c041840d013501260d680b30b1600dc147829501020b0415d809b16f2012404a808f0736147c27e837503be0352024c08d008f028c3ca4003879e000a018c47116ee01ac04d402b82ca033c02485390a8214a2007c8690afe003a012c30300c20194181401f8ab22a941f28ae6801f011c2638030801b0034291804c801b0134006829b052e003c13a84d700020d9c21b801f03a606f401982810372113416c87d1062a1c2a00fc3f5008e0d9c22286b90056109c08b400d809a003c0068295051e0d94093812508c2007c0e981bd0066147428c8035013e01c409982a5025602f200fc3f5009e0162006c00f009a003418f835f0786007c47a80f701ce074c15c8153037a0a74019811d0171007e28e801f03a6000409781bd00660a2415a8071013d007e21b83f5009e016414480f2801b013428c851d06da00340e981bd0066007c07b80e70572054c0ac829d023a131408380250171007e00681d306da0134000812f05120ad403a809e801b003c02788f5039e0fd41b6804d0a32147429386b9088a22641408427001a13141ab82b906fa1c2c000801f01b60ed202cc0470afe1ae4263828080a7308460a404d888e003e0078367052e0332007c47301be159421f843d0652003c0558099009a0a54066400f81be15941948465037a073c02c803300be03c409280b50196014c06c800f170a13dc0e3817c81e306f4019843f087a03c2065c0cb029901361b6804d053903c61b680f1050102ae29d853d04550036080829d001a02aa06fc42100022f7c23284b713ee2bac577850915e902d605a83c9079a037c27382f2801b00341308b2c8283000404f4025804a0c6c010413f81ee0c2202fc43d02e5012e025805e816f060405b412d885a04b2037c13f00dd03fe07f83d316d904b6105860c8207133c08140f18a6603c2095c083041a0772079c6bd0fd203cc3e140ff868604ec09640b581fe02d455c83e11569040614e812b054e0db2065c2cf04610136166804c81570a7406580aa80e311fc06c820d00e101d61e581010461013603a804c827b097c23f4139811212a209bc1a50f8504be591809e825b2db41a183d7029102e60218263017104ae14782910155045e0c68116815702ac1b6411d8386074a08bc31d065d043e4ee89f3048a27da086cbff1745018e031888e8213042401240f7801203da084c03508c5041627a834081ff02d41f783e5161d01d629e807481e7089c3ed40f18a76150c2a3804c80d701ac11a40c797622dba050c0c70141039639c806d0d79034e2238ae2815302a411b40cd8f8603343f340cf82b6055401040178a86005a065c0d306d902a606580a880eb01d459f406b819e)))) (q (q (ReplayFast.packedGroup 5 0x4638584650002008419182e508da1f6c00887e6803f0b5400f82d506d2033200fc70b050e007c3f54007865a001c072402982da1e52013c44f063e1f6a00ec3690e15006e13c870a802b0f8c467401385661ce2006c199071e10e400a852d0911002639c80e7003a0022005c289007d00260008a72800f001c13a803f0221001e012800708420024003802518310026003827508e600fc012800d0a7612ec0eb83f5177e065c0058076800f15ac23b8b8904ea087c00481d707ee06ec00381d48013029413a821f0ad611dc22a8c07007e009401380290036075c0dd80090232004a013c2750722087a003c0070295004e15e80130909009615c80030199008e1af87e28043003c0db4015800210e416d40138a76009a007c00f052e0a54144827500261a743ce86fb00421e64001807b002a1cba010c66f0c42187c2cf85a705721cbc036819280270ae414a80130cea1b8403d801580da0a5400080e7003a2812009c295052e000400986c505721d0403d806d0029004e009800300f60a54000873901ca00560738432801b005400683808033050c073801d096e129c00c401d81b61c2a00dc48d094a2dfc24a40158002007449a801b10fe005420d88af0496271c4a5401b8042000400d894b120e000400e89350036252c41f8931047a22ba00dc0510046000400e893500360f8c019848302050086034804a803b0004019801b080601441f182d1059a212c01c8147133e155200dc001128d0056424841b002a153412488a0802b005403c40178f5e1fb400b87e88033000453d4017840a1db200ac41b109100460cf82f4801b0fcc06e842500fd000e194831f06560d7c00882d3002a003400183c30ace0e5c0828529091617ec0c08030802b0cac1b3836909560adc15c811100021af43e181a105ae176c2e787e50fd21ebc3ed8b9f04fa07d41134011802a06f401983690ace0d9c1af832b0572197400b8011072204e2008c1bd00660f0c1cb82b7001a000c2b38529005a13c42158105076a006405482370082004200cc10f01da044c385401786560ae432e801506d2159c15b8367000604f414e81cf04ca027c0de80330a2e2f04084401586d2159c1cb82b706ce0cac00680030572075414e82d103a60134294802d09c61f943f487af0eda1af409885c0801b000c1e18397002a24540b3858b065215fc00183970786005448a816707ea06ec003804f014e148c28c82b9056e159c0548001001a0fd45bb80ed03aa00d41fd80190221005629180030656003400080ba8007000c00b8427002a0014193813e802b000c00b842707860e5c00a80630612002447a80bf007a) (ReplayFast.packedGroup 3 0x1c2c3f5866f0c42187c3278647000e001401287ed08da046a003c0050022004c1948c0900161f9c3858493000d004e3e18329076d004619686bd000a000439c807b01ca065400887c305ae177c2c980ad010e0c843ed401180020ca460487e70e1628d414b8289000f1fac2978794800b000413a801f0f8600143f4832d181200fc003807b147a28dc00a84011471001600f87c30022001435e801b0eda004c15c8739056a04543d740138eda114400286bd010a11943f680170186004a00dc1af0c022fd43ca827b0fd5004600f87c304ea004435e802b0fd600b400d8794805b18043b6836703461f9a015c2850e15)) (q (ReplayFast.packedGroup 2 0x22005c0030e72001c002846d088e002c3e18019094e12dc14a8b0a8017000c39c80070fd211b40028001004e0b7a001c0070fd2000400587c300220074001819d08da009c2054011819a002e00380050002124c008800b052a0ae423680d28023124c3f5800700061fb415987af002e1804014400b8fce) (q (ReplayFast.packedGroup 1 0x2e00387e900061ce400487e7001a1fb4002800100f603941db87c3001e28d2004c36700060014005836900121f0c38587eb0e7208040114009801e) (ReplayFast.packedGroup 0 0x2001400387e900061ce400487e7001a1fb40058021026d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18398 : (runProg 6 (evenMask 217) (s18398,get4 s18398 0) p18398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h42 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4593 u38 38) u42 42) u102 102) u106 106)
  have u81 := (R (R (R (R Z4594 u38 38) u42 42) u102 102) u106 106)
  have u33 := (R (R (R (R Z4595 u38 38) u42 42) u102 102) u106 106)
  have u97 := (R (R (R (R Z4596 u38 38) u42 42) u102 102) u106 106)
  have u22 := (R (R (R (R (R Z5383 u38 38) u42 42) u86 86) u102 102) u106 106)
  have good : Claims4 f s18398 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5814 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,Z6884,Z1130,Z1130⟩,(R u49 Z2597 49),Z3686⟩,⟨⟨Z300,(R Z6048 u88 88),Z300,Z300⟩,⟨(R u26 Z1406 26),(R Z7104 u116 116),(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u49 Z2929 49),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u79 Z551 79),Z6230,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z7643 u98 98) u99 99),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u127 Z3166 127),(R (R Z4993 u38 38) u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z6536 u98 98) u99 99),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2344,Z3352,Z5497⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1196 22),Z6917,(R u22 Z1196 22),(R u22 Z1196 22)⟩,(R u49 Z2719 49),Z3760⟩,⟨⟨Z354,Z6098,Z354,Z354⟩,⟨(R Z1470 u30 30),(R Z7202 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2992,(R (R Z4831 u42 42) u106 106)⟩,⟨⟨(R u108 Z601 108),(R Z6310 u98 98),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u104 (R u100 Z2062 100) 104),Z3220,Z5044⟩,⟨⟨(R u15 Z766 15),(R Z6596 u99 99),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2400 u102 102) u106 106),Z3437,(R (R Z5634 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5960 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1296 26),(R Z6958 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R Z2800 u102 102),Z3830⟩,⟨⟨(R u1 Z426 1),Z6140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z7291 u116 116),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,(R u127 Z3061 127),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨Z669,(R Z6372 u88 88),Z669,Z669⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3256 127),(R (R Z5163 u38 38) u102 102)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6704 u116 116),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u108 (R u104 Z2497 104) 108),Z3538,Z5705⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6008 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R Z7044 u99 99),Z1371,Z1371⟩,(R u127 Z2852 127),Z3876⟩,⟨⟨Z486,Z6186,Z486,Z486⟩,⟨(R u94 Z1644 94),(R Z7500 u88 88),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z3119 u116 116),(R (R Z4912 u38 38) u102 102)⟩,⟨⟨Z715,Z6444,Z715,Z715⟩,(R u108 Z2275 108),(R u63 Z3274 63),Z5451⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6746 u68 68),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u49 Z2543 49),Z3619,(R (R Z5795 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5819 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z6891 u98 98),Z1168,Z1168⟩,(R (R Z2645 u99 99) u116 116),Z3701⟩,⟨⟨(R u15 Z315 15),Z6056,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u84 Z1425 84),(R Z7143 u99 99),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u113 Z2943 113),Z4766⟩,⟨⟨Z562,Z6246,Z562,Z562⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7685 u116 116),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z3189,Z5010⟩,⟨⟨(R u79 Z752 79),(R (R Z6558 u98 98) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2351,Z3359,Z5507⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z6934,Z1235,Z1235⟩,(R u113 Z2733 113),Z3764⟩,⟨⟨Z365,Z6106,Z365,Z365⟩,⟨(R u94 Z1480 94),(R (R Z7212 u88 88) u116 116),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R (R Z3015 u90 90) u106 106),Z4836⟩,⟨⟨(R Z612 u68 68),Z6336,(R Z612 u68 68),(R Z612 u68 68)⟩,(R u104 (R u100 Z2073 100) 104),Z3224,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R u79 Z786 79),Z6616,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3454,Z5648⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5970 u68 68),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1303 26),(R Z6979 u116 116),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R (R Z2804 u86 86) u102 102),Z3854⟩,⟨⟨(R u65 Z441 65),(R Z6160 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7401 u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3071,Z4879⟩,⟨⟨Z689,(R Z6394 u88 88),Z689,Z689⟩,(R Z2135 u97 97),(R u127 Z3260 127),(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R u84 Z951 84),Z6711,(R u84 Z951 84),(R u84 Z951 84)⟩,(R u49 Z2515 49),Z3575,(R (R Z5722 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z6022 u68 68),Z247,Z247⟩,⟨Z1382,Z7066,Z1382,Z1382⟩,Z2870,Z3883⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6198 u99 99),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R Z7529 u88 88) u98 98),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u63 Z3137 63),Z4920⟩,⟨⟨(R u15 Z727 15),(R Z6456 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u108 (R u100 Z2286 100) 108),(R u127 Z3294 127),Z5461⟩,⟨⟨(R Z1075 u81 81),(R Z6751 u68 68),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u49 Z2547 49),Z3635,(R (R (R (R Z5799 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5839 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1177 u88 88),Z6902,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R (R Z2671 u20 20) u36 36),Z3722⟩,⟨⟨(R u79 Z331 79),(R Z6068 u99 99),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u84 Z1429 84),Z7172,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u113 Z2953 113),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z576,(R Z6284 u116 116),Z576,Z576⟩,⟨Z1990,(R Z7768 u98 98),Z1990,Z1990⟩,(R Z3201 u30 30),(R (R Z5026 u38 38) u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z6566 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R Z2373 u38 38) u42 42),Z3395,Z5605⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z5918 u99 99),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6944,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2744 113),Z3793⟩,⟨⟨(R u104 Z394 104),(R Z6116 u88 88),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1499,(R Z7218 u99 99),Z1499,Z1499⟩,(R u63 Z3024 63),Z4845⟩,⟨⟨(R u15 Z634 15),(R Z6350 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2083,(R u127 Z3248 127),(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R u79 Z792 79),Z6660,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3463,(R (R Z5676 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5980 u68 68),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z7000 u98 98),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,(R u63 Z2815 63),Z3861⟩,⟨⟨(R u65 Z450 65),Z6168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7421,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z3094 u44 44),Z4895⟩,⟨⟨(R Z697 u30 30),(R Z6410 u98 98),(R Z697 u30 30),(R Z697 u30 30)⟩,(R Z2210 u44 44),(R u63 Z3265 63),Z5183⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z6716 u68 68),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,(R u113 Z2526 113),Z3591,(R (R Z5734 u42 42) u106 106)⟩⟩,⟨⟨⟨Z275,Z6030,Z275,Z275⟩,⟨Z1392,(R Z7082 u88 88),Z1392,Z1392⟩,(R Z2883 u40 40),Z4736⟩,⟨⟨(R u15 Z518 15),Z6210,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1782,(R Z7562 u88 88),Z1782,Z1782⟩,(R u127 Z3151 127),(R (R Z4957 u38 38) u102 102)⟩,⟨⟨(R u15 Z735 15),Z6472,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2303,(R u127 Z3300 127),(R (R Z5478 u38 38) u102 102)⟩,⟨⟨(R u22 Z1082 22),(R Z6791 u68 68),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u49 Z2551 49),Z3642,(R (R Z5803 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5844 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1185 22),(R Z6908 u99 99),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R u49 Z2706 49),Z3746⟩,⟨⟨(R u79 Z343 79),(R Z6090 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1439,(R Z7193 u99 99),Z1439,Z1439⟩,Z2961,Z4812⟩,⟨⟨(R Z588 u44 44),(R Z6294 u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u104 Z2007 104),(R u94 Z3212 94),Z5033⟩,⟨⟨(R u15 Z762 15),(R Z6588 u99 99),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2395 u102 102) u106 106),Z3420,(R (R Z5621 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5942 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1287 u81 81),(R (R Z6950 u88 88) u99 99),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u22 Z2768 22),Z3813⟩,⟨⟨(R u1 Z414 1),(R Z6130 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1542 94),(R Z7256 u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u127 Z3049 127),Z4855⟩,⟨⟨(R u79 Z647 79),(R (R Z6362 u88 88) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z2107 u33 33) u42 42),(R u127 Z3252 127),(R (R (R (R Z5158 u38 38) u42 42) u102 102) u106 106)⟩,⟨⟨(R u84 Z906 84),(R Z6692 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2477 u44 44),Z3498,(R (R Z5689 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5992 u68 68) u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,Z7036,Z1364,Z1364⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨(R u26 Z462 26),Z6176,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1628 u30 30),(R Z7451 u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u108 Z3109 108),Z4901⟩,⟨⟨(R u94 Z709 94),Z6428,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u108 Z2219 108),(R u63 Z3270 63),Z5432⟩,⟨⟨Z1023,(R Z6731 u68 68),Z1023,Z1023⟩,(R u113 Z2534 113),Z3613,Z5752⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z6038,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1397 26),(R Z7091 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,Z2912,Z4748⟩,⟨⟨(R u79 Z539 79),(R Z6222 u116 116),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7596 u98 98),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z3162 127),Z4980⟩,⟨⟨(R u79 Z744 79),Z6488,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2319,Z3321,(R (R Z5489 u42 42) u106 106)⟩,⟨⟨(R u22 Z1089 22),(R Z6817 u68 68),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R (R Z2593 u98 98) u116 116),Z3666,(R (R Z5810 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5815 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,Z6885,Z1135,Z1135⟩,(R u49 Z2598 49),Z3688⟩,⟨⟨(R u15 Z302 15),Z6050,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1407 26),Z7116,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u49 Z2930 49),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u79 Z555 79),Z6232,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7649 u98 98) u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z3175,(R (R Z5003 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6540 u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2345,Z3353,Z5502⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5867,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1197 22),Z6930,(R u22 Z1197 22),(R u22 Z1197 22)⟩,(R u113 Z2727 113),Z3761⟩,⟨⟨Z356,Z6100,Z356,Z356⟩,⟨(R Z1471 u30 30),(R Z7203 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z3002,Z4832⟩,⟨⟨(R u108 Z604 108),(R Z6312 u98 98),(R u108 Z604 108),(R u108 Z604 108)⟩,(R u104 (R u100 Z2063 100) 104),(R u94 Z3221 94),Z5048⟩,⟨⟨(R u15 Z767 15),(R Z6598 u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2401,Z3445,(R (R Z5635 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5962 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1297 26),Z6970,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R Z2801 u86 86),Z3831⟩,⟨⟨(R u65 Z434 65),Z6148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,Z7292,Z1553,Z1553⟩,(R u127 Z3062 127),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z671,(R Z6380 u88 88),Z671,Z671⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3257 127),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u84 Z948 84),(R Z6706 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 (R u104 Z2498 104) 108),Z3564,(R (R (R (R Z5718 u38 38) u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6016 u68 68),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z7050 u116 116),Z1375,Z1375⟩,Z2855,Z3880⟩,⟨⟨Z496,Z6188,Z496,Z496⟩,⟨(R u94 Z1645 94),(R Z7510 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z3124,Z4916⟩,⟨⟨(R u94 Z716 94),Z6446,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u108 (R u100 Z2276 100) 108),(R u127 Z3291 127),Z5452⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6747 u68 68),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u49 Z2544 49),Z3620,(R (R (R (R Z5796 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5820 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R Z6898 u116 116),Z1171,Z1171⟩,Z2652,Z3703⟩,⟨⟨(R u15 Z318 15),(R Z6062 u98 98),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1426,(R Z7144 u99 99),Z1426,Z1426⟩,(R u113 Z2946 113),Z4800⟩,⟨⟨Z565,(R Z6256 u98 98),Z565,Z565⟩,⟨(R (R Z1922 u97 97) u102 102),Z7687,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z3194,(R (R (R (R Z5022 u38 38) u42 42) u102 102) u106 106)⟩,⟨⟨(R u79 Z753 79),(R (R Z6560 u98 98) u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2352,Z3375,Z5508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1236 26),(R Z6936 u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2738 113),Z3765⟩,⟨⟨Z370,Z6110,Z370,Z370⟩,⟨(R u94 Z1481 94),(R Z7213 u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R Z3016 u90 90) u106 106),Z4837⟩,⟨⟨(R u15 Z621 15),(R Z6340 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u104 (R u100 Z2074 100) 104),(R u63 Z3237 63),Z5099⟩,⟨⟨(R u79 Z787 79),(R Z6620 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3456,Z5650⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5974 u68 68) u88 88),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1304 26),Z6980,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R (R Z2805 u86 86) u102 102),Z3858⟩,⟨⟨(R u65 Z446 65),Z6162,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7402 u88 88) u99 99),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3073,(R (R Z4886 u42 42) u106 106)⟩,⟨⟨(R Z692 u30 30),(R Z6398 u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2189,(R u127 Z3261 127),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨(R u84 Z952 84),Z6712,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u49 Z2518 49),Z3578,(R (R Z5723 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u22 Z250 22),(R Z6024 u68 68),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1387,Z7070,Z1387,Z1387⟩,Z2872,Z3884⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6200 u99 99),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7530 u88 88) u98 98),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u63 Z3138 63),Z4953⟩,⟨⟨(R u15 Z728 15),(R Z6458 u99 99),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u108 (R u100 Z2288 100) 108),(R u127 Z3295 127),Z5462⟩,⟨⟨(R u22 Z1077 22),(R Z6762 u68 68),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u49 Z2548 49),Z3637,(R (R (R (R Z5800 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5840 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1179 u88 88),(R Z6903 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R (R Z2672 u20 20) u36 36),Z3724⟩,⟨⟨(R u79 Z334 79),Z6072,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1430,(R Z7188 u88 88),Z1430,Z1430⟩,(R u113 Z2955 113),Z4809⟩,⟨⟨Z579,Z6286,Z579,Z579⟩,⟨(R Z2001 u40 40),(R Z7852 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3203 u30 30),(R (R Z5027 u38 38) u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z6568 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2374 u38 38) u42 42),Z3397,Z5606⟩⟩,⟨⟨⟨Z88,Z5922,Z88,Z88⟩,⟨(R (R Z1283 u81 81) u90 90),Z6945,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2745 113),Z3794⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z6118,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u94 Z1529 94),(R Z7224 u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u63 Z3025 63),Z4846⟩,⟨⟨Z643,(R Z6352 u88 88),Z643,Z643⟩,Z2095,(R u127 Z3249 127),Z5123⟩,⟨⟨(R u79 Z794 79),(R Z6664 u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2454,Z3464,(R (R Z5677 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5982 u68 68),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1341,(R Z7007 u99 99),Z1341,Z1341⟩,(R u63 Z2820 63),Z3863⟩,⟨⟨(R u65 Z452 65),Z6170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7422,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u108 Z3100 108),Z4898⟩,⟨⟨(R u94 Z703 94),(R Z6412 u98 98),(R u94 Z703 94),(R u94 Z703 94)⟩,(R Z2212 u44 44),(R u63 Z3266 63),Z5188⟩,⟨⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R Z6719 u68 68),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,(R u113 Z2527 113),Z3593,(R (R Z5735 u42 42) u106 106)⟩⟩,⟨⟨⟨Z284,Z6032,Z284,Z284⟩,⟨Z1393,(R Z7083 u88 88),Z1393,Z1393⟩,(R u104 Z2888 104),Z4738⟩,⟨⟨(R u15 Z519 15),Z6212,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1783,(R (R Z7564 u88 88) u116 116),Z1783,Z1783⟩,(R u127 Z3152 127),Z4963⟩,⟨⟨(R u15 Z741 15),Z6480,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2312,Z3317,(R (R Z5479 u38 38) u102 102)⟩,⟨⟨(R u22 Z1083 22),(R (R Z6793 u68 68) u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u113 Z2572 113),Z3651,(R (R Z5806 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5847 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1186 22),(R Z6914 u116 116),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u49 Z2707 49),Z3756⟩,⟨⟨(R u79 Z346 79),(R Z6092 u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1440 84),(R Z7199 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2965,Z4826⟩,⟨⟨(R Z590 u44 44),(R Z6296 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u104 Z2013 104),Z3214,(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z6590 u99 99) u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2396 u102 102) u106 106),Z3432,(R (R Z5622 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5954 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1290 26),(R Z6955 u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z2774 u38 38),Z3823⟩,⟨⟨(R u1 Z415 1),(R Z6132 u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z7263 u99 99),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R u127 Z3051 127),Z4856⟩,⟨⟨(R u79 Z648 79),(R (R Z6364 u88 88) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2108 u33 33) u42 42),(R u127 Z3253 127),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z6696,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,(R (R Z2479 u40 40) u44 44),Z3505,(R (R Z5690 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5994 u68 68) u99 99),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,Z7038,Z1366,Z1366⟩,(R u127 Z2841 127),Z3873⟩,⟨⟨(R u26 Z471 26),(R Z6178 u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1629 u30 30),(R Z7459 u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z3110,Z4902⟩,⟨⟨(R u94 Z711 94),Z6436,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u108 Z2225 108),(R u63 Z3271 63),(R (R Z5434 u38 38) u102 102)⟩,⟨⟨(R u22 Z1025 22),(R Z6733 u68 68),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3614,(R (R (R (R Z5789 u38 38) u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z6042,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1398 26),(R Z7094 u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u49 Z2920 49),Z4749⟩,⟨⟨(R u79 Z543 79),(R Z6224 u116 116),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1871,(R Z7604 u99 99),Z1871,Z1871⟩,(R u127 Z3163 127),(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R u79 Z745 79),Z6490,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2329,Z3324,(R (R Z5490 u42 42) u106 106)⟩,⟨⟨(R u22 Z1092 22),(R (R Z6819 u68 68) u98 98),(R u22 Z1092 22),(R u22 Z1092 22)⟩,Z2594,Z3668,(R (R Z5811 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5816 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1153,(R Z6887 u88 88),Z1153,Z1153⟩,(R u113 Z2633 113),Z3697⟩,⟨⟨(R u15 Z308 15),Z6052,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1410 26),(R Z7135 u98 98),(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u49 Z2932 49),Z4764⟩,⟨⟨(R u79 Z556 79),(R Z6238 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7650 u98 98),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z3177,(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u79 Z750 79),(R Z6548 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2347,Z3355,Z5503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5871,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1198 22),Z6931,(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u113 Z2731 113),Z3762⟩,⟨⟨Z359,Z6102,Z359,Z359⟩,⟨(R u94 Z1478 94),(R (R Z7205 u88 88) u98 98),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R Z3013 u90 90),Z4834⟩,⟨⟨(R u108 Z607 108),(R Z6316 u99 99),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u104 Z2064 104),(R u94 Z3222 94),Z5054⟩,⟨⟨(R u15 Z768 15),(R Z6600 u99 99),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3451,Z5640⟩⟩,⟨⟨⟨Z146,(R Z5964 u68 68),Z146,Z146⟩,⟨(R u26 Z1298 26),(R Z6972 u98 98),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R (R Z2802 u86 86) u102 102),Z3832⟩,⟨⟨(R u65 Z437 65),Z6156,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7305,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3063 127),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨Z680,(R Z6388 u88 88),Z680,Z680⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3258 127),Z5166⟩,⟨⟨(R u84 Z949 84),(R Z6708 u116 116),(R u84 Z949 84),(R u84 Z949 84)⟩,(R u49 Z2509 49),Z3572,(R (R Z5720 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6018 u68 68) u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,Z7051,Z1376,Z1376⟩,Z2859,Z3881⟩,⟨⟨(R Z506 u90 90),(R Z6194 u98 98),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1657 u88 88),(R Z7511 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z3127 63),Z4917⟩,⟨⟨(R u94 Z717 94),Z6448,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u108 (R u100 Z2277 100) 108),(R u127 Z3292 127),(R (R Z5455 u38 38) u102 102)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6749 u68 68),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u49 Z2545 49),Z3632,(R (R (R (R Z5797 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1174,Z6899,Z1174,Z1174⟩,(R Z2668 u36 36),Z3716⟩,⟨⟨(R u15 Z320 15),(R Z6064 u98 98),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,(R Z7170 u116 116),Z1427,Z1427⟩,(R u113 Z2947 113),Z4801⟩,⟨⟨Z567,(R Z6260 u99 99),Z567,Z567⟩,⟨(R Z1923 u97 97),(R (R Z7766 u98 98) u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z3199 u30 30),(R (R Z5024 u38 38) u102 102)⟩,⟨⟨(R u79 Z754 79),(R Z6562 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2358,Z3380,Z5595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1273,(R Z6937 u99 99),Z1273,Z1273⟩,(R u113 Z2739 113),Z3769⟩,⟨⟨(R Z377 u40 40),Z6112,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u94 Z1482 94),(R Z7214 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R (R Z3017 u90 90) u106 106),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u15 Z622 15),Z6344,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u104 (R u100 Z2075 100) 104),(R u63 Z3238 63),Z5100⟩,⟨⟨(R u79 Z789 79),Z6624,(R u79 Z789 79),(R u79 Z789 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3460,Z5651⟩⟩,⟨⟨⟨Z194,(R (R Z5976 u68 68) u88 88),Z194,Z194⟩,⟨(R u26 Z1308 26),Z6981,(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2806,Z3859⟩,⟨⟨(R u65 Z447 65),Z6164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7407 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3082,(R (R Z4887 u42 42) u106 106)⟩,⟨⟨(R Z694 u30 30),(R Z6400 u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2203,(R u127 Z3262 127),(R (R Z5175 u42 42) u106 106)⟩,⟨⟨(R Z969 u81 81),(R Z6713 u68 68),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3579,(R (R Z5724 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6026 u68 68),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1389,Z7080,Z1389,Z1389⟩,Z2877,Z3885⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6202,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R Z7537 u88 88) u99 99),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u63 Z3139 63),Z4954⟩,⟨⟨(R u15 Z731 15),(R Z6460 u99 99),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 (R Z2291 u106 106) 108),(R u127 Z3297 127),(R (R (R (R Z5474 u38 38) u42 42) u102 102) u106 106)⟩,⟨⟨(R u22 Z1079 22),(R Z6763 u68 68),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u49 Z2549 49),Z3639,(R (R (R (R Z5801 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5842 u42 42) u106 106),Z35,Z35⟩,⟨(R Z1180 u88 88),Z6905,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R (R Z2673 u20 20) u36 36),Z3735⟩,⟨⟨(R u79 Z335 79),Z6080,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1437 84),Z7190,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u113 Z2956 113),Z4810⟩,⟨⟨Z586,Z6290,Z586,Z586⟩,(R Z2002 u40 40),Z3208,(R (R Z5028 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),(R Z6572 u99 99),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2384,Z3399,(R (R (R (R Z5618 u38 38) u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5930,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6947 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2750,Z3799⟩,⟨⟨Z406,Z6120,Z406,Z406⟩,⟨(R u94 Z1530 94),(R (R Z7254 u98 98) u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u63 Z3037 63),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R u79 Z645 79),(R Z6354 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2096,(R u127 Z3250 127),Z5124⟩,⟨⟨Z810,Z6668,Z810,Z810⟩,(R (R Z2475 u40 40) u44 44),Z3465,(R (R Z5679 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5984 u68 68),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1362,(R Z7034 u116 116),Z1362,Z1362⟩,(R u127 Z2834 127),Z3864⟩,⟨⟨Z455,Z6172,Z455,Z455⟩,⟨Z1606,Z7432,Z1606,Z1606⟩,Z3101,Z4899⟩,⟨⟨(R u94 Z705 94),(R Z6416 u99 99),(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z2214 u44 44),(R u63 Z3267 63),Z5189⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R Z6729 u68 68),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,(R u113 Z2530 113),Z3595,Z5747⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6034,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1394,(R Z7087 u88 88),Z1394,Z1394⟩,(R u104 Z2899 104),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨(R u15 Z525 15),Z6218,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1785,(R (R Z7565 u88 88) u116 116),Z1785,Z1785⟩,(R u127 Z3153 127),Z4964⟩,⟨⟨(R u79 Z742 79),(R Z6482 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2313,Z3318,(R (R Z5480 u38 38) u102 102)⟩,⟨⟨(R u22 Z1086 22),(R (R Z6804 u68 68) u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2574 113),Z3661,(R (R Z5807 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5850 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,Z6915,Z1191,Z1191⟩,(R u49 Z2712 49),Z3758⟩,⟨⟨Z349,Z6094,Z349,Z349⟩,⟨(R Z1443 u90 90),Z7200,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u26 Z2978 26),(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R Z591 u44 44),Z6298,(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z2029 u99 99),(R u94 Z3218 94),(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u15 Z764 15),(R (R Z6592 u99 99) u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2397 u106 106),Z3433,(R (R Z5623 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5956 u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u26 Z1291 26),(R (R Z6956 u88 88) u116 116),(R u26 Z1291 26),(R u26 Z1291 26)⟩,Z2781,Z3826⟩,⟨⟨(R u1 Z421 1),(R Z6134 u99 99),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z7264 u99 99),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,(R u127 Z3056 127),(R (R (R (R Z4869 u38 38) u42 42) u102 102) u106 106)⟩,⟨⟨(R u79 Z658 79),(R (R Z6366 u88 88) u99 99),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2121,(R u127 Z3254 127),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z917,Z6700,Z917,Z917⟩,(R u108 (R u104 Z2491 104) 108),Z3530,Z5696⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5996 u68 68) u99 99),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1367,(R Z7039 u88 88),Z1367,Z1367⟩,(R u127 Z2847 127),Z3874⟩,⟨⟨(R u26 Z473 26),Z6182,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1630 u30 30),(R Z7486 u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u108 Z3113 108),Z4908⟩,⟨⟨(R u94 Z713 94),(R Z6440 u116 116),(R u94 Z713 94),(R u94 Z713 94)⟩,(R Z2241 u99 99),(R u63 Z3272 63),Z5440⟩,⟨⟨Z1063,(R (R Z6734 u68 68) u88 88),Z1063,Z1063⟩,Z2541,Z3616,(R (R Z5791 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),Z6044,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1401,(R Z7097 u98 98),Z1401,Z1401⟩,(R u49 Z2921 49),Z4753⟩,⟨⟨(R u79 Z544 79),Z6226,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1885,(R Z7631 u116 116),Z1885,Z1885⟩,(R u127 Z3164 127),Z4988⟩,⟨⟨(R u79 Z746 79),Z6492,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2342,Z3326,(R (R Z5492 u42 42) u106 106)⟩,⟨⟨(R u22 Z1095 22),(R Z6827 u68 68),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2595 49),Z3680,(R (R Z5812 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5817 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z6889,Z1167,Z1167⟩,(R u113 Z2635 113),Z3699⟩,⟨⟨(R u15 Z309 15),Z6054,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,(R Z7136 u98 98),Z1413,Z1413⟩,(R u113 Z2940 113),Z4765⟩,⟨⟨(R u79 Z557 79),Z6242,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7658 u99 99),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3183,Z5009⟩,⟨⟨(R u79 Z751 79),(R Z6556 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2348,Z3357,Z5506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5872,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1202,(R Z6932 u88 88),Z1202,Z1202⟩,(R u113 Z2732 113),Z3763⟩,⟨⟨Z364,Z6104,Z364,Z364⟩,⟨(R u94 Z1479 94),(R (R Z7206 u88 88) u99 99),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R (R Z3014 u90 90) u106 106),Z4835⟩,⟨⟨(R u108 Z610 108),Z6320,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u104 Z2065 104),(R u94 Z3223 94),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u79 Z785 79),Z6608,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3452,Z5647⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5968 u68 68),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1302 26),(R Z6973 u99 99),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R (R Z2803 u86 86) u102 102),Z3847⟩,⟨⟨(R u65 Z440 65),(R Z6158 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7397,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3068,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z686,(R (R Z6390 u88 88) u116 116),Z686,Z686⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3259 127),Z5168⟩,⟨⟨(R u84 Z950 84),Z6710,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u49 Z2514 49),Z3574,(R (R Z5721 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6020 u68 68) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z7052,Z1381,Z1381⟩,Z2860,Z3882⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z6196 u98 98),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R Z7528 u88 88) u98 98) u116 116),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u63 Z3128 63),Z4918⟩,⟨⟨Z719,(R Z6454 u98 98),Z719,Z719⟩,(R u108 (R u100 Z2285 100) 108),(R u127 Z3293 127),Z5460⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z6750 u68 68) u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u49 Z2546 49),Z3633,(R (R (R (R Z5798 u38 38) u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1176 u88 88),Z6900,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R (R Z2670 u20 20) u36 36),Z3719⟩,⟨⟨(R u79 Z328 79),(R Z6066 u99 99),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1428 84),(R Z7171 u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u113 Z2952 113),Z4802⟩,⟨⟨Z573,Z6280,Z573,Z573⟩,⟨Z1989,(R (R Z7767 u98 98) u116 116),Z1989,Z1989⟩,(R Z3200 u30 30),(R (R Z5025 u38 38) u102 102)⟩,⟨⟨(R u79 Z755 79),(R Z6564 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2364,Z3392,(R (R Z5599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5914 u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,(R Z6943 u116 116),Z1274,Z1274⟩,(R u113 Z2743 113),Z3773⟩,⟨⟨(R u104 Z383 104),(R Z6114 u88 88),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 Z1483 94),(R Z7217 u98 98),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z3018,(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u15 Z633 15),Z6346,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u104 (R Z2080 u102 102) 104),(R u63 Z3247 63),(R (R Z5118 u38 38) u102 102)⟩,⟨⟨(R u79 Z790 79),Z6628,(R u79 Z790 79),(R u79 Z790 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3462,(R (R (R (R Z5673 u38 38) u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5978 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z6999 u98 98),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,(R u63 Z2814 63),Z3860⟩,⟨⟨(R u65 Z449 65),Z6166,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7409 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3086,(R (R Z4888 u42 42) u106 106)⟩,⟨⟨(R Z695 u30 30),Z6404,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2204,(R u127 Z3263 127),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R u84 Z998 84),(R Z6714 u68 68),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u113 Z2525 113),Z3589,(R (R Z5725 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6028 u68 68),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1390,Z7081,Z1390,Z1390⟩,(R Z2880 u40 40),Z3886⟩,⟨⟨Z512,Z6204,Z512,Z512⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R Z7538 u88 88) u99 99),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u63 Z3140 63),Z4955⟩,⟨⟨(R u15 Z732 15),Z6464,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2300,(R u127 Z3299 127),(R (R Z5477 u38 38) u102 102)⟩,⟨⟨(R u22 Z1080 22),(R (R Z6779 u68 68) u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u49 Z2550 49),Z3641,(R (R Z5802 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5843 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1184 22),(R Z6907 u98 98),(R u22 Z1184 22),(R u22 Z1184 22)⟩,Z2700,Z3742⟩,⟨⟨(R u79 Z340 79),Z6088,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1438 84),(R Z7192 u98 98),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u113 Z2958 113),Z4811⟩,⟨⟨(R Z587 u44 44),Z6292,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u104 Z2006 104),(R u94 Z3210 94),(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R u15 Z761 15),(R Z6580 u99 99),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2390,Z3417,(R (R Z5619 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5938,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6949 u88 88) u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2753,Z3800⟩,⟨⟨(R u1 Z411 1),Z6124,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1536 94),(R Z7255 u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 Z3045 127),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6356 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2104 u33 33) u42 42),(R u127 Z3251 127),(R (R Z5141 u42 42) u106 106)⟩,⟨⟨Z864,Z6672,Z864,Z864⟩,(R (R Z2476 u40 40) u44 44),Z3467,(R (R Z5688 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5990 u68 68) u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1363,(R Z7035 u116 116),Z1363,Z1363⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨Z459,Z6174,Z459,Z459⟩,⟨(R Z1627 u30 30),Z7433,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u108 Z3107 108),Z4900⟩,⟨⟨(R u94 Z707 94),Z6420,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u108 Z2218 108),(R u63 Z3269 63),Z5190⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R Z6730 u68 68),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,(R u113 Z2531 113),Z3596,Z5750⟩⟩,⟨⟨⟨(R Z295 u102 102),Z6036,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1395 26),(R Z7089 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R (R Z2907 u88 88) u116 116),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R u15 Z531 15),Z6220,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7566 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u127 Z3154 127),Z4965⟩,⟨⟨(R u79 Z743 79),(R Z6484 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2314,Z3320,Z5486⟩,⟨⟨(R u22 Z1088 22),(R (R Z6805 u68 68) u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u113 Z2576 113),Z3665,(R (R Z5808 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5851 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,Z6916,Z1192,Z1192⟩,(R u49 Z2717 49),Z3759⟩,⟨⟨Z353,Z6096,Z353,Z353⟩,⟨(R Z1468 u30 30),Z7201,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R Z2986 u42 42),Z4830⟩,⟨⟨(R u108 Z595 108),Z6304,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u104 (R u100 Z2061 100) 104),(R u94 Z3219 94),(R (R Z5039 u42 42) u106 106)⟩,⟨⟨(R u15 Z765 15),(R Z6594 u99 99),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2398 u102 102),Z3434,(R (R Z5624 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5958 u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1292 26),(R Z6957 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,Z2790,Z3829⟩,⟨⟨(R u1 Z424 1),(R Z6136 u99 99),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z7290 u116 116),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R u127 Z3057 127),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z6368 u88 88) u99 99),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2125,(R u127 Z3255 127),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6702 u116 116),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u108 Z2493 108),Z3536,Z5703⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6000 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R Z7043 u98 98),Z1369,Z1369⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨(R Z481 u42 42),Z6184,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1631,(R Z7489 u88 88),Z1631,Z1631⟩,(R u108 Z3116 108),Z4909⟩,⟨⟨(R u94 Z714 94),Z6442,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u108 (R u100 Z2273 100) 108),(R u63 Z3273 63),Z5441⟩,⟨⟨Z1064,(R Z6735 u68 68),Z1064,Z1064⟩,(R u49 Z2542 49),Z3618,(R (R Z5792 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z299 u86 86) u102 102),(R Z6046 u88 88),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1404,(R Z7098 u99 99),Z1404,Z1404⟩,(R u49 Z2927 49),Z4755⟩,⟨⟨(R u79 Z550 79),Z6228,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1886,Z7632,Z1886,Z1886⟩,(R u127 Z3165 127),Z4989⟩,⟨⟨(R u79 Z747 79),(R (R Z6534 u98 98) u99 99),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2343,Z3351,(R (R Z5493 u42 42) u106 106)⟩,⟨⟨(R (R u22 Z1101 22) u30 30),(R Z6883 u68 68),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,(R u49 Z2596 49),Z3684,(R (R Z5813 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18398 ok18398)
