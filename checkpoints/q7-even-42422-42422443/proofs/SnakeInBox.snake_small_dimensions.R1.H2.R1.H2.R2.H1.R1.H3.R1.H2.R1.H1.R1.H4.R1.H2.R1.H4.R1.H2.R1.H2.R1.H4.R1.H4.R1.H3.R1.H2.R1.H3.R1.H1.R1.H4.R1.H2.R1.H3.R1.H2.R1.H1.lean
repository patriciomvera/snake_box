import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 127556503011396) (lf 57349)) (node (lf 4362346513) (lf 13087211616) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 95663283666990) (lf 1679437) (lf 1679437)) (node (lf 140753663541480) (lf 13288333382) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 89619862323216) (lf 8117459206319666413624) (lf 5033517067)) (node (lf 16040452239) (lf 864770298930003984) (lf 16040452239) (lf 16040452239)) (node (lf 63228026216531) (lf 1080963973643927606) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 1044950569250971730) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422740499) (lf 107214061436974) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 1134992876326256668) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 1080976068271833164) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952513) (lf 120955675049996) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698127515) (lf 107215269314624) (lf 14698127515) (lf 14698127515)) (node (lf 12953559225) (lf 100063611633704) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 12818907144) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 882786898073387028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3539321) (lf 14764834908) (lf 1335431)) (node (lf 30239724216359) (lf 702640712478588944) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315496973) (lf 1080966172666970164) (lf 7315496973) (lf 7315496973)) (node (lf 66528306159701) (lf 16376127604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 42333143965709) (lf 89620667334684) (lf 8560172059089269456956) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 927820693847523344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 927843784262795322) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792886373586534460) (lf 91268592222216) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190509573) (lf 119857706909748) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 918820091662532636) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 981897974504915022) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 8117414146134136815628) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 112163272949836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 1080969471201902632) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040680) (lf 666609717040283660) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260743) (lf 107763280150566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 13086556195) (lf 9002956955159259398182) (lf 10000343173)) (node (lf 1333096278779019272) (lf 79171279978512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5302214727) (lf 113255335444532) (lf 5302214727) (lf 5302214727)) (node (lf 16913440996) (lf 1004418177973239864) (lf 16913440996) (lf 16913440996))) (node (node (lf 13758505101) (lf 107214597963816) (lf 9002920942854914785348) (lf 13758505101)) (node (lf 64324987412501) (lf 981863891657768976) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248573974) (lf 927847081992372288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007727) (lf 8117369107938839773192) (lf 1007727) (lf 1007727))) (node (node (lf 5838659591) (lf 100066497560630) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860085) (lf 1134992876326518812) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 119852807929940) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 1098955282677858316) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 113260637192270) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503843527) (lf 5772050472) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930667) (lf 9932890132) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375445) (lf 11409391658) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355901063) (lf 878304191582781456) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 12684976269) (lf 79170608988176) (lf 12684976269) (lf 12684976269)) (node (lf 7584096335) (lf 131948912312372) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 13087014952) (lf 990902975944425546) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 981870486713860124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1080969471202164800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 81373255860236) (lf 1958079) (lf 1958079))) (node (node (lf 1220745) (lf 107214866661434) (lf 1220745) (lf 1220745)) (node (lf 16980091037) (lf 5637570600) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 8053850198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 9002758786880050085908) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 13087211604) (lf 1564833) (lf 1564833)) (node (lf 58829979607051) (lf 138546787581992) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194347) (lf 14966636582) (lf 16175194347) (lf 16175194347)) (node (lf 3293533) (lf 115461069619256) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 90119) (lf 3309933) (lf 127556637229126) (lf 90119)) (node (lf 10805813393) (lf 131954482544752) (lf 10805813393) (lf 10805813393)) (node (lf 5167996941) (lf 95665565368366) (lf 5167996941) (lf 5167996941)) (node (lf 7718199347) (lf 14966931530) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 107212853018652) (lf 9002920936257845018680) (lf 11476770955)) (node (lf 1433745) (lf 8855301925681393827856) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 100063611977782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 1044956066809110620) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1135002774548742190) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 8855274910680699322396) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057693) (lf 112156629188684) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 105564055797824) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 102260219002920) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 882780300131205128) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 7748542319452104507412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3391869) (lf 16375513196) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 702640714760290320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 927847081589604404) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306045013) (lf 1004403883113906214) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9887797112474035109892) (lf 981891931620196380) (lf 8117477222917199183932) (lf 9887797112474035109892)) (node (lf 133602945163411) (lf 927820696129224720) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045589) (lf 1135009369000935482) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719069) (lf 103363220307976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046450943836164) (lf 131948911951907) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 918820093944234012) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 1135020364117213262) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7748515293456293724172) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 112161125564492) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940561512599404548) (lf 112155823800360) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582820) (lf 860288693293219852) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195211) (lf 120957419880486) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 112161125400643) (lf 7453313361573549899818) (lf 13221666949)) (node (lf 32438747488267) (lf 783705503489703952) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 119852807913524) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 103361341546556) (lf 8121147479) (lf 8121147479))) (node (node (lf 13758603405) (lf 107215269134376) (lf 9002956971651933814852) (lf 13758603405)) (node (lf 64325524299797) (lf 1134986279256850448) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961290) (lf 8855365002464456196160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 8117396129536604045320) (lf 2105591) (lf 2105591))) (node (node (lf 1499287) (lf 107214598307894) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 1080949679992864796) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 119853210615892) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 101165002326036) (lf 3490079) (lf 3490079))) (node (node (lf 8117414155484147122316) (lf 1080977173353726030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630405) (lf 8053751848) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314408036) (lf 1004410478975811604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539285) (lf 107764085456946) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541129293831) (lf 918841536031588368) (lf 7305757431078695960632) (lf 22541129293831)) (node (lf 25841409253391) (lf 79172890689552) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510190609) (lf 1135039055815114804) (lf 6510190609) (lf 6510190609)) (node (lf 2056315) (lf 990900776048754758) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 95668450787374) (lf 990907373990936658) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 1134992876326158364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 9298239982621621616704) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 7748299120674179547148) (lf 8658067577) (lf 8658067577))) (node (node (lf 1515681) (lf 107214866743354) (lf 1515681) (lf 1515681)) (node (lf 516151) (lf 131948911951912) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 9298239996915272777818) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 801722104780570644) (lf 3424565) (lf 3424565))) (node (node (lf 1564827) (lf 10939531350) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 95665565106222) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 12819251250) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 134152767569976) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 127556905664586) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 702640709391581200) (lf 1335331) (lf 1335331)) (node (lf 59929625469003) (lf 837769590141796404) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 14765514844) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 990893080339775544) (lf 11476885643)) (node (lf 1974465) (lf 918813494458548240) (lf 1974465) (lf 1974465)) (node (lf 119860928987282) (lf 8043645209526441345082) (lf 119860928987282) (lf 119860928987282)) (node (lf 68727329366077) (lf 127550597431391) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 107214866432052) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 7600923335263932383260) (lf 12886417590) (lf 12886417590)) (node (lf 68725718491165) (lf 9298140910026889052236) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 7231952416195958210572) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521677) (lf 1080971125838446656) (lf 51129505521677) (lf 51129505521677)) (node (lf 581699) (lf 102262634922024) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 945830694914506760) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 9002956945263654748180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539325) (lf 6936804525309719674918) (lf 1089541)) (node (lf 1035927981531652258) (lf 819734300642836496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 105561169854516) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 882798991828877354) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787531) (lf 1080971123422527516) (lf 9002956967253887303740) (lf 112709673787531)) (node (lf 1089971177395601554) (lf 79171280338960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308438262509879316) (lf 1135009369001033786) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609606975708) (lf 115457848393736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182981059645553156100) (lf 13087211572) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227824150620029082) (lf 927827291588378652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 981897974907617358) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 8117477196528920117260) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638229) (lf 1080976073842098252) (lf 103914654638229) (lf 103914654638229)) (node (lf 13758931077) (lf 112158239719464) (lf 13758931077) (lf 13758931077)) (node (lf 8255266891) (lf 1004413776973873164) (lf 8255266891) (lf 8255266891)) (node (lf 3178833) (lf 97867943788586) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 878287698908119056) (lf 8560136020396645777450) (lf 4764803079)) (node (lf 11745452171) (lf 8043564121643404345360) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 138546787287092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 10939433000) (lf 9003056050843736145988) (lf 5301739535)) (node (lf 11363716797751741530132) (lf 85765396955164) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 105559559405632) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 7748479262460251439112) (lf 2056439) (lf 2056439))) (node (node (lf 12416376981) (lf 864793393975787578) (lf 12416376981) (lf 12416376981)) (node (lf 106115557187741) (lf 918829986595848232) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 131948912312404) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 111060607123476) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 1135020368882270286) (lf 221207) (lf 221207)) (node (lf 1908933) (lf 119853210615848) (lf 1908933) (lf 1908933)) (node (lf 13429788193594314358860) (lf 1004413777510744084) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3490135) (lf 120958225186866) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188972292462395396) (lf 107212048072720) (lf 8560136028093227171896) (lf 1188972292462395396)) (node (lf 11142328850567594852366) (lf 8043600150440423374864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513262256589733904) (lf 864791189650931766) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 8389615675) (lf 1004418179181199434) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 864786796906020910) (lf 9003056064037875679324) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 837755296490618908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 8043708269816829296716) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 93467883945996) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 1135014320964337722) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 864791188308672552) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1135039055815180400) (lf 16443580645) (lf 16443580645)) (node (lf 3506487) (lf 8117396136133673811988) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 119857706958938) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 864786791604420654) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 12348809272) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 120958896275516) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 127557442535506) (lf 1335429)) (node (lf 1368227) (lf 7084252365015470014480) (lf 1368227) (lf 1368227)) (node (lf 7315497029) (lf 864793387331960884) (lf 7315497029) (lf 7315497029)) (node (lf 16846315699) (lf 15571083368) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 918823944650850332) (lf 1098979471933669432) (lf 1155085)) (node (lf 1466419) (lf 8855355968876922372112) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 918836585008037946) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419772) (lf 7231790284410349322248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 113260637044788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 864776898415689756) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 1080976068808933452) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1135014321366990912) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 105558753935400) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 1044909887320743944) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 93469628776486) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 8560136018197622521894) (lf 1409392645)) (node (lf 31338833174537) (lf 927820693310341136) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027404) (lf 112156629106740) (lf 120960038027404) (lf 120960038027404)) (node (lf 138554908754148) (lf 860290895269298232) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321394720901) (lf 95668450738216) (lf 9002902928456405270596) (lf 86321394720901)) (node (lf 31339638579221) (lf 79171280355344) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 918839883542921280) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609204125884) (lf 134149546344456) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 981870486714220572) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450695200) (lf 113257751511118) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 945832894810177548) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 113255335444515) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 113256140750888) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 76973062479884) (lf 16846250187) (lf 16846250187)) (node (lf 3342673) (lf 111062083518506) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 89619861766160) (lf 9002839868166017318962) (lf 11208302727)) (node (lf 15771984011) (lf 864770297587728400) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 119853210615860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 1044942872669577284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956871) (lf 119857706909736) (lf 9003002008747719229510) (lf 9731956871)) (node (lf 30239992635415) (lf 918820090991149084) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 105559559422016) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 8117477194329896861704) (lf 2023663) (lf 2023663))) (node (node (lf 1515671) (lf 927843788759089210) (lf 1515671) (lf 1515671)) (node (lf 139100906021021) (lf 102258474123304) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1135039055815114836) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 9932996628) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 10939531348) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 8053850152) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 81371108990996) (lf 7449960527) (lf 7449960527)) (node (lf 3473755) (lf 103366441533496) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187977) (lf 89619862126608) (lf 7748515317645549535288) (lf 1187977)) (node (lf 11745452175) (lf 837748701971038224) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 918834387595395126) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 122609103372362) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 107214061338670) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 85767544537116) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 9298086866831360507980) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969217) (lf 107761535320076) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 927848738507571264) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 100061329932328) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 12818677855) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7453367392674450538516) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 918829987938271278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 14966816828) (lf 7584211049) (lf 7584211049)) (node (lf 3342691) (lf 108864805060676) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 13154222148) (lf 90117)) (node (lf 6509830161) (lf 138549404860512) (lf 6509830161) (lf 6509830161)) (node (lf 5167996997) (lf 981880382318870574) (lf 5167996997) (lf 5167996997)) (node (lf 1990771) (lf 14966898758) (lf 1990771) (lf 1990771))) (node (node (lf 80396297311661228071944203) (lf 107212048367632) (lf 9002902921859335503928) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 864770299064221712) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 100063611879478) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 115455969452114) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 1080959579020197934) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 112158239785036) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304157569216) (lf 127552744914956) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 1135007169977434152) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 9127583752) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 9002893894868871446548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3187075) (lf 134155183489116) (lf 1597575)) (node (lf 25841275035655) (lf 8043483056850111528976) (lf 25841275035655) (lf 25841275035655)) (node (lf 59929625468997) (lf 102262634922036) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867109) (lf 16375513183) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 81000833945388945089052676) (lf 107212853379100) (lf 882808888305942588) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 8043708236831480463376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 8855364999165921312826) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245789) (lf 93467615510536) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801187861) (lf 119859854393396) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 8043699236229295472668) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763637916) (lf 113256140800078) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326217) (lf 846753703007846412) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 112163272966220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412128261) (lf 105561169854504) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196222757368004648) (lf 12818939916) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293511) (lf 108862791794726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 107214061027363) (lf 9003001991155533185062) (lf 13221568645)) (node (lf 1333122668064743462) (lf 1080943082922639376) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7449731143) (lf 113256140750900) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 105015709368376) (lf 2023543) (lf 2023543))) (node (node (lf 10537246853) (lf 102265520603176) (lf 8117513256112264724548) (lf 10537246853)) (node (lf 33538930286613) (lf 9298140877041540218896) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 927847082126590016) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 6936804508817045258248) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 107214598209590) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 85768350122012) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 6443155540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 91269397528596) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 113262784675918) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 119852807913512) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930661) (lf 14966489108) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391829) (lf 134151828045866) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 9003001997752602951730) (lf 13356032135)) (node (lf 1548429) (lf 981863889644191760) (lf 1548429) (lf 1548429)) (node (lf 6510206993) (lf 8053850164) (lf 6510206993) (lf 6510206993)) (node (lf 13872496543863466164280) (lf 1004413780866187334) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 131952334995496) (lf 9003002010946742485066) (lf 11745222791)) (node (lf 101717107957927) (lf 85768349745180) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 105561170116672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 6936642381429482881036) (lf 1827007) (lf 1827007))) (node (node (lf 1515669) (lf 981886984287633466) (lf 1515669) (lf 1515669)) (node (lf 1135012671898730652) (lf 5771788328) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 138546787385430) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 7231925398996240449556) (lf 3522863) (lf 3522863))) (node (node (lf 1826977) (lf 138549404860500) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 837765192095268910) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 12819185706) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 120958627840056) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3342701) (lf 13288439878) (lf 155655)) (node (lf 12953329821) (lf 1135039058432458864) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688581) (lf 1135002771931168814) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 14094426194) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 8117513249515194957880) (lf 13624254603)) (node (lf 1974447) (lf 864770301345923088) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 7527136375461634375738) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298289549712696230074) (lf 120953527591004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 100066497314868) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 837755300651417628) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556749) (lf 1080976068271849548) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 7231925394598193938444) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 105559559266368) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 981886979388424232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 891787499385962504) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 909808495837659156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3416479) (lf 6567806593440074252326) (lf 1335443)) (node (lf 100617059360903) (lf 9297861653864642740240) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793849541) (lf 105558753935412) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306044981) (lf 882796792805621798) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887797112474236461060) (lf 89620667432988) (lf 909830486070214716) (lf 9887797112474236461060)) (node (lf 133603213598867) (lf 9298086833846011674640) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 102261024538682) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 107761266884616) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182981059645553156114) (lf 131952334995508) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001260109979) (lf 9298077833243826683932) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 113256140816462) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 8117450174931155845132) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 112156629106755) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 112155958018088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 882782499154460684) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 127554489745446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882786900221427845) (lf 13086916643) (lf 8117396148228301717546) (lf 882786900221427845)) (node (lf 10994736874783047434250) (lf 7527055287578597376016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 6443139124) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 891820484734795844) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 112161125400616) (lf 8560280149878373056580) (lf 7526974222789667537028)) (node (lf 11363464596172608782356) (lf 1080943083460100112) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104575551798932480008470554) (lf 927847084408291392) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105583) (lf 8560117987306438590472) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 85769960816668) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 1080983764853276756) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 103364025614356) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 113260637388878) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277897) (lf 138546787287080) (lf 13356277897) (lf 13356277897)) (node (lf 13429734148749317144652) (lf 891794096455729172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359063) (lf 108863597101106) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541129293829) (lf 927831143100301328) (lf 7453331383668640809016) (lf 22541129293829)) (node (lf 61026049810471) (lf 1134986279256490000) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583932433) (lf 138546787582004) (lf 7583932433) (lf 7583932433)) (node (lf 8389615731) (lf 1004423676470984774) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187857) (lf 107214061076526) (lf 9003002015344788996178) (lf 1187857)) (node (lf 135802102669479) (lf 783712102841171996) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1135012667536113728) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 666609717912698892) (lf 8658067569) (lf 8658067569))) (node (node (lf 1515657) (lf 1080966176089964602) (lf 1515657) (lf 1515657)) (node (lf 516143) (lf 8053489704) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 131949449314400) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 9002812830075578630164) (lf 3359031) (lf 3359031))) (node (node (lf 1826971) (lf 13087014998) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 837765194645454894) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 11946156082) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 107764756545596) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 13556875338) (lf 1106053)) (node (lf 319523) (lf 6420169578360718196752) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 864791188308672564) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 878304192388087836) (lf 9003002001051137835064) (lf 13624369291)) (node (lf 1974417) (lf 918813494592765968) (lf 1974417) (lf 1974417)) (node (lf 133055068520594) (lf 864793389479493690) (lf 133055068520594) (lf 133055068520594)) (node (lf 68727329235005) (lf 76974940848136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 105564055535668) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 864776895999770652) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983244) (lf 1080976068271931468) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293443) (lf 7453313345080875483148) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 105564055994432) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 1135009369000722472) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1004418174752014344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8560280123490093989908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8117396146029278461990) (lf 872488965)) (node (lf 1035923583015338118) (lf 837748699420753936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 1135012667535654964) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434676557187077582389332) (lf 882803389875388466) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246859) (lf 89620667629596) (lf 8560280145480326545468) (lf 10537246859)) (node (lf 1089973376418857106) (lf 1080943082922999824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308434414017740820) (lf 1135009369001230394) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606975676) (lf 120955406614536) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537312403) (lf 138549404860468) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 8855364982673246896156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 8855419053356566134862) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 909804097791148044) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 112163273244748) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878448541828) (lf 1135019264605519912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 101166478721066) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 8117450191423830261802) (lf 4765048839)) (node (lf 15772016811) (lf 783705506442493968) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 119852807929908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 13086916648) (lf 1098986069003436100) (lf 5301723147)) (node (lf 11363716799950966136852) (lf 819740897712603164) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003542139091) (lf 1080969471202066496) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 8117414143935113560072) (lf 2056431) (lf 2056431))) (node (node (lf 1237141) (lf 878307492936286266) (lf 1237141) (lf 1237141)) (node (lf 139101174472891) (lf 95663149137960) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 8053850196) (lf 1892547) (lf 1892547)) (node (lf 3522857) (lf 115458653700116) (lf 3522857) (lf 3522857))) (node (node (lf 221199) (lf 13086933076) (lf 221199) (lf 221199)) (node (lf 1613961) (lf 1080983764853276712) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 1004418175557320724) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 127555295051826) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 107212048089104) (lf 846777892263657528) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 819734305072136208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052682756112) (lf 864791190456238134) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8255332443) (lf 1004423676739420234) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956877) (lf 878307492130979886) (lf 1098999263142969436) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 864776894657495068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294605) (lf 927853679867445324) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034785) (lf 97865930522636) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378251) (lf 918839888039215168) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 918834384642424872) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1826879) (lf 15638241477) (lf 15638241477)) (node (lf 3522871) (lf 9002839851673342902292) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 119859854442586) (lf 1564815) (lf 1564815)) (node (lf 129206375243915) (lf 864786792409727022) (lf 129206375243915) (lf 129206375243915)) (node (lf 8855513644349823500462) (lf 14966784056) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195235) (lf 127555966140476) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 14093746258) (lf 1597573)) (node (lf 1400995) (lf 7526974222785304559632) (lf 1400995) (lf 1400995)) (node (lf 5167947789) (lf 918836583665713204) (lf 5167947789) (lf 5167947789)) (node (lf 16309182643) (lf 1564780) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 918841536836894748) (lf 7453367414664683094076) (lf 15944059559947)) (node (lf 32439284441139) (lf 918813496874467344) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 8855355991966666555450) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 7748299118475156291592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 13086916660) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 9298023790048298139676) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053652125) (lf 9298239989218691383372) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 7231970430594467725324) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 927853686511222860) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 105558888153128) (lf 1663171) (lf 1663171)) (node (lf 66527500738601) (lf 74774039224328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 97867675353126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 9002857875967457067046) (lf 4630618117)) (node (lf 57728185999399) (lf 79170474672144) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 1080976068271767604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16913441010) (lf 1004410481391730744) (lf 16913441010) (lf 16913441010))) (node (node (lf 9731940485) (lf 10939170856) (lf 8117477227315245695044) (lf 9731940485)) (node (lf 64325255864371) (lf 79172890968080) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672326) (lf 8855355995265201438784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1056891) (lf 6789149491433807593480) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 918834390481076278) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 85768350105628) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1135020364117311566) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 9002956940865608237068) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 113262784577614) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 1080977167783411752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 122604942622732) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 115460130095146) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 79169333919760) (lf 8560136024794692288562) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 918813493921480720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510207053) (lf 1080983764853276724) (lf 6510207053) (lf 6510207053)) (node (lf 66528306077753) (lf 107759388057668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745239183) (lf 6442778659) (lf 8117513259410799607882) (lf 11745239183)) (node (lf 65424633258023) (lf 927827290380107804) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1080969471202082880) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 8117513223126915891208) (lf 2023647) (lf 2023647))) (node (node (lf 10805747849) (lf 927848738104918074) (lf 10805747849) (lf 10805747849)) (node (lf 12953559197) (lf 105557411659816) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 138546787582036) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 134150351650836) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 13087014996) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 138546787385384) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 122605479493652) (lf 7449960495) (lf 7449960495)) (node (lf 3490139) (lf 107764488110136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 107212048171024) (lf 8117450199120411656248) (lf 1138699)) (node (lf 16040452267) (lf 9297996761853464100880) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 927841584568451126) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599019) (lf 1099000918181838922) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 981880387217866798) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 85768349843484) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398229021) (lf 112155958083660) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657838145) (lf 108861046964236) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 105564055699520) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 981884780365135912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 630578720997998600) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7748515297854340235284) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 131952334995552) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 8855355985369596788782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194665) (lf 13154902084) (lf 7584194665) (lf 7584194665)) (node (lf 3178857) (lf 111063828348996) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 134153572876356) (lf 155653)) (node (lf 6510092321) (lf 138551552344160) (lf 6510092321) (lf 6510092321)) (node (lf 6241755211) (lf 95663954755630) (lf 6241755211) (lf 6241755211)) (node (lf 7852679251) (lf 13557555274) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 1134996725959720976) (lf 8117477220718175928376) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8043645186436697161744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1135007169977679926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 122609640243282) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 7527109337371195686940) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057741) (lf 1135019264605585484) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 9396125708) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 14698111123) (lf 14698111123)) (node (lf 17248559293) (lf 864793387331960872) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 14966390792) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 7748524305053594992660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3219847) (lf 15570141288) (lf 1204363)) (node (lf 56628003282983) (lf 702640713149677584) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458639373) (lf 1135009369000722484) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 16376389748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797105876965343236) (lf 107212853395484) (lf 9002893916859104002108) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 927820694518611984) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 102261024522298) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245757) (lf 97865662087176) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 46732801122309) (lf 10939531316) (lf 46732801122309) (lf 46732801122309)) (node (lf 138001394393243) (lf 918820092333621276) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763637916) (lf 1080977167783460942) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3457291) (lf 9002857861673805905932) (lf 3457291) (lf 3457291))) (node (node (lf 86322065875085) (lf 981896879892283468) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565911115702338) (lf 1135012667535654952) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145191) (lf 9396019212) (lf 16175145191) (lf 16175145191)) (node (lf 3342663) (lf 111061815083046) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 102265520676922) (lf 9003056034351061729318) (lf 10000375941)) (node (lf 1333122668064743432) (lf 79172890591248) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 61028197556295) (lf 1080977167783411764) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 1099000916973879352) (lf 8121147507) (lf 8121147507))) (node (node (lf 112710479093893) (lf 107214866432040) (lf 8560235113882099269700) (lf 112710479093893)) (node (lf 64325524332597) (lf 1080943082923098128) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 8043708263219759530048) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 7231952413996934955016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237139) (lf 981884785264377910) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 981870487116922908) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 131948912230484) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 93468420816916) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939732) (lf 1080977167783411747) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503777927) (lf 6443139112) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930637) (lf 1004393986301149204) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 101167015591986) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7305658333200028598407) (lf 878307490117713936) (lf 9003056040948131495986) (lf 7305658333200028598407)) (node (lf 12617859212) (lf 79171280076816) (lf 12617859212) (lf 12617859212)) (node (lf 7583948817) (lf 138546787385396) (lf 7583948817) (lf 7583948817)) (node (lf 13872528070710259417144) (lf 945864779774967878) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 10939727912) (lf 9003056054142271029322) (lf 13892706439)) (node (lf 101717107957911) (lf 1080949679992406044) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1135012667535917120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 7231790286609372577804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416458889) (lf 981891933633462330) (lf 12416458889) (lf 12416458889)) (node (lf 532543) (lf 119852807651368) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 119854821277786) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 7453286327881157722132) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 138551552344148) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 95663954493486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 11409285162) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 127555697705016) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 134153707094086) (lf 286727)) (node (lf 1319057) (lf 138549404860536) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 1080959575597514798) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 14093639762) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 89620667072540) (lf 9002956965054864048184) (lf 11476787339)) (node (lf 16174817455) (lf 9298023783451228373008) (lf 16174817455) (lf 16174817455)) (node (lf 133605361344659) (lf 7600923351756606799930) (lf 133605361344659) (lf 133605361344659)) (node (lf 2072701) (lf 122610311331932) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 107214597963828) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 9297996768450533867548) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995575837) (lf 981896875395989580) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 7453286323483111211020) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 107215269396544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 102261024309288) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 909801897895477256) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 8117513229723985657876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 6936741474914936373286) (lf 1597587)) (node (lf 127005875364007) (lf 783705503087001616) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 105559559241780) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305913909) (lf 1004413778718703654) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86321394720907) (lf 107212853477404) (lf 9002920938456868274236) (lf 86321394720907)) (node (lf 837769598262853778) (lf 79170609250320) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308438262509879364) (lf 981886979791339578) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141304224522429) (lf 108860778528776) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182981059645083369476) (lf 131948912074804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010609527555859234970) (lf 927827290783072284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 1080977167783477326) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 882782500026875916) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730843) (lf 112163273048140) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926681115943859833552900) (lf 112156629106728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 1004410478438940684) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 11140956198) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 13087014947) (lf 9002839863767970807850) (lf 1105927)) (node (lf 10994736881380117200906) (lf 7600842263873569800208) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 131948912214068) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798647) (lf 909834883244310596) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 113260637044776) (lf 990899677409542212) (lf 1171471)) (node (lf 11363716799950966136882) (lf 9298239956233342550032) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357961242) (lf 9298086860234290741312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 9002839845076273135624) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 100066497855542) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696718364) (lf 1134992876326617116) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876131) (lf 119854821228628) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 113262784872526) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 6443155496) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314408012) (lf 1004411578487455764) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3408215) (lf 111062620389426) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 927848735286345744) (lf 7748479288848530505784) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 7084369458605781860368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7584096273) (lf 7527136373262611120182) (lf 7584096273) (lf 7584096273)) (node (lf 8389615723) (lf 1044943972181205062) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143082815497) (lf 819750800632234030) (lf 1044950569519480914) (lf 18143082815497)) (node (lf 135801968418983) (lf 783712103512260636) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 927853679062138956) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 9002677717688710758412) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302433935496) (lf 1080971125435793466) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581247) (lf 138546787024936) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 1135039055815114848) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 7231952420594004721684) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 131954482479190) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 8855274920576303972398) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 14966734898) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 108864268189756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 134153975529546) (lf 1138821)) (node (lf 352291) (lf 702640710196887568) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 100062001020980) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 864780749122306076) (lf 1044936275868319800) (lf 13624500363)) (node (lf 16174817425) (lf 8043699229632225706000) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 8855301948771138011194) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68726792364093) (lf 6789032397843495747592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 112161125400628) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 864776896805077020) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 112158239883340) (lf 139103053766861) (lf 139103053766861)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 107215269593152) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 918839882200645672) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 990866691188293640) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 9003001981259928535060) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7231970444888118886438) (lf 1409359877)) (node (lf 1035927981061849222) (lf 864770297587630096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 927853678659469364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 1004411580500721714) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 990895279363031100) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 79172890951696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509764628) (lf 7600977398250670227520) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153060609606779068) (lf 127552476479496) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537312389) (lf 138551552344116) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 927827293198991388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 9298140911126400680014) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 9002920912068589207564) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682637) (lf 1135019267223158860) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 113255335444520) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 990868890211549196) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 103365502009386) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9003001993354556440618) (lf 9597689991)) (node (lf 12550758539) (lf 8855220860888101011472) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 6443155508) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 135805928259766) (lf 990899676537126980) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5301985295) (lf 10939449384) (lf 8117513257211776352326) (lf 5301985295)) (node (lf 1499191) (lf 837755296490520604) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 105561170018368) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 7748515291257270468616) (lf 2056415) (lf 2056415))) (node (node (lf 12416376969) (lf 918836589504331834) (lf 12416376969) (lf 12416376969)) (node (lf 12685107357) (lf 95663954444328) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 138546787385428) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 120956211920916) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 119857706909780) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 119854821228584) (lf 1908873) (lf 1908873)) (node (lf 7584211023) (lf 990873288258060308) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 11946262578) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 981874338628845584) (lf 9002857885863061717048) (lf 1122439)) (node (lf 91277957943849737030778894) (lf 7084387473004291375120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271053890732048) (lf 864791192066850870) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8255266907) (lf 1044946171204460618) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731940489) (lf 918829992434565166) (lf 1099005860212736104) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 918820090991247388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 8855365009061525962828) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 101164465455116) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959660571) (lf 918841539252813888) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 927841584031383592) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 107764958093380) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 8117414150532183326740) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 1080983770423492698) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 7600977388355065577518) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 12819333180) (lf 1974385) (lf 1974385)) (node (lf 3228003) (lf 12617351228) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 134154512400466) (lf 1138823)) (node (lf 1466531) (lf 7600761199080276983824) (lf 1466531) (lf 1466531)) (node (lf 7315628109) (lf 102260219002932) (lf 7315628109) (lf 7315628109)) (node (lf 2007157) (lf 884831) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 927831143905607708) (lf 7748515319844572790844) (lf 15944059559941)) (node (lf 63225878454323) (lf 9298077826646756917264) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995624981) (lf 918836586618650682) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672121417788) (lf 8117233999950018412552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801122323) (lf 13086933044) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550665754) (lf 7600977378459460927516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944780) (lf 1135019264605880396) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 7453331359479384997900) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 112155823800355) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 981890277923356712) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 122604674187272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 101166210285606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7748515307749944885286) (lf 4630683653)) (node (lf 57727112241161) (lf 79170608889872) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960037978252) (lf 112158239719476) (lf 120960037978252) (lf 120960037978252)) (node (lf 16443654372) (lf 1004411580903374904) (lf 16443654372) (lf 16443654372))) (node (node (lf 10537279629) (lf 13086654504) (lf 8560199085085080240196) (lf 10537279629)) (node (lf 33538661834773) (lf 1134986279256768528) (lf 33538661834773) (lf 33538661834773)) (node (lf 12617996332616565440534) (lf 918839885153534016) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056887) (lf 8560036922513145774088) (lf 1056887) (lf 1056887))) (node (node (lf 5838659603) (lf 918841538581725238) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 1080949679992766492) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1080977168320561230) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 990868891083964428) (lf 3440925) (lf 3440925))) (node (node (lf 121508719730837) (lf 113262784593998) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 113257751363624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 1099000914021089292) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 120957688315946) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 8117450195821876772914) (lf 13355835527)) (node (lf 1548459) (lf 927820693310439440) (lf 1548459) (lf 1548459)) (node (lf 7583948877) (lf 119854821228596) (lf 7583948877) (lf 7583948877)) (node (lf 13872528070710259515496) (lf 122608700719172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892722831) (lf 10939531304) (lf 945866979670638666) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 85767544438812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 981890278326222912) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 9002956938666584981512) (lf 2023615) (lf 2023615))) (node (node (lf 1319061) (lf 107214866645050) (lf 1319061) (lf 1319061)) (node (lf 16980123837) (lf 112155286732840) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 119853210615894) (lf 1990851) (lf 1990851)) (node (lf 3440943) (lf 7231871355800711905300) (lf 3440943) (lf 3440943))) (node (node (lf 1319063) (lf 131954482479188) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 131949449314344) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 12819152934) (lf 7449927727) (lf 7449927727)) (node (lf 3539291) (lf 108863999754296) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885787659) (lf 1080953530431176720) (lf 882806689282687032) (lf 2885787659)) (node (lf 11745419407) (lf 7527136352371890192400) (lf 11745419407) (lf 11745419407)) (node (lf 63227757764691) (lf 927841586850152502) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1080949679992504348) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 981896874993287244) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 111060070252556) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 107215269298240) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 100062001020968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1004379691844468744) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 8117450179329202356244) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 131954482479200) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 927837186387722286) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194345) (lf 13154115652) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 115461874925636) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 120959567364166) (lf 548869)) (node (lf 1319069) (lf 131952335061104) (lf 1319069) (lf 1319069)) (node (lf 7315497035) (lf 1080959575597416494) (lf 7315497035) (lf 7315497035)) (node (lf 7852679219) (lf 13556768842) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 89620666974236) (lf 909828287046959160) (lf 10403029131)) (node (lf 1581231) (lf 864770299735310352) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 100062001283126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 1099000918718709842) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 95668451344430) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 837755299040804892) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555702301) (lf 981896874993303628) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 105559559241763) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 918836583665713192) (lf 12953526433) (lf 12953526433)) (node (lf 15638257831) (lf 860288693024784392) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 9002902902068126203924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3375485) (lf 134155988795496) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 8855139796094808195088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 918839882200645684) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 860288695038050342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474236461066) (lf 981874339434151964) (lf 8117459208518689669180) (lf 9887797112474236461066)) (node (lf 133603213631667) (lf 8855364976076177129488) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 1080966172667183162) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067049149) (lf 101164197019656) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182836931262867980292) (lf 13087014964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 8855355975473992138780) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297830044) (lf 113257751412814) (lf 138553297830044) (lf 138553297830044)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 981896882039767116) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868503918561476612) (lf 927853678659469352) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145189) (lf 14966423564) (lf 16175145189) (lf 16175145189)) (node (lf 3162443) (lf 115459861659686) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 112163272884259) (lf 6936804527508742930474) (lf 13221601413)) (node (lf 1400875) (lf 1134986279256391696) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 113257751363636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 882808887433527356) (lf 8121147495) (lf 8121147495))) (node (node (lf 13758472325) (lf 105564055535656) (lf 945863681135755332) (lf 13758472325)) (node (lf 64325255864341) (lf 79172891050000) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278171) (lf 927847082797678656) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 7748461248061741924360) (lf 2105595) (lf 2105595))) (node (node (lf 1237127) (lf 100066497658934) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 9298140883638609985564) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 138546787303508) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 97866467393556) (lf 3473695) (lf 3473695))) (node (node (lf 8117414157133615939724) (lf 1080977171206242382) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 131948912214056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630988) (lf 882786897200971796) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490133) (lf 103366038880306) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 918823943845543952) (lf 7231970454783723536440) (lf 1122313)) (node (lf 1433647) (lf 1080943082922737680) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 131949449314356) (lf 7584096333) (lf 7584096333)) (node (lf 13872528070710125199416) (lf 1004418178912763974) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892968591) (lf 138549404860456) (lf 1098989367538319434) (lf 13892968591)) (node (lf 135802102669491) (lf 85769960357916) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1080969471739166784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 7453151215494289850380) (lf 2105473) (lf 2105473))) (node (node (lf 1319049) (lf 102265520914490) (lf 1319049) (lf 1319049)) (node (lf 516155) (lf 6442876968) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1135026961187078234) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 7748434233061047418900) (lf 3227955) (lf 3227955))) (node (node (lf 1269903) (lf 119859854393430) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 1080959575597154350) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 14966669354) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 12348915768) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 120959835799626) (lf 155659)) (node (lf 1581217) (lf 138551552344184) (lf 1581217) (lf 1581217)) (node (lf 42336231399437) (lf 95665565466670) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 14966997074) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 819744752848519196) (lf 8560280143281303289912) (lf 13624270987)) (node (lf 1581201) (lf 7600977371862391160848) (lf 1581201) (lf 1581201)) (node (lf 133055538421954) (lf 864793388674187322) (lf 133055538421954) (lf 133055538421954)) (node (lf 68727329366109) (lf 1098999263142838335) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 102265520603188) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 7527136358968959959068) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 8855419052257054507084) (lf 68725718556701) (lf 68725718556701)) (node (lf 3252619) (lf 801717706734059532) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1080966172666970152) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1004413776705437704) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 8560235087493820203028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 6936777503711955402790) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 79168327188496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 1080969471201902644) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329300533) (lf 860288695306485802) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731940491) (lf 1080953531236483100) (lf 8117513251714218213436) (lf 9731940491)) (node (lf 1089973376620322978) (lf 981863889644453904) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544200348022960848916) (lf 1080966172667281466) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664395965) (lf 111059801817096) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 83418980840616371454885892) (lf 10939727924) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 8043708243428550230044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 1135020364117229646) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 9002893890470824935436) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1080976071694614604) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 1080976068271767592) (lf 15369609413) (lf 15369609413)) (node (lf 7315742763) (lf 891789698409218060) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 134151559610406) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 734172510832263184) (lf 8117414162626811232298) (lf 2617319431)) (node (lf 12550791339) (lf 783705505637187600) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 8053751860) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 113262784528424) (lf 9003002007648207601732) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1134986279257047056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 981890277923520576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 7231970428395444469768) (lf 2105535) (lf 2105535))) (node (node (lf 10134659209) (lf 1135007172595253302) (lf 10134659209) (lf 10134659209)) (node (lf 12953559227) (lf 1134992876326813724) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1135026961187029076) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 108861583835156) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 1135020366734786638) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 131948912230440) (lf 1630345) (lf 1630345)) (node (lf 13429788191944845590604) (lf 909808494965243924) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424599) (lf 115460666966066) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061023700435124228) (lf 89619862028304) (lf 8117414170323392626744) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 819734302790434832) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271053890732108) (lf 7600923349557583544374) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 8389615707) (lf 1099000917913403462) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957193) (lf 837765199141748782) (lf 1044956067077619804) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 8855220867485170778140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 927853679196356684) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 91268860657676) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 837769590141796392) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 138546787582048) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 7748461254658811691028) (lf 3473719) (lf 3473719))) (node (node (lf 1564823) (lf 138551552344150) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 837765196256067630) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 12819300408) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 111063291478076) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 120960372670546) (lf 1204357)) (node (lf 417827) (lf 6862891436130552741904) (lf 417827) (lf 417827)) (node (lf 6241755205) (lf 100063611633716) (lf 6241755205) (lf 6241755205)) (node (lf 16846315731) (lf 15570108511) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 9003056044246666379320) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 918813495263854608) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 9298023806540972556346) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658419804) (lf 81372987424776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 112163272884276) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232299) (lf 8855301932278463594524) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733389981) (lf 1135019264605683788) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326211) (lf 828739304498331660) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 1135012670153392192) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 927847081589604392) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 1004423672310235144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 9003056024455457079316) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 8117414160427787976742) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 918813493921382416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 112155823800372) (lf 112713499443340) (lf 112713499443340)) (node (lf 138554908754148) (lf 1004413779524010034) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13758472331) (lf 1135014318951071772) (lf 9003002003250161090620) (lf 13758472331)) (node (lf 33538930286643) (lf 1134986279256752144) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 918839882737614912) (lf 65426781003847) (lf 65426781003847)) (node (lf 1139548161054572732) (lf 9127690248) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85771907383428) (lf 837769597188259894) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 9298086840443081441308) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 1080977167783559246) (lf 6510321697) (lf 6510321697)) (node (lf 3326229) (lf 8117513225325939146764) (lf 3326229) (lf 3326229))) (node (node (lf 121508719763613) (lf 1135019269370642508) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834057990151) (lf 981897974504865832) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1044912086343999500) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 107763548586026) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 79168327147536) (lf 9003056036550084984874) (lf 10134560903)) (node (lf 15772115115) (lf 837748699420852240) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 131948912230452) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440393833) (lf 1004423676336767044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956875) (lf 13086933032) (lf 9002956972751445442630) (lf 9731956875)) (node (lf 31339772796967) (lf 864776894657396764) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1135012667535818816) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 9002893888271801679880) (lf 2056383) (lf 2056383))) (node (node (lf 1237129) (lf 918841538850160698) (lf 1237129) (lf 1237129)) (node (lf 16980091067) (lf 100059182432296) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 131949449314388) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 127553281785876) (lf 3244331) (lf 3244331))) (node (node (lf 778255) (lf 119859854393428) (lf 778255) (lf 778255)) (node (lf 127556637982856) (lf 131948912312360) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991)) (node (lf 3440987) (lf 134152364916786) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 981891930814890000) (lf 7453367412465659838520) (lf 1122437)) (node (lf 11745452199) (lf 8043618164838932889616) (lf 11745452199) (lf 11745452199)) (node (lf 1513271053890715664) (lf 918834385984782390) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 8255135803) (lf 111057922941002) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 95668451049518) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 927827290380206108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 927853681478058060) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 103363488743436) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 100061195714600) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134155989721284) (lf 122609103093823) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391803) (lf 9002857866071852417044) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 1135026963804553306) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 918829987132964910) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211053) (lf 12617244732) (lf 7584211053) (lf 7584211053)) (node (lf 3309923) (lf 134153036005436) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 127558113624156) (lf 1204359)) (node (lf 1368103) (lf 702640712344371216) (lf 1368103) (lf 1368103)) (node (lf 6241755149) (lf 102261024309300) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867123) (lf 1826924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42332338626565) (lf 927848736091652124) (lf 8117450201319434911804) (lf 42332338626565)) (node (lf 92487031319406406334308386) (lf 927820693713305616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158341) (lf 9298077849736501100602) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852565098911132447113276) (lf 9002677715489687502856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29139004465157) (lf 119852807651363) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550600218) (lf 918820091528314908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666272924) (lf 113255469711438) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227913) (lf 7748479264659274694668) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 112161125466188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 105559559241768) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1099000913752653832) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227975) (lf 103365233573926) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 57728185999369) (lf 981863889644093456) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1135019264605519924) (lf 1695823) (lf 1695823)) (node (lf 138554908754148) (lf 1004413779926663224) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 112710479126669) (lf 100066497314856) (lf 909834884116725828) (lf 112710479126669)) (node (lf 64325524299827) (lf 8855419019271705673744) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248672278) (lf 9298077853035035983936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007735) (lf 8117333079141820743688) (lf 1007735) (lf 1007735))) (node (node (lf 3691175943) (lf 927841589735833654) (lf 3691175943) (lf 3691175943)) (node (lf 33539064504349) (lf 85769960718364) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 9298239990318203011150) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 9003001976861882023948) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 981897981551394894) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 1135020364117164072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764498567338) (lf 12819005460) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293523) (lf 127554758180906) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 882803390747803698) (lf 11208417415)) (node (lf 1400973) (lf 79170474770448) (lf 1400973) (lf 1400973)) (node (lf 5302231057) (lf 1135026961187029044) (lf 5302231057) (lf 5302231057)) (node (lf 113643749955258445950943288) (lf 1098986069003108415) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 6442999848) (lf 9002956974950468698186) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 85767678656540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9298140903429819285568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 9003001974662858768392) (lf 1958111) (lf 1958111))) (node (node (lf 12416360585) (lf 102265520832570) (lf 12416360585) (lf 12416360585)) (node (lf 139101174472861) (lf 113254932578344) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 131948912312406) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327))) (node (node (lf 1319055) (lf 10939727956) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 1135039055815114792) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 11140849702) (lf 7449731119) (lf 7449731119)) (node (lf 3277149) (lf 111063023042616) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033271307) (lf 1080971122617221136) (lf 9002893914660080746552) (lf 5033271307)) (node (lf 16040452263) (lf 7600923328666862616592) (lf 16040452263) (lf 16040452263)) (node (lf 63228026200147) (lf 100062001266742) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 95668451147822) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 85769960456220) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767885) (lf 112156629172300) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050817) (lf 115458116829196) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 105564055715904) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 1080963973643681832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1004384089891045384) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 8560172037099036901396) (lf 3244349) (lf 3244349))) (node (node (lf 6509830173) (lf 10939727968) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 927837187193028654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 14966882372) (lf 17248952553) (lf 17248952553)) (node (lf 3309929) (lf 120959433146436) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p31563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc3a7523981c6037c01743ab871e0eaa91bc553004646428ccc52b0df614e2885c467233140f60c3910a9ebf0cec91a4493873a124a7aecf5d1ebe12ac81e4f5d8946127c7ae52358a064832919c175033948c625190c2a45f12ac25190c4a45b062406b81f6a4571bcc297922708f61f4c3ea883510561f943e68539039e12fa914c6f30a0623140ff87ef033a1d063c68740a41b0814906522782f219dc23d84cca44b08340b652238cfe0cba910d1f51ffa3d3424e8ffe8bc3178c2f08560a43f0dc40a482eea43b05ec017521b83fe140c90cc52b0de614e432e92178fd2206e40e881a918b14ac0ff85030a71222644488c911c2231419d920ca42b161c2d44f35881a109c79a52139f2a433c25090eaa4231b2436886b0a0830e3c01e812d23860eaa249c61b092540fe37e86b29ec33d8482084a1207d3dde7bb90b109424292249c1170925483e281850d1a293b8e78f8ee309423c6a906c52b0df614e48be837ca41705dc23d84caa4130e6c2de8560a297011c8a5433186de0cc2903c1db03ca05b21d9c42b076548160f181f102d9480e10381e5038948060868494a3ff14cc24751fd8b1e162c37242a1842e0a828fdc20702d947e61ce810d092547de33f8330a3eb47d47a984991ea947d625384a1202d327665e8b29067632728b8c6fd22e147ce37f838aa3e30e7424951ef80e247b63ff87218fc61c828f5c14905e942e685c8441218147a610c85870461479e0678272a3cb08241ac851b23c10cce1b78332a3c70dbc33f8332a3c305fc0e351df8dd2189c34d51dba3aa47622d1c5690b4517ae2f785eb0ac10e9e1c783a6a3b3085403e824c881747642058f2b081a3cf2205d1d923b6102c79651dd8ad20eaa8edc41123b33ccc79884231e4d475e20d84092175475689e8726a3a71bac34d5135872616cc89a91cca3a3104c20790cca39f00ec8e551cd842a020412651cb8ada0eb28e4c4270ada16bc1c7821500fa00ec126875507591e5e3f187968e6b1f8c39a51c78bfe17f437251c58d5e18ea8e1c7990e6f1e0439b4edf9dbe12a424e8edc9dbf3b6c2518edea383153c2a8868aa23b164488e51bf824606728dec6ff0d6946ee2eb836b019e09c28dcc6ef06f51ae606480bd01661ae402d802ea36f0e3c20c856d075146d603e8806a3670e6429a83c6a3630204125476590461d928d7c20d235b037407c51ab9fb608e47d051a9a00615ac8024497822e125a16fc36905bd469e01b83a900da469638e8790a2f30d948bc51a3806e0ea28d0c39900ba039c1e342338432018c13f8232a33f00bc0a582a905e5467604583f8a33706040be83f8a33311b42308a8ea32f1e0c3adc8350eb546560f081f301f11cee415873aa2ef192c8bb46798cf619e42b051938b6a17ca8c8c2190465463e04583faa23b086488e518d8b720fec1fb80270d0215828c5c5710b51462633e85190d69461e0bb84cea30b175c110827288ab14d40738454a307022c1fe51818a3245fe1b086b6a2fb1e243f5c7ed0fd545ee1b4830122f308141bf517786d208842eb827303aa0b828bac67702f20c728b9c36f0d0e45c62f086e4a2df186c08b82b08397182c31e41c98392076c0e551658a8645942e7471d904a1c728b6c045037204da8b5c6fd0d6145a634784290b9d201e019842101de0292387c7930bf61c3c40385caa2cf150c8b2c80310461fc28b1c5ad0b9545862d785caa2bf0ea48aec5cf22b71e4c8acc815100d455e3488634a2ab15ec8a9c5fb0b411d568a987548f4f1e9c8a9c8230f1d45460ad814f03ed453e2b7803d09560eb28a6c55d0a92452e21883b2a293186434482b2a28f128c07f812ea28b07fc0ec85390e8620d43f251398cfa138a2e8c407000d17361cd91388a7b174429e85cca27f16b420885cea27316f404a83fa820f042408381f68e9744fc3a544558be2115287fc5350be2116235cc1a5035e02cc0fb810721fd1ade35b86c70d7143fe10c80cb005e06940d790fea233087488c4007800e000c89c51438a6a11523a7d12103ed1c6638c874e8e9b1d343d1c7e30f4544b68968754a283208c3d3479b872e0eca383c7070f3544fe41187faa2570e5c8954fb98b5e16b47dc513d90461d5289dc025026d44de3ce87a88f7b16bc89b47118e221ef23fec007000215ec1de470b8e161ff23cec70b0f3944e62d683e4a26f200c2e7513587ca44ce38a8758a263173c897c7a7225b208c401512b8aea0eca894c2631fd51eb608581368e2b1c543d651278de21982892c8230e951d9e3b38757902a1d5a891c10d026d052e0a6814b005d44860a38145005d447e33e818109c544760318234a23714cc1f4845486fb0d941be4c75811a09e412d464182160ac231dc6410a9218ea5c0cc7506120bec1838b8098eb446c63a82fd1745446e17f830b16e1446608586110561445e0ee81e5038d44560be818107f9444e8899087084e41da889c415081e41f2888c4272135443e36786cd035206cc0fb510d83be079c0e35105894a12648465103a202440c8828ff6a2171b3c36382550665440688082c5056e3f5a884c47b1345441e36786c702fe0cc2882c2bb1f8d440e7ec91019fd20afc7e250ff80be07da87cc04721f143f60228136a1f743ec87e80331dc143f674b90fb806a00e474950f9885a0eca87bc20506f5) (ReplayFast.packedGroup 6 0x4b2601d80a8a58f16ec12d52c58d0e0cca905cc4f09d213bc90581c6a58705d419d819ea52f0d2494b464d86861932960c6d905094afe3698332a57b19c418f52bb86fa1a7495cc8110f094ade09a92a08e8f1cbc3a352b583024a32959c70b1009133e0f6816c87b719dc1ed84cea563052c17a52af8d12139a956c0bb015e00ba8cfc64f02861302326c67102ea0d9c28486ed03fe14ac3f287e70eea1cec408831f063a06740cf869d0d36467c03e85af0c0e03f405085cb100644f43b2874904960a8432685dd0fe54aae0a482f2a553011406552a78fa61ce28e7c3ff086d1d063a08830989f473c1b08aff18c6313c95351cf98d6318c8e792a798c60cdc952d1dd241a30c2951c179099d4a86099802ea53f161c94ec05923214a6e2f38600a533161c8c852978dde0df294ac18109c94a4e0f380f8a52305dc27e928f8cde133a93dd27b18794a361f484e4a51701e48d7528987d21152941c18b0d12139293ecc6724fa4a0c631928788c2311c10680c1250b01e48d6528394d24a062368c62a4ff07f493c527d987a319c93dc46718c549e637c837ca4ef072c37252758e621e22939c6fb06f949c60cf926f8e761f9c92a526d84c610f2627c503189d49ae060843ca4d319f42725267852629a2932c1770cde498e23d84cca4c30a4c633525f8bbe09ca92ec7110f29496e33784cca4b320443f35243817e070a91ec3a9245b1e5c3a2522b887a10dc1f48520a44f1fcc3f2520b8302317202bc05500ae07da8f5c7130e894776631828f23ba29a28f3c1d90fed4776148846d18cd47462f28456a39f140462751cb8bca18023f6c66f0fd946e6376850924a946c608b861b0565469e00991a3803e04da8cfc69b0ad61a723a7c0bb0e9d1ae602286b885070dcc141518d86e2467a8a2c52b2289457e1c7915ea30f1924915517b86e247aa8bbc38f234d45c61829176a2d3086491e51358a5a482a29cc6f30a7143de2b59168907f0dbc921483d8a6648b241dc52d244d20e620a91d0906f109c8e74835806e4772415c67b22e120a6040913487670e6c1d9482586d6479a411c365237120761c791ca902b0e3c8d1480f8b6646c23f6c52d230d1f8e37d917a8fb70e6c8c6437f86ca0dfa138c36b04e1093610a824c8497085412543b987220ee21dfc391077d0b861b482e08453084c11442278426089a139c36b04e509b61b5826c87cb0e4c1f242dd86d20b7213ac36b04e909be1b5826e8547085c151429f842e0a7a3c6c36521ed0dee1b2837a86f30d941bc437786ca0dda1d4c38f07510e961c783a4875b0e3c1d64487872a121a1ddc39107750ef61c883bc890b0e54242448b872a122a265c52d0995133e29684ce899314b4264478b8f1a1e2a3bec78d0ef91dce3c687728ec71e343b147538f1a1d4a0ecc7ed03b11f1e3f687c68e7f1fb439f47af8fda1eba3c0c7ed0fb51cc63f6873080231e04008472f8f021cba391c7810e451c4e3f187128fc31f8c3f047b78fc61eda396c7e30e591efe3f187be8107203c041475f901e1d7a3e2c81d0f891da640e87688f9f20743e74811905620a23eac82b0fa91f0e41587c28eef20ac3bb47f3906a1fca38bc8350e2d1f4e41a87d28f9720d43e54775906a1dd23b5c8350ed5203640688108fbf20343ef47b5902a1ed23d5c8150f551dfe40a877e8e57205439547b3904a1eca3a4c8230e911c1641187048f77208c3dd46c590761b12419c83f0d891fe641b86c48fef20f436247f590721b123f9c8330d89150e3fa85428fe31fcc2a147498fe2150a3a3c7f90a851d163fb854283b31d240ec47438e8e0762392c74503b11c5e3a181d881071c9404140118e2e0042389c71300211c3638680108e131c2400847058e0a004292bc0490f350c761b3831c863f0d9c18f44cd8a5a133225dc52f097512fe29784be897b14bc25e44c18a5e1302223c531088d0f9e1c983e687c70e4c1f14489872a122292ac52b0a7146661029198a4470dbc91151398a6644e28f9c36d23e5452e1cb914aa413086c90451f786de47da8f2c0bf23c948061ce9200a4a71bec8bc51cd8b6647328cdc39b233546761cd919c892f186c24b51838736460a8a7c38f229d452610e9148a2eb0d9c8ba518f8736463a8a6c0472299447e28c911e850b0dcc14244598a6a116287cc39b21f1137e29984de87ff0e6c1ff43f987360fe21fbc39b07ed190610e864088a714d422944518a6a114222bc53508ad0bc61b882f085eb0dc417a42f786e20bda247c39d091d0cd61b78334865f0dbc197432d86de0cb211ac219046908c610c8230846f086411b4c75843631d2156c21d05590ac610e82b089230e74248422f843208ba177c37105dd0bce1b882f2856b087415a42af843a0aba159c21d0565096e10d825a878f0e641e343fb87360fea1fec39b07f912561ce849487170db41c5511b8bca446a273c53309cd138e29984e289c314cc27044e58a66139288ac39b222948ee1cc923aa3ff0e748ff516f843a45ba928c0492255493e2b88638a49b3f6c2558fe884671644119524b834e07da924c03d0755491e2a886388ea320743a852458ee21f463f687d08edb20743b65243849e0cb2920c17f038148fe3cb88129ec303f48204f5d9eba3d8291ec05b24724642141c6e5050607da91dc0630b220f1a3a7c20d015e)) (q (ReplayFast.packedGroup 6 0x204c19d8734a6ff37ec2b68e1aa6fb005c01280caa2af128c302915681130dbc1b98088a6f70dcc1b68296a1ef16bc87b535b898a0f9a9a4c05126dd37769a48ddd0dc21b3c9ad860106e60db43fe513f815213f489f513780de47b42d047fd81820a5a2e8c4410ba244dc3fe53798af61682993d13707c937766ee935b264e1b84367837306da46549bbc601052d4dd630791f0825b03fc09653499bba4d1c9a45373a34a0eaa3d1c7a30e894dc611f803726971e643918070a6934d2c9a48ddca6df11041de4c838602320a9b6c4d1091d3d862558f60a6d7196c039536986de0dc41b99367855e0ab42a8801f046d0226044825aa6cb01f40525349a6924c9c6c0534980ce4d241eb536386de0dcc9b0c5bd012a096a9a5cddd06e20dcc9a5854504614d7e20385caa6bb16bc3a4535ba68e377239ac735025d4d66220807f26af16cc1f25355a3e24d4e00b879aa6a3153c1fd534ba69637729a7c7110f414d3629880d503b14d2e1b883730f36004c117534986e20dcc2c88063046d4d1e1b8837323d14d1600e80caa68715ec1dc534189a2460a99fc0810b660f9a403c07f100d4cf62fd85caa67715d48a553398832173a99bc60f0c6d4cd61b78371022e186c15a5333808e1e6a998c611055d4cbe19d8c24a65b01f405451d98b5e4762922c1bb21f92c0692282e095e32bcc578833d16014cae1868072a6530dc41b68310a64f0dc41b9932580b208ba991c34710454c861b386710fe531ae0ef81e718d54b3e30c92cea63f309c52c846918594c76325829b05fe0b7234ec6710d394c6e05081fb033d4c660478085086d4c5e027803700e20e9e8d283a6a62b062c34484e298bb1bb462e531381ae03640175275a4ea0dfa988c1750ce20c72987c35723c54c3632982f685c3193c0a182e0a61714240cf53098eda1de23bbc7770ff14c1e2848bcaa60b13f427b8d54a4e307fc0bb84f124e14c0e3248660a60305ec0e051d7a3ae102a088c115022207da97fc5050a0e13b45a352fd8a0a141c27f8b4095534bf4563845b15514bf6234845f1a714bee1b7817f03ed4bbe07285e525dd4be60bf8332a5c7349c2318ab4a5bb118c6654acba5ba35ac56584631a794b7696e846d08ca34e296ecac708c22aa2968c5f101ce115a91fc56f075248fc3194c478286311a950cc6322054a1e8cb8270a50b0d6496e5273840a49ca93ed27d158e2b2c2338a9aa50305fc8fb527da4fa11a42368d18a4fb35ac2358d14a4ef184431e5267840246ec37c875b0f060dfa930c17709ee46fa92cc17f25c548760a1864f03b21dc416f520b809e08a28a4c2b32292186c271511b8da24524179510781920d548f04e2785de19441594c6b81920702633c29b22e9318e08582ac98bb495492c869a989f0e741cd84e0988f193c16f4c3d87d22fa2618c63102463e52611c18503ed2fa636386cb16d7139457fc1e7228529a63a0819e8ef71cfc3bd493182ee1332497c1e709c902d6385879080e749f49338aff16d631ac1038aff17d2318c2348c3d189e308c93e8073067a0a44618407395fe2fa493e8c4f126224bc05a820900e6311c06e85e508ae0f0c53480ad017200bc0bd8133038929a606e8209235a072488b81c7008207a40be8e2680e72bfc1048be918c6313c498892f08b630f405f81c9221a071c03980f8816b2fa493e8c63189e29a405a8c6b0dfa49dc36b86b4816b29a457f80b503be082c62e8c30816b2bfc5f48c6314d2118c6238469187a313c498892f18ce031405a920b1862441c62ed27d18c6080c93987890fd6118c6238469187a446c62e84ef2331482e57f8be924fa318c5348469187a319c05a80c508c6311c2f28c4f126224bc1b691211c4e441e0f380e525420712713c53508ae07dc1e1921c98cf49f457f8be918c6118c62385e5189e24c449781c9221a071c9058f2108ae05ec0be80ef078600bc0208ed29847308c06491e080e7010403992e097d3319c5f4926698cf389c61e8c6717d229a422e8c4715fe082405e928497d32fa4713cc631c4e4a1c9304e279c4e2bfc28d8c6b18c6313c498892f14d211b42318c67188e14d42f2928118620cf4611817f220e18042d285a724f61584952c687251b095c199527b86de4b42883cc630a3631ac618833d184603242318c47189e441c81e820718620cf4611817f06de14d46278931125e07040858135224200bc07281f6a3bb010402b802e9c4f318c27492a495ff389c93d8aff18c6118462380c125162bfa713cc6705262bfa60bc67d25192bfe57f8a6916d747745b54be9987a11a46314b6b9862318c236846318ce311c37e85e524ee18041b983710b4a2fa460b831104622dac18082211c4d2bfe6358c6315fe477461881fd252e1e243f5850923314bde1e18452a5034a045345277989e24c44978463188e14d42f286010b4a169c33c92770d654a06940829118cd4bd60e8819ea5e7151c2ab863ca5cb095497252f18f9e1fa2977c3c308ad4bb62b8863ca5d7081c0e352e986fa067c973c73f0f114b96152802ea5c7093c8f152bd82ea4af2970c17b02fa00ba95ec34325794b7e30791f8a5bb05fc8f152db8aea18f296cc6c90da21ad296bc5cf25ab1cbc405467b819247840e386b502fa19ec969c25b04c94b463418331259f185437252cd8bbe09c2965c20b23c1) (ReplayFast.packedGroup 6 0xea43c7914102060f9a069c0d31b850ede29a857d0af6371491d8dcc820716b46ed40d3876e02640fa81e30a6614d420980d31b7a040c1e483d301f2121c7338d93088203bc54f8aa509d62a8a243c3b70826034c0818487093602640fa81e307920f4c73780f91b3e110407793de890f0edc2098103098a267420983b701a6040c6de80991c3207d40f185330a6a058c0b083c901f2121c7438d9f1cde13149ec44878a6614d432d8e411c7a126c262819188823482081ce191cf6040c32d81631c7d040e73d8dbd1ce2126c04c81f503c614d46a9816101f24b8a076c05100d9034e20983b70322034c7048e190ad236f47078425007612649ad87a70759034e0698dbd1c1d034e2a0853f08260edc0c88425007638642b480990a5214d424c83ad0f1e1eec71d8d771cf605846c780d318221214244800f0016040c24380ed1c5a131e91d83d681db1e3c8928425007608f4710822701da4dc406a921c890f14cc29a8cf081a7109401d856909320eb43c787070a6a034c9748e63247638b411e931681a735dc21284990a52034c04c843519fd034e2ec84c70cea109401d856909320eb43ca880d0f321cbc3c787bb0e0e150427786330cae19643fb87af01a6111c29b84b9090d034e0698e4e8a6f14dc0ec44878a8214fc2434e4f884a00ec2788e4e99e310d46784e53831e393e23180a29c770edc71283b70826064424c84c50a66353470c865b1a1f058c6f941919c32393c7308d0f0cb6058c71d40ed832203b49f480a29a1f39846de8e53093613144cec5331a99120e2999200882739cc2098dbd1cfe386436f86cd0a663a3420a86010bf6343c685847b1a01104e6de8e7f1ce602640fa81e30a6a104c72b83d3079203e4735441381320e7c21a43b7813238646e193e72766104c72b8435081e00ec70c8569275639fc03f83930a6614d489f8cfb19fa33b44ce83ad0902120c1ee878f0e0a1d2402683b7236544fe207803b1c324eac73f807f0dbe1b34746913f08f617ec3008d0aa27f16b42b483e722821e3c1d44413a76601fc36a841327de4fc42b4803b272244fc1d487990e5e02a49f9c53309ee140c686513fa75644fc742539189324e429f8c4132756026436a81e303d614cc72984c52722343428085031a222c8c1b081c6a7df026421a53b3a75639c47398e4f0932109404c86d50d9a14cc21d8cfd19fe13bc2788d0527662c7a9f3d251013210e2735cd9727ce39aa89fc42900760eb43c787990f2645043979159227d46ce2bc91b31cd54fb608582b2a27f01fc2d683e700fe44fa9f5c65d10361fd29f4d3b500dd4f9e077844127be2a7a9f2c42f23394f8e029857f07794f8629985350882131459753df8a6614d4550847b15451c963e78724a7bb1b5436685330862147428f81bf0d651c7e38d871f0e0e45641de853b0b9d4f6e2308d4aa7b303bc2208aa2a7af155c24a53d58a662d046a784f11aa94f4e187838aa7a314cc29a93cf812a16f41ff53cd82164f2e30882b2a79310ac9df53c781de287a9e2c03901fe0e5425091c3106d4f0e3578520a7831a3429053bf8a6614d41fc83f7002a151c3cd52b9a5721a629dec533092d4eee308863ea773035496651c3a38604a29dbc6df0d9a18028bcc6fb22f203542ef9286a76b1cac38f53b386c21ad29d8c6f906f14ebe10286fb0cde13bc1a39323275b4ae434d4dbd8a664ea26d9c4ab094236f46d993ab8c1e47fa9d4c10d0921125e1ce8496a74f2d049d2c4ef16714e8e344818b06654aee377866f25754e8619c82c122e94e7e29585010c4a14e490b8660a73b02d42d0539b822247c2949c1db25254d6e03f841326b54e6675282c11d2d4e5e18991d8a72b1b643004487890e002c1df539188f213a49c853938cfa137a9c8c4df098a104c67e538f8b7a0ff299ec42126794e3613b9190a7171cbc4059334a713108407780aaa70f01fc20a80a4a70b05a40ac81f6a70714740c08526a6bf147429393498302139a99ac5ad0bf64d7a708c07f0b5a3842974c57b00a20ef2905c57b269144c633f86b29c4315f49054e11882a0f92705c2e30561381621383a89beb00741fd4de980fe16b420a913107c936fe37a837b0e6a1982612c1fd25d13046082860909112f8e20685ad0b9d1efe07e81268e6b1e2c41040898e6a37a46fd8da3266a30946df803d0f7e128425584a71c163884708860f0c7a18ec2b185470d1a02249a08e1b1bc638142d7840d22bd1efe6fa82bd1bf637741b7837106e61efc6f1831517c64e0c60847bf9bea0af407e87be984b1cd461281631bdd4e0e1108b58a68310bc9a053818dea19849bfc8210f160dfa99cc6f506fd1efe9b180891c0a386c2d5840d0ada1efa99ac2631b4530966d18de904c637d415b8ddd05ae0dbc1b88c11062a097c6f14813821a4912041c0830e851cd69bf87351b451efe01e836f06da0eb43cc87930e6e456409785cf06920d0c6474735a66a382c6fd836f06e20dcc1b682ad18c60abc07d80251b7e180c2ab861104b638846f1873510260d8c0df87bf1c221a3c70d48139c42382c6fd8dbf0d1a1efe70d85af10261e5c3df8401229d204e40493388f7f12843df87970912453c261840d2306381239ace211c1637ec6df8df510261cd470d48138dae1b3c3594735895600f41b7836d05921a448ab8c251866))) (q (q (ReplayFast.packedGroup 6 0x14641fe4c118bd215824dcc09309b20ff24cec6cb0da61ac248fc53318451d16105838a8e4307fc0ce463383fe067a2e8c1fd25850f863799302854312442a49352832f181c1504191858237b2081c5752665004619b81c0801b00346ff801108261b7c36685350b2a174402886331bb600d408185650c0245542fd87ff1a4a3544390846300dd040e31985d10aea0f4c00893ab1bb6046c20981f503c607ac08180f9032211040cb93c9038636ec1f08e8c832f065c6d841918a6a2a7c0778da6820714cc29a914b0e8a3a3473c8103032118ce70f859501a617440088565082645543fd870725d211046d387451c1117462ba83d32756104c29985350b2a364c2e880d31afa452c3a293b71b3a365c6c785fb0882131469945d187a6104c6ed85951b3a4edc2fd81f503c614d46928d510882118c6c78ab30e8a03e2240cbb5178a11845e3419781de28ea094d3a71675004600681f503c607ac094847f0236376c0cb80111bfe0f4c07c891f1b4e361407791c50386287a008c00d1bfe0034094847f1bb64eac209874507a6387c2b28e0f1c12361407f85d1002111fe6878dc2832f00349d5841303c607ac08d8ddb08fe37fc70787452676382470a81c5032e4f8223fc1e303d6046c0e081f51bfe37e46d383d30326361407c93c6825308fc3198dfe801b04a42408e29001a26742b48ddb007a03fc1d587990e6e37e46d382c308fd26762ca80d31b4d04a6714800d0ad216546d380d30072376c07f83ab0f321cdc094491f8a66063c9e1891e890338a400685691be6058c6e18ddb007a03fc1d587990e6e1204094d1c50252247e6d381951c2912066f981631b8600f42b48ddb07561e6439b8e29001a378424080ff007a369c6fc83bf08ff064c09743dd8f96205a006ce29001a387a041c6f324e1003600681631b860264041847e832f38540cb8df8877f37b415e8df88107104c243803d0ad2376c1d5878f0e0e01441df84b925d21e6439187370f7603fc6f083910a5204a403681fb01a235cc2408ded042e182460887050e921cb41ee81770105120636a81eb0c220b8c6e882b1055e0e0400f8e2c88ff05ac6c2400d8ad21b7c36685350b2a00346f9823f1b0a03d40b086011b862b2c6ed80ff0616410223ecd251aa2118c559400d882615a4006847d1b8600f423f447d88fa15a423fc3ab0f221c2c8aa400d8826376c24c8dc308fa00340228df31c2a15040dd8df9026e0adc0858dec88fb00dc0b08d84801b12642b48391090e14cc240899d0e0e11f43a4800d077e11ec48f447d8a6611f423f8c52933b14cc3c783a91c2a10046e444818b5616b44ce8e0887c306549e3401180a20e4424385330a6a11044dc8d1f1a424ba424087a50f3a00441f087f09c9f4cec9ee4e3b849e4c3a716c22f04ee0cca6f4c45d1771376e6ed8de91bfe12ac7124de99bd238a69d58e0e9bd3376c2508dfe9bb7376c2a4857523fe38942518e0e9bb70f4c20981f503c614d42ca8ddb22964f249db80f91b0a369c7048dd31c3d376e6ed8e15093a383a6edd3ab1c2a12a47124dd381de11042fd8aa6960300941ff44138a6a104a25ecb010979374617183109b9b058c6e14dc98376147a6e2c11b2409367e1718d7f87020c426bbc5351c7a48ec7144d2da24a1c6a243c535090d33c669085011a692a8e0b083d6938b0b8c157499d8a6614d404583fe8e8b14cc29a842d23391c3e38783a88e5b08542b2935c820739e42628e8481a7370c70f80d31c324f446f381031c2a1d146ff85af0aca4cf4404872d236a18ca3a2c4290b5e01f42b2838f00761d147128dbd1c1e126441b91c90f1e1e643c983130f761cbc8ac93cd0152173c6f684fd18211e9e27e85a38a123522081d3d11bce4f246ff8427007615941d485af00fa109c01d8102816b02d42d14745871e129487b915b106d1c563168d588cb30e0414b463387a6361229bc44127c5040e299865881a7034c0818e1f1c1210542d6807f0a6e38642b28dbd01321b7c36685330e2a1a346f485cf10121cb49c380a9031e147c300843701de110431983cb1c051c560698e1f1c32159429b8e0900fe10542998521031e4e2c05446598f321e4c39791590152173c32bc18f2781089e2be804f047a089a319c5651b1e364c03f85ad0bf64cd4401880922821cb470883e7270e118c6a8847b1abd14de70480330076387c70c8dff0a6e36122ecc569075115060de8533278514de1e585d11c05121e2be857b0827378491d8e02876f081437d837f075b45f48cc41039c32374408183ad1b9215a401d840f07521e3c8a084411c22376a1d6c3931c320edc36f86cd0a6614d42048441075a376c30085650b5a17ec70889c51a6634b43d491410e2a0ebc38588030e8a34942cf85c70c061204310868d23fe18dc7c843ad875a0f4c6bf43ad813207d40f1853500ce03bc07c8a8e8207373408183c91b91040e6e881030a6a373491d8dc504260e4c70c83b70ad200ec20783a90f2e376c2d684130e8a1a3430191ff1ba611fc1d644138f26456420785690b5a17ec2e343ad81a6374470c840f007615a41d6878f228201fc1f287990e5e0e7c04c86df0d9a14cc30084370bf6148c7298d12820737340818dc9079635fc04c8e190dbe07d436681e30a6603e46ed860101de17ec55f41039c3201fc2b4803b081e) (ReplayFast.packedGroup 6 0x421a39ac6f50e6a0dfa7c6c11109213df67c6849f1ef9523e0bb84f10e41523637c837ea91707740f680f8a913192425d5487a90e0cf41a48b06a90f32c419d8b4ca90b030421b5483849e05fc1aa8332a88f511c68c4cb399660cf41a48b0a99672d3c19d8cb28ef70cfc8ba877b24c152061b09188a80305bca00547fa8e22a32a3ec1e503da025c89045b78dc21b7c2db825b28b202340fb4e619cc2475e0e8831c907318942808c5c8817102c8eb88390852109485f547b8682322a39ac7350cc551e639a935aa8ef2a341a58a588453014c114474786c21b4c365851b0d69191e32286470e8d51c6a388a19068629d258dc33f06822c6aa2ec6f528b951d63af876ea8e700fc065541d89e65072a38c33d0692285a69bc45f1a6d5106a0f94410c7951be39a9302a807500c9ad4c918cde3242a36ca8908ce29f2a35c46d08d232eaa34c6270c5a2adaa33c35d23795196a32834706922852a32ca2b068a29aaa31c019004e032aa30c3c300c94d160099344a8bf16bc8af545d8dd23392a2dc2a506c551660489442a8af2c54649834319c951562e290f2a8a716241e35451881e3e02a27d0291eb20b047ea544d8c220ac2a1cc0dd08a53256a1c8c2f192a0cfc58b544b8de61bd4670544988ba2cc2a23c46708c233da9c5c6f52715511606c8064a88716dc12d54418a8a5102586c339068a0d1c5864cc99992510c663845d1971510e2308467196951062a385f2a87f1bbc6b7543d8a2213f46864f1d868e3c72a1dccd119ca30b46188b14a87350e457e833b184150e61a28339161150de19a8362a86b16d41fd5433810e02140fb4e719ce228e422d8a36a863004c00a80e8a85f0a6c623542d878e0f5aa15c50322f950a60a19144a84f26344ba845b12f1489e29592271ae532b63378caca28b13c40bb9144a4df0e7498a89f89847142493792048e7b05d4316812318461cf40cc54258b2a1992a11c21d05ed50861a29260a7bb0c249ee541f8aa2155c2f9541d8a620f6c33b87f8a83749dc179414d85e60bc40a691908e83143c3a054058dd207fca02541982ea0cfc8df5417843208741785415a42e198aa02c34b0a12189ca029254a8274c843388343104e1a6a89fc52f227e19bc3fcc7d50ff130462f68c10a1471ba431286609e4742ac79190a28d7b19dc0bc84cc8ccf183c31e46638cce1af43315411867a19c4a07c6250d35503607481f6a81707fc50c54098a2a1392a03c62d0c4e2f2aa02c7e90fce206c408866128071afc8ef540188f2139a68ecd1d0c5a30fa3a0c69b0e8206729ffc63100e54ff6313862516c11a6640d88110c4e1a629f0c6e90c4a4f829f3c51925292ffe9f38660949b293422d8a5297eb2fd45fc845f17fd2fd6231846917e94fee012801f01d139c62348e70a7f3050c25f53f78de62f729facf5727ea409a34cc6990d7e19829fac2c11fa54fce1a982b2a7e31bb42809254a7df14241a4917ca7d3079417b470980de1c743844d3d89ca137c0c291f09a3334f46b5845b1a314f9e4088818a3db01448f69378a7c3142c3505113a2263c5c788840d1e254f7e34a869121254f761a2917ca7b3062c0c18494a78f206c32e4f9782263e5a9e1c1fd0692208a0e6c7d50f09068e22d8bae834306840e681a2a783048c91453b7988a299c2318c60a76713a421e53a7948628e49cfc46114814e7602f82349e8b0b047a24fcba01a3d3c1608fcaa6174c2c801841b1e094e6e28a86b0999332ec670845b19914e660c5833480c7018c8c8533580be4cd29c8c04f23491d2e3a585a0958b4e6475c4aa7954e2b1422d8a98a71b33242318ce0a7170dec9c4c7350cc91c563138714a6bb192c92c4f9786420aca39ec7690e793dfe7bf8d931f2d4d6e37486270cc14d4e7a1934d85823e6a99ec40d10294cd61748234a62f00d4755517da33245f43c651eda3da01ba913c677244d02ae3258664814f02ac00180a6a34b00dc03791a510294c46217918e9e3b189c18490749e373c742068f1aa61710642108ef89e47103c7915305a1a6439c2078f40a587043c15852b5a73a0ea2097c12f001e02a294bc8170cc149c60bd81188d73086435c5265a7564e6a8c6c55d2319457e2b6915e9b3b08046ce44bd828612f28a9c56522a5381601d8e04a2af0b248ab52598dd24e7a924c033271148762b2933ca40b07fc9854c318a1e30c26b9c1ff1ae547fe2b49248a2ab15948aa4be38ada2f8a8e4c565266946ce1b5934ca30b13c498243db82f20f6a89fc4f724c944d627b91348a7314ac29c511f86d6461287bc50d27e5388611e8e209f270d0c9884e8d86ae4962743c1fd252d305e28a8c16906f145c95a438f871e20da41ac38f1069203e10a880e8f1b1bec3c64e8581ba474273fc533223d39ee73d8e7f12de0cec45a4e7f867a0d244484e7b92a2265c1a188949ce715a440a4e71974e118c5d64e6f80fa16bc1254e6b89a20ff2733c107026d16062c085830dc9398e2c3938c9cc3192c16f4e578302138a729c2c71d7138b60f281dd0385376e2da83fe9b6301740fb444781aa177c2234d9d86ee465c4124d97841203640fb4d93894a12ac7c94d8fa59e0aca6bec53501ba07da6b9c4f124a934ce6998423081a42a2699d09f0822426a687c52b0a5e3582629c33906762bea611c29b059d16f62de80950a36)) (q (ReplayFast.packedGroup 6 0x98c6fb86911bca06ec28c8dc1094635526f2cdfd1c0e022c02385310a56032c12f80eb1bca11d42d787b3100a53c2709cdf11c2537f6298852b080e53f423787a98f661ea26f8c5fb0a6214ac20e868f08de1ecc402853c9bd717ec298852b080210b423787b1228253f47034dd58a6214ac70e8da50bf6108423787b10e0e4d0c1e48e009b3704bc2b98e169b2b455c24280cb09463652097c12f1bf936560228dc69b07107472d47df8a6214ac20c94fa88e30e942528e12825f388c0978d950fbe360c3c887b30f1e45042a385630a6214ac01b925d1c3a1064a7e847101de369470693411c0d36562b18d83006e205492e91b72a0d1f7e3ca87df1baa366c6ca8419094a54026eac5490ac600dc92e8deb094a12ac73e91f91ba937ae3ca87df1c3a1064a808e129bbf134473a8403102a1e3c8a094fd1d2104be0978e22832f14b42978d40825f387420c812f0f1e453c0b08dc0825f1eec097849f090904be0b08e1d08324504a7e95050a8e14c42958e071c1a3704255914f007a1e643ca87910e6e1cbc3ef87b308de540470993411b4a065c6ef8df703260b240974ddf807a457c12e85af1bc9065e2fa8765227a15143488df704ba379473791d904ce0c4c14b929d0702377c8d88df11bd60b1c07e82d7032d5406296852b2a01541e20b9506a4bb127c92e55058a925414255849f1b8247e470655078836100ca83550581d6158ca8284191c3949761d5925d0909541e2a38e8b1b7239dc9a08e82890b14b4297860509095416298852b08e2539c1d25157837606fc6e391571c8d540e045802eaa031a3c2894dcb895605846e554ff810a022c8a154fd8a6214b42d683e2a68714c42979342a9f717ec23754f9a282472640191c8a9ef14c4297852b29e653d61f48d2aa9e714b4297852b1ab945fe28d917e87cf16b41f3406f806601ba9b8c04f26e153c6348856b0b912086236846518851d4e9b091428157088405582430ea620829c7c095271d53be7a682c11f91283e96782ae93c327844f28a0f0c5a24d24f0d3ff13c2189c48d53ff8c4a4ffaa76c6170c261b92a75c4a509563d52a74cd05186e189c681477b85361deaa73c7b50f25182e306860b0dc951be10086f528de0dfaa72c66f09ea1a5aa71c33102321a24341848ea4bf035492f548f8692523aa70c73b0f0a0dda9bfc6f306124dfc1f04fb19dc20b047794f459e8a3ec2013c02707f9537e27f83b6a80f0d24612448d891a139a2c6c58d0dc94c76a03931ca97f16749fa531d80e62f243188be0a583086414251d7a5820bda647c341068e323a88fc20106f92afe0a4816c94ef080439a4a718c1e123a528c62d26051fd69c4837e85bf1e1c3c1876d0eea475c16f41d78cfa075c560476f8da61b1c30041d783ae19f4a5f82911509075e33e94bf150a2afc378867d14a2175c33f8a7706ce19a453194dd061e28fc53882210c964c743b7876d0ebe1fd40eb911ea9bb083c1ae91f2a97f52fc1ba8296a97f19f443a88770da61b1c3009487a90e169433c54878da61b1c2d386008263052417b400d801a3862095c131000a04aaa2ecb11191a0d0c666545795ae2e941a18b84a897521ca2b53e797a22f6c27e8ae2a503140ca5f4e058ada38128abc56b22ad461e27591869e671bcca2e4c798de2512a2c8c67d27cd018e2c8806298db0d64940467b8a3619ea5b9cb7318f231b465e4c7986020c3463c4c6d860a31b2789c421080e3c4a793cf271e653c5e78b841908423c4278bd07d08363c5aa6dd15b074941de2039076a9b308ec7d454d7843609925c3cb8715b1326e65d8c9b06762c9a5c3cb8706762e5285fc9ed13ea11ec4ee45b58b6a0fda799cf330812106c85f4f339e5a100c79954d58b3a354aa65c0591db952a627d85071a913ca62518f289bd337a4a548f5a9bd3127c2558f528347068ca6584671bd1534e28184f717a15316397880b0a792dde1818b76971705dc0ba8b8a99135314180830d1911534619d8c98a97752ec75954cf8b1608c2a51d4a3174141262d685af20912dce5d88b9506062dcaa66cfe71d6e08e47d641a39776068c5eb4f27880e108420c8f26a9972eb42308ba6a993117469c51d5a36a475473754c788424b5aa5bd4b71d6d5316671830518e5530e5cf8b7d06062f62a60c20503fe2b5a9abc08126ad52fe2758ae0a97b08e47d74eef9e0608f477754bba03e08f47d45017a02e3d542519022a973340467f846119d9489689092249f4b404411e8fa4a96f3eb411e9024a96b013c0288fa29edf3db47b9849f1edd52ce2019012919303fc2509040911322244708205119152c636986cb0d6552be359933b0d693a86a568eb51d4208ec75354ada95a08fc11c8faaa95b3e7411e8fe4a11b15b42b490249dbb162c8c84ed78b1609fc8c84ed59daa12ac250908c9dab41fc25190789d3f014c109808123d53a6676a8e991d36127c74f4ed59daa12ac2508edc9dab3b5c2518ed4a95714dc7a854a989424072a53d0011f4208f475546358c0a18d2a52cea91fe608f47cf522f9eba08f4813922f1ead3ff67fe8f4d09464012a51cb8f06762b92a49c33b292552865cf8ae306762e32a4fc5e9230650e2a4ecfbf047a3e62a4dc44923254b5e2d7807d25ae0292a4cc56d2351525e19d8968a92b13c467e549382ea3092a48cf170812) (q (ReplayFast.packedGroup 6 0x311e1a0829b18ce4c246234de58b72135c1fe4ddfa6c209741984dd989b206a428f4dd78aea18fa6eac70725d1373e26884949b970cec93f4b038b9e44b48e64af195e22c3458d8b029b8f03240e34dc184fa46426dbc107026e054c92548cf92f2233c18689cc8f87495425a87c30fcd36d6377817709fa30926d7c6f3285136ae33f91bc9b43175c1108da104dd36961a0876a9b4351d416e4d9b861a494a6ccc6d30dbe1b2c2c0918a9b2b1334265867507c9134e269848e9b233b547b74d8d8a9e155c159814c9b174ff45b64d7b9af63d0420c8f2e9a3b53a49ff8d1c92eb25d44b9802e9b130e5c7934d83883e10747964d7b883610848694d798db2532c17a4c5d883231726bac56d0ad215bc87a4d5f8a9e151c2d44d5d8aa6152c2d44d0f8aaa15342d44d0784364b02167c309068e189c1674caba5c20702054c039032602a262ec41b082e3cf25f4cb1f1a0a142467f4affa5aa4cb2534c21500fa1c12498c46d17711a66377830910461e1c34c8784925f24bc7b5849f1ecd24be25584a120c120c6216804701951dae17f829b0c9619c43b5881726b51dae3b587751cc1201628481ff18b91ffe27a883a8fab13dc49847cd89ee4984953883a8f671f543e645ef86e617bc37240018002085a2cfc041026d06260c4859e8f4300fca8143b98302081c0e1419794d21a6a000d4f3032e00041dc847518790ee629583b90a5e34221dcc001032e0ee423ac6a90c750ee61dc819729e62fa423a8000832f065c6e7474f905a1a1640d90a28c4318343078e56890b062c23884930f65065e000863b0a5a14ac2978d5d000214a433e84850ffe146428a8d090d0a18843a7914308a207cc06e81970c1647c400b937d0f363c9a3a7c52f0a5614b46ae85151a12188428c8b43000219f44f489eb1822183c62a84e702460614402924524a23c9a342c52f0a5614b46ae8001090a1ffc28a8d0913d227ac29484d9106215d42b886852396357c23587a10e9e2ae2418c52d0a5614bc6ae8001090a1ffc26c85151a1214645a1867d106220149289277066232ac62a833f1c8e106472448318a5a14ac2978d5d090a1ffc28c8b4302463152402c0011bb2108420c8da12676371a3ffc52d0a5614bc6ae87f18cfa1ad2242c52d0a5614bc6ae867d00021abc24283e91a120ee423ac57521f211d46d78e8a890b34f430784848fbf062c3d9c68906611e96418878b06f91e86297852b08d63702388ca4108d62f5a342cd75083235e2310c0010aea188473b84031cb5188620384191c99167e0c2802e8a7718b4621419783ce112c2734027804e1582000c52d0a5e14ac6ae8001032e388c10b853b0c42114422986d303ce139a29dc21700021a142288001042e1a142f2853b0a5e14ac2cf8d5e8d0b373c0cb8e23079a0f241e78e591b3215bc2528ddf1d11167e297852b2872122c55c851508d6342229dcdcf1c4614bc2958d630c4a343a298c67d09cd122e22884530da624ba242c4df09c21b4c57f447183164aba1ddc6810d0a1582097c5e522850006a7b80010a5e14ac684812f07a20ee61dc8e5508323a2a1dcc4171b0504be0cb812f1d12105c20f8e5921f236da10bc52f0a6214ac695400581ba115a000c52d0a5e14ac0008d5d0a6214bc29594f48003388c097819729e6134423883d507a21884298852f000239446c88e65006e01441dd87070f1e46dc74140019c46065ca7984d10c4204bc23883d507a214b42978605077200043d287a10e46203438884850916127c002800b1b1201b41ec80eb01de085c72d43b99c96167c6c540018a6214bc1dc83bb0a760004028925d1b1111c631085310a5e39b4740847107a639642b7849f24ba121400087b288e33a043108e6d0a6214bc1eb8d9908e2014424287b3a69e0eea310c3c9079e0f346cc8e591d02167e01b856f24b911c692b83d11d02128c6eb41979c46165470e85fb08e2065c2cf86210f66101c2108dab1c9a1f7c98884490a5e14ac6a18d5f1a1e180431286fd1ac51f7e298852f0a5653cc1fa8d2a8f6718842cf8e231c3a11c4296852f0f6636ac6cd8e4d0fbe1ec43dd8d071ca21814242848b094603ec9228dc68fbf17ec298852b08dd1ece31081971c46387423885fb0ace14c4295846f0f721ecc3db872f100a1ffc1e78d89236a38c46bd9153047a38ac3cec27700c518861e481968b3f065c1e48e231c3a11c472a8e231be238720cbce231c3a11c42fd85310a56065c2cf8e551c9610749a18db908dd167e70e85fb032e388c09785310a5611d423787b10f661c1c40293430fbe39a223ac401083a10843cd80471b69065e7008e1d0bf637f471184710ace04bc298852b072215ec9a187a10f3e1c1c3ce880d0e221ed43fd846f08ea167c200842101d6065c6c682179ca239346d5808b1b29065e2b38d8d1c9a36ac2689341092e065c2d58e330c42085c3f84d8da29636926bdc53f0b951f7e347853c88e317ec2b384190fbe37f43d887b30e0e1e449a1914f236e205401d8d7b1b1a0e9424f88151b9611c41e78d9088e311c4683c52d0a5e10bc6834dcb9b96362a6e7c52f0a56350a6e0d28b157136e63da879e9b5f107c6dc4d0789a2341a6bdcdaf079e35ea6c6cd8d02c2373a6cdd4f929f904be09785471c4614ac6cd8dd51c3a17ec6f58dfd1c26381c8c193411c1a) (ReplayFast.packedGroup 6 0xe7473f93410ff222b444d846910a11fe614a9341265e13a444187f911d626b437981ff118a1f9c39d9419122d23ae14a853103ce0e641cd845310db4cb443d845b10d922f6475890d044222f23fcc2952682276c4d0846910e1175632487f910751746500888287b726eca1c846b10e10a562ea8295052627cc43b93e708c626fa14ac2950baa17444be890123321f943e9890507b64f9c4f648d39b36234a482c8831342461c4d1490189d613b44d042958ba217544d6829511061bd49f389c3139a177c1458900852b26b405f94b3052917462ea88830ba210040bc8313072e0e6c219843709d2451428d809912fa1bd4a068c248ba3220c1cb839b120a26cc4518d7309e21f9c39d8437013217444be49b3872e0e6c4d94905872e0e6c48289b38a3610ca482c883230e22944828f5f254d241627581ff110635cc3f3873b2832461c9f388eb11061bcc1b389bd0bbe53bc91345d5910626cc2ea890513e611844df92af08da21da482d35b06ce220c2968677120a525c4ed927f0fee1e044fa4a0988f64fe24fac397073610cc4f584e910752416236890508c227d2500c64913a527d695789ed910626ec8c389bc920b220c438918710e517562ea8905135a26c42368868920b220c48289b393ba27f44fa918713d924162338c228bab4abc4d98a01051228242ea85df120928269ad89cd08b627ca500c9ad08c226c24e6c45b06ce220ca4b941d13b526ce4e189c908ce266a441c88329e626cc500839914123a1422d89cc910753d444154f787360e74273938309bd53d650094f308d226ca8b2c56522c9282650494f5140153ce50094f3141253d6236888308c24abc4e654f3a7ce273450083970736118c21b80c111053e2604c84369f0b0e641cd839d1f1211047c25485872e0e6ca42514f867e13c48a74d738de635caa78c351130153be324891ca9d30e04a5254e7861a4fbaa59d3e72659525e32489ea93cf14bc29689e6a4c303440679260a4670d0c9195475851e02faa14c47112e143d614890f4852b0a5443d5427869236d2a06d49711590a8e30482a2a67b0d941b592a71201455e0669156a4ff17542eb92619386498448051e5881e42b28a2c8ad0a3626b287ac33d017d308e235887a961b27742368870933311b423493e7136126561878375254e48dc90f499192c211c44f3498d8cde1bbc34d498583d61b923b3d2a711f10a8e082831505461d9c8e6498182fe0cb24bec291017d25e687a8b0c886b030421a4975805a006c09b4953898a10ec4d348f38dda308a44bc56d267921962b685cb22b62052114c57f0451035636886b2817f2634432927f133200b4011802900364abc4c88975017e225c0ff80d5130102fe1cb851b017e10f206ac0d50fca49fc4cc8023003600b40148865255e26444ba9341130a26344be899509d614e206ac7d30f9649fc4cc8023003600b40148865255e26444ba9341130a4a9c479897901aa26341b5897d132a1bcc23d918709d652244a991e5112e45140e8844109954d0628a932ea55f0e641cd943893231004a13486593222192298c39b073a14c24c8c98d08da118c4c893e712f149fe9a092af1322263493f8897072e0e6c9f3897908c621949fec0bf086d4d0695793fd13214abe4c692af07320e6c2309340a55f11b4432527f931a50344ca86e9255e4a9c479836b07360e7429581ff0a1249543f287eb0fee4c8493f540da54e23cc1cc839b0ba6177c2288978a7fb0e641cd924b284d4f9e1cc839b24954d06a1c8978a54f0a249535309a6124d0445b539d85d608d26c4c39b1b114d6e9ad8a010dee28229adc6f10de627f29a7c9d1140a4d0e22d89b68d2b52dca5d869529490d7e105835f23e54a9e14392a6a683281427889f8a65f0e6c1ce9392a65b11a422f89c2a6134c2427e850913e54c2645684ef11514b06960850f0a12276a960c8a30a0222b2957c64913014a9e14592a68e83048c3188740a54f49844bc899108ca2192940c397073235766ae83d6a4c317c4930527f92a619bc2388984a4c30e641cd80e708b110ee064843a989f0604627525d8a1613cc4fc524b8bca11428abc3990736033c0689156a1ff039c87f5157937643fc47c5153a79646c40899138a29f05d40ff86f31ae61fa43f287e710361dd439d9175033a0ae41609302a263185c2474f2d9e5a2eb2896c20725f543d61a48af0961b2bc4586932ea17b143c592508d867a20e2830c017002a06b40c64f6f9ede3d6c15f8f469edf0af41648fd69ed74a049f34f67a9ce11ca7a0c35524813cb656c93ef17653a46187921e967313b428384ff16713a2e04983fe9d13141427f8bca9d0753bc8024e818a022eca73ed3ef142139dea19940c9ceb2cf46698d5127de3562736c4d10a4139a673294b32005399620c84071ff539865dd846317ad396e28a91389cb3183c24a4e55a11a400c2b290009ca331842348a66992f0d2c64b4e4d8dfe44c2725c41b00760ea2719c4191c6539261e3854f07fd391ea6d853c9c67101c85e4e319eae0af47e94e2b88be331a5dcc45f1771388e06e80d707f529365fa8a4c9c3b00ec70bc5690afa4ad2709ca35060628c2706cf03032a3d5a703c5e528a538062c38df69bfb146c21e4c13860a304a6fbc149273902d605a8e729be3134424b4deb841e2afa343c6870669))))) (q (q (q (ReplayFast.packedGroup 6 0x4a02298c399073a14c4252849f21a914c61cc839d21ae126486c443b820a14c41cb839b087610cc4d6443b820a14c421d874f189e0f6c2ae854b0c6e008c1cc839b073a140486c90eb088221b49f3943908a642fc0ef846d10d2441c430486d937a11ec4df443b872e0e6c21d474f8e9e14c64f0855d0a9618dc298839d203914c6298851d0aa60f6c2ae854b0c6e128443b839707320e6c2208f87037610da298c10500460e6c1ce85308aa70414011839b073a154c436853113c215742a58637072e0e74864839b073242e443bc87708f621fc9f389bc90ff26f4957887310fe27aa43bc9bf255e4f9c4f9887710ff11b485f486d8aa60f6c2ae854b0c6e04141cb839b073a313c3a790cf12a643223a7c10511060e5c1cd86250875154e1ed855d0a9618dc4418397073a154c436887f1112189445b926f09ee1d3c8614889872e0e7486790c9098a22a4287926e90ff15742a586370046220c1cb897112ca189427a90ce90db15742a586370046220c1cb839907360e74238848b12e2256c31290b88aa715742a5863700460e5c1cc839b073a154c85c852108e2256c4b487ffa55e4f9c3fcc86108da25b22a9c02311060e6c1ce862512e211c429045318a2e11c44ab43db8aba152c31b839b13c24052082c1050aa614c42ae854b0c6e0f6c9f384010046220c1cb839b073a1ffc238851d269e1fe431288d68aa70f6c9f3840100460e6c1ce85530ffe11c428f886d017a36223ffc96908b6256a3fcc39707360e7485d90db093e438a3b5c67f06ae40fa342c64b060619821edc3db13fa0f6c200845b13924abc4cc887e87b7362401183db072e0e6434284010052006c065825f250a25a4236886087b70414441855d0a960e5c1cd863707b618942e290e70806434a1edc3db0802008c1cc839b073a25c423885251b1206fc22e89d108a21b4c2acc25f25f10f6e08288830aba152c2a986370a620f6c08285310ab2008c4b8926f0e9f11ec4f74531880214c42858889116d1a1607a8d5c8aa70e5c1cd840b0aa6182613186b68ab30e5c1cd839d21b6430c20690e88aa7152c2ae863c888b008c441833727820d5c48843db8c4a51521d1c74f27c10a5618683b6820b0a549f389bb0526041214ac9dd07320e6c22e83da820b117c438402380461dac22287f90aba152c14a863713c2276c28288a3072e04141d190d3072e0e6c2e283a113ba06fc87a90a487470e6c20183a30b8a3cd44ee81bf21ea42b21d1c39b21cd04161cb839b11d5008e22287f90aba152c14a86370626220c0168023005215641c683970aa60e641cd839d0c4a142c3ff82b50c124a9c12d8237020a220c3fc84450a161ffc30492a7074518262e894970dd21744a088949105a0c0c34243a3888a100414a85270ffe1fe444186250aba152c31b88bc87434c1479a90c1082a3cba082d0e321d6433c86c906320aa410c304810507420e8c2bf85b31d3d22f66c480230aa608dc0168397073a06fc9228f771eba0d0445e47ff8ffe11143fc850b1106189420086e9052a00b4a7b88f9017e1744a0889eb105a206c981830d11c11ffe22287f90a16220c312855d0a960a5431b839707361ffc475d0e311af433c20690f28fff0e743fc88830c4a111420086e90aba152c14a8637072e14946c481bf03763ddc1a0891d1246142c338839707360e7423d87ff2192437c3e9840d104e1a5a458c97d13611116222876b11061fe445688a30ba202fc148828f116211b442844458ff2235c62788eb13b627cc27a844491d7235c62787f911d6275c277844491d7313c3fc85010889235e1cd839d052a235c28e934911061fe44d089ad0ba202fc01688eb11f30524187911a91d7235c44187f9127a369448b48d789d2145c22247f7819210da2e8c671040a4232260ca090f661ffa222c8830ff21ba4338836713ce11142e889db13ae274c0bc88c1137613043fb85df11f24a9c19e920c89831fac3e8878124aa4a3c0e784410981230695793e7161911161cc839d13ce220c3fc86e90ce215742a582950c6e0d9c1cd8625118227aca4b89f30ffe11ec3c090df21ae1fdc222927f13864f9c4fe48c191821fe4338888311ae20e4101820528ea21ca46bc341123923064f387f91106461c4608341124523068c386490c4a1ba433888390d36080c102882710ee4a9c99092af11fa177c4df488989d2313c92e47f9852a281414a888313ca1fe44fc918713dd1fe614a876b116e313c3fc8517268627423fcc2950ed622dc1cd839d26921b4c1cc8450887710ec4db476b8ed60a544418a0503fe1bcc4f287f924aa1f9c39d941912691fe62818a048ed7063c960834311061ba433882950626157401687f90ba22784159891b0d361dac4168943103619841848995017d1fe62ae854b052a18dc33888830dd20d0c312869b104e1dd47c9882d1036063c1898397073a1fe47bb836306ea4a9c4448397073a364414c9237243e3d7445e82d706162302444c375254e0e5c1ce82f902d6198c9818e99246e165491788d68ff3063c4ba45318a62144428689e48a6326dc28789a0852b220c14a932f09d21fe4298888905260a3c05f81fd06760c34906949713fa16749c548898ff20a5499784e9073a39fc189828f111114c614a853103ce0e7473f9341115a226c1cc839b08b6114c44f47f9852a) (ReplayFast.packedGroup 6 0xbe417d921f11d9212e10e821b06aa26023f7c84111e2240c425888b03fa1fbc1ab88ef11d223fc6e587890e7e218605488f6909b157c2a6863c8fdf212c481884111e2087410d9223109a1fbc132484b90962132428c0c929ad2136420829690970d84423c21b108702f41324841843a08644208e9111d9210647488410522240a420c84111de241c6d28909053622e4421821d0bea1674687835d20b5210e421884111de157c10e854d108e23a4148890311720c3c4838d0f11da167414d863d20c9211e474884111de0cfc1a0888b06be2422421c8e911ee18b44834841843a086ca78888b0abe1534474834f244624241a588410c723fda420c8e90fff189c48343a583160e92390c3490a1207fc919948f0e4223bc47d816f07491fe61f48b6a8fdf1be404c80c1051223d444588ef067605d4612850d11ed1aee2a6855f0c7d1a8600d820d026a4adc98980ad01f11a7e35086bb0d3d1f5615283348ecf345467b84611a311d3e131928a8e8b06ec395c08b25511c9625384a1211518a62f38d788a9700f42a545b1989611b452f455d83be079c1d990f90385154e01e80ff0a97470c1d545318dde4eb41bc44cd84c60712265c347165512ee12e8334888b08f47d3443589ee143c2818d6687c30d0c61943db83fe07f40fd8a86874b087410d868906690e760fe81fb10c50e6e4b9846910c50e664da846911090e5e2348bf6871b139c270867d0a4d09d613a8347068a2d0213acc5106922be20e8cbc515ba2e649f78bca82834a4c0e0413d9fba11047ef4105a45e3a6205fc64f141102a62819418805b1104808402986a21d1200dc029290a0f6c01489b30035008e316830928dd006e1ed80292682006c01189d7114613c44ed4023804613ac28188a8804722b427b89f280370f6c0149341110602a4082813d267a525c43d88ad13e649844f5817703f614b400d89491412050c392401b90f6008c4b483db1106073c05f801b05f2249c316946e80370f6c0118969039e02fc441855d005a152c1cb801b073a18f409b89270612364209ec6f30a7223141018850820b220c4eb88a31ae6276a054c3db00524d0444187ef0f1602a409e8105028210d44eb88711146276c8ab8daf1286073c46980be839f083c18781ce82830414054813d07b600a49a0888308f622a40a0888307b600a49a089f30fd2206c1f082f912464f7405f820f039f1bfc1a9838a820b008c2a989d310e622940bb810513d6080c3f3873b00520e5c1cd8f89033504f61ed80292682008c4ae896508f62582054c88301521fa44e988a5027a18b448e413d93a61f14258810582462472054c7e50fa61fa440d87c50f9e0f6c0149341020a220c1c68649097602a44ed884d115a27cc89a87d50b621aec339813d0cba12c4256857b0ad200f491e413d93b6220c31689268153220c1ed8029268202a44eb88a9027a05063168922827b0f6c014934113ae1fa43e284b10246248a054c0a9027a1fa43e788830c9212fc0e887e50fa6132c1d284ab0c521bcc0a081cf02721f9c39d881b072e0e6422286650b2a2a8c13a44459106196c1ce844507aa05847c7444585f20414016801b026e0e641cd839d1f0a3a6c0b6917703be03bc229819b113d0e9644186f30f9e192425f81390976206c3e2839707320e6c1ce84af0236110413a8665218a0be41ea816d03be083c22988ce84eb18741cb8399073a165432d83d702d6364209ec87108da118c4ee93e7137502a63f287d30fd21f3c4418649097e07442668673099616c437984bb103604141c6865d0af602a4425813d0ad248b41d2413d87b61a34082838d072e0e748b290c68153220c32487e910361bcc3e784bb0cba15ec3f287d3097e074426686730d82132c2d881d50fde1e2c3ad87c5020a0e3425884ad007a15a41d4878f0e92084c10a827510864a9c6cd884080530f6c0828023110600a41c6839700360e6c1ce89571342211c4d6853108e224044d1874f0c921d9c43482030a721fa43e787c50ff212fc44d851f0196074409e814121863cdc01d809b0e1a1c14222872b0f1e42bc1d480a90ade12c23b3c1050e9e268c4d6853112024abc4cd87670ff21fa48cc846111611fe6082802312ae0f6c1ac88830c9226b429889010de626842ae854b073a1f1440d863d122e18b48588661058612c23b3c10500f203ac44189a30c921d3c4d6853112021bcc1ce839b0046255c23883970732226c28f8d7321aa430c76d87e900a245dc40d856f0ad219723a7c10513424424298455387360e744c84531820a008c1cd839d12ae11c44d3443b88f612fc0e8925a886b0d941b5876687b70414011839707360e741ed89a112ba11c44ed88c11376118c21d88710a4210d221dc39b072e118c9fe887087b7154c3fc84a10e9e14c421d83db0aba152c31b802311060e5c1cc839b073a1484238889312d21ffc4ad84411f0e05841eb89610b2a192490d47f98e9e14c421d83db0aba152c31b802307320e6c1ce90d708821484238896912b64f9ca1c87f88e9f10ec4418625073a0e6c011897108e21484298c10511060e5c1cd85310c4a10cc4db4531887615742a586370e9e0e7429890ea8e9f008c1cd839d26124b04a1445318aa60f6c2ae854b0c6e14c4220802307360e7424c874f12b611c4436474f872e0e74909816127ce)) (q (ReplayFast.packedGroup 6 0x5d47c992bd0a120664040933f10f203f43d580cf01e201ac034870c8cdb18e473d88c711ce230c44388ad0a1223722a1c4071fe9074e0e9863912e6150c43184691311150e31c89730526263c233898883a7047c29281d30c721aec13382970436099405e8e7b1fea101c31c8e7b136a25544d488990a1222b20e9c1d3136a0a4c44284691405074e292811f0526086c377826528c6063c0e9833d0e261e14408854313522114203869c8a8719c419e86ef10de150c34d41d383a6259a1cdc8cb08d223721ccd09b083242aa0b8c7812545047e292811f073605c4501833d12cd05c61cd86391cf6086c336829310a209941cc833d02e119b631c86bb04ce0a5c31c88471cf50e6e31c8e7b04360e6c4c4411f823e18e43368895131218e410d839b84ca032405e839a8cdb047c33688b51406535c06480bd073119b608f86ef0e261e14408866d29ae1d64064884510df1414280899e908b26a420e8ff48eb322ac28088a08eaf251c27789448e27087410c837924e60be443b88dc8cdb1bbc292920d12ce27fca0889d88a87086c13280c9017a150c23489150c62267a2a1c8590c6221ba0e9c171112105ce4b3889104ca05c606480bd12aa11a442f411f8a4a18e435d8211031e39ec43e88b103a605d40b9817112a2230c42289671d0e14243c387890f061e143b4873f0eb6204445b86c10cda19ac139827104420894111824d126e1d643ab831b0e26150c17c890f0c5e047c16948b78dde087410d869b0c3a099404c88b7034122c631c8525031e39ec43e88b10f1220bc7438951131219c437685090d36244c313899291631cfc31c8525031e39ec43e821b116222e44c448b18e7e086c45889671173222c90248b7921e21fe43f8fc6916322b4284850f13b11ff635d826704361ff413248ad8dde05d410d88ac90fb18e4292818f1cf625bc43e81750c72265c10d8a030df622b64458c2490fb280c278850713ee26d443e89cf1137118c23088850526282a43ec3e91fdd149635d852511ce21f44a782210c72265c10e821b065a05fc45a87ed068a24ca3f6c2191f3d149629287ed043a086c196817f0c7222541a3888c8fdb14941a4834b0c72244a292c6390d761fb4292822111351fb610e821b065a05fc43e83a5127225143f6888e8a4b086443e86391136149417e83112061226e10e821b065a05fc1d288c711b2221c3f6c88b1b69149610e821b065a05fc44683a50a4a143c27e89d48a4b18e41d2821d04360cb4132809902de14944c186ef280d149610c90370c720e9410e821b065a05fc13287ed013205bc0cf839d018214923f6c0991b6a086c10e832d03ce0cbc36986bb0e721d6c3e9925f0fda25dc1ec91428c730a3c31c4889853640ba43ec21d0432086c197832d0da24fa23f7c2f105de1b240ee838a8c7321f41488639110a11b45054639913618e414888890a9a15542d4821d04361fbc4958341069625aca7888ae9113226c31c887d08da22b444487ee915b0a4468748a99146223a44dc29110fa214c23688e2911702641324639852221f42af854d1146343c31c889b11ce239445d862711163fda44dc54d0abe18e410e88a52206226c0af8a0d297e282a452c8a510b1226e35d821d0432440c0af8f6f1fee189c44d894c914b11b449548a3843a0864748489f84363ed244dc2211f3d224e23588ca9117087410d83410696230ca7888869113087410d885906820d2c42f94f1109d220ea31826490fb280c43e8925043a086c1a0834b12ce53c4455487d91ba086414889fb10f627fc687859d207121ee46e86bb043a08641108e91128d21de180921f128d21ce90f88be8fdf0864a748ea08637087410c921e85b725ec2808503132e0d8444a42d986360b6416d91e68d771aec14587ee90e31bf4300486b91560cec4b3486990c6217c19d884e8fdf21a435d87ef10e221ac4e0846510f121ae236846110d521c635d87ef10fa271c23189fa90d30a2435d486190d227c443088aa90d321a445384eb114121a6278850313a9218627b89d890ab0f4421b484184321ffe7778e928fe30cf488f47ef81ce17c468347b38f6620ea260c64f09811aee47f87f10fde222c35d884111e2086c37d87ff12121c8437e88ef04ca0264a4984e909e21ad433e88fa8fff210447886fb0fe21fbc44583490a121ffc47783a511f636d404c94d68fff1fc442088f10fde222ca6b809929251fc642088f10fde222c0fe83370fe2242439088ef11d221dc1bb87890e7e218447f47f18fde1a34484888b108223a41b1887b074a23ea3f7c8ff0fde13a435d87ff10a223d428284ed121223ec37e87f08fff1fbc1b0887312111fbe42588ef0d761fbc19b8361121223a43ff829310a91ffe338884111e21bbc10088690f0a20443ff869a8fdf1aec149885511fe535c064846911e91aee3f786ba8e43087410d835724451aee35d884111e22424438888b03fa0d2447488690f121e0c39f877510f623ec1d288ef06c63e4c43f872111fd21fe1608ff690f7210447881fd10d21e14408834909fa19bc8ef890690e321c44748877908223c4184890690e321c43c288111206242442588ef11d223fc3ff8671108223c419e91d310e7140447b487192122104478884b11de0cf49d889028d771fbc35d486d89fa2632434c84111e20d1c10e82191046) (ReplayFast.packedGroup 6 0xb6435d821d0432238c49581d3062a252a0e9c8a303a509a60e988a3062e09a449d8467128d09a60e9831706320e4c08f819f06be09a417c817305b21aec10e82190536319c817877904421db4a1788d48727067c08f81d30dfe46240b982d90d76087410c88d904422224490431982e6074c16c86bb043a086442988a310b2217418ac22111110b8682f84211e150b6616c82dd8436210c0cf42d9833e0c5416c885107350b6618a82dd02e6047c16c86fd033e0c641ce89392312260c296817912fe1aec1108393019e0dac0a182e10ee207641018988873b0b6408f855f043a153410c814905ee1b4431e903e8727087410c82f9243e24e417e891286330c640b98339062a11a418b8914863305cc19c8924862f21440cf431585ba05cc431833910b105ce0cf818f043a086c08f922302e50b7614882d983a60b6435d821d0436047c911885f12d6067c10586ff04ce19ec235895485b3074c16e82d911c60c5c451894a85b3074c16e86bb043a086418a88531146217414d82d8862b1aec0cf8267023e074c10586ff23120b7433d8315114611ac49d4315823e067c1af82f905360c54472831785361aec10e821905b10c56325831700020c5218bc6bb0cee0c5c6d088d8862b192c37886bb0bae0dac41987730ec645c444942dd8d762164495811f033e074c10586ff04ce19ec134c46b1229074e35d8267052d067e10e821b023e488c0cf831904d20a3c0cf821d0436047c91181d308da217c427833f10b1074e0e9819f043a086c08f922312d60e74457426983a609a44c78623131109a610d8265043a086c08f9223033e21ac0e98269067625ac16e846d10d10b7610e821b023e488c060846712a909a610e821b023e488c0cf886b03a609a445741d383a6067c1c9821d0436047c91186bb05220a4c434852510d618cc4488887062a088418087e30f0e1e0c3b6875b05ba1b0c41246338d760cec461822106021f8c3c3876d05c2257a292c21b023e0a440e9819f0726087491186bb04322544463831505b308847cd41d3833e087410d811f2446074c29282d9052222544a8833f122514960cf821d0436047c911831992ce19b445542d983a6067c10e821b023e488c16c831912d60e7619f892a8633074c311819f043a086c08f922311460e7449b42d991522252134c46708da2264060886883a7086c08f819f043a488c0e98891067222320e9c21b023e067c10e92230676074a0cfc21d0436047c911819f0a4a09a449b888f05b224e437d83190dfa099404c949309d213c435a867d12890c664a584670ffa24ea16cc28f05222174135c46d129509a6134821d0436047c91186bb0fda0884461426984323e7c1c985250c7208747e386bb044209a4135852b06d60c6416c86fb0c660a444634639840a080c0ff8895051e213a319c6f30dee281a292c19f128e1aec10e821b023e488c4b3821911ba0884817829b1249067e10d88a30c662624455852510f20a4c4fd86f91116067c4d4821d0436047c9118967292614344ec45258c66228c4c488ab033e086c0758882833f08744f4852f03fa086c08f922312ce05d435d82650132030443c80cf033e1e2488f86f513fd067e08f86bb06d6087410c873f03b2067c09c85248c67087410d811f244618cc0b7863904ca03043868891109e05e423188a7182e2272386c16f043a086c08f922302ea05dc42f896308c6305c4ac4639843a086c08f92230c7225540ba88988c7311a431c8175109e0a4c3ac4639843a086c08f92230c71188e3fe86228c671aec1c9863304d21fb234ed1590e1918ce451821d0436047c91186331122254437d869d12aa099404c87fd184a1bf4422469d843a086c08f922308d218e642f829308ce25aa319c52b1146087410c811f0d760dac133821b0c721c4c14b86fd04ca0264a3188450c661a740ff819f0e2e1cec09c878505ee49cc96c897f0a2a264c4c1918712f51a7690688948c671ce43c186330d39211608f84e90d6a19f4430475988ce22ba389c2930a9a08642aa821b04ca03d42d494a48d3b49cc44a4639918e1beca6088870a56047c35d836b043a086410d92730f1209940ec80990272524c292c2f709d24b621c9c39305220e4c29288dd11c60a3c23688528a4b0e4c10e821b023e488c2928967115618e4336c33f124918e610c821b10f640b2292c393043a086c08f9223051e14944b5846d10bd149635d821d0432086c4518d0f114a1494110829b2055149610d894d073a252c2ce9050873b223c19f890a87270e4c1ce85248c47119c4b94525912a244c19f889e873b0e4c44f8339067622321c9c21d0436047c9118951043a086c08f92231122227c0e9c345121d06663d59356823f074c08f863905261ff208fc1d30a4a18e44288e7b023e225445a884f0dde08041be87890fd622cc45587590a71047e29281990d76099c31c829703a6214473d85f50802047c44f8ff50a7a200c8a08a0311364d5a0ccc639073a149435d8267052e074c428821b04ca026473d811f0332254433881750726264c0418988872717d4200889f1fea4cfc8a089931006262437491610a12188c0cb41998c7214940e988510cda086c13280991cf6100408f8db50332227c2d98081267e44cc12641999d0e1e0c3ba87890e621cfc6da8639073a0e4c35d8211115a))) (q (q (ReplayFast.packedGroup 6 0x10fc01383370522210c1318853110e08041bb87890f061e143c08775102204e446183a50e4223644739427091a4a4427e92bb014218bc708912f22c504e639f82010d76033c00c8887004e0cdc1b5821d04320c4c0ba83630dfa0c7445f88d50a5e076409c82f7242213a48df88d0863b05d41008027066e087414d831d01424c6c20e8f0e863b05d401383370536319c18e86690d6213a48df899f0a2a27522e7c67d27350e3e1c7801911c90e3e00c838f05f20bfc1e5c21d043221ca1c7c6bb04ce009c32c884f0c56189c316884b108a0064013821d0432098c7ce8fc51fce3bd41608f490b9e200c404913d224a1e5c8ec838f05363f6c1148fdd01de0f2c75345cf8b5e15342e78401084e495c7ed484f909a1aec133821d20b20a5c00c8027043a086490f834f117e0a6c461484b84363eca0e6c4fd0399211e42389e30c4e277a423c6310c5a2832420c845108e118c42048498032232a3ded33f22821ef2423c01911b9211600c8852908700644634841803223323fec51703021ff2030c0611b6120e60c58689262a124c19848338cf2070a418c73103851ff610492428fe306043f6c20703891f8e103920703811f569068b9a8f67087c8fe858700191e8e072802e8173080c41c40ad815a02e418d47a18d5e183c9ec91f6839b05dc92d81cd27851dce232939e8ee30a2c9b0476d8f460ef2244c0ff09111d8e2aa85870b0a01940174325864a0d8a3acc67d0d651a8609986a0816302c407c475786c207222c6c5890b191d063d980be8e7b0c24a3c93228037006c3d043bb80360eea0c4c01b03111ce600d8caa8e63006c970472980364ac238ec01b290d1c4e00d92248e1b006ca3e46f980364b92361c01b18211ae600d93128d3b006c95b45eb803617aa33cc01b23b919b600d92ac8c73006c8b445e1803617822b0c01b0d71157e00d86788297006c0a5431b80364482017c01b005d0bf600d856083a73ec4783401980320b540138d7f03a509ae10c8faf043a08649a6424584323d0a00cc1d305f209140138381132609ac4a6821d0432052417b86c90db20062135c027066e4ec41bb8a0704020a4c4404019804e074c1c082f904c6006435d82670f0e1e0c3a8875b0486497c2ca89cb25164dda122c02703a60e04188824504d50b6e8da92d50b9509ae01381d307021aec1338297043208740a482f70d921b643008219043a074c013838102920bdc32182f9066e1654135886310f208149c5426b83a6009c1c086bb04ce0a5c10c821d02920bdc17c855f0db21b2432182db131109161498d0f004e074c1c082f904c6006419b86bb04323eac2ce898f0dea0de43c1875b24be4a2c4e341d3803208647ce81d3048a0c6c4854245803208647ce81d306160c6c4a641d385fa0c1403940198032074c149867b1a1e09120e9c02700320e041358989043208740e982f90d76099c14b886302920bdc32186c90db20b6e4c986f30406009c30085950cca207c3f582db0a7109ae0e9802700320e0417c83370d76099c13582970abe21e493986fb0f0e206c10c821d02920bdc44086430d921b64a1286008abf009c1c086bb04ce0a5c10c821d05f20cdc10083770f0e1e2440d87eb0c72052417b86430d921b4436c86010b2a1bec2af8665233213a497686b113be1404506463985f2080410c821d004e0cdc0a482f713fe190c36486d90c0216549c54623a2720d8a135c2931a1e006433d824581d61aec111821900f218e442094b70b5e10840b190fb26ca1ca4397871d101601b490e8eb483a7009c6bf8018805718c4280869a80331aec1108027066e0c6c485862310ba0064183893906b60a441a7835d111e252c49b894f03f61bac0ba86710e82250200cc31b0d760884311824503a61aec110888f121600ac00c81371282048c7a441d38d762174013833704ce212c1ad8361126e24e414b894f04020ddc3c28947102219b423491cb12761b1c41b894d12821d5c0e942458d76088442e8947048a24e4148826a848b1aec1108947004e0cdc93987870ea2165442e867b1dea03bc12246238d76088418d867b05264a2c311467b84c6009a336c94710ba118c49f46398432086c319d49d1d45188e4a3893f08c2252a035c06b086d156e01d8f008a8707a44c2452b83fe23ca292c20106fd134e37787f0891b0d2443640a983fe02a21cec37512f10e6e3708d9882f3157c0bc439983061f521c9c61709a50c7e33e940886330c3c6f54317811620c218ac18509190b7600d82670d7648e216cc2ff0e7909a61b0867a8423527c00241d38dde50420cfc60f24c905e6328918c82e71434a54417186722c6a08fc0e528c104060fe942080d710f428b83fe804f006c08f819f03a60c5c37e82d90abe15342ad8555043609948c4802700d626a4080914b0a860e62080c01b00d6074c08f819f062e26a42af85550a9a156c37e9189004e0b642a1826880d70c5c08f81d30dfa067c8c48291052605cc16c82dd0cee01ac276846910c649cc3c4854302e101ae0b982d9062e047c0e986fd033e462414982910436099404c82dd0cee05e429585f50d1a1aec1b5821110ce25cc42488cb019e080c93987890f061cc40ec877501e245d418f806b00d23fd408082490d3a14f216ec87508d22692134c2d92156153400c879b1a65074e16e826902e6) (ReplayFast.packedGroup 6 0xf7e0f58dec874f0e9c70483bf85363854299853527c90e9e14d8e151c9e0f7c70c84871b0a37fc01b83a7080615a41d4878f0f22450438583bf08ca11042d084b708250f7e14d8e151c9e37fc6c283cd1c06387c2208403112e1e3c8a083bfa6ae097c6f343a78ad2121c2018e730a5e1e3c8d28707096e4dbc209439584ee099217dc5490b5107ae2b788408323118c5cb40ff861a32ca03dd29905164852029c5510c7900360f5816305f6193c6e180ff1c4a128c30283bf072a06442998535001a0f541e983a71c3237fc6f08487085200f48ff821300a61e3c38287490e0e01ec2d5853707fe3822006cd851b860bec3278e25094618141df8191001a07ac1c08dd11bc211fc109803500a203fc1ca829b1c2a14cc29a871b0e461c1c3dd87050f324f8c244807b07be38241fc8e1f080210ac40e8dfe88ff0efc2bf82131b86361401a805105f6193c71284a30c0a0e5403884b71c320f446ff856f09050efe17d864f072a38943028e030826370c1e683cf094638646c28429077e1e3c41a83c91bfd0efe243821308fd0e9e0068d9f03d50bee006829b238a3852006c1eb02d636142a08e1905f6003411e852f077e07ac1d38ded1c1e373401a92770aea01c46ff872309421e6441a454185f60e9c2b892771bd90bee7128df905920bea1dfc479275636f432741eb83d637ca1d3c29905f60efc1d382fa89070eac3c7847f8e921ddc70f43a782360a6414d8e15238a064217dc47f03d70e9c24181eb1c3208ec00641eb85f20bec241857105f20a6c70a86e30daa07c436681eb0db6210c2a0941705e60bd430893cd0f664a3417e448390961e3408583a706160a6c70a8e25058a37e40de829b1c2a14cc290851f026e1a342008031009236f47078e251bfe120c24f923e874f0a6c70a85330f4e21144258dbd0f1a042c7078e2508260b146fc81bd02c2147c09b8d85080200c402480511bfe01c424f83a68f1b1e346f648458f4e0be40f886db001a15c417d941b10851e9e42282f90f4e0a6c70a91c5109738941638dc2908b0a6c70a82f90db607c410f82f510861e342998e251bda0b146318df9037a0d5c29048438536385488c85411bda0adc6fc484185823d823d3cdf31b860b0c6fc412d9c1e04b46e1478d8576389225dc4bb06c51de69eb83fe8c9f14cc0c884971c1d181630286070c9e383a3bbc5ad0b5e38249e88de68907180c30284831c1d193e9de8dec891b0a5c12e828485bf0c34641429b8536123416f84e90daa1b3493686b48a530c7469144b7847a361214dc4b70a520a6c29983d307a2003410f864f02c63a8456e8bc509e22f0a327c48d09d21b5436686b50a520f4c1e8857524ee14a40f181f102da003410f86db05ee35fa25bc77707a214a43bb864f093a0a6c25b8dc3009204dc012800d043e1b6c0f8857524ee0bdc299853507a6058c1e48ea10c7a155c1ff87790f1a0b5c71f84411c791e3671b84411c691de62998b7908f62dea3bbc64f093237fa39ece19001a4dc4739464f9c5214a636686d509d21ac4246c29b0a5212349ea45298a6610d429484eb09ea2d32294c533086a2d1c2808b44896f12dc27b85330a6a2cbc2818d30896f14cc29a8b3109d62cba246c29b0a6612349d28b3a891b14cc3d3444388c6330217dc1f103c60f540b6429b85360b7c27481e303d603240e1429b90820d846de88410536110c27a82fb0c9e31941ad848d02c63902246cce5060e2f6a221c2fb0536210416f84e903c607ac29980c906b60d840e18c5919ba110c1838bd0888714cc62c8d670c6218ec0b18e4485f721041b0829b09d6123414982fa85372104299829b1a9235041ad83611892333c6a78d4d059f0814324873c8537210419b82df09d2078c0f582cf088612dc064910706b6070c6548c5119ae0a6c1838bca8537335c6a38c510df619dc102829b190a07c436d878d0f061dd48ba829902c60bca25bc3611081110e1b08d54859f210419b82df09d2078c0f5853509de19bc6918d430192441c1ad81c3194a312c668811b1b7a1bbc4218c4718fe0b3c10f816306ce07c429486db1c820bcc6bb8299088612dc3bb9174859f07c436d82f7053245d43bc8769059e354a421c3071789210616f84e903c607ac6e3464f8a66358c6b3847b1aa9123629a848d09d613bc6948463156d12362998535080a118c6784405955e140456142fb8a6614d417d85011ad2118469a42fb8a6614d49ed8d2085bf1b5416f86cd09d21ad420242df891a0d84202429b8c9e0bec14d82df06f51c8667984651a25101620285330d7718bc6868d1709ea33fa317c62f0a0213ac68846598c562cac2778b228c5f34142778cfc8c5713c42848d108323370c0c88e24891b1014299848d084b10942819494884b2c8c2758b1e880b1094202452f809e014420944298ace3892202c41d080a39e2212c5330a6a46749df84251cba10a46d64425884610946dd448d8a66123459d8b2509e62d12246c53321ee05cc67f40d181a24b3221dc0c903910f2e4178781105a1f3c21d43a58c9e4fe21c7c33d22f90c7623184651aa107668b784708273006445d838f02720be400c829110860bec1e5413980320e3c013833702720a44421836106aa214c47388c30402208c3c288110ce21bbc013833711ba00ac468413980320e3c2fa884d1082)) (q (ReplayFast.packedGroup 6 0x4c1c56e409783ca025c0a542b58656044c15a496586e2052c01781f702260bda415c18910551a2e26b868a897b088425e4963a52623ca4b0c5030a022ba24afd4c116e22e949ae8ba292bb10946868cff09ee2c92212cb390849256e2868ae292b32e7c5ec8b8d15c6255e37a949292ab0f5c2c6942c8c6f160431b488b91163bd245ac8b519a9254e11d8fa092a3179ca65494f96ea0c0c5cb494d9e5a2e524a5cd0503a232dc58f8d0329ce33fa4a4c36f03ed01865c08060928f1bf430086d3295d2516022856092872b9c569830315ad250636786e10c0124fe2758b468e9708f42be874b1c4124f63649394927710b48c740a38e4e028a433c23d10cd24e67d28eae88e7108423949378a8a491a49ac3ff09b210f2499c4191ece46da39ac2050e6916ce20180818b66020422093270a6d24ae1b882fd112e12dc0a6492798720edc6134923972a2eb45d3917916a11ea67828409202511ce2208e110f5211ca490cf132921247678d84152221246e28f87590a4d01860308073061a304a48bcb83174a0c0c5f045838b06195248ac89705e5244e44b92aa92230f54267490f8c761aac463490d8b7e0bf2485c1e103de05b21ccd299005e23c41cc49098de61ba46b649078ade526481448c78b0218f21dfc36f05360efc46349058d060cd2481c6d10b7e225a480c689273123fe21b843d07de148247ec5d923e123ee0b4816303850fb61f6914291f3009407448f78b0218f42a2865491eb1e4411748f38412070a478c6d106460bda453c6a7114d23be69e848e91db225c14d48eb80b608d2474cfe91f8a0b047a448e7828e0192470c191146923660ff81fb1481235e175829a91ab12ac7ab48d391a23ffc254900491a3129c2559022919f129c24c48cb893212ac90948c78d060bf2461ca1f15022ac49f78ab6918311a445fc463196922f610180b90d7e496245dc4f519b922e66968070916f13ac2808cde880b101427584ef156d22d659f8d5327de356a459c3730b1a4682458ca9f08c22ac2457c4a109563cea456c5d9115704448f848a99dca3bb424f8ee8914f1ab414d48a5a8a23e2a451cee51dd6103477348a19142129c254907e914341ec2559092913f12947b8489d9aa6356c2848b3e91372d3c2808b4a91333dc484984a32115225e329865105f9225618d81f6912706242724891a21611a4553488fa8d2297a446c2070381222e01d886a9113054c0ae81f6910f17347934885804e220e37e88818e3a1aca43fc58f273921f61c6851e90f708d4398814b03ed21e60f3887783be071243ac1b5035607da2d8c5b1189921ce9748db908e521be54d8a910c4a2a72155c2ab05f921b67f784411fd921ae2b492b482cb05940aa860490d305940aa81f690cf013c2be913690c7055c0b381f690c30b1c7fb465b9e06196c783485f8e6207da42ec10b005d216607b80f303ed214e29c92f12911214678285651e05213e8ed93648d63157c358484d877621122a0c093011e1502425d36514d21c9a190c321064e0992422c5b907fd210e2d78b0290830eec27248358cfa0632419c187030600ba3cac045029e056c30287950196069402b482b81260ff2406c6b901f1133e0ef84ce900b0dc40a481f68f77083406d81f68f6721fc7a547a7a41210da3cac1390c0a011434e80ca8d3f1894287869e8f23017c02d81f68f1b079c8cd91150bd2115a3bbc1170c36382a3a4c493243d1cf62b081a503ed126639e84991f2212947bd44998932126c7c1473d9efa3e52385c0b5076d1c1607391d08dcb02440fb46e38ce20d0c40246df87f60fe42dc84e28db72edc2778bbe80c32e045ab807306062d6a006c00d00c11636006858c8dab003441946cd801a283a33cc00d1ced1966006912c8caf00346db464f801a4e122f7c00d0bdd18d60068f8c8c1700346c74605801a50ca2ecc00d29d91606006860a8ac300347334541801a454229ac00d1b2d14ce00685808a5f00348e344b7801a4b3a244c00d25f504460068110890f003433c4483801a49ea02bc00d00ad0a0e00682828853003441543e5801a47f21efc00d0ac10efe0069172820f0034083429b801a1b920fbc00d03ed078e1b081810a324baa0cbc6e9281d04b60ba8671032d04060fe834529c2040205ad2ff0cb100e601c8f48801b003405a8dc281a714fc1f2400d81a600f400691b703c638642b485d91c960eac20183bf1b65003614d87990e6e034c01e811b001a38949d58e0f094204b214dc0d30ade1e5440687990e6e0a6c70793bd07bd0efe1df8e78816b058405a429b81a612ac01e800d0536385429991470cae18d2209caa9074f33dc54d84631a2907d6a2394c883e30edc5cb40d381a637fa0f1c3d50169034e1e980b59b0a02d470c83cd1c0601440698dc307a237fc241803705363854299847f1b4e06ec21485210802387c346877722bd034e0fa82f91b8902d60fa82f903e2078c0b68d8503ea08fc24385950536385408d80d31b4e393c2148dff080202d439e865b1c4907d614d8e150dbe07d436681e30a6a0e9c6c28da7082637fc1e883c9279238647018e091c3e03e43008dd288270e9c6d38d851be6104c70c83cd1c06014423f84838ada387a209c1631b860e7c209447f81de106c8bb4429853638542998dc8882700346ff85691192383c9d593bd1c4a) (q (ReplayFast.packedGroup 6 0xbfc5b34ceb91ee0a6a66fc7012395333e1078701071502b60dc802701591f365b38bcd178a2b8c5c68bd111b21f3265fce13148932f690688e08c9b19344624cbb88ae039494c49cba99a272c4b94cb5912e0bd2142c5f101ce0a12659d2c505f9211604588448b1b0a6c2c68654995700740c6879085e3225c1784ca5806e01b264fc5690ada4252014c701005132763c892989937232c1594c9788d6119c5324c858d861142641cf0503263d62638cbd908da291262ed48d06fe314e63c8d6a927f10d4280893e989f51ec65f4c47983e0cf463249d786720d1c64f427584ea275c6154c458b9a099261dc363186a148226bc43d086e135c4224c35920209743ef4c2399260d046724b47968e25925facc5d17e926ee31289ba983311ac69b4c13982611a422d8a7e982738ac5434c1195920cf453c4bf79972326419e8d1697eb360c86684211e552f2e30091cb28692ebe6f48ffc95572fd452544439502110c66848cf919e2aac56484651a752aae230846d15552e9e959853c970722d473a859d03a105ce0b98b3a970311746914b7b831226825bcc59d13012dde20490e096eb119c22e8c428997132c6138af5069230fa5a3c025168e07da3d9cf6f0f65132e2658cbf06962c3a265c34509952dc651d846917892dbe37b86eb1aa921964b684368bd3079443240d1952e2fe40688cf2836f06dc0d681f6800b114c00285e913712dae0c484e696a31b6448149c98566507c30548cf959a35b42318d3e9197043c4e448a58bc6164a24cc8cb093212a446748a39e8a3f0a20ac8a3114a10542138f78969f3d4480a82c11f991cb6303872c968f0bdc0c393ca8c7f1a9431f4b419cd6155c6e74b03a89a18444a4c113021e25241574a0b9efe2c0c5054b3f8926138a59cc4691aa1263e37f898e9667507c2c04b2f967a287c2368b3a963728bc5b4846d16cd1c8658d872096572f145e3846d14752c8e62583b71855124626884909637442c54c846319e91c46388846908ce290a58ccc351876118461c4821a76e208452e846114c92c4e630845b188917be6208c4b08c23132141c5ef266a0a0a586cb5f16d211845b34b0b9876296c2368c38960f10842038f3096073dfc6c984a721e123b61b888ec95e7062428f4ad3a86a379414d47a78a9e151c2ab87a68ca7194c94e47218e422a5a561c17f01212aa65549360955f4e3c3ef936095531f7c9e74aa3a6c210da17dc55105f52a6e67f8a9108da3402534ca81076e2ac20f0c1e10381283e2368465194124c65998a2708c62d223b9d3a71cc24e9c3b98930941b2ebc51b846d1759282e86884a9219528265938cbb1a264fbc68d4a07964e16745944a0588c2332a501d1c107c9280664d859d193927fe2ce8b0a93fb327464d859d170d27ee7e48f4d057a3faa432c1dd03810f2e27a83ca8aa712842a9402b8dda00aa39cc42710c9144601387388a0f141c288462b8a0e18aa342c6f50d0902c606b80b092131bc448448c583fe46e23ddc3730f751d1637988c484d710bc3a2424584d6091215ac61905690c56340831493f30a4c09c449589a210ac2a383fd004a152424a43e5843e0f92055c305015521962d7886493ef060ca7142d9867e0b624fac3691b5d1f3619f87cc93e708149bf46f9843a1be245fca7d117e32e24f8ce71175927be65e8cbf0c4a32da4f6c50b169927ae4d68511167527a698c80e893cf03a40fb48878802221a201c4190806421a155c1830555276e67f8ced08c62a424e5c41912e9105e20b89ca921b0a4c09c890c85bf0b7c638830519a924d649a8436934b18444d249d993b2276c1a3834915f5279617994170295278e013869d1119245648a821905dd27864f089e30612264c5d849e3972a0c2c65e49e196ba264c61349df93262bcc1858b18919f127446790c8882f105c20e907c87ef0fdc1fc854f13bb00748c849db985a0d2c58a49d9969a33941a28c6493af335c1a58b128c37186c9ec91b092af32e45928c9912ae34524eac6f319d51ca6a0b872893a730b422d8c288b93456c2e449d184aa0cd24e7cbc916ee2e624e6d0730832419a155c02705560cca4e5d091083241ea4e4c11303ed271e9c392d522c50dee943837a9387009c35c49c197462dc45c28ba51b4a2d6a181cb8516de0c0c5c849bf937e2704616833f192527066298345183d26fe58a8c53160d144628685111aa926f65be8bdb16ce2f646d28b8c93771bbc95c8822936f2d9c5ed834b15c50aae12b82ab06610f861f08c1882e305c464b490d8bc22432048c09104b526d6324866493670c9c12d48cba426232c9188498935b4bf44d649b1873a515a4d6cbe90a02140c5954699868e1a624d4cdf7041a1e443dd9190934f1bf435a49a58c1e04624d1c5e7299d268604983f8933f1e448c8499b8b4e0bf24ccc6f30c5a505446249978b024bb24cac06307ad264e183932a932319fc81f498f8cfa0a6a4c4c6fd1305261636986b493071dbc35a49818c921bd49c4837884733aa411c8f9e92ff3f647f9823f1d5125f67ec8f9f04763fca251c4ab094642724bdc6f506f125e64028f97243d25de6ee8def047236024bac56d29b6172a3cbc8090f2e20547534973a3563b124b8d315092624024b7c21f04620f966ee83e492db18048e58dda92d74284767823d206925a60c484e092cf) (ReplayFast.packedGroup 6 0x5d22bec04f0afa16820bac797052205d40c68d97117f10046c948878a1e2b8a441cb95175a2ecc56c8ba9069248d23cbc18d1d4114ae4a78bbc860726b485e8d1682eb0634441818d1d4214ac13183030526097c08d8291031a026449e817522f605bc48b8943197e07ec4e7850f03361cec3f388c5298514ae13183030526097c0c6815302ba0a443cb85f50a560dbc9d18605255210042fa8b991ed60742181c18d0606220e37e879704c6260a295cea11362353445f906e8607220c0c68ea1240e0a4404c825f04c605d60c6876f127a0ccc8bd89b10606245c4a181750a56530a441c18d240e0a4412f82631d421dbc19989b11fb11e5e441818d0f2e0a4c9548085010e2504444488385261e5c022818d027210044a0825f052202dc131831b1d42057444181e70e79220e0c6815d127a45ec3b7833300c225042fa8d4d13621bf44e5479784c61e5a440c3f5112d1e5e3cb8ccf031a1f3649e917b00c11e5e0c687970f9a022c29386fd17951f36149937d240e149c28f86fd0eb219f49ba84e68f2f06347508ccf099e481c27482930bea10042178d4d0ede04bc12f833329420edc4704771840e481c3a481c28e734ffc61946db8de61972291c55f0d65120e18d8064880b225c8bd43bf89d2249a0c6c2910bfe17f42d285a7077e063420284831a0e0994291806113c20dc490f917b0ca22fd44cb93ed037a1dac293452384ca0cdc14885ff0bfa165414985f50db633dc4cb8cb31755120e0c683bf079a0a442ff85fd052617d4793845113c222044f889970f2e1a346d94405831a0efc1e682910bfe17f4267890b08ae265c202848326162782241c2930bea3c5c65989f0880b17fc2fe890b132e0f34267845705220a4c09c825d110e27844418db2831b0efc1e685a70b4a0a2c14885ff0bfa0a4c09c843d086e120c0ae840504ca06f48d3818d00c234848bd892b0ca200541f580e912f1063621e8265238a06f419b84e9086e100414981390bea33dc39c8cb312ee06341f5845707d20bf40f384b7120a2e743e6418da34e057414989e916be041c444931d09b2024c3b5818c880b0a2c12e92090ee24d8c6c0840489070efc21b843d09d20f342d385a505160a442ff85fd052604e4267890b21f6115c4cb840504ca0cdc2418061029224ac8fd85ab11fe1a346bb8cbd1a59120e485843d09d2100414985f50e7232cc5af8977263a36442e78d36880b097490484b715510efe2d385a505160a442ff85fd04be098c2028483008a148c0308d2106e2487c1df81330c15148e202848302a6057412f83cd0bfe17f414981390bea1b6c44089970c0a32cc95489f125de1a72241c26304be169c2d282910bfe17f41498139240e242c241874926fa148c305921f00c11d2606180b3063647ea202c26304be0a2c14885f50802032406384051a4243f408587491966440c5ad8b6715a22d84481c503076d1d262ff85fd1bde265a202c0c904c6097c04c83cd0b4e169414582910bfe17f41498139240e133c485848308ae265c3a4806122f624ac67e890307de484420247498bfe17f44858997079a133c22b82930272169413185a704be481c24180c90802026414885f519662d7c6d4917b0e9233f424c921103a132cea668fb30b5e35a2202ccb3136210145e28f6b12b132ce11c8d33289603fe07f8d8e8dcb02343724483890632ca6bbcd7f1aed2e769068b9b973a2e8c5cd9187170936ce78b8d1d1fd136c6085860a9b5f153c6fa4dad88063c5c0458bca9b03360422b4da981123f644cb86cd1edd2eae5d88b9513022eaa6d3cb9f068e2f6a349d3df21321a4c848438f948228d4523838f1465368651a8a411cfa291a450d46528ee286244fc8a11eda227c7b94d9f811e0ff26ccd15b0751364e9d98d929b2f3c5c14985f51b13362451b4d93852617d46c48a35076e290204bc1ed012d363e231945c9b13363c6c480ef1d8a387475d4d899d2a3c4401b8d891e11363e76580ef1e2936262be8f1510d63c425ccd07b211e3b245cc90329b0f478c9d189a09b0b1b442c94d4da0e23b0c8339031173300dc70b49cb8c020f5c0068e0692ef2e641db8bc491030a4c0f9897723a22ee239cd099209a41fc76687391e31148e14885ff0bfa0a4c09c85f50132098c12f8089132e22042938523082e228468e8f72877f0a4c09c83bf0da24be2291c9cb129a105c4e68d4d0a45272ea6689cb1b0716bc7d94d8183ce120a6bbd4cd22be35da6bfd4cd083235de8d58eaa97732ee44f84b359452118c59a4d73806e3a9a5afcb5f16ce118c5174d6b9fba3ecc7ce80811fbd1e5ea66897308321e5a6b4c9cb0f2e4ffc7f44d5d83ce01926adc28b00c516868f785a09a9b4e8c4d84d418c0a032a69fc28b232134de2ec848e9a6b16049274d3381fe51fa698ceb905763a9245fd067084641ca395c25705f9172660988be875715b42e483aa8db7100436d8f170376105a36dc4030e563c5a202ccbd0db6118c2024d2d97b22e7c1848b669a43018409b8149003e042c94c82ee9a23147c47e838c977339c45dc8a409a0f48243b8938f26c612dc61a42db8b5e0b6a682c4631895100e201907720f933f6063825f016e10bc48187288f2f53344b9853d0ada1e5a67bcdfb1b5238bc72187391b0d32ae00f8caa99eb0f944cf4cf180921582676cb7d17b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35745b547218e3a1dba0a5c13902961c8417b42c185820b824ebc9d7189d361653e83b7152d34be3598d850a453416303876c954b3ccc3fa48d391a63d3253fca7f271a11b45524abd957a118c6974a8fa4be209454744f99aaa13e46a44c418dbe13825a6ca59076e299259bcc411a0a297a57dc463177d16ce8078fa91f7a16cc8034445888a3ac20c8c3b7032128ae59b8b4d08c628aa57bcaf715f6118c50a4e0b810a03a26ccc013003e260a657c50f282532b694e88af2649221e6cc888717b5310e22f846918852d161e48452941f283c65746978dd21a5a558c671195902d627d80b5164a2d3427c8b4481e3080493a80f0953f2a7c558845f1a452a7e22d8469153d35de1b88d7700c238e2704c13307bd381e0b18c3f99fa0722282c505189631942858c388a0b141461b8501187d141627f850518a1380ea25846914f537fe3b88eb296e32dc45d44df98516308a6c3c46913b1308e1eb806302e922c65ac8b6d067a2d6a27ac8b11846319427a8c5889db13b42828d4e89e713fc279850b1acd18ae9508dce80374d1400d44fb8c5613ea644c5cd1b0d2c1e20e8b0698bf039497b4bd586a24b2a4c7c36d131d2c2e1a98e4c90bb087442e49af82720a4c4d748e382720a4c471439982960e6243dc21910f523de36488f68edb0e443b6473d808a1cf249fcc89298504a6094893f161522c662f8c4a8a532f542788bd888fb11f429488b0912322442a491f8996b373c3209102812f025c65a4a1da10a420482580812065260e1e18dba926324c44c1846d126228744c1452988da14a26facea10ee537ce39881c6992f042c64b4deda20a41fa64bc641192e0ab26f5c0c7009537a6a35946c82270ac4157811323c5379e9f68641029219626f0c5510ca205326e9c0750a210f7e10f8ddd07bd309e61f8c27067a306a6e7cdcf10c30b144308f4a858b0b141618f5a9b9f3f647f482c91e912e4e03b8075005d26564ca8ea095e32bc45c9833f15d13736101940a9b973b34762849f1d8d29b6186830514d9372646582ac89f750f427d4a7ba8fe51c453d833b1455371e76880ef1e3d371679080ef1da5370e85390a9209e020481b45ed878217b42284dbd8f66250a415c1e71056114a4f3c45500c6279a6bfca41147e461c5194891a75206044484d759afe0c4222cc5b708b135b66ba90050ace4002566cd6d08ce11a45664dbb8f46115a478c8f1066906360c4818c87db00bc3d183ec94ff29fc544432586c60dbc192401b82724df400d438387061c0a6dccf6b12b930661a28c189b6f32ac8c8432583ee0c9414d44fb9a2e13ec6b341d983b20aba53fca7f150d36d602e80e89b6725c41b1487788ae1e3443b4483890600ba651c46d08c6328a6d4cafb142a11b457e4d9992c2257244ecbe117b21424573489b913a226c281850f1add23e68d3856111f204da66bccd72149365e0e391e10121364e01b803d1d2d362e37c83109b1302cc061802e97330b8c9b349d393a6309a212cb330c7905ce2128b9902e5360619c8ad49aff225c09849e788a611440728edc912347e49d4855110811c863c882e913cd1176390889108b9150e13a8171173a1262195c1e703be0702172c2e505ce0cac2a181f69aef0db41b7817095e30d2c6bb43e197c20d2c573439d85923d5a0b8c3e115e20e740b84a7f88c211b453f43e1873a0f845784d7786822b5260cc34b17492a9e6e887b2954b1194663445d98322a9422e8aa6941b233c3138aca889311241eb47118e2228326b6cac908d635b23d1c0e10f45322e6138b0f067e322a6b4d223261e060ca264d4d88ce3252699d215132934860c98f569a0f04644064a1d88c22872098c131062133f62939383197933de18a82ac99af47947924ccf9fa63e6c11e8ea4836706cc0d481f6997b058c4464cb39d5e03bc77e4ca9876e332264bc61925f10cae0fb832b1935280e5019190991f03bc77b42a39db63b047698ebf05463b625d9d05d20a6430c15190ba8a1b323c287850d1765323e574850b15b1317e62884ef189130ce6478cd7067232a2611c4eb0a02317a5f4cbe912cf308c1a38339196125764b38bc482e710940b9895c97d3311c6164bab88ce528a5ced3a3092e0cbc196861727b12e664ae84f30a1a2d12598d44b294922ee45d8ce496172d3427a8b4493e32f145e3846717510ad69b482b493d727ac5f442b5846223d415a83e493d33ae4813823d1f5d273e7ab82c9204d1d36247941f1a6d08a63a68228939711b459249c19dfa4cfc7784983926228942328b3092932524158494f8c7a49dc32882f692872c2c495cc971ca1245e749823f1e05241665c94d1164923fe2dc918e91c31a748fd48c5836a06ac33c48bf9b32172a41ac23107ca19fc41a48af8a8a153c2a893ed122520d610f8ddd046208bc47a83e5003a007c41a4771847e407a3a4cb5915a20cec5ad41e38e921f8a0c6c3bb09cd05d60c682910f9a06343b881750526081c2fa8ea1115e1bf41b081e305160994134938f22263622457c7710c7636cc0c68ea10ee20a440c688be8ee305d43b8818d1d4206e40dd89890c763fa4454d31d1b1601ca3b8c18d1d4205d414981390e921f8c1b083370ee213a41038abf1e820a444e0917d13791e5e5d68e811751168645488af1e523cba16fc2df139d05d60c682910f9a) (ReplayFast.packedGroup 6 0xe6468c81f701b235f43dd83c907a20f141d8842b051e12f447a8ed705d60b8c4538c3a89cf074448483b712bd12f614791c502c60be418884bd0d7230ea25ec0c100f243ec12e828f080213a419b80eb0d1a14541ab84bd0c661ffca5b8b1925ad12f61498add1c6a2c34080862d194a40248729057010241121e2c293070613a40ac820d00f20e6468c81f701ae35f43dd83d102c60be4293828f0d4e0c4467a83c51c46151c8a581a30ffe52dc6648421076e2f021e2c5270d4e0d5c346851f1a320a4c07584e709260bdc36c8d11002e1e6c2b1854704b6068c31994b704c60e6e87d94c70ffd0e6614783c5079a0a4c6af82fb0732160c25e802702b2058c17c8079041a16cc71180f92306193c45580bb231e06241448457023e0e6c4ce91e905c618da2d9c293078a0bec1cc8583097a05640b182f900f208342f9885903ce22ac14485b31a6647a417185710d6e18de24c87b313d62c8a2d9c07904be083414983c505f6079c45580bb079a0e642c184bd004e05640b19445031219b40b988cb0b664bb43d945b39fe216cc5d945f385260f146af8399004e05640b18079041a03e406c804b04ca203463a8d8b13ed0f16147807907ae0e642c184bd004e058c17c820d052617cc0f39293015e02ec14480630ec61cd41e283c3031219b431a8173030652ec4d88e38878b1c0c0138b7b11fe46748c79435078a0a6c41c85470aae195417386370f6605c465747358ec601e42f9828907ae018c949825f017602bc04c81e70732160c25e8027052605640b182f9041a1adc96c819f0e6a0f0c4b281891ad2256239ac2930d6e187403c828907ae018c17c8c89107a252c0d194a519921d9c50087351209252e4a5841d296d252e4ad89f0907b0a4c589476380f217cc14483d700c64a4c1cc8583097a009c14982f90ec620f42868ff1297626c40d18183078619b2286c1730a1a26b441c8b30907b2e0c4f5894b1c6643ba3b1c0790be60a241eb8063252602ec05781e70732160c25e829302b2083435b92d9033e4e4c0b994bb03460f0c4b283108be7056442c8159041a07dc1cc85831afa01e41eb800d285a153c71185510a8a514c3dd8063097a0a4c0b182f917ea17cc3818637129a28244a5895514161264898868913fa281c2ce920f1c2517ce013815902c6083435b8d3d24ee29c40258d068b070a4c03c820d018202c48d7843709ae0a24949828f09aa0bec6af83ff170e1c0c2999193053609942c182e71bbd135603c820d018203e406c828f235e02c414983d712aa39245c38702897b13a41cc8027052605640b18079041a147c293883d051e19f425e8099017617cc0f384d909aa06140c581890512317c58f83cd0ec6313c8c591e9186f0b8c5e1c7b30e592c7e144829305f201e41eb8063163e32a44ab4b1f8526068c424ce65296d17ce70e84bd8a3e149c33e8159041a20f41cc829300f20a2494980f9097a357c71184e7092647dc96944bd80f2083407c80d9235a4a4c144851f0a4e19f414784e90526056417c83d7285a0ed4031854f1c463c9c273847909264c340d18ca917f231dc25e8d08873317cc9358159041a01e468c81f701e617cc0ac820d00f234640fb80d901ae35f43dd829302c60a3c5fa825d1092012c5e182fb1abe388c97682f906220e641b18d3d02e6123c4938499163d2f0e42483d7285a018c029854f0a8a35d42498623093205cc58f8c368be7056410680791a3207dc06c80d71afa1eec14981631786030421b84d700960e0c4aa82fb1abe343c299936d0be6203414d811905ce160a1c1c6ad07052f0e27480791a32147c293828f0cfa1ab45e14d1984c64a4a5e1c3110526056417c8079041a20146be80d912aa357c71180f305263c9c6548bc083eb07d468c4bc199fe34546848b25197230e4324862d03fa4e025d5d195011302640444b878a2a49aa4acc1732976256471c8bab170d256e27f895a9713014c8c84907920e46a258fcb1f19fe340c9ee8cb695bb2d845e08b8917922f1456e914f178532bea528b0c8adf15bc8369075093e419a484cb5516fa2e345ec8bdb17ae2b8c2eb864b121218946574e3d96b648345b34e399eea42bc84f84a112ed38de2408e350e82140c2308ada9c6b2f5c5d0923515c938c61fd838c9c5f0c2c3168fe89c57473c28f4e29999611846734741979a2b8c5be8bd1171a13dc3a04915841a23d44d4854f12291c9683d87251ee137fe04983fa9acb37fc7f140538a8a014a69ec67d1a79235e13f88d6884b15d431d86a908492816617920d18c10406080917d140904066b28b4b0202338a652c5fb20512d263558b3325b52596a11896492f351245a44615861e487c8bd86c90c2a25e41c5456f9d86419c83a856f1949387e70f8f809c4b0c9c6e44e1f8592434a70ec15910b13296652803726e51ae610e945b0d713866163936a9c2b38c47f94e13a1663b4c11e9036923b05c4a524779923a3c8a08ac1150ef12dd60f481e7119651323bcc09309ba1de233dc67b0cd9188e98a86229633159c812856b204d159e2b3856520512c4ea5d81a28e5b2c645ba8b128af73acc7809007203e00cc1c8857b00a201b47e88fbd2042408c396871a873b0e744f440ed958a03b47e54e118dae1aca5a3c371168d383e5e98b6917424ebc5ef4d5d83da04643d14c4f89ce)) (q (ReplayFast.packedGroup 6 0x46b407c948b2526258c06b80d901b60cac2748383238a0cdc1c0835506c2097487d81d1079203b420087fd076210ac501874d0232272407d81a3296e1ffc31985af014e01f4393872f227a202c125921d20120e44425805104463af20d1c293161a4c742c18e0f17ad03b6106800501f20cac87d825d06aa0e044b191c505260e0c06d80d901ae46b417c80eb034621fc5cc8ad30e5a3f2c45180ed0e362d3c0e9914108124d620d1c20d01f20014195833712c613a48d6829303463324a5b87ff076e10846848d1516f2344a0e8c20d01f2036406b800512c646b4149942d12aa153c1c984d71c462ebc79394b88233046401781d1140a2464230892483a3086c7e58245108e228c040901482030e8420a84ab058103ce692845b1aa103761778653255503060f394590ea502ee0a281470cf6522a058cac527ea08f49a989e8815f4c341e34009804e15dc291400580f200141b686cf0dae465406082630012242c5d592510d6635da004d329000b01e410680050162009c07980af01761c4c06e800901e6030400280bb00f202c401380af0e2649441e8828f02021adc0e88d6512fe05cc4d688392895040607980c1001202ec3cd85471276001403c80b1004e02bc389854923f2494408d8099051e0a4c274851f0a4e0e340c5875902de1b9c0d18cc9047207d41db897903fa066c973837e81e700241e88005016201e41068293051246b407c948b2526133c0f88049075e1eb448a8ea101e6109410b40f3a2062c3206ec0dd128900260028009017601e4058802701e50026004800501620a3c03c820d052646b407c929301b2133c08091f9087a31141c6840b02e627847f14009800a02c40138009017601e4079c0af01e61c4a11cc957052a1d9a0fac30d03e903ce10680f30ac1074614981a28013001403c8399041a46b407c80d9099e035c05892930512265464e829302024bb46af859523f20744200828f01d6099421b89071c5653345548b870f5a1904018917b0c86002411c89df132609d44ec84811c5e1ce490d400992e646dc3cc872f1dea0294004847f0ade372c13a43998162083403c91ad01f24a4c06c8005099e035c149810123f2074414783991abe4bb41498e2b170e2c3498e8ff718320f845748f1d15ad0e66080802707ae50b491d85450a9e014c2028cb51619074628f8c45071904062a882fb285902c60028079041a0a4c19b874f020203040588289051e03e4a45825d1a320364267839907a20f241d883af10ba24541778ea12246074421c862307fe376c343890f1c6e0e6a0e8c06118760d5c0e8439980f20014080820d018203e42678d1904ba0a3c14480b108021d3c14980eb24da10dc26b84d51abe32741ff8b8718760d8c3d6831300620e64a6683c5132612041858c29185e118461644819c52338a1e2cfb30b5e213c77a439980f2040468c820d01820a2421b874f0162135c26a8c9d000a0a4c17d80f9099e49b41478d5f07fe2e1c61d864122f6190c2ca91c509d20cdc586931d1fd234b4a60920d243238a2080c74f00f2040468c826303e30f440028079041a0a4c07c84cf24ae15144d48ea1034504063a7828f04c6001403c820d05260a2468c80f904ba035c06c84cf02022fd44f081a3132a0bec6af83cd193a47e41fd862302e62872080c51f0a4e1ab4353895505f6357c8fc8e30800b0a3c0b18159020201e40138399041a001406083b1101a0a4c1e891af05124a4c07c80d9062207c44cf82e30a9e27dc63a826483e307c410bc26508724f3c41c936083e3009c25e831105f213a413281f1294a52dc10b86f9192a26fc2fd8461076e0e746144217826227dc36486d10d6605c20f8c481161a1ecc37c82172946528423081f0842f3fcc71a85fb1fe9074627482170902074428a8741076e2e6a002c101004e0e641e4815902c601e427380bb0f36151c2ba885903ce0c441e2845710560014108899d023e20e417181710f6614147f843c581761e6c2ba83c907a201e40ac816305260c4461b80270526511457983c489cf01e41cc820d235a4a4c144810107a2058c149831109ce267c17180531785139e01382f9097a068ca5287ff19921cb41a2839d140e107c1db8978897b15d431e92770aae35d21e2c6b7034652ec28689ea82030e641e483d102b2058c03c820d052603ac19b8d190f7635f41e284bd080203041d8828f04ba040410c88f5133e0b8c406805301f6139c1cd852900e617bc2bd859d204e12a47ab457b985e318491a8afc8a5343ec7e58ac511460e44028884b03a5139e14984811c6a2c349fa85fb289d0e6e075857a820312f4060807902c609741cc828f07620f140ac820d1a3235f40fb87bb07a204020e8c1d109ce2584484410185f20c4408083630d7223c2080c337052603ac3468b4924220bdc2498623020218cca5b8b190735040614984811c6a040458685830c5a14a45734583994a409a080ce35161a408c3168100897b0a3c0ac8079073234643dd820d097a267c2c1854501761e6a25ec39900f234640ac820d03ee35f41e285b307a20a4c25e45b381ae388c36f85470aae4d522c1c079073209741e28159041a34643dd83c907a203ac47a899f05c615142a880530f36005c8f8862302e615ea25ec25d0b060d8c4b884bc8b0749a425ec17316250f160ac820d00f2) (ReplayFast.packedGroup 6 0x1c1650f8a17144628a451291871441128e2518f768dc3189453b44dd82f613749eb91148dbf2b544ff8b088dbb11042d6876c8daf0ba447a462f80c64a641eb42d189da18ba166c5d704e5004616882cd0236004224ac4950f36005400b8b408d9f001456646b9811e1e8c1fd4151800a0542356c1b5115519b6002937d026d199613189468c2b1b6433645858b0a1cf21c1c4f70705074636e81d089ff083c30a402180421992276c4ff09d905462c28794828b05140a846a780b637021a9c3531b55061e0c389d08d43076c5ba4205840a00146e64543866e150a349d25318b91a3e2b688be8cf715d4463466d8dba23da332c0131305196645b88ba8ca7155445746418ee23f8a264c66f09de132231bc9d7184d08a611493e28c470bf41f7890c8c430da4374864b0d8917ce01382071be517be024912281e703cc2338b808937126c74d45eba02e17a62f48f5b093a40722f4c49b09523d4a2eac7d517990f861f08ba516da0d1457445bd840e20c2181c30313d513160c083e910820f042454411898a10443de45b78a4e148421581d9a2de07642388cf68b6b03bc9c8405f843e37749a2805b00be21d206bc07d01ad16ce706901e8817161402281bb081516a60f381df03850ef69c5807281a7450438380510882034c1de42f383da0bcc475449f893e37b4849449f8b52422c24f907a8b53441424d90788b2706ec35b45858b0a16261b9836d0b0516164a08ddd043e05841e8816302e9160e00282968af7097c5ea828704b515be349907520de1a3c83945358fbe05c428b81c88a63081c002813900ee01d40aa81b7106114b655885308a53145c22e452382fe325c196450d92a63f6a282cd4d08c1139e01388cb05660b9441992be85cb12dc17244d58b5e459c8b0447fa796373a1b3c36708fd07c636886c907ca07c225ec6f5061a1fd2240c36709ee11fe33b852d0ba911866458461160a0ce457a446186760d1460d4425882617241868bb8881700140ae81531a8101be07791b5276a01ba075c0ef01d50f861f0834b06922d6a1f0cad1068e2b5a0f9c6c90e0204c20f7c03d00763bb20f0c56d0bf6391a0d9c175052d03e67a48fdb09423f82056c0d110e1010e05680430aea052a021c1b3015a15d41b08027041a072419585e90f36099400a80430b7a07bc32c836101f207840e486a904ca07cc10680d1004e0f84438845c87c317aca2141f38c221604636827b288507be2ba914308aa1b0ca21861118d906ce056857501a20d8492880c90a361d1c96c910d036631b421c826526c209dc1e484570b264f3c3109208836718446f340ad86c21adc8bf842524ae151c024840b04ca52c40688871036607b40f98c7518da042c05683e083670d8435b8425035206cc0f7888883671adc0d9910f1c2110961b094b1081645fc132832b0d6e16f4068914310e2103e002845c88170d848bf80bd01a2251ca5891810296151c8c1845d080b0f242284151826649c2068c0d101760542104c877231d035636480d482a305441b080d1017a03248c08d5f230652c41e6845108b90546002840506c208242b886b704ca151c068802726f60f840d9815104a204d418d4151880a0d8410485710d6e03449bd854704ca0f840d9829702a20d7a1f0c27907c110161b08405040e01dc6e9440586c208242a385e9065609941e8804b111a05fc0138731012209dc1e6806484130344002820902c602ec1b0835f052e099413c937b0d6e054c0d943e198ea2c2c14b420986c217a419583d101a2009c2d4921507aa161402580650e6222320f4c46d19fd07860f481e082970324061879a81a30f441b080270e3a40fc2d392f305221bf41b0802701a2052c476831082970344148829306c21b6437085e7047252c42f283110292081c10481ab018602cc462814b003e4f2c1d3c25f261d0826103814906c2179c06882650b6e058c7a040d18dfa5204148829306c2009c1f086e10e8e179c11c85e50bc616d4274840504ca091c79389e112460e9c2e486f5052a2a5c10480d0880b0a4c0da81ab018602cc4cf817500aa22521f0c8710b4e21c41b085a50dfa009c2918997268e0f161ea817487433d942068f6287371e8c44443999fc6536480f42e585ca25221c8c1510bd10e0e0bb926285df326c159802500a90b0697785950b4a0f341ea86650e0a0be48c88174849b093437b93f6849b2f5c3788bd8849716bc1264245881e422211cc6cb1309088e443895c84371894a0a93f0842f0a6c17386cc841b146c0e44209a32e149202ac05501d107d60f38d5c83e30bac11841d18f2221fa0d1cf39218e103c86e414188621ada08cd01505923d42016c02d201103e6104814081db1624a4d40eb8bf6219a06dccf327722fe206ccd392772303a06bc39100a21c2203cc88116a10066a588d2e800b01e400280bd232a001405e8019000a01e4a4592930a6a001403c9293041a03e406b89e32516063c14980eb07a2343c6af86a111e647141b0825d120e43ec0358e230a3a3c9c2618d1d200a0ea43c7879922821cbc05389c081770bec976401980f20062056c1bd138606ca00cc005041a02ec09a8133003202b406d4019841a46b4406801911c6237423088cc8177036410680bb02d903660b180d881b71cf48b689c281b3001405e800505f2063c106829301d6))) (q (q (ReplayFast.packedGroup 6 0xc5c9be818923e20e32045c047011619b404592570a9a152405991f904110dce3cb8e8917b6142c5e242098302395c62086d31b321a72045c00504c6009c023808b04124d149be89691126185c8f8420984c61fc2045c2630792022c18b878d10f2071410590f90a8e0fec10491d106e525161648f588f6b32fc53687b48d170c8c345487790ee08d24a0c253052d1ed65228a8b060229ca3d5c4371e4e11120a7c14f0efd1d4e57f91608b8f10643a943e38b5a1ed43d5915908de0f8c27785c6924b14bc17d4199a41611040cc879e9247058c3d946ed9d4e394c74b46958df61bb44ea458587a205d225ec6a30d520a6a222c58516522b6459086490526286c34a8b0f164a11142318b1d0bca0edc10184bd0b2a21c44d6469585221612222c4450b0b2c9c00289cb143511162c28445165116161488b0e888b0c3456c441196b60edc5b343858d8e0e14198439d84ba0a120d7c1af0b090466a5b94a50c6652ec34a839d0232104422248cd825252ea3d0c29302720fb21d0c3a11ed107365148acf039a2b023a4c0c300951c96466863a891b125c3d043e58e920f9456b833f17090f961a28d80843b0094152825a821f001430883570566007c012835d1f2e1aac352810f043a193a087c10f0c220d5c159801f06ba24947cb884b123e1aac352848d07ca0bb48c8827f121512368bd81750db21232087c91f0d5e098c5fa861106ae0acc491810f22a646c49e6835d036624944a0890b05da278448881730e4a0e644bb494183be2afc1408d789277213c425804a924b0d5c9984923923e098c357843c923f184496d491990422b2c1848a7e855f0f948c841b386c2184493b81b3055e0acc0bd801f004a005c8d88e7f279a15c42a38545040e223440281c50d4e146c35486a323064f4c28d821d0c421ca436c8601079e0a5c87f845c843b085c14082970bca03a20d9c17f250a49dc2ba85450c22087448c810b123e0d7c1038de7026a023431c8279090e06ca48fc17f250a097c65e491982fe4a1412f888c8bc30a4c09c85e08c43009c0f140018002188248ac00127d5243e00093208e8700043a146c580021b123f9c0010fe5242e35586a505352426351829a920b21744f248ff809e4d2a47ec79104691c5e0a487bc8b2706e42c943a5a12217ec84743698b3a26620a1c00102860da43f487e50f9e1c5ca0083a491f30b8c4b740f58ae2160417e401b81ea006a47bc671192123d61ad829691e7122443d44099dea10847f340d380fe102406942a18542123a478c76f22d523ae6198c2b183a0cf462848e38c921d8e10084bc8383097412f8ac303810946002813905ba09443b14459a1fe11620a7c005027204d40a787bc8ec70c6c0fb43c5879a0f443b383c4872f23ac3b18c05000a293c1cb88e3000a494c3c487eb16a6293c10088eb1812118c5fe85e51802192429c84bd09d216543008871187a302c2778c0291c723ac3b188e3181123ae6038005149e11b460248e3861a2d4a38acc4d0e2a355a46eca1f165a118c59d48d7a5c6354a466c6fd0ae515ae2b58fe889373b7c7ad849b1d391fe62f287f8919705ac46583d30a1b143480048cb82d6232c20c8fe691971064463d02504763eb236bcf031a423fca044c0890dad1ab604486ac90d3022443444e78112139a298c0890a61059604481648a8302242a046e581121b92177c08905dd085e044821685cb022417248c5811233aa45fc0891c4922ee0448cf0916f02244a248af8112235a456c0891b9122ae0448d40914f02246db4895811223e2444c0891a6d221e0448d3490eb022443a467b811219ea440c08919e91636044858c90ff022447e487b8112326a43bc0891955219e04488ca836f02240db486381122cca42fc08912a9216604488a6909f0224444484b8112218a423c08911e91e460448790907b022443d400d8112003236ac0890da91b3604486cc8cf3022433c46578112195a327c0890c9d18d604486348c1702243054605811218122ecc0890bb1160604485809073022448f456181121582299c0890a6514be044852e833f02240cf44b7811212da088c0890221121e044848680af022402b4429811210a2083c089020d0a6e044829a83ef02240fb482b84fe532a406c0891159202e04488aa8b470f2421944358a4210bc5b541298252461421a85a31a9d129625384a48ffb005489d42bf857a0afc7ad439b811204cc09a81a907351fd60fd81fd0fab001453e47bd8112081c42f47bb876a52223d6c017054a27923cacab51aae11b46a94459a6c211623bfc2070a211db604486c90da21b641998db08ecf17949688cba8ae702244cb44a5894a3d6a15bc5730f35027615b82c31e8d026e04e809b23d51d8e1488bf08b132adc55985c51521125600280ca86e717c414b40f381e652e21b8d2db07ad0dbe2d78d04811302241e889410b110db6215849481134ca46f7876301120dbc1b8837306da4c2c1328aa316e51d8e6fd80891b46106c01d837306da001414b825d0bea378c70d87538b5e1a3a3a7cd091572117c6954219843217842f38de113451d3648383d116311d1e37f838704ee20d23a0cad515c22b7c8c38ae28a0b14144df473d8f46114a39cce8b08711cce3bf87328e6b52c4438471d8bf603bc4e3471b8bf653149244713847a385a384cca3141d) (ReplayFast.packedGroup 6 0x5d212cc2510dca052442341bd837a06a40999245026a081c002813904ca094412c8791108e1a740a486e484b3058c0028139026604d40d48207037a491413282b104b2121c12a855727da094414b84e9243e05d42c280431bae3a8431582a2856304cc92281bd0352099412a8c75109d0a8e4588e3c84ab058c151835502fe4a940998135040e001409c825505220e2c36486c7207a0e14199869d090e15ec3c8839b0e520ac417d8df485470d540bf8133026a081c16e9483107e2014341894884ab0d5409982550546099212ac005052e0abc31d817f026604d4103813904aa1a7424387910b0a3a84454893d0e5201847f442a38a460f7c151437d9c4e45ea17ac37d05e901468418ecd212e3c64028803300e21c8c40091548e27297c55a830915010a8e099921f054645ea387c133026a001409c87a3023e1ef201ac0350af90a0e761906b208e41c40cc906883a3074414142898a920a2205ec431017918862f287a08aab0d843104359806e1c4a044c1e501110abe1ac82ae8a8b15542a24667804a1eb230fc5750ccd116e0f3845a8043007c01046198526187a196d2f902fe18641964623800a04e229ac9f90c45135610a84d485830cdc29a402787a20b0200cc02700311b8e0af8cac898b145c26245698ad21c3a349c3750d250a0e14188808cdb231c7f341e18832078206ec14901b916fe022866c88b7076c45f42c788c633ba15dc2bb058e3d1a15cc129073108ee7a48f5704763d0a147cf5b1fae0ae447442898aae184448942579dea1b8c78340f597b2095c07a889d17c22b9c144873d17450a261478a4508da0a445ee40f581ea1cb45ee40f584ae2b9c5e4850305222e8c1498a4508d203d45d8425785122f840028a4518e211a45ee8bb105222e8c5e4850104ae16fa144c45b05162f741448c7088b7001410380d10e860a5c37e82691762116c8e58bbc8e870a4437f8bdd04d2119c5d845bf97922f64299c5012419095e07a8be1068e01ca07acbd90e860cdc37e8293148a23942318bbd0e4217948e586b5207e14cc28d80f515ce0fac19d85bf04ae2e423a1d20d17b11cf61a4920c8e5b11b40028a44855f31b414981b3132103de14983d107a624f43b780f70ba61b2c2f185e50bce2ee420980f31d42087c15789a30d5a004c00f814d22561e6c2a48a8f0eb61e0c249872d0e6a4fcc19b842512f61722396d35f09be1aec6b240f787a21804380887107920f4c2fa89af01ee4bbc8e880e1099e1a7429383031aca220a07bc3d1127a1804380887107a60a4c5dc8413084a191407b8ea105161cb49288fe88e5b1cb449b8fe88e5b0f4c6fb9191046247ec009814d0a4e0c0c89584931131021e043884a8ddf0b1c7ac437da43e19449f6411786fa49e408b46e986fa49e462945078a0e27b44f545458a8a153c11682f08dc70aec77946d98b4a266a368d43902721cf22adc55b1ffd00e601c8ef48d6f183c47745e18aea18442f046ad8bce178c2f289dd28691a6e94c8edd0c0119ae98c809303ed110684084412109039658380e51e79191654f89da8c3f179c2f293fa818b031402546178dde1e944c6460b8dd22ffc34d45c580c6533c22b459385220c422b8c3eb1909158e0b5897c8a9b3d2c7ec82b91f8d139e3a1875f04e1126e2b8927687c728545358a5727fe1b8a1c6c02718d61ef219ec20507b62c52191c63b27fe3d6a151c6c90da21b6497c860a85430f8c3cf40eb8066159407542118c8a19ac30f86e90fe64a5a0d8c4e3025106be0d78265034e06c40fb4209807a4c5a0a3c18302e1046671691fa822f1bd43778d7081ef21bc4ed862519f2118c68b40f3949a2aaa072cb0716ed032e7aa8e19204502d626f8e57062d021602383d322560212045c29b0646182a042c0bd01160f441e493330a8e15248c18085016a06e412f80cb01ca058c88140e58372069464b81630eda38248bd40cb8b2606e4065829304221cb2065d20112861dbc92592f927da032a05ac08b0542022c9998547230602f4042826310f22d1435b92030a92158c1e883c9016a039424488f304be1cb414980cb89ea1cb406582a281cb1adc07b825f09ea1cb459b876f09364be4065c38d0ee20cf47f840b590f2480c6e787b311e603dc12f845d0ede4be44e281190719021605a8263010902d6023866c810b02f404582a1008e4ccc2a483c90bd61adc04c80e51b9e1ecc0428275016a3fc2042c25f070e0e240428293042203ca042d3450196021427340e595f23144624942718560a3c14885b0817b022c28f808b00861472045c209017a022c1048519037e06ec8a5854d0a8a011c89584e907a20f2412f93a3028e039408b838d0d4e529475082f90679045e22e84510e7a1b4c9a481171b790cf6148924b0b920edc6088bf708be34ec19e8ca0871b2ee4925871086db0e2438140e5808e022c0a38085041206fc12f93a30a3206ac0dd914b0a9a151c2a2912b09d20f446f283fb06da1134072838d1ab9162668d846d1a2d142e54d8acd0b12171459c438d810a07b435388e105f2085c1c4838d0a164c741c78ff71b4e11a44eb450ba96e52944b389d708d20edc4f4869115190e365a6892708224c7c2348c472949051e0458209037e45340da825f274621d443d86ad229615340a281471b110826045914b0a9a45340238005268a)) (q (ReplayFast.packedGroup 6 0x2da43168123179e001452181fb031e2f5c12685030a724f7409987e917420bfc3e28b7f0962073c23c847b17a6062c34484e308e2149c1f484631775071e1438268837b354c1868bc483732ea41868d02835f2ed41868d2680c7018c3b341a98aae0a9c12d41a7883616d20d2d13d2391037606e932483473a5c2558eb8826f042c028813682fb16bc1d5415191d20aec1474125935a141c181411da39603a2082c0510fd904061b081c4818301440f140ad87920ebc45282fc802300445cf409f800a04e418d807500aa1ef2008c01104be098c04f8005027202cc061831b018201d4398802f0f7a18640568101254a0cb415892f88203004413180c1019232e46718c2d0616259c1e9816b139903060088263013e001409c80b301860c6c0648cb9010a3344028828b040e001409c8c1325de1cc43de81c501820f5c031844b109103062f280d10bfe0f3428e888708a213445d7409f802200145438ce1019211ac65c401181821f743be8c2d0022027c19b8051040e04040e183b903ce05fc0be920719ba324c8ba8c67053231cc90f80dd0a8a08ac03b883c8203338c06087d3104e30b404f833709d247140808ce5020a477a080ccd1185a18b428d8cb9008635ea060c09f01820d8467240c18182334461686310d1a004404f8051040e338c31d8f5b0202145c65c8355192636946398abf07a6047476a8f1920fe1344122411d985a0c2c5cf410199c6027c06084e9185a334419b8cdd0cde477c66c864907950306668868d00a2081c0e183b902fe337432c81008023334404f833700a2081c0608ce50022070c1dc817f19ba196447b8c930c76338c0cb882f0f021af423c85ea8023030431d8c2d19a20304672863100a23d6c092811d013e06b427482f9066e00141038311100a338c06680111fae054410f8355192619c414e8197105a209c3a8875b04fa2e7c543898713162fcc41285dd0bb60904121826d00d2166c12491ea82a3338c616863105f20cdc09886430c16041633881048023027c1aa82990182338c04f81ad09d233446168ce50c620be419b8207192619c40cb882d0ed20042082c35519250406649883b19b103061b0809f985a01444468181040e4c040e48005150e063c0a88cd1034a1a3428d8cb90086027c0808e5903664bcc4dc80c107420b8421084a103450406028888d040e490466881a50392146c65c8043034e034498082c5057e04046c8816b03520ab41718105173d06a649782e08203137430d8100834f072428d8f4b034e06a42558fea8353335c26e8f76834f146c97989b90ef10696028888d0302072427482072482259c66e8c9300a2339433b8ce30c76477c413877522ea0a643d9415180a22234103800502a2010c103805119a2490467289670c6218ec792415199a20604980924102a233944b386311dc63964792415199a205f40c093010392146c65c81510c3639643d941518392146c2d081b302a24bcc1fe41519dc6105415e8f0f05c210347864135810a0f5a099d303242e14e2060c4150ef203f415e81270e660d32048c005128502360028710801302340ac816b061e081c1ad829100a2001409c80c10122034402186ff050e0f5c3a48269223a117408f83c10e621ef400481c5089e185448440c186b60a444a1882118d6032424481f704ca0a1c0604091811a18ec002820700a20d6c148830f02b2063c09c87b322de0244635832b08ba49f406180850f46241c07d8baf1536142c5668ff51c3e189c2a58f5a81231224456408d80a20d6c148800502720d7c0f1807500ee055c1c6863b1b9e250a028c08d000a04e4099813501221e8c028829101921172046c005027204cc09a80910f4601441ad8291221a14a412a809100a20d6c1328c750aae4fb41038005027204cc0f3808d090e4bcc1488d5f02a2058c1af87ef22063a845ab8b6516da2d645b084c116c502460288287109e07940d7884f030205f40d4825500a2054427f8c6306b60a4404892c71abe4bcc8de8163220613d41cc88a916ae424c7eb82d720850546028835b04aa04cc09a82071c12099414381511586096412d41518a9e08c41878d8d0d920e2a028c255026604d41038005027206f40288e0902c605440d2879d04ee09749b082970dc6365c88b81c708b2151c2ab85bb03024fb431e89a7220613d40398ff111622fa46b2829510aa274a0d2c207026a04cc12a805102c609440a8c1e705ba18e4329884680a30694129805104ca03240a88163010a05d2028c13304a6069c12a81bd054645240b082b706c218ec0dc8005027222448f884db0aae15243098d7505e214bc0ba80611d420f2402842b7834e06f41518253000a04e42708e570b721a04158c6d90edd0a8e0dc81bd054610f41e881bd03720a8c21c82b102660d8431d843d04aa054c0b183c906fa3a8403080519152014484c42b1834e06e40998207000a04e42a086d48547069409a813304a60d840dc8005037a081c0c7813905620a8c3d18656856317d415b8bf50c76347448386bb20aa3cfc879855b0ea50a8e002816102c63a845dc4253800a0a5c0d28133026a0b74128c153035d06960de8133026a081c00281390546094412981e5034a0604398828b00ea1c3c745843908b90a8e12e825f02c6081c0de8d97000a250488b81350be6443403a80650792) (q (ReplayFast.packedGroup 6 0x128e148806088ff01dc03a828f00a2063c1498139029218a438b891107a624f443882910c764aac4f08d6d09264c6401780fb07fa22a48028f5b175e152a1fec993175e33541858c2a8563146c158428f851e01d4149813900ee1cc41e983d510964c6401780fb0c3221c4300863b0e0235b4028818f019210f4274847f07fa2c8a23fcf4902a2124c5d7854b1fb50a3e0288293027203dc14884a300ea01dc2de877f09d20d848e28927004e34745d78493051d103623f840c894700fc0288293027202cc18d829100ea0f546c487310f7a1dbc49e82630c320a6c08284e908ea373c493449b9a2e33e42318a9c892f3334546846319c90c161db852c837b14ac0de8305061a31ba247ccd91506118c66144899e923f844648fda890f1bf42e7445f86d6139a08cc05102310ee602883b888bb3a6407785a0833306648274459978a2ed42318a3a88372cd45a5441595f62f6a206c54d013b02747a482bd1f89025604a82648427128c7a54007a25e001a0d1c21f175e0ff40b581a3047a084c20688d513d110360b58d93082a46dc3c78707079a103220acf59095640a2206c40d082a12aca558f4e882b403429b9014881b129420a840d20451056a75840d89a2123c1c986131249084e0b581a3047a013c4838baf0426400480288d320060f347fc857f082a0bec20644159ff215fc80182130bfa17fc2ec840d89264db47e48ffb0c0e1b721fed24d1e91068e0d18eaa87cf02ec1eb4275866e23ac920827487cb0d8c0b88f4a878318b401343ad9c0a205474a43ab8a4e0494a5d43a1809204da045c5fd0bfe022a136c00504d906a60d4872b05650ad6171838707120ad21cdc97b0f0e206c3424385800a4aa21a8c1291fe10d369bc91ed0ff6117c6ea432d922e3bd2191d4bd1fd10c7675483039d2e0b2475c42d785ae2082180c1df07150bfe1a48616837b31f41808cca835f1c4c0de81ae85cb380c23041f583ea47420fec20103fa289a104c2091e9902ee17280ba85e3001456542e58bfa1c92170ccc3191a331c6659187198906f62218463037906be0d78cc085bb05d470082a285af0f3496842c588da2e7a02fc00500bd0afe0ae8106855b2fd424c8026844346c4098407d9aae0b141568d590e2a18ec14382bf167a31341a582c5041e02a418582d7098600145598221061e41d412e82632132413478c856b00fa16bc05085cb004e200c8a083e721120fa418e8d2484430e5c15f8b3d189a0d2c16b82c5015232046d28221194e0d3c0c5884720750b5e1568d4b057e148415f8b3d1ab213f4626834b058a02a46ab87150c760c2c8498381216d0b1616282ad1ab10b166a88cd3189a355c1678d44855b35440028ab308d20ab401342bf800a2acc6a88469004e0b5c0048cd305ba35641038051057e032428b92411a960b1465342dd9aa200145598469056e009a16bc2bf066e13a41ad920d19a50afe15f800919a50afe0028ab31aa20afc2348026857f0adc6ac8d51040e0afc6a582c5220e329a162c4ef000a2acc162878909a50afe02880c907710aee3c4911e855b354415b8b3d057613c415642bb9aa20adc59e82bb19a60eb46ab82b7167a0aec66982bf1aa10b163f59198857f366c05442bb9aa2313437f835d1aae0aec35a83530cfa329c6a5914f1a890aee0028ab3050e0e5c06794dd061e32046ab8d510a2a352c4fa8d44856f146c15b42ad855a352a15bc051056303243ab42ad800a2acc2348027000a0ab41f4847c855b14549c9867d000a2acc2318d25187a1adc2e742a380a247ea14bc29725323b74438429d92160d8a136c29707020992134ca6b08d2319212cc0510efd095602885ee84a720cc1994251942229042848a468493160431e42458d1a0c8a11fc5f7227d07a61f28e3c83730d5c8fb4027804e32dc00282911535009e0dc8cff076e009c27481250d7601441038181099a0ee2013cd03000a2a4410081b926721e1c40d86f503d2340467d86450c9217940138870829f0014322412b80ea01dc0a7412784fa201447e403d845e016c2e2400b8e6e04ac01e87bf001612847e7803d0e6e1efc095812701f6002c25593751fad003e31186d8801700f439b812701f604ac08d825100164dd48fa400b8926003c128803d0e6e049c07d800b025612843918719289a0b5411f849b1d623e9c7109018847f184417682e31d623f84038823f203202ec92786a30a5d003e249803d0e6e049c007812b09421cbc1ea90192036092477f824504be3eea122d01b048a16bc2b44251807a1cdc093800f0256046c1cf8baf092e130c2559029007a23446f89015081a0f9c8a0878f236d092621392c8848b106480d42439a162a4c2368d0884170e1c17241e380a2167a0e3c42d08a104065178b6708d22d7205cc6ff0416071a054cbc717ae04045e980051486078c5d080a917be19bc07a80b9068e2da2054c0f501522b9400281e3052e3a345c78bc717ae04045e99187179d078e054800915c9040600280a915ca060408081050a2e1c42080c0a915ca0144103810117be0cdc12181e31741090e19b8bc701522b945eb800514860d445c78671017203d20f1cbc701522b945eb8051040e04042998bde8203060428c810081532f1c0028a4303f603d40f18b8f17ae140c29c87e70e7602a45b44241861236fa0f1c0f5178e) (ReplayFast.packedGroup 6 0x80427042099b26082208ec62317250016002811c87fb00141fe439b800a0e6a02cc00500b1126e002849a892f001424b448f800a123a3c6c0051579106e002841a8eff00146fa4459800a11620fec00503f90b5e00282d68353188c0d442e5800a0b920fac62303e906be00281ae8efb001448c4779800a36d2134c00504d1090e002824284a300141284101800a040214bc005052d0a2631182888907188c24140ad8c4602b22b8c6230ae10cf6002833c8eef00149fd43e3800a0f8a05ac0050169073600281cc836700140d947738c4636223b8c00511e9030631180c08e2f188c38b476d800a235a3b3c00511b91d4600287948e9f188c3de44358c4610d2212c00508491c1600287048e8700143a747418c4620ca39ec0051b0916f631185bc898b188c2624055800a0152358c6230d6101e631180788e6f00145a647338c462d1a398c00516bd1cb60028a2a8e57001457b4725800a2cda1c7c005071d1c860028a7e812f188c04b4719800a2a7a38ac0051bd11c4e0028da88e230014455470f800a35fa386c6231ae91c1e3118dba87db188c1f6418d8c460632372c00512551b8e0028a0c8dbb001444a46d9800a368236ac0050f691b2600288a08d87188c64240f3800a03ca209c00508251af60028bb88d73001453d4443800a110a35bc00518251ad600288ce8d3b00145974689800a2caa342c00510411a0e0028b1a8d03188c4764679800a24c223ec00508f919de0028a688b9300142e446658c46213232cc00511b116c600285b08caf188c4204645800a223a31cc623106118c631188968c5700143b94629800a230a135c00504d50f6e00283da8c37001433c4317800a0c5a1ddc62307750626311818883af00140eb46138c461c32305c0052861182600294688c0f188c36145f3800a4df22f7c005263d157e311855e8637188c18d40e9800a03a22eec00510b5176e00288568b97001452f45c7800a295a2e2c00514d516ee0028a588b73001453045b5800a2992017c623005d16860028a3c8b3f0014516459b800a28da2bfc005146115ee0028a108ad3001451a455b800a29e22aac00514e915460028a3285fb188c17e454d800a284a2a5c005149115160028a4a8a8300145294537800a28e2299c005154114b60028ac68a57001455c4529800a2aea291c005156d142e0028a808a1300145564507800a2a2227fc005152d13f60028a5c89f3001453344f3800a2902277c00514b513b60028a4689cf001450c44e3800a289a270c005144913760028a5489b7001454c44d3800a2a1a266c005151513060028a208963001456444a5800a2a32251c0051539100e0028a6286b3001451f4323800a2b02184c00515090c1e0028a9485674e8c0944293976e2b6c5df9427172d092e31381ba837f240c01341bb9d4202ec1918eb8836b1ffc21094b6835713cc27684f8827317ec2e34087817624f202bc29302721c8201ad1a70ca64642001c0350176000a01ac00304c62212001c6650006100c01a8401085e21c412f82911056055c1e7816b0c5201846b5403580061bf48e5828b00ae0a4c9a294731c16021a001c6fd23960a2c02b84030d1a0a4c2fa893d0ede0f5c6118e5504c6097c1488429207e356c0b193110912217c308801f268a0acc2008313035606d40018eb7204a3d6401a8fac800714f47dc8803227a000a0dacf991f7e3a8c1ac8fb68007473412590111ff6000c2b441ab9caa52dc319884312710596183830901e9047622c88d708861d8c5344057880606ac0da86fd052606ec014805702ca0344145811d10d106ee37e8403035606ec0da829301a20a441458555037e1a8c0d98881091324f409841bf880606fc068873488071824131840288ff0d5c33f89a6880702ec4c443fd96be11643a080f502462e2c7a4922919d90e6e37a839b12f61e1c40d9303190e29bc2318c7a86fb10cc422843c86bf18943248dbe85df4bcc31d91f704b50a86094852129750a362fd847284a7001493e422d87a63aa41168ef7010a1004218842d1fea3fc41e483d11fe617ec2b28fef1fda21b4150920a845b3fd412983d11fe602641e98ea901d63e7c1468fef085608b4132428d87a23fcc1e98ea90bf60264647847307923fb2129c3c907a20f4c04c8ea9191e3fcc7f680331fea159407585fb1f3e47b4239897f1fde099413b85cd155e0b8c01e400b80161e62116c2771dee10049b08c8f045a1e747f6422d8bf615942ca803300ce47b44bf822d279e10fc439422da62a1ddc3ef417f8246009a06ec42d0109016609c803f04be094a014c29100520a3c200805100b225441e983d5082e3c5c20188710c7614741318d6d09a2373c244405980b21bf4014828f00a20f4c1ea863b082e3c5c46584e904c6373c208405980520a3c20083d307aa36b2014c05902fe0374116802900c108b61038051029218a48bd88050d92244430040dd80b2081c0bf80dd051a0184116812681bb081c0bf8057051e0374992929d05da199c402854f08020a4c09c807707a600bc35c80b31e4d01661478401040e0144149837d00b20a2c06e929d253e46c42a8893705de337c1e983fd175e2dc202cc37d05160d7c02c8293052d0df61be828d00c245ec36483d525350df610382930946052490f917b06fa1b2443393fb07aa472a147c28f08fe))))) (q (q (q (ReplayFast.packedGroup 6 0xbc1e6924b00d20f348e885a70b4a0a442f280ad0a3a0fd4070800e815b079c43c8125015a4a941728ff0815b079c6cf870d07762cfa034c0dd079a492c049803d02ea05a405d80c7052200bc2f2802104c6012c38380ad17ea18e4013894d024a01a40d19042815b169c148851d07ea02b206ec0c7012600f4148802f0bca0084438893d0ede0a2c1eb8c230c5e056417c810104c6012c06e874f06aa03ec2de4101812600f41458c2305f21794010862f10e2031c148802f020233f40e480dc8203024c01e828b18460be41eb815902d21794010862f127a1dbc43880c7052200bc12f80dd0ee6030c97c817b0e9e071407dc44b04424d7a078d30307ba522206ec3ab024a03d44bb86d9129a11a45cf8bdb15c62f34100834906bd031e049803d052200bc2f2802101ba21c449e876f05160f5c611862f02d2056407880fb0192031c12f83ed0202079c22583330866088421a41018bca180443381f281f70be43b785e510e248ac21e818f18d620dc27486350c762ebc6b6867704ea25dc6e38f4b0aa625aa078c2631bd648ac21b844b0e9d03761e285a70bca008403d80dd0aae169c14885e501c31c342ff84b681bb169c00783cd0ae102b6007831105521c3203cc31104ba01e428f409387aa179403b8093079e1c1a049c5e501260f3c2284093879e24f403b8093004a00f40b5872901f60a2c3b785e510e20a4401780ad0c7615da056c16b005247440f38077015a377c0fa8335266e39b41b1854300c23f62056c16b09264eec72a8baf05be3d247ed88b51fca3f9c7f481e10c4e4102049c02501f60a2c49e85e510e201dc01e8291005e4a74992854f126e35b40b5802913ca199c0b88493043a0d8c1f282131b9e09948209128807b0f4c01e406993de0edc68a86251a2d00f62f2802f080a0a4421f80dd07920f448e892d110e218043b780cd03ce133c37382f901261a9c01e82e30af224dc6ef8265066e12ec2d484e9085602b4070842100d2074c08040e1a89e2c8c2f780730e6e09a41d182010d7e26ea034c8511e0a01a40e9873680d311a400880f100d23bc477d8ef31e0e08541b740ad8e7a249c68e8ac501de3c1a049c5e5004200bc20280dd0792474487d80e103ce0f4443885f5012602b41d783b108560fa42ae88cc815b52dc3ff8421002e0eac58c818f13c61d4c12e8632812700bc1e491d1099e0be41e880e103be079c2f288710042101406e829101ea024c1b98977015a278c7a0833708220e3c2ea8023002211a45ca40ad802e149c4a686d9204611a43128bda81270f441e485e5005e47440f681e7127a21c42028021075e0ec41f6842b07d60fa4056855d0252269445490228083132c6c386c8805f179401083070dfa024c0978701005e010402886c7024a3fc41728741026e0cc2049c093060e1bf4380802f0082014436385e500421884084810b066205c41164093860e1bf4380802f0082014436385e50042024c3108109021a042c9158331086a05c43fc835081270c1c37e8701005e010402885e5025e024ca7f8494825f01442934093860e1bf4380802f00a210fc5fa8093099617d4790909f216a00ec49981611b89024e028812480830144022804924560494293863b17ea347426590b6805f179401081630082097418387010dfa1b1c2f28021005e038409785e500420c1c36386fd0e02097401780e10126213a017c05110ba00bc0849436808301040248175051618ba183c5e501fe1802146c4e90b4e169417c80030dfa015c2e784370cd617f4444804b06ae2ebc10b81f50519018e27485a70bfa17fc2d282f9051637ac13184370cd60a34031922b023e18840fa83eb06aa164c154868b042d0a362ca86650009070605d816901fe0a441e883cd0b4e16940b581c1077614bc146855707de14d412f8436851b169c3188310838317f42ff888505220be444481c1093210cc21d81291bd60a340fa83eb096e003a146c59506fa001600286430a5d07064428521032b0a2c06482650f4e0702081c4370cd624d207fc16107a2058c0ba858700a2469c69f40a3a8961ae407f89b0806333946b789811ac5005e04283d100623c0c928808507a20f241e9801700623c14895801321f618ec74988510d1a028c3ff826504ee2e22069c6fd25361a6a051cefb0bf645541a68ba680630f4c018801707a20214928842101461e5436b84448147108400b863b0d1a17ec05180ef09b608b414887d50e360d1427740a38842005c1e992511d521e5422281931d2d005e31d86af2256005c042925101463c047708f05083a009c24e93751dfd028e1e980a3006300c475b40a38c761abc1e992510842009c05180ef1d663a5c24e861f1d61028e210863b0d561abc895801507920f44051901f200e17ec23984db1796403a051c421004e18ec35586a50d5e44ac00a83c907a2021492880a31796136c2fd8f57093a187c80c40a38842028c22281950b663d441468f4e81474a5427f84eb060d00c631d80310d5e1e5c810841f004d00c61e4900b01de44ac01880150206494411684e31906101c809807f01a6028a3cbd2511eb218ec3579021093a187c80d44e38c760f44928822d19061e54222841f20421aa42708bcb08ce138a3cac0430c75101e73481030f5210842038efc85873d547f182c31fe11e4613f85828c47) (ReplayFast.packedGroup 6 0x1af4033800304ea0e7c01d8f1700aa17d42d5854f0d1e4a74336405587f637fc047884a803f0f5402a80310b9a027c00183d11e2e11140ba85a70b4a1f6c2ca826505160a4405d852f066e007c10e87f50c860bb407f815107790156018808b00a9027e1488424811700a41e882dc80ab00c401480550113000c3008701084a0a2c611840901ed0156018802900831ab475086bc80630a2c14880030b26052401880632336014410381c303ee023c3bc860b07f6027c2a383b307ad00c601883f91342023c32740318522000c2e6826500620be4020835701f6104c2e486bd26721e1c40d8055010f19f48b59153010e04c202ac6f509d2053c14a87430c9219843168c39188616d2020c2910b26000c2e6826500620d8c61a8321054a0b9c04586bd0756088408e40318b9a000c132829105160fdc0f88089003e0b8c48080310a9e10a43538363036e0ee2018c28b07ee173400f82e312020a4400182650d5a0fec00a801d011e4a6438b887106c5007e1188daf045d000e00f83d504c6007c0188029005e00fc00180750522059c0ab876f0c0a047414580550c36044441c8147038a0d42018c16b003f0a44059802f003e02ec2ca82f90006026405e8041016a03fc0e083cd066e04d40f581ab09d210bc0be803105f207ac07d81a103c60b7c6638f330c9218944da90b91eb6207c250873f0fa24bd425f41a185f20d7c411841b0f121cfc0d0812300e506ae17c8595026a06ac0f5c0fb03d6086c280917d05bd07ae24b942b0e5906ae17c8595026a05f401880fb017650ec17c835f083630c4039417d891e05f42958d610dc2358a0bed17d0a021e3209ac76d08b21d9c22186290ec619246a394e71a8502d60648041803e098c059800300c602d429380411fe102f61e880b2816b13a409281ab03020412059c263003e02f4017829106220b543b7816301660be400185f50ab204d47a58ea91fe602d42b3874b0e622a9c7cf413591d62fa406485c929be18da05ec01f05220c443b7800304c602f41f0817104be0cbc9d182e3054102f6001801f0522098c18882d50ede058c05985f51e963aa47f985670e9602d47cf80f504c6058c12f8dd1065e1ecc01e40b5a94a37447fb80c703d63f1a059c0030c75017e1e4911d02e9016e1798730803f017c04280c900b602f400f829104be098c001802f035e02cc31d807a816725fc6b282b3014501ee07a82232046189420a84ec80bf37e402dc01f0522098c05d80ff10c20bcc03d401f803e0f4402d801f1d4e0a4412f82630006026402f876f026a10040648431085a492c05a828313624e8c0598441052502d609a843101921dbc32080b3800604a412a80b480bf0f2400f405b803e0f2400f83d11d4e0a4412f8263000602f4042876f080203242168283240e0ccc27289b10252190200fc28b04be098c0ba805b1bf217f42ff80bb253205f400f887f1b21016e02f80030c7601140ba8d5b05220a2c12f826300b6464470491a280b73f640ba80030bea153c2c5858f0166007400f805b07be05c45ce93a308ae0ffc19a849f060e3f9a19ac0030a4102ce022822f120a02cc3fe405f82ea0a2c12f82630006100420b805f232224dc2058fe91e9205f42558fda860f41244ba8fda82fb08242fa8fe71fd23f6c7d98fd90d2205f2179c99304250b960088b1485b7108416d42df99c64b7426641cb85be0f4c16f85750092014405d815d02c61dfc93b856100a6072c17942df8176058c0b083d724761dfa156cfe7073e00ec78b888b0a7e1a3a154c08f0ef100ee01d8ef484eb3f6c139c3d31d4d043609b810c84d303dc0ba421d8faa087465c4221811e21a210ec8c1005e1c52109cc2d0b76118c2368c29005e30ba0f1c4e7162a118c2368b11005e2c5a0adc5d304e5041e31d86fd0426056c0f181070c3215cc43842138c761bf410981750cf649441d885e70bca057436e4213a34e014c69f4205880210ac1e48cb301023ab20facc4b182a316405f8c5483e71c8433c83b706760402099c6f30265027e03b809e82bf158ca52412b82be04aa0d5c1ab0d7504be367812e83bb01443f1408983ba02220f6c0510b7d0786028888c83bf08f447f41c5886a149a0d1c4210e390656028838c82f7248c881412d868604b20afc15f0a6104be2c484a2821b34c475340d180a216f2031c3d500c501ae145805480c7014403585ff0bfa00bc1e88311029202ec103828b021a2ebc0a780c9005e053c10380510bfa17fc145810d01a20f341e880df00c610f2086c80d0eee21fa06fc20700a2065461f406b879a160c9688311029201ac064840e80d701441e887490b060f34103806b0a220cac1ca88e680d70f342c192d105f6357c1e880bb040e0144035864f036e202c08182ac80d7037c035840e82171c9401785b082130a2c07440fb87b603ea080c7090ab503ee102862306790386285846d19a103766348929125a2bf43268c2081ab52b427940c7845a3faa056c3cf25a1024e306863e80f702ec01780ff1b9e1cc203cc3d50b0900d601a82f480d34b44315403d96b22d9c5b68b610ba22d6a017c03d012601e4034817505f200ba03cc0dd0b4e16940638093007a0a442f280210dfa157c14580d10a5e1a6c05d921101aa01e40ba402f805e01a606e85a70bca008403d402f812600f40ba80dd018e)) (q (ReplayFast.packedGroup 6 0x3e00880170006003c21e84370a4213641f8802f00aa00a4035884a80ab004400b8003001e10f400284370a4213641f8802f02d6193c1eb805d021100a60028df8801f00a402a8011002e003c290842b09090156014822d001e13a4008802f0146512c35c83b71b1d00a6008800f1876004400b800f0a4210ac1b1849308e1003e31d828b001e057400b800f0762004401786dc801f0f4c007802f035e004403d800f05f200140088d6511360c341858212801f015400b800307a6003c02b8065002200a4160822d04ba36ca014c003002204a48118f011d6603bc31487370c1200a2032c0050ede004424982e3240e06c46b240578292001449e801105ee0a840478493262901561cf805500ce164c13a4055800a0044001859304e63d24007832d1aca3fa4077889b09521912007c011005e01ec22c400587aa0f4407f805700aa003c00b8011000610dc21e83f30a42012c18d80050176221400b8003087a0a441e681690519015e02a800f002e000c1f7885480ab155c00285a50b4e01541dd85ff0bfa1a042c940558aae001414885a7005e01541ff801d05164a642ff85fd096e1c3202ac005002e004400184390a42015c2c986510a5d00161e88004807b04dc6f040058b2a004400b802f000610dc21e829107aa01e407f80bb240e00f4002851509a20152002c29107aa01e400b80ff0176481c01e85fd0bfe000c21e84e90b2a004401785211112015c6c88004807b17f42ff8017000610f421b85a50b4e004401781af007a019429093cf00ae22142978681066e0bb434380db1112117206dc02f035e004438280d101b60b7c91a852c81b700bc186848f09a615548c3830881a303d438785a080cb0eec1f7868080ab364409a403d805e24fc36a84630379004600b840100220a3c06d83b10006077415181190856097430940118522000c0178011007a471447d92f300a900f60088051002e000c106863a8023081c028801701ca036c1d8800300220e4439a8259065649040e4816b07920194274859305c61ecc039803d04260a545f4822c80230d8406886951e6650fc00840d18516164c0a48361066e0be401780df0216110c3b683790f0e1e0c3c2881b0eb6204406884e9076e500c6aa40d1802e000c1cb802f0886014406d83b101a216a40b583c900ca087c92f809f1a520b3c68f40df802e0144001802f01be10e447d81150bd5037e00b835506c20cdc17c84e90a2e03cc1bc83b701be1e249ff87811ace32c441d8d6281e700bc008849705be123c45e88f7032e19241e5830881bf005c28b84e905f20edc1828c65096235bc0118d6281b7037c06d80e58522018a06fc01701b6000c21b802f087a145c6fe80e507ae081c0ac866b1c9200340d680de81cb005c00180db086e00bc103807502560554335810881b7005c0178401051e05d4263801708020a3c16e40bd890e005a05ac6ef205102ce001828b1552099204fc39724be348a047c3631239022629082b880ab079c0f28017000606040db8738805314a4266832308f6073200fc0030bea1ffca5b863316320b6c74b4017803e000c0448f27011e015400b8735005202240018e07013d01561e4802902d60e0419b8089011e0be400f800324961af438c86b70826015437a897b043e1e1c3c1881b0eb602f405980b505161d0c079930324be14ea05ec02905f2104c4bd87830eb61e1c40d86f50ba6179c0798d9d24be14cc52884fc8167023c438809f803e149c092809e811300a4148821d05f2000c04484ff016a00a4148821d05f2022405984fe811300bc0448412816706fc2224089805e02241638d08811300a4148821d04020be499c802f011251bc30e80bd0936036c22280b302fe30e206dc08900520a4410e82f9003e000c2c882af016a1e0c3ba8d0d19324e8461c40bd80520a4410e82f928de189401340898522087404486fb0dea3452044c28b00520a4410e836505f2000c2fa8089040e01440178f41016a13fc5d689ab1a2a2fe46798c99040214942ef87830eb6036c92f822518720ce47a583610936189c34c821114ee159426a40b580a20edc27483b90eae0b42044c089088a02cc68a8c39016a0f047ad40b582c600a2059c0290522087404782f9076e4fbc274802f11e2126a044c0290522087417c80fb06fe1e2439f8163016602247a540b3888a00a4148821d05f211842658345077e11fa044c0290522187422280fb043a0be400f91c5016a079c05e8357250602cc3858088817b00a48e2816902d60a4410e808f05f2007c1b186fd0d4a49a40e88173076e52ec5d640b58052471419b829102b205a422280fb003e193c0b7819d01660d8c352817309be20e49ba40b386ae4a0c27d408f87a2023a04fc00301c9023e00f80031e4e00a42ca82f9005e1af4209814f0522018c2e487ab120613fc47187428117345427f80231a11022668b82ff1a1900a6148808b005203ec001801f011203dc3d5821d005e109420993390f121fac033827502c23d240a78745095613fca37874281170224017842504d203dc017801f2476053c1eb85a70b4a380405d80ff0546364444f85ff0bfa0e4c2ec891b04ba2432044c02f003e000c2128920803f00bc00f4055800606d2020c0030bea0ab47f2403180063bd200fc01f00620154020808880ab007c018809f0516) (ReplayFast.packedGroup 6 0x86308863d0aea11241b880210b1a112c49d86f8827b1abc3548191231202ec04a826525e6096c13b8287027a057c0464191a5e61abc4dc918303c2147a001c0030395037600180dc8203000c080417f80061e420bec00303e501a6001806882eb000c0fe417380060b5a0aac0030ef9053e001836c829b000c121407d800601f20a3c00304d902a600180a8827b000c282413580061ba208bc003022d04be001812e8263000c3b8412b80061d42092c0030dbd0466001824c822b000ca20410b80061c82084c0030e29041e001871281db000c07640918006024207fc0030dc903de001869c81e7000c37140e580061a4a06fc0030d69036e001868881b3000c20740d380061a1205ec00310c502d600186788167000c17d40a3800611f2046c0030119027e001862a813b000c6af409780063252047c00318f1021e001825280f7000c178407980061c0a036c00315f901ae0018c2080cf000c5f340658006141a02fc00309f101760018b1680b7000c62b40578006339a02ac00318c101360018ce08083000c26e403d80062fb201dc00318d100e60018c0c8063000c577402f8006336a016c00317f500a60018ce8803f000c62d401d8006160a00bcb0b0dfe0c3c366401180061a0a007c5af0ada457440e400d800630842e3846d183d001600180a90b4211b45e64003805a0be401d800f000a0a4437e8871002203ec3b7802f001a00a400180d310be12242f088f10e6a02f43b584e9066e0ddc3c480310f020edc01c8c55183e20ec62c4003801a00a40078291005a001400b86fd10e20be42f185d3002203ec94d8003005e007400f83af008210e4358823908fe25b430e8337010e0ddc10f87830eb601343b68397021600f404f404d8082003c002801705221bf4438847f005a0074001843912da021c10f8239066e007c1d785e30d621874006802905f2174c94d8011005e01340918039083627cc5758d9d09810136008800f0522005c07d8005001a00a401682f910e2010411c833706ee1e1c40d86fd003a007c1d785e30d621874017872b00e6240c37a930318a9010600e801f001a00a40078005002e0a44438802d05f2174c2748515076e00c401c873700e6315462c86f528de0d9c30e876b183d00e60068029002200bc091841b09c2008c5a14031801a00a400b8005005a0be427483b70006003c14886fd10e24a6c28a803b0ba6004407d802f0ece1db439283970cee35241a286f5019e36740bb8c2506f603bc10240298522004401781e30886048c109401f801e1bf40028017000610f428a8864801b007c0078291005a001437e88710076178c94d893d085200bc00180290912178408783d7285a09940b4801d13660032014c01f0c3a0a44016803105f20044017803908b203d401481e3173e15a42818190805300b417c803b0522004407d93810c923a5c2d080ef005100e60078291000a00c4001876f002200bc01c89a704ca3d2c27482470082013422183450ecd013601d8005001e21c411983d7073e0a4437e929b043e007c30e802d05f2174c008802f096a1f043e487c50eb61e2c3f4826f009a106c16f890301b1013601682f90022003c14880fb000a1bf494d93390a722fca020c00f0522001437e929b052e007449e8429000600e4132825b06261dbc4d384e9005a23e401780b3007621c400f823306e2180c018859305aa084c039829500a900e600b800f052217d4200868d005a00c47ac853d10121f843db801f0c3a0be400880fb005e0cdc8e28f5500721c94109872b00e636fc481864918a900e6016800f0522001400b86fd10e24a6c0b485e300220d5c45384c3066e087c00f861d05f2174c346802f080200e4221876d072e144c01ecd9d13e6142201cc0170006003c00f802d238a10e41ec83370522001437e88712536178c353864f02de08cc10f861d05f2174c008802f0072106c16f89030a5a36746074039807600141eb839f005a0be4008829101f600e41bb87870ed20b4a01cc017000a003c43885d300220a4407d86fd253600bc20085f503c6123c9e0847708de2fcc412875d0ec21f143d791b3096612e4223401f801e00b400286fd10e200c401d85e32536004439a80bd0ed63d6c12e8039003e1a9c45381db0c9d00e601784590e6218b407a403182c600b601d8005002e003c14886fd10e2178c94d893d0852000c0178c2307620ebc17e803100c206bc0a6803d22f6481c2498289054e43ec1198e5b11e210ac02086ed02ca02d401c82df05c22c6432d802d03463d42020c291005e016c0184039805e0a4401881af0022059409181e28063005c002800f10e2178c49e842900761bf494d8c23075e0bf4008802f006217843078107029a0864750873101ea481c04e81b91cb60ff2018c005002e003c14886fd00764a6c611839f04ea21c4001868d002210044788735085609740208297046601348d38031007203bc036813d1fce3f747dc871e8083001400b800f0dfa1cd412e803b2536308c478842b075e0ec449e84290802000c04b805f1ad500ee002805702d6005c007806704ea327c43889510d1a100400185f500760ea43c99159008214f43364057800a003c438816b12a20a443e6400f8522003a02ac017080217d474b8f59005203bc23b87b10f721d94397829f100e3d92014c0031dc1))) (q (q (ReplayFast.packedGroup 6 0x10e1cf85cb0b6a13ac07f80d30086041c3a287e90fca1f143e9805907b201d40418337080a16e4a58847b0c3a12b203ac7450fd21f14275807f00ea064c257847b0b7101d63a287e70e761f943e981ff02ee13ac21f819d024202942dc872708f645046ca400b8122003403a800b0b8a03246fe400b801601d400685cb00a20912005c07707b201d40c7800d0022100c2da85cb01fe02442ee85db0de202046fe863b0b8a19bc9ff80890bf617dc2e185c10016397c79789150c8e029a005c11b03de002c8db40898cde13ac8698697094220bc3c084c8810301d4064809080ef01d43fb809080eb00342e585b50022100c27580ff01a6041c3a281ff0fd21f943e7875b0fa601641ec84550a96175c2dc864908f6214c25f83b503aa11440ad808104e1016689a85b8802300342da85cb01a6024437883e9002210cc28b8515020e17141f187450fd21f9c40d88110b72121419b80588023034c04883e918be17b42da839f07620ebc0c484c50cae063418f810709d211e42e2874527fe1fa43e284ac801b1bc4236809101a600341f485ed18be312c008839f07620ebc0c48657031a0c7c274847918ca4ffc2028c550c0e12b418a87c10da21f2c3dd40118122034c62583e9086e10cc04c84e90a2e14540838c6503f64ffc0968c1f08e21214249826112010036232846d0122034c62c8c55001a0804625801106ea11ac03a810709ee44d441d83d9105211545f29267132634b203acc4b06ea3164103805101920ac47a08c6509ea2fa49ff8616802311ec32487d70fb21f743e7875f0f1612fc05f948901ca07541da899325a208a41668be4801b084c2368c5518b202443788c4b08f6004430e93ff18ca1bfc05c8b0b020e003427b83670ba6175c2fb85f911122f940b990ec8023084c004846d1896084c62a864918b21bc408384f700ea319403b801110760d9c3eb85f9278d00462368c5518b2312c23d8213183e0d4c585848d017643b42ce801080ef11b462c8c551896041c03a8c650c921bc42fd85f70cba120440f8c1f0fa2073c0fa407589ee1924378868d079618ec29094e51d1e08fa02cc6490d3e4ffc2fd865c809f0a140a3403f844e013c45c4025804a01dc131803f0192059c03a8161023a05ac1e783d5015a007404a838b0d8e1b2c02c8451085e0fa40448129114e24dc7f180cb203d01de0b5803f07a60094056801d29ba00249154025826218740b3807502c204740b5803f07a60f54051807b00ee4dd42498a710222009461a80e904fa0a1c286823b243e042c0aa84a707360e6428b817c80ef028c098816700ea01dc0b0816b007e0f4c910814101460324131814b02aa03e20a5d4dd07161b1c0e24141886e10f4011863a826305840b5803f07a604c421b843d010a2ebc051413184c6373c069411d813e05ac01f83d3015a01dc03a811d0262096404a922a8263007409894dd24550476131816700ea055c03b8161015a0f3c01f816b003a02540ca838b04461b2c228842f05860042080cfa31f5a45547d540df823a1a3a05bc56f025d00fe05b808d02d600fc0b0807700ea059c043802701b202b4048830b1e92048c22281310a2102de046816b007e0f4c78b80870616024201fc03f02ae059c38880d9001202b400e408589a24db424885571601011e0428431075e098c0a580b702020e2402380b5045a05c406f8141047209220b8c34b01a5011e0238085086210b4131825f075e052c1e483d107a610040e385ed09161b444f386d3047204a415594bb1b862bc40084101808e0214218842d04c6097c1d7814b016e0f242008101038e17b424586d10da608e40bf8129055605c2080c2f9010a028c05a810b120605e40a0891f2446040419d822c82f302d406f83490459057e10a8fc0816f021413183c907a20f4c0d183af0296097c21880b7028208e40e380a3016a042c00181a10a0608b419d8101240e4c3a05bc3af0296097c2168401086202dc05a80df02be042c1a490a9214e3aa40cc8ff2816f0ebc0a580b704be10b42008431008e071c2f6848b0da21b0c62f86d302520aac0bc823502e305c46e141a3810a0ebc0a5826307920f441e9842d086253740d181c708a61b2c18041a3813e35940afc15f014506866b2809e832f099c00e415f816a143c06f411d8a7e21aa087c123016901860548ae308da15ea002c0f5015202ec30e863b238a043c1b0921f00c20e941ae80ed01b60014236850313e6139a030c35d00c1044e1ae863a81db2e7c5e6946f09e50346308831126621a84a268b0302260e241948e3b0eee113c2c640078b5a2f8c003915e812f4b4400e40238176006e00d851b0a2a1a8c35486af0c3a057c076842f09d209941ca828704f6093c01181bb294a52dc17c8163042e025c4df85fb076e3854109402381b603d400280a903d2034401182c481db006c08e842f0d461aa435780ed0b0216341329361039e00720c8ceb50bf63ada0afc3cf023904f6a6a807c823b008400d842f0a2a1abc13293cf25a202560b3816b23e60072010c01b08560f5a00dc6a90d5e06448c480bb00424cec00d83d70d521abc0c8802125e6463c13584d9089646242f9864f01220e9c206402183221364357813d23ee184435486a30176025413292f307f6008408e819100a6136432a884b089a12f208ec2a50239) (ReplayFast.packedGroup 6 0xdac00087f30ebe209c8dd91df048e4e8c6dc40078012001437f835d29ba03d417c830f0016001c5be84f315c607ec00c8bd10cfa1d648de8bc5004614540ec8bad186a028416c8b8c803303d408c835d178a05dc26184f303f6033c5be864b11be236c00580a90bae0dac31694d302461dec5c68b0b1ad2091c8dd845f0eba1d843af813b027e206c39f86c50cbe066c33986750b32165c04d4007a9ba0c3c17c811901ea0d7437f80050152175c004836b00be15ec2bf81ff0c96001c29c87e90fca206c3f986690d661874893400789d213c40264005800a001c02084690071001e002800708d61502003c467000b00140b1801d000a002c1c4838105f2002400d8397003218ec01881231e960cfc01683530cfe008c003891f25b60cc405e81e71689001e00e8005003218ec00d82f900160e5c00480310702048c7a5833f005a19fc0b5820f07120c3c41a8029000e008408a88c4805b2fac016803c8043061c1988deb03ce060c3a083c30905001e1cb801d000a002c00d8009003218ec018812302d6083c1c4830f106a1a34022838126620344a268b0306a600843bb94b71e9a10fc0038f5080330e5c022801d000a002c1c4830f0702002401480490f660ad48b785eb07920ebc00c85b6809300141cb801d061e0e0401d4045803a0014187838107a202ec0b183970077002c3d9916f175d001600280bb003a083c01a8003008600940b680b32585001601d8003003a083c00d8025240e0012018c0310a9a11b4576403b803a00d60018025063100b61b48bee80531514016846d17f1006e5aa805f0b3d005603e8d5508da148a009cd53027a02ac63f4005908e3a82001c01b0026079c0018051234e1ff400a8005005210dc225803b010a135c72482871166396c03c4029800a004c0018051234e05740b18263008a204c036814b08ea18ec35188b30039006e00981e7000601448d387fd02c60054002800b03da149ca6e80fb003621f479392df0926009c10e814d010e4404324862d0481006e2259351078d004e0ae816300a2000c27480150016213c45b816f0026149c28f8dd929ba062c07d87ab1e4e009c10e8461237e48d439d87850269004e001815d00a222dc4278561002a00141e6843709b2148400d807302ba014445b884f0ac20afc0a98163001609940bd832708b6019c9f6865304ee1524009400380a20054005800304c649b45fa84450052009c19b8113043a48d40454029802a000c1318bf524da002c0b18027010e18b47f4830b0119000e028801502c6000c21e8bf5004e002c0a680870c9218b4046830b0052537410e80fb270100a631d80b6800701440ae87fd02c6001445b838500da168c2258002802b0f240024013802600540d48236800b058c0b08005005200d402891a70ffa05740a9800b07ae165405d80b3013a01b48fc84370206135c1ff884f1cb603a4143828101f6003403c81650536190c552807a806b014496883d7003a02eca6e806d245500a60b0800507ae00d40b081630016021c01494dd011a092c09740298052036201ac00500a2469c3fe815d00ba012401a80690b0e4a64014809d024e24d406c407386ae1454830406982c200141eb405d82c600140b083e700d901260028051234e05841328e6307ad001602887fd02c6011c1d0805d03ce001413e804900aa0bbc132404980ba001413e8035003900161d0804700920f441cf816102c60144005811b000a0434750825701ea0464034806101b603bc00e86590c5a0354a6e89610f8500161d0816300ba079c0b0800b0c764bcc0dc8c75008e0f44750800504c901b61318045026e015201ac051234e0a1c01a822e80cf0bd4631406584fe231202ec05102ba22ea02bc2771d4100d60a4830f050e0d3c01a404d83ae519a017c0ef032100ae0068165001500a61e68096801b019c0158065009a015c101800d00ba002c185807d0a0618b4099802e801b00ac02b800b009a042403e806504060adc01493f10fd2206c033830b001a00ba015c06700e611b408484cd0b3a01b4005850b133218b427386630192206440882b7094a086c0fc80511e8215543388341005501b6039846d099a01b4033407380ce338c03682e519c6023c033859d003a33644da810b09a611ac10e8cd9251233742f8881701c211ec3e587d3291244d41da83d908a101b6185800a80cf019c5cf406b8302146408240678ad2017e23680a880b70e5400e40598712082a02ad1030015010e0a8800a8077112c154401f9b9e002a006c6492145002e005800c80231fa43e7919f076a114c22880cd0da6050a006c07d00e60244006801100da002402882070192084c1588f41007617440354011831e003402180d30122017c02d8055003e0fa424280dd0022145461e405580e6192403e800d0e8a1f943e9875b0fd21f3c281805f08c603fc0698383107644d423d86c107b220a425f845503aa09c4033404380e6003402c82130df60cdc02f82bb00aa0d8403680430019015602c8337001a017c101803b00ea1e243f5805480eb045c109405980be00341a7835d06b60372021c7eb008501569f8807c80871d1403e401187d2305c2e78515272606149ba400d80aa002e039800d0b6a172c008840309d6002c1cf80430b8a19bc9ff85b90c9211ec1e584ad0d2e1f1c2fd881f0db5)) (q (ReplayFast.packedGroup 5 0xf5c01383b50042021c0a694b70ffe529c047862d278a03c2016c01d062209f4115871680370f2404b80d880234fd4562944f0162011a007c0110036002c0078263001a0074133825f005a0a141a280b48037006c008c3870702002c001800f061e00bc008863b0c2203441b8402f8702000c01c40118082004200dc00b001e000c0188035009643ec00d815902d200bc08f8021006e010400e8311009e0b9c13c8732804339540104035a1f63a5c7a18f591eae3b847a681df1c0900c6005800321f6006c00783c9045a00c448f874d0082273c1818035008f17eca5a80710afa1c8c4008100806b251481440318016000c00d800f0f6615d4979870c804300c401a401b8042002c12e8299066e003c17c800d009e006c3c38769008b0b2c017c10f014500a60e98e83289e228c0148e050d1a1e3c1b1913d272d00a602281d280430564010800f003a0c4412e839d00520f5a010c00f001609740108003016200bc05440459d06513c451842728bd0106a5289cf063a27a411e82c91e8500e60088037a94a385466782bd007100b6a5280c71d5200dc016400f8016003c0018041070201143d9838902d218ec351830f00ca20d2020c17f003a0c4413e82e305d60ba4020817b097a18ea020c16910b2053c192400f8016000c0078381008a01043d94045856a09f413f805880830c3c1c383810c2a18ec02987471ad208e44c78876801f002c18882eb05c60074115827704fa00340bf800302d2193c01e8209008a1ecc70a89fb0c76067c3469223244201047f88ff51f6a108c00740458412098c025874103120d8c14e86350d1a513c5fa88a31d062ebc007403d86220b8c00e827704ce000c023805b0042074ca27803d1589010619c8345024900f68ea88a280733a5c11e8f42806339549858031007200f201fc00d01ea0edc076403d9e063ad40d38faa806b3c1475b80351f5900e62fd80de806b069c80140319d563e8480080eb1df100be87d83c9032200d47828f5902be3f047ea900b005e00c201ac5fb1e063ad47df94b500dd00c607e80d68047008c00e402d9fe63aa401f8f9e804315d41c0801d02b20082014d1d701c602ba010c3110c761aac04988af0041008e133803e8043253c188401b86ee4ec40ba4019850e0012008c2870001001e00e8001801201840038035000200140ff80a90dee175c004836b01ea017c27682510afe119c325859b0a721f943ad890f0fe61544337834f06b24e8c12393b90a6e0fa400885a08003001401a8b7d09e602a45ed800908d62eb400589b7137a0d3c07a80010cde2f443ef81d907d2027a000c64b01522f6c37584f30bae) (q (ReplayFast.packedGroup 4 0x974131856b00350016001800500160c3c0028381000202ec00c82f907a200ec0048011000e04ac03e80f7002a2dbca028012800b00041ea80030002018c005800101760f4400283cd0f66124c0cb8baf0046028a002c337001603ec000800d01760be41e8819704ba098c072820900521e1c14c8dd10ed2001402240018006009400b8019001e083c9038abf0002009c750400184ce0002003c267000d00161ce8004804f099c4234023a5a2001200ec24f0009005e0158017001e00947f28fe700463f6c12f8d7302723eca00bc01d04ce003c00b802501823f947f3802304be0c5c7d98fdf034a203a011c00f1fca00740128ea7002e09941ca8ef500ae3e740198022802f009400b402182ca003200dc00d003a05941338fe71f663bd478b8fdb1cde1d541d6401784ba098c005801d001e099c00681651d4e3f9c7d991d51de90046a5880170f65003e01280110012003a008c0110016003c00d80c904c6008431d92f3036601ac538918301b2051462f87728043000c13180410119006e061802c8023002c00190fb001e056400d82b10c760044062802d087a008402089e9003a06dc07380f28023002c00190fb079200f43a680110926025c00182f9014603cc2f489e9007d006e007800b000643ec0c782f90036012c01680352616) (ReplayFast.packedGroup 2 0x41ea80010176000c00280010166001c1078319099e25240214007804a00140038001001600240038005000202ec02a83d1001a008405981971fce3f647ed93ed068e35cc20c801d1b06457a004c0bb003d001e0058001000a0f440108fe70176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31563 : (runProg 6 (evenMask 217) (s31563,get4 s31563 0) p31563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R (R Z7254 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z4716 u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R (R Z5488 u106 106) u107 107),Z1924,Z1924⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6199 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4042 u124 124),Z7656,(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),(R Z4852 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2095,(R Z5635 u106 106),Z2095,Z2095⟩,⟨(R u127 Z3162 127),Z6663,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4356 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1399,(R Z5114 u90 90),Z1399,Z1399⟩,⟨Z2360,(R Z5799 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3299 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4532 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1643 88),(R (R Z5245 u84 84) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2621 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7135 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u65 Z26 65)⟩,⟨Z922,(R Z4762 u107 107),Z922,Z922⟩,⟨(R u40 Z1940 40),(R Z5529 u90 90),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2968,(R (R Z6230 u18 18) u82 82),Z2968,Z2968⟩⟩,⟨⟨Z262,(R Z4162 u106 106),Z7694,Z262⟩,⟨Z1259,(R Z4877 u107 107),Z1259,Z1259⟩,⟨Z2145,(R Z5683 u112 112),Z2145,Z2145⟩,⟨Z3203,(R (R Z6748 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z477,(R Z4402 u90 90),Z477,Z477⟩,⟨Z1479,(R Z5159 u107 107),Z1479,Z1479⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5818 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4596 u106 106),Z696,Z696⟩,⟨Z1729,(R Z5265 u84 84),Z1729,Z1729⟩,⟨(R Z2670 u36 36),Z6031,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3647,(R (R Z7178 u18 18) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3906 u84 84),Z7387,(R u65 Z63 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4780 u84 84) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z5559 u90 90) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6472,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4204 u84 84),Z7747,(R u86 Z289 86)⟩,⟨Z1298,(R Z4896 u124 124),Z1298,Z1298⟩,⟨(R Z2214 u44 44),(R Z5725 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3238 63),Z6814,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4442 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1507,(R Z5177 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2518 49),(R (R Z5838 u106 106) u107 107),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R Z7036 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z718,(R Z4634 u112 112),Z718,Z718⟩,⟨(R u100 Z1797 100),(R (R (R Z5292 u84 84) u106 106) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2755,(R (R Z6103 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3707,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,Z7622,(R u65 Z129 65)⟩,⟨(R u86 Z1110 86),(R (R Z4820 u90 90) u107 107),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u40 Z2038 40),(R (R Z5581 u90 90) u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3094 u44 44),Z6568,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4240 u84 84) u112 112),(R Z7813 u118 118),(R u79 Z341 79)⟩,⟨Z1366,(R Z5068 u84 84),Z1366,Z1366⟩,⟨Z2343,(R Z5747 u112 112),Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4492 u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u86 Z1546 86),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,Z7067,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4668 u106 106) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1891,(R (R Z5312 u84 84) u124 124),Z1891,Z1891⟩,⟨(R u127 Z2834 127),(R (R Z6172 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3747,(R (R Z7232 u18 18) u82 82),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R (R Z7262 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4724 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1928 40),(R (R Z5492 u106 106) u124 124),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2932 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u84 84),Z7666,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4856,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,(R (R Z5648 u112 112) u124 124),Z2108,Z2108⟩,⟨(R u127 Z3166 127),Z6691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4366,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,Z5135,Z1407,Z1407⟩,⟨Z2364,(R (R Z5803 u107 107) u112 112),Z2364,Z2364⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),(R Z4538 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),(R (R Z5251 u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2632 113),Z5991,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7146,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u65 Z30 65)⟩,⟨Z941,(R Z4766 u124 124),Z941,Z941⟩,⟨Z1944,(R Z5534 u90 90),Z1944,Z1944⟩,⟨Z2979,Z6248,Z2979,Z2979⟩⟩,⟨⟨(R Z272 u22 22),Z4172,Z7708,(R Z272 u22 22)⟩,⟨Z1277,(R Z4881 u124 124),Z1277,Z1277⟩,⟨Z2155,(R Z5692 u106 106),Z2155,Z2155⟩,⟨Z3215,(R (R Z6753 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z481 u12 12),(R Z4409 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1491,(R Z5163 u124 124),Z1491,Z1491⟩,⟨Z2401,(R Z5822 u106 106),Z2401,Z2401⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩,⟨⟨Z704,(R Z4606 u112 112),Z704,Z704⟩,⟨(R Z1735 u36 36),(R (R Z5278 u84 84) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6054,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3663,(R (R Z7184 u18 18) u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,Z7426,(R u65 Z70 65)⟩,⟨Z1037,(R Z4799 u90 90),Z1037,Z1037⟩,⟨Z2015,(R (R Z5567 u90 90) u106 106),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z6527 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4212 u84 84),Z7758,(R u86 Z293 86)⟩,⟨Z1307,(R Z4900 u112 112),Z1307,Z1307⟩,⟨Z2316,Z5729,Z2316,Z2316⟩,⟨(R u127 Z3249 127),Z6825,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4456 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,(R Z5187 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R Z7041 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z722,Z4640,Z722,Z722⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2775 u22 22),Z6132,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3715,(R (R Z7217 u18 18) u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z147,Z4016,Z7634,Z147⟩,⟨Z1141,(R (R Z4824 u90 90) u124 124),Z1141,Z1141⟩,⟨(R u40 Z2045 40),(R Z5585 u90 90),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3124,Z6587,Z3124,Z3124⟩⟩,⟨⟨Z349,(R Z4314 u90 90),(R Z7838 u118 118),Z349⟩,⟨Z1375,(R Z5072 u84 84),Z1375,Z1375⟩,⟨Z2348,Z5751,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z6895,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4500 u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5232 u84 84) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z5867,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3566,(R Z7105 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4678 u107 107) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R (R Z5429 u90 90) u124 124),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R Z6182 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R (R Z7237 u18 18) u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R (R Z7269 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z811,(R Z4751 u84 84),Z811,Z811⟩,⟨Z1932,(R Z5509 u90 90),Z1932,Z1932⟩,⟨(R u113 Z2947 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R Z7683 u118 118),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4869 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5658,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3195,(R Z6703 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R Z4376 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5140,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2368,Z5810,Z2368,Z2368⟩,⟨Z3324,Z6972,Z3324,Z3324⟩⟩,⟨⟨Z686,Z4544,Z686,Z686⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5256 u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6007,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,Z7162,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7332,Z35⟩,⟨(R Z965 u84 84),(R Z4771 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1968,(R (R Z5540 u90 90) u124 124),Z1968,Z1968⟩,⟨Z2984,Z6311,Z2984,Z2984⟩⟩,⟨⟨Z277,Z4180,Z7722,Z277⟩,⟨(R Z1285 u90 90),(R (R Z4885 u106 106) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2159 u44 44),(R Z5704 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z6758 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4416 u90 90) u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1496,(R Z5168 u112 112),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,Z7012,Z3397,Z3397⟩⟩,⟨⟨Z709,Z4612,Z709,Z709⟩,⟨(R u100 Z1751 100),(R (R Z5283 u84 84) u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2717 49),Z6072,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3689,(R (R Z7189 u18 18) u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3980,Z7441,(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),Z4808,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R (R Z5571 u90 90) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4226 u84 84) u106 106),Z7767,(R u15 Z309 15)⟩,⟨(R Z1312 u18 18),(R (R Z5059 u84 84) u90 90),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2326,(R (R Z5734 u106 106) u112 112),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z6833,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4470,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1529,(R Z5213 u84 84),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R (R Z7045 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),Z4648,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5303 u84 84) u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2779 u22 22),Z6140,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3722,(R (R Z7223 u18 18) u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4024 u106 106),Z7640,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),Z4833,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5601 u106 106),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u63 Z3128 63),Z6608,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4326,Z7850,(R Z374 u24 24)⟩,⟨Z1389,(R Z5103 u90 90),Z1389,Z1389⟩,⟨Z2352,Z5791,Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4512,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5236 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5872 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3578,Z7114,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R Z4694 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R Z5457 u106 106),Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R (R Z6187 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,(R (R Z7244 u18 18) u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7280 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4757,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1936 40),(R Z5521 u90 90),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2956 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4154,(R Z7687 u118 118),Z247⟩,⟨Z1235,Z4873,Z1235,Z1235⟩,⟨Z2141,(R Z5676 u112 112),Z2141,Z2141⟩,⟨Z3199,Z6738,Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4390 u90 90),Z455,Z455⟩,⟨Z1464,(R Z5146 u124 124),Z1464,Z1464⟩,⟨Z2384,(R Z5814 u124 124),Z2384,Z2384⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨Z692,Z4552,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,Z6019,Z2658,Z2658⟩,⟨Z3641,(R (R Z7173 u18 18) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7350,(R u1 Z40 1)⟩,⟨Z978,(R Z4776 u84 84),Z978,Z978⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5555 u90 90) u112 112),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6450,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z284,(R Z4194 u84 84),Z7740,Z284⟩,⟨Z1291,(R (R Z4890 u107 107) u112 112),Z1291,Z1291⟩,⟨Z2204,(R Z5721 u112 112),Z2204,Z2204⟩,⟨(R Z3229 u118 118),(R (R Z6763 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨Z1501,(R Z5173 u106 106),Z1501,Z1501⟩,⟨(R Z2477 u44 44),(R (R Z5833 u112 112) u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,(R Z7025 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z714,(R Z4621 u106 106),Z714,Z714⟩,⟨(R Z1786 u36 36),(R (R Z5288 u84 84) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6095 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3696,(R (R Z7194 u18 18) u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u90 90),Z7577,(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),(R Z4815 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R (R Z5577 u90 90) u112 112),Z2029,Z2029⟩,⟨Z3082,Z6559,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z331 79),(R Z4234 u84 84),Z7793,(R u79 Z331 79)⟩,⟨Z1355,(R Z5064 u84 84),Z1355,Z1355⟩,⟨Z2330,(R (R Z5739 u107 107) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6859,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4482,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1536,(R (R Z5223 u84 84) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z5851 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4658 u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6163 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3738,(R (R Z7227 u18 18) u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4034 u112 112),Z7646,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1158 88),(R Z4845 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R Z5623 u124 124),Z2083,Z2083⟩,⟨(R u127 Z3151 127),(R Z6624 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4344 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R (R Z5108 u90 90) u106 106),Z1394,Z1394⟩,⟨Z2356,Z5795,Z2356,Z2356⟩,⟨(R u63 Z3273 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4524,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R (R Z5241 u84 84) u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z5947 u118 118),Z2594,Z2594⟩,⟨Z3593,Z7129,Z3593,Z3593⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨Z1919,(R Z5477 u112 112),Z1919,Z1919⟩,⟨(R u40 Z2865 40),(R (R Z6192 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3774,(R (R Z7248 u18 18) u82 82),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R Z4718 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1925 40),(R Z5489 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2912,(R (R Z6200 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z218,(R Z4044 u124 124),Z7659,Z218⟩,⟨Z1174,(R Z4853 u107 107),Z1174,Z1174⟩,⟨Z2096,(R (R Z5636 u106 106) u124 124),Z2096,Z2096⟩,⟨(R u127 Z3163 127),(R Z6667 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4358,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨Z2361,(R (R Z5800 u106 106) u124 124),Z2361,Z2361⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z6914 u18 18) u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,(R Z5246 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2622 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,Z7136,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R (R Z7289 u18 18) u82 82),(R u65 Z27 65)⟩,⟨Z923,Z4763,Z923,Z923⟩,⟨Z1941,(R (R Z5530 u90 90) u124 124),Z1941,Z1941⟩,⟨Z2976,(R (R Z6231 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z269,(R Z4164 u106 106),(R Z7695 u118 118),Z269⟩,⟨Z1260,Z4878,Z1260,Z1260⟩,⟨Z2146,Z5684,Z2146,Z2146⟩,⟨Z3209,(R (R Z6749 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨Z478,(R Z4404 u90 90),Z478,Z478⟩,⟨Z1480,Z5160,Z1480,Z1480⟩,⟨(R Z2398 u112 112),(R (R Z5819 u106 106) u112 112),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3359,(R Z6990 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z697,(R Z4600 u107 107),Z697,Z697⟩,⟨Z1730,(R (R Z5266 u84 84) u124 124),Z1730,Z1730⟩,⟨(R Z2671 u36 36),(R (R Z6034 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3649,(R (R Z7179 u18 18) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,Z7394,(R u65 Z65 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4781 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u40 Z1983 40),(R (R Z5562 u90 90) u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3018,(R Z6486 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u86 Z290 86),(R Z4206 u84 84),Z7755,(R u86 Z290 86)⟩,⟨Z1300,Z4897,Z1300,Z1300⟩,⟨Z2295,(R Z5726 u107 107),Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6818,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4444 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z5179 u107 107) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R (R Z5839 u106 106) u107 107) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7037 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z719,(R Z4636 u112 112),Z719,Z719⟩,⟨(R u100 Z1798 100),(R (R Z5293 u84 84) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2764,(R (R Z6104 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3708,(R (R Z7201 u18 18) u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,Z7629,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4821 u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2039 40),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3095 u44 44),Z6572,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4242 u84 84),Z7814,(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5069 u84 84) u112 112),Z1369,Z1369⟩,⟨Z2344,(R (R Z5748 u112 112) u124 124),Z2344,Z2344⟩,⟨(R u127 Z3262 127),Z6890,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4494,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1549 u90 90),(R (R (R Z5229 u84 84) u90 90) u107 107),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2541,(R (R Z5859 u107 107) u112 112),Z2541,Z2541⟩,⟨Z3543,Z7097,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z746 79),(R Z4670 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5419 u90 90),Z1892,Z1892⟩,⟨(R u127 Z2837 127),(R (R Z6174 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R (R Z7234 u18 18) u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4726,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1929,(R Z5493 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,Z7674,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4857 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,Z5654,Z2109,Z2109⟩,⟨Z3175,(R Z6695 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4370 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5136 u124 124),Z1409,Z1409⟩,⟨Z2365,(R Z5804 u107 107),Z2365,Z2365⟩,⟨Z3320,Z6961,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4539 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R Z5253 u84 84),Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z5995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7150 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7294,(R u65 Z31 65)⟩,⟨Z960,Z4767,Z960,Z960⟩,⟨Z1955,(R (R Z5535 u90 90) u106 106),Z1955,Z1955⟩,⟨Z2980,Z6255,Z2980,Z2980⟩⟩,⟨⟨(R Z273 u22 22),(R Z4174 u112 112),(R Z7710 u118 118),(R Z273 u22 22)⟩,⟨Z1280,Z4882,Z1280,Z1280⟩,⟨Z2156,(R (R Z5694 u107 107) u112 112),Z2156,Z2156⟩,⟨Z3216,(R (R Z6754 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z482 u12 12),(R Z4410 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1492,Z5164,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5824 u107 107) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩,⟨⟨Z706,(R Z4607 u112 112),Z706,Z706⟩,⟨(R Z1736 u36 36),(R (R Z5279 u84 84) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6063,Z2700,Z2700⟩,⟨Z3665,(R (R Z7185 u18 18) u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3946 u106 106),Z7430,(R Z87 u82 82)⟩,⟨(R Z1046 u22 22),Z4804,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2016,Z2016⟩,⟨(R u63 Z3025 63),Z6535,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z295,(R Z4218 u84 84),Z7763,Z295⟩,⟨(R Z1309 u18 18),(R Z4901 u124 124),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2317,(R Z5730 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3250 127),Z6826,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R (R Z5188 u112 112) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R Z5844 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R (R Z7042 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z723,(R Z4642 u124 124),Z723,Z723⟩,⟨(R u100 Z1848 100),(R (R Z5297 u84 84) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2776 u22 22),Z6135,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3716,(R (R Z7218 u18 18) u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z153,Z4018,Z7635,Z153⟩,⟨Z1142,(R Z4825 u90 90),Z1142,Z1142⟩,⟨(R u40 Z2046 40),(R (R Z5586 u90 90) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3125 63),Z6588,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z353,(R Z4316 u90 90),Z7839,Z353⟩,⟨Z1376,(R Z5096 u107 107),Z1376,Z1376⟩,⟨Z2349,(R Z5752 u124 124),Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R Z6899 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4502,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5233 u84 84) u90 90) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z5869 u112 112) u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4680 u107 107) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,(R Z5450 u112 112),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R Z6183 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,(R (R Z7238 u18 18) u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z5510 u90 90),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4144,Z7684,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4870 u107 107),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5659 u112 112),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3196,(R (R Z6714 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R Z4378 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5141 u106 106),Z1447,Z1447⟩,⟨Z2369,(R Z5811 u112 112),Z2369,Z2369⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩,⟨⟨Z688,(R Z4546 u124 124),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z6008,Z2645,Z2645⟩,⟨Z3635,Z7167,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7339,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z4772 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5541 u90 90),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2986,Z6411,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z281 86),(R Z4182 u124 124),Z7727,(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R Z4886 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2160 u44 44),(R Z5707 u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3225 u118 118),(R (R Z6760 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4418 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1497,Z5169,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5829,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3415,(R Z7014 u118 118),Z3415,Z3415⟩⟩,⟨⟨Z710,(R Z4616 u124 124),Z710,Z710⟩,⟨(R Z1763 u106 106),(R Z5284 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,(R (R Z7190 u18 18) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u84 84),Z7449,(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R Z4809 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),(R (R Z5572 u90 90) u107 107),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4228 u84 84) u106 106),(R Z7768 u118 118),(R u15 Z315 15)⟩,⟨(R Z1314 u18 18),(R Z5060 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2327,(R Z5735 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3254 127),Z6835,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4472,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1530,(R (R Z5215 u84 84) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R (R (R Z5848 u106 106) u112 112) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3515,(R (R Z7047 u18 18) u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4652 u106 106) u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5304 u84 84),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2806,Z6148,Z2806,Z2806⟩,⟨Z3733,(R (R Z7224 u18 18) u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4028 u107 107),(R Z7641 u118 118),(R u100 Z174 100)⟩,⟨(R Z1154 u24 24),(R Z4836 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5604 u112 112),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u63 Z3136 63),Z6616,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4328,(R Z7851 u118 118),(R u88 Z382 88)⟩,⟨Z1390,(R Z5104 u90 90),Z1390,Z1390⟩,⟨Z2353,(R Z5792 u112 112),Z2353,Z2353⟩,⟨(R u63 Z3270 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4518,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5238 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3579,Z7117,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),(R Z4696 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1907,(R Z5460 u112 112),Z1907,Z1907⟩,⟨Z2855,(R (R Z6188 u18 18) u82 82),Z2855,Z2855⟩,⟨Z3767,(R (R Z7245 u18 18) u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4759,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1937 40),(R Z5523 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2958 113),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z4156,Z7689,Z249⟩,⟨Z1236,(R Z4874 u124 124),Z1236,Z1236⟩,⟨Z2142,Z5677,Z2142,Z2142⟩,⟨Z3200,Z6742,Z3200,Z3200⟩⟩,⟨⟨Z459,(R (R Z4396 u90 90) u106 106),Z459,Z459⟩,⟨Z1465,Z5147,Z1465,Z1465⟩,⟨Z2394,Z5815,Z2394,Z2394⟩,⟨Z3351,Z6982,Z3351,Z3351⟩⟩,⟨⟨Z693,Z4592,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5262 u84 84) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2662,(R Z6023 u118 118),Z2662,Z2662⟩,⟨Z3642,(R (R Z7175 u18 18) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7352,(R u1 Z42 1)⟩,⟨Z979,(R (R Z4777 u84 84) u106 106),Z979,Z979⟩,⟨(R Z1975 u118 118),(R Z5556 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6456,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4198 u84 84) u90 90),Z7744,(R u86 Z285 86)⟩,⟨Z1292,(R (R Z4892 u107 107) u124 124),Z1292,Z1292⟩,⟨(R Z2210 u44 44),Z5722,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3232 63),Z6767,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4434,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,(R (R Z5174 u106 106) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z5834 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,Z7026,Z3452,Z3452⟩⟩,⟨⟨Z715,(R Z4624 u106 106),Z715,Z715⟩,⟨(R Z1787 u36 36),(R Z5289 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6096 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,(R (R Z7196 u18 18) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3995 u90 90),Z7585,(R u65 Z126 65)⟩,⟨Z1075,(R Z4817 u90 90),Z1075,Z1075⟩,⟨(R u40 Z2032 40),(R Z5578 u90 90),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3086,(R Z6563 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4237 u84 84) u112 112),Z7804,(R u79 Z334 79)⟩,⟨Z1356,(R Z5065 u84 84),Z1356,Z1356⟩,⟨Z2338,(R Z5740 u107 107),Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z6870,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4484,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u86 Z1540 86),(R (R Z5224 u84 84) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2536 113),(R (R Z5852 u106 106) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R (R Z7052 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4660 u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R (R Z5309 u84 84) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2821 63),(R Z6164 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3739,(R (R Z7228 u18 18) u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4036 u112 112),Z7648,Z194⟩,⟨(R u88 Z1159 88),Z4848,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,(R Z5626 u107 107),Z2084,Z2084⟩,⟨(R u127 Z3152 127),Z6628,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4350,Z406,Z406⟩,⟨Z1395,(R (R Z5111 u90 90) u112 112),Z1395,Z1395⟩,⟨Z2357,(R (R Z5796 u106 106) u107 107),Z2357,Z2357⟩,⟨(R u63 Z3274 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4526 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z5242 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z5955,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7131,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R Z4710 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,Z5478,Z1920,Z1920⟩,⟨(R u40 Z2871 40),(R (R Z6194 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3793,(R (R Z7249 u18 18) u82 82),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R (R Z7256 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4720 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1926 40),(R (R Z5490 u106 106) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2920 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4046,Z7663,(R u65 Z221 65)⟩,⟨Z1181,Z4854,Z1181,Z1181⟩,⟨Z2104,(R Z5637 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3164 127),(R Z6668 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,Z5129,Z1403,Z1403⟩,⟨Z2362,(R Z5801 u106 106),Z2362,Z2362⟩,⟨Z3317,(R (R (R Z6915 u18 18) u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1647 88),(R Z5247 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2623 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7139,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u65 Z28 65)⟩,⟨Z924,(R Z4764 u112 112),Z924,Z924⟩,⟨Z1942,(R Z5531 u90 90),Z1942,Z1942⟩,⟨Z2977,(R (R Z6232 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z270 u22 22),(R Z4168 u107 107),Z7696,(R Z270 u22 22)⟩,⟨Z1273,(R Z4879 u112 112),Z1273,Z1273⟩,⟨Z2153,(R (R Z5689 u106 106) u112 112),Z2153,Z2153⟩,⟨Z3210,(R (R Z6751 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z479,(R (R Z4406 u90 90) u112 112),Z479,Z479⟩,⟨Z1483,(R Z5161 u112 112),Z1483,Z1483⟩,⟨(R Z2399 u106 106),(R Z5820 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3366,Z6991,Z3366,Z3366⟩⟩,⟨⟨Z702,Z4602,Z702,Z702⟩,⟨(R Z1733 u36 36),(R Z5267 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z6035 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3651,(R (R Z7180 u18 18) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,Z7396,(R u65 Z66 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4782 u84 84) u124 124),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1989,(R Z5563 u90 90),Z1989,Z1989⟩,⟨(R u63 Z3019 63),Z6492,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z291,(R Z4208 u84 84),Z7756,Z291⟩,⟨Z1301,(R Z4898 u112 112),Z1301,Z1301⟩,⟨Z2300,Z5727,Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6819,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4450,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,(R Z5183 u112 112),Z1512,Z1512⟩,⟨(R u113 Z2525 113),(R (R Z5840 u106 106) u107 107),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7038 u18 18) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z720,Z4637,Z720,Z720⟩,⟨(R u100 Z1801 100),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2767,Z6108,Z2767,Z2767⟩,⟨Z3710,(R (R Z7215 u18 18) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z139,Z4008,Z7631,Z139⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4822 u90 90) u112 112),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 Z2040 40),(R (R Z5583 u90 90) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3096 u44 44),Z6579,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4246 u84 84) u124 124),Z7816,(R u79 Z344 79)⟩,⟨Z1370,(R Z5070 u84 84),Z1370,Z1370⟩,⟨Z2345,(R Z5749 u112 112),Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z6891,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4496,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5230 u84 84) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,Z7099,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R Z4672 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R (R Z5427 u90 90) u112 112),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R (R Z6175 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,(R (R Z7235 u18 18) u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R (R Z7264 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4730 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1930,(R Z5503 u112 112),Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4134 u90 90),Z7677,(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),Z4858,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2128,Z5655,Z2128,Z2128⟩,⟨Z3177,(R Z6696 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4372 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨Z2366,(R Z5807 u112 112),Z2366,Z2366⟩,⟨Z3321,Z6963,Z3321,Z3321⟩⟩,⟨⟨Z669,(R Z4540 u112 112),Z669,Z669⟩,⟨Z1659,(R (R Z5254 u84 84) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z5999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,Z7159,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7296,(R u65 Z32 65)⟩,⟨Z961,(R Z4769 u84 84),Z961,Z961⟩,⟨Z1957,(R (R Z5538 u90 90) u112 112),Z1957,Z1957⟩,⟨Z2981,Z6264,Z2981,Z2981⟩⟩,⟨⟨Z275,(R Z4176 u112 112),Z7711,Z275⟩,⟨(R Z1282 u90 90),(R (R Z4883 u106 106) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2157 u44 44),(R Z5698 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3219,(R (R Z6755 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z483 u12 12),(R Z4411 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1494,(R Z5165 u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5825 u107 107),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z6999 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z707,(R Z4608 u112 112),Z707,Z707⟩,⟨Z1737,(R (R Z5281 u84 84) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2706 49),Z6064,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z3958 u112 112),Z7433,Z88⟩,⟨(R Z1048 u22 22),Z4805,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R (R Z5569 u90 90) u106 106),Z2019,Z2019⟩,⟨(R u63 Z3036 63),Z6539,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,(R Z4222 u84 84),(R Z7764 u118 118),Z300⟩,⟨(R Z1310 u18 18),Z4902,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2318,Z5731,Z2318,Z2318⟩,⟨(R u127 Z3251 127),Z6828,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4462 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1526 u22 22),(R Z5189 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2529 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,(R (R Z7043 u18 18) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),(R Z4644 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2777 u22 22),Z6136,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3718,(R (R Z7219 u18 18) u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4020,Z7637,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1150 u24 24),Z4827,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2050 40),Z5599,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3126 63),Z6591,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z364,Z4318,(R Z7840 u118 118),Z364⟩,⟨Z1382,(R Z5098 u112 112),Z1382,Z1382⟩,⟨Z2350,(R Z5789 u106 106),Z2350,Z2350⟩,⟨(R u63 Z3267 63),Z6900,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4504,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5234 u84 84) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5870 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,Z7108,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),(R Z4684 u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,Z5451,Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R (R Z6184 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R (R Z7239 u18 18) u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R Z7271 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R (R Z5517 u90 90) u112 112),Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4146,(R Z7685 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),Z4871,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),Z5660,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3197,Z6719,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R Z4386 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5144 u112 112),Z1452,Z1452⟩,⟨Z2382,(R (R Z5812 u112 112) u124 124),Z2382,Z2382⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z4548 u124 124),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5259 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6015,Z2647,Z2647⟩,⟨Z3637,Z7169,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7343,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4773 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),(R Z5551 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2990,Z6416,Z2990,Z2990⟩⟩,⟨⟨Z282,Z4186,(R Z7728 u118 118),Z282⟩,⟨Z1287,(R (R Z4887 u106 106) u124 124),Z1287,Z1287⟩,⟨(R Z2162 u44 44),Z5717,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3227 u118 118),(R (R Z6761 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4420 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1499,(R Z5170 u124 124),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5831,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,Z7015,Z3418,Z3418⟩⟩,⟨⟨Z712,Z4618,Z712,Z712⟩,⟨Z1765,(R (R Z5285 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6087,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R (R Z7191 u18 18) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,Z7485,(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z4810,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),(R (R (R Z5573 u90 90) u107 107) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6555,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4230 u84 84) u107 107),Z7783,(R u15 Z320 15)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨Z2328,(R (R Z5736 u106 106) u124 124),Z2328,Z2328⟩,⟨(R u127 Z3255 127),Z6842,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4478,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u86 Z1534 86),(R (R Z5218 u84 84) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2533 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R (R Z7049 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R Z4654 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5305 u84 84) u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2814 63),Z6155,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4030,Z7642,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1155,Z4838,Z1155,Z1155⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5606 u124 124),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u63 Z3138 63),Z6619,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4334,(R Z7852 u118 118),(R u88 Z391 88)⟩,⟨Z1392,(R Z5106 u90 90),Z1392,Z1392⟩,⟨Z2354,Z5793,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R (R Z6905 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4520,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5239 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z5915,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,Z7124,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),Z4700,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z5473,Z1911,Z1911⟩,⟨Z2859,(R (R Z6190 u18 18) u82 82),Z2859,Z2859⟩,⟨Z3769,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R (R Z7282 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4760,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1938 40),(R (R Z5525 u90 90) u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2965,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z258,Z4158,Z7691,Z258⟩,⟨Z1242,Z4875,Z1242,Z1242⟩,⟨Z2143,(R Z5678 u124 124),Z2143,Z2143⟩,⟨Z3201,Z6744,Z3201,Z3201⟩⟩,⟨⟨Z469,(R (R Z4400 u90 90) u107 107),Z469,Z469⟩,⟨Z1470,Z5157,Z1470,Z1470⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5816 u124 124),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3352,Z6984,Z3352,Z3352⟩⟩,⟨⟨Z694,(R Z4593 u106 106),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z6024 u118 118),Z2665,Z2665⟩,⟨Z3644,(R (R Z7176 u18 18) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7356,(R u1 Z44 1)⟩,⟨Z980,(R (R Z4778 u84 84) u107 107),Z980,Z980⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5557 u90 90) u124 124),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6460,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4200 u84 84) u90 90),Z7745,(R u86 Z287 86)⟩,⟨Z1294,(R Z4893 u107 107),Z1294,Z1294⟩,⟨(R Z2211 u44 44),(R Z5723 u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3233 63),Z6776,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4436,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,(R Z5175 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z5835 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3454,(R Z7032 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z716,(R Z4628 u107 107),Z716,Z716⟩,⟨(R Z1788 u36 36),(R (R Z5290 u84 84) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6100,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R (R Z7198 u18 18) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,Z7593,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4818 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2033 40),(R (R Z5579 u90 90) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3092 u44 44),(R Z6564 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4238 u84 84) u112 112),(R Z7806 u118 118),(R u79 Z335 79)⟩,⟨Z1363,(R (R Z5066 u84 84) u106 106),Z1363,Z1363⟩,⟨Z2339,(R Z5743 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6873,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4488 u106 106),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u86 Z1541 86),(R (R Z5226 u84 84) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),(R (R Z5853 u107 107) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3539,Z7058,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R (R Z5310 u84 84) u124 124),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R (R Z6170 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3741,(R (R Z7229 u18 18) u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4038,(R Z7650 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z4850,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2086,(R Z5630 u124 124),Z2086,Z2086⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,(R Z5112 u90 90),Z1396,Z1396⟩,⟨Z2358,(R Z5797 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4528 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R (R Z5243 u84 84) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z5956,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,Z7133,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z761 15),(R Z4712 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R Z5481 u106 106),Z1922,Z1922⟩,⟨(R u88 Z2892 88),(R (R Z6195 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3794,(R (R Z7251 u18 18) u82 82),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R (R Z7261 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4722 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z1927 40),(R Z5491 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2921 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4122 u84 84),(R Z7665 u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4855 u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R (R Z5639 u107 107) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3165 127),Z6672,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,(R Z5134 u112 112),Z1405,Z1405⟩,⟨Z2363,(R Z5802 u107 107),Z2363,Z2363⟩,⟨Z3318,(R (R Z6916 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R Z4537 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),(R Z5249 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2624 113),Z5982,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7144,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R Z7291 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z940,Z4765,Z940,Z940⟩,⟨Z1943,(R Z5533 u90 90),Z1943,Z1943⟩,⟨Z2978,Z6246,Z2978,Z2978⟩⟩,⟨⟨(R Z271 u22 22),Z4170,Z7701,(R Z271 u22 22)⟩,⟨Z1274,Z4880,Z1274,Z1274⟩,⟨Z2154,(R Z5690 u106 106),Z2154,Z2154⟩,⟨Z3213,(R (R Z6752 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4408 u90 90) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1490,Z5162,Z1490,Z1490⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5821 u106 106) u124 124),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3372,Z6993,Z3372,Z3372⟩⟩,⟨⟨Z703,Z4604,Z703,Z703⟩,⟨(R Z1734 u36 36),(R Z5277 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2685 100),(R (R Z6036 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3661,(R (R Z7182 u18 18) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,Z7423,(R u65 Z68 65)⟩,⟨Z1023,(R Z4783 u84 84),Z1023,Z1023⟩,⟨Z2003,(R (R Z5564 u90 90) u124 124),Z2003,Z2003⟩,⟨(R u63 Z3023 63),Z6495,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4210 u84 84),(R Z7757 u118 118),(R u86 Z292 86)⟩,⟨Z1304,(R (R Z4899 u112 112) u124 124),Z1304,Z1304⟩,⟨Z2302,(R Z5728 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3248 127),Z6823,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4454 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1513,Z5186,Z1513,Z1513⟩,⟨(R u113 Z2526 113),(R (R Z5842 u106 106) u107 107),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R (R Z7040 u18 18) u82 82),Z3464,Z3464⟩⟩,⟨⟨Z721,Z4638,Z721,Z721⟩,⟨(R Z1817 u107 107),(R (R Z5295 u84 84) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2774,Z6131,Z2774,Z2774⟩,⟨Z3713,(R (R Z7216 u18 18) u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,Z4014,Z7633,Z141⟩,⟨Z1129,(R Z4823 u90 90),Z1129,Z1129⟩,⟨(R u40 Z2044 40),(R (R Z5584 u90 90) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z3097 u44 44),Z6580,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4250 u84 84),(R Z7817 u118 118),(R u79 Z346 79)⟩,⟨Z1371,(R (R Z5071 u84 84) u124 124),Z1371,Z1371⟩,⟨Z2347,(R Z5750 u124 124),Z2347,Z2347⟩,⟨Z3264,Z6893,Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4498 u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5865 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,Z7101,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z748 79),(R Z4676 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z5428 u90 90),Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R (R Z6176 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R (R Z7268 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4732 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1931,(R (R Z5504 u112 112) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,Z7682,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4868,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z5656 u106 106),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3194,Z6697,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R Z4374 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),Z5139,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2367,Z5808,Z2367,Z2367⟩,⟨Z3322,(R Z6969 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,Z7160,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7321,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z4770 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z5539 u90 90),Z1959,Z1959⟩,⟨Z2983,Z6302,Z2983,Z2983⟩⟩,⟨⟨(R u86 Z276 86),Z4178,Z7719,(R u86 Z276 86)⟩,⟨(R Z1283 u90 90),(R Z4884 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2158 u44 44),(R Z5702 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3222,(R (R Z6756 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z484,(R (R Z4414 u90 90) u124 124),Z484,Z484⟩,⟨Z1495,Z5167,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5827 u107 107),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩,⟨⟨Z708,Z4610,Z708,Z708⟩,⟨(R u100 Z1750 100),(R Z5282 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2707 49),Z6067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R (R Z7187 u18 18) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,Z7440,(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R Z4806 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R (R (R Z5570 u90 90) u106 106) u124 124),Z2022,Z2022⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4224 u84 84),Z7765,(R u15 Z308 15)⟩,⟨Z1311,(R Z4903 u124 124),Z1311,Z1311⟩,⟨Z2319,(R Z5733 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3252 127),Z6829,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4466,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u86 Z1528 86),(R Z5192 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2530 113),(R Z5846 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R (R Z7044 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),Z4646,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5300 u84 84) u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2778 u22 22),Z6139,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3719,(R (R Z7221 u18 18) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4022 u106 106),Z7639,(R Z164 u36 36)⟩,⟨(R Z1151 u24 24),(R Z4832 u107 107),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z5600,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u63 Z3127 63),Z6600,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4322,(R Z7849 u118 118),(R u40 Z366 40)⟩,⟨Z1388,Z5099,Z1388,Z1388⟩,⟨Z2351,(R Z5790 u107 107),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5235 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,Z7112,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z752 79),(R Z4692 u107 107),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R Z5452 u124 124),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R (R Z6186 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R (R Z7240 u18 18) u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R (R Z7279 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4756,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1935 40),(R (R Z5519 u90 90) u124 124),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2955 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z4148,Z7686,Z244⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4872 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2135 u107 107),Z5662,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3198,(R (R Z6731 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4388 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1456,Z5145,Z1456,Z1456⟩,⟨Z2383,(R Z5813 u112 112),Z2383,Z2383⟩,⟨Z3327,(R Z6980 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z690,Z4550,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6016,Z2652,Z2652⟩,⟨Z3639,Z7171,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,Z7349,(R u1 Z39 1)⟩,⟨Z969,(R Z4775 u84 84),Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5552 u90 90) u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6420,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z283 86),Z4188,Z7729,(R u86 Z283 86)⟩,⟨Z1289,(R Z4888 u106 106),Z1289,Z1289⟩,⟨Z2203,(R Z5718 u106 106),Z2203,Z2203⟩,⟨(R Z3228 u118 118),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4422,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R u40 Z2469 40),(R Z5832 u112 112),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3420,Z7023,Z3420,Z3420⟩⟩,⟨⟨Z713,Z4620,Z713,Z713⟩,⟨Z1783,(R Z5287 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6091,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3694,(R (R Z7192 u18 18) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3993 u90 90),Z7487,(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z4814 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),(R (R Z5574 u90 90) u107 107),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3073,Z6556,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4232 u84 84) u107 107),Z7786,(R u79 Z328 79)⟩,⟨Z1343,(R Z5062 u84 84),Z1343,Z1343⟩,⟨Z2329,(R Z5737 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z6847,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4480,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u86 Z1535 86),(R (R Z5222 u84 84) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,(R (R Z7050 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z739 15),(R Z4656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5307 u84 84) u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3737,(R (R Z7226 u18 18) u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4032,Z7644,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1156 88),Z4844,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z5621 u112 112),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u63 Z3140 63),(R Z6623 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4342 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,(R Z5107 u90 90),Z1393,Z1393⟩,⟨Z2355,(R Z5794 u124 124),Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R (R Z6906 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R (R Z5240 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5922,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3591,Z7127,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),Z4706,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z5474 u106 106),Z1918,Z1918⟩,⟨(R u40 Z2862 40),(R (R Z6191 u18 18) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3773,(R (R Z7247 u18 18) u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R (R Z7287 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z917,(R Z4761 u106 106),Z917,Z917⟩,⟨(R u40 Z1939 40),(R (R Z5528 u90 90) u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2966,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z260,Z4160,Z7693,Z260⟩,⟨Z1257,(R Z4876 u106 106),Z1257,Z1257⟩,⟨Z2144,Z5679,Z2144,Z2144⟩,⟨Z3202,Z6747,Z3202,Z3202⟩⟩,⟨⟨Z476,(R Z4401 u90 90),Z476,Z476⟩,⟨Z1471,(R Z5158 u106 106),Z1471,Z1471⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5817 u106 106) u107 107),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3353,Z6986,Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4594 u106 106),Z695,Z695⟩,⟨Z1712,(R (R Z5264 u84 84) u112 112),Z1712,Z1712⟩,⟨(R Z2668 u36 36),Z6028,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3645,(R (R Z7177 u18 18) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7361,(R u65 Z62 65)⟩,⟨Z990,(R Z4779 u84 84),Z990,Z990⟩,⟨Z1977,(R Z5558 u90 90),Z1977,Z1977⟩,⟨(R (R Z3016 u90 90) u106 106),Z6464,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z288,(R Z4202 u84 84),(R Z7746 u118 118),Z288⟩,⟨Z1295,Z4895,Z1295,Z1295⟩,⟨(R Z2212 u44 44),Z5724,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3237 63),Z6789,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4438,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1506,(R (R Z5176 u106 106) u124 124),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z5836,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7033,Z3456,Z3456⟩⟩,⟨⟨Z717,Z4632,Z717,Z717⟩,⟨(R Z1789 u36 36),(R Z5291 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2750 u118 118),(R (R Z6102 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3704,(R (R Z7199 u18 18) u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R Z7595 u118 118),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4819 u90 90) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2034 40),(R Z5580 u90 90),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3093,Z6565,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4239 u84 84) u112 112),Z7807,(R u79 Z340 79)⟩,⟨Z1364,(R (R Z5067 u84 84) u107 107),Z1364,Z1364⟩,⟨Z2342,Z5746,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z6880,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4490 u107 107),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1542,(R (R Z5227 u84 84) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R (R Z5857 u107 107) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,Z7062,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4666 u106 106) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R Z5311 u84 84),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R Z6171 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3746,(R (R Z7230 u18 18) u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4040,Z7651,(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z4851,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2089,(R (R Z5634 u106 106) u112 112),Z2089,Z2089⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4354 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R (R Z5113 u90 90) u124 124),Z1398,Z1398⟩,⟨Z2359,(R (R Z5798 u106 106) u112 112),Z2359,Z2359⟩,⟨(R u127 Z3294 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4530 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5244 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z5960,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3601,Z7134,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4714 u112 112) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5484 u112 112),Z1923,Z1923⟩,⟨(R u88 Z2903 88),(R (R Z6196 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3799,(R (R Z7253 u18 18) u82 82),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31563 ok31563)
