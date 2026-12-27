import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s17953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017069474971702) (lf 57349) (lf 57349)) (node (lf 2007229) (lf 105015306682418) (lf 2007229) (lf 2007229)) (node (lf 16846250155) (lf 990899677141106756) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 5301985295) (lf 117661166649420) (lf 5301985295) (lf 5301985295)) (node (lf 581699) (lf 1098993770618060882) (lf 581699) (lf 581699)) (lf 16712130743) (lf 7084252365015470014480)) (node (node (lf 10268885140) (lf 138554572243056) (lf 10268885140) (lf 10268885140)) (node (lf 8781650092016033906830) (lf 801717706465624076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056439) (lf 864774696439644184)) (node (node (lf 10805813393) (lf 1099000914021089292) (lf 10805813393) (lf 10805813393)) (node (lf 68725718491165) (lf 990895278289027110) (lf 68725718491165) (lf 68725718491165)) (lf 3309863) (lf 109961632383004))) (node (node (node (lf 4630585349) (lf 9150449853951027707962) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 134155384815672) (lf 1531963) (lf 1531963)) (lf 16175194347) (lf 3342691)) (node (node (lf 1187983) (lf 981902379933450326) (lf 1187983) (lf 1187983)) (node (lf 12027736550504854511682) (lf 846753699786227720) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17181909236) (lf 9298023783451228373008)) (node (node (lf 1286173) (lf 122605478772744) (lf 1286173) (lf 1286173)) (node (lf 63228026183699) (lf 7453367388276404027404) (lf 63228026183699) (lf 63228026183699)) (lf 8657969249) (lf 963853888912982040)) (node (node (lf 3959808043) (lf 909808494965243924) (lf 3959808043) (lf 3959808043)) (node (lf 778331) (lf 882798992432857130) (lf 778331) (lf 778331)) (lf 3424567) (lf 138548935098396))) (node (node (node (lf 5033517067) (lf 9298140900131284402234) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860061) (lf 945863680263340100) (lf 68723570860061) (lf 68723570860061)) (lf 1974511) (lf 3277173)) (node (node (lf 1220629) (lf 1117010363385823308) (lf 1220629) (lf 1220629)) (node (lf 50033081294923) (lf 108856349229064) (lf 50033081294923) (lf 50033081294923)) (lf 2072701) (lf 9298167898639304491024)) (node (node (lf 8117288054694580748428) (lf 122609640030216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1108007568553951430) (lf 882786895388786708) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3219847) (lf 9298122867041077215256)) (node (node (lf 1351139265865924620) (lf 105015306240038) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1925351) (lf 882808885621522488) (lf 1925351) (lf 1925351)) (lf 3227973) (lf 8265006131814288850990))) (node (node (node (lf 5167521805) (lf 9150512907644345892928) (lf 5167521805) (lf 5167521805)) (node (lf 532543) (lf 1098987168514957382) (lf 532543) (lf 532543)) (lf 13724936103172250681444) (lf 783709902542848024)) (node (node (lf 12282175639) (lf 9298140911126400680014) (lf 12282175639) (lf 12282175639)) (node (lf 59929625469003) (lf 7231790286609372577804) (lf 59929625469003) (lf 59929625469003)) (lf 1153060609606779068) (lf 9297942723055982067736)) (node (node (lf 1826971) (lf 105012756152332) (lf 1826971) (lf 1826971)) (node (lf 121510733373595) (lf 882786897804951572) (lf 121510733373595) (lf 121510733373595)) (lf 3522835) (lf 9150404801462079504412)) (node (node (lf 63225878437907) (lf 1004406082405629994) (lf 63225878437907) (lf 63225878437907)) (node (lf 16040911047) (lf 134148204101688) (lf 16040911047) (lf 16040911047)) (lf 3359055) (lf 9298167915131978907694)))) (node (node (node (node (lf 548869) (lf 123157516910646) (lf 548869) (lf 548869)) (node (lf 31339772796967) (lf 1099000916571226162) (lf 31339772796967) (lf 31339772796967)) (node (lf 68727060930637) (lf 1098986069003436100) (lf 68727060930637) (lf 68727060930637)) (lf 3293533)) (node (node (lf 11745222795) (lf 136352864600140) (lf 11745222795) (lf 11745222795)) (node (lf 1630403) (lf 122610311331932) (lf 1630403) (lf 1630403)) (lf 16577650871) (lf 8264843985735028801552)) (node (node (lf 3959660571) (lf 9298167939321234718810) (lf 3959660571) (lf 3959660571)) (node (lf 16175079631) (lf 882782497342423052) (lf 16175079631) (lf 16175079631)) (lf 2023647) (lf 8043645190834743672856)) (node (node (lf 12953329817) (lf 1004396185324437524) (lf 12953329817) (lf 12953329817)) (node (lf 139103322218715) (lf 107759119400998) (lf 139103322218715) (lf 139103322218715)) (lf 3457325) (lf 1117002669220626460))) (node (node (node (lf 2617319431) (lf 1117002671233892410) (lf 2617319431) (lf 2617319431)) (node (lf 94905178124558541550600218) (lf 1004423675799896124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040911055) (lf 3342697)) (node (node (lf 1204243) (lf 1135030264822464608) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 765693303332175880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8255332443) (lf 9664299024)) (node (node (lf 85837127537679366701088780) (lf 105015306240008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102158438020456222074355730) (lf 9002893890470824935436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 17249050865) (lf 1134990677303197720)) (node (node (lf 129204361715851) (lf 1004418175557320724) (lf 129204361715851) (lf 129204361715851)) (node (lf 1827035) (lf 1098976173398360114) (lf 1827035) (lf 1827035)) (lf 3391803) (lf 9150593952646429409308))) (node (node (node (lf 13624254603) (lf 9150666026733141884986) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 107759119622212) (lf 8389107741) (lf 8389107741)) (lf 7718199347) (lf 3449251)) (node (node (lf 1243008891726479364) (lf 1117015860944044108) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 99740291179273090748661770) (lf 7248216072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68726792364093) (lf 7084252369413516525592)) (node (node (lf 270351) (lf 12818677768) (lf 270351) (lf 270351)) (node (lf 6510272537) (lf 846758097833099284) (lf 6510272537) (lf 6510272537)) (lf 3326211) (lf 8855446045267516456984)) (node (node (lf 11142328850567594819598) (lf 105015977410598) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925315) (lf 103361341259832) (lf 1925315) (lf 1925315)) (lf 3162439) (lf 13423198254))) (node (node (node (lf 85771571798154) (lf 131954281152576) (lf 85771571798154) (lf 85771571798154)) (node (lf 1581247) (lf 1004423676739420234) (lf 1581247) (lf 1581247)) (lf 1675407239156768868) (lf 1008889885857701912)) (node (node (lf 12282159239) (lf 123159664394326) (lf 12282159239) (lf 12282159239)) (node (lf 51132458639373) (lf 846753699786440716) (lf 51132458639373) (lf 51132458639373)) (lf 1056879) (lf 7600878297068635340824)) (node (node (lf 8191210140627507527822) (lf 882810539720867852) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9224371956933029609626) (lf 1098959680724336660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293461) (lf 102265050841116)) (node (node (lf 12550856883) (lf 945860936517435434) (lf 12550856883) (lf 12550856883)) (node (lf 13282196226605860044900) (lf 9002893916859104002108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162451) (lf 9150422830154240180278)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855446061760190873654) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135252682399922) (lf 122608700391480) (lf 135252682399922) (lf 135252682399922)) (node (lf 110016824881924623630630988) (lf 120953527664732) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440993)) (node (node (lf 9346855575561) (lf 1008919579651211342) (lf 9346855575561) (lf 9346855575561)) (node (lf 1459221259950268482) (lf 14966161512) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 66528306077753) (lf 7084369458605781860368)) (node (node (lf 10537361555) (lf 9298240000213807661152) (lf 10537361555) (lf 10537361555)) (node (lf 131956429406408) (lf 76973062160396) (lf 131956429406408) (lf 131956429406408)) (lf 9445859000902036996286) (lf 9298023787849274884120)) (node (node (lf 8265006124671490523280) (lf 81370236256276) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 138553499295962) (lf 846770192461004842) (lf 138553499295962) (lf 138553499295962)) (lf 3440943) (lf 1116978477548535836))) (node (node (node (lf 13355901063) (lf 1135009369000869946) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150620029082) (lf 122608163848252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1974385) (lf 3408241)) (node (node (lf 5570453523) (lf 1135020364117164108) (lf 5570453523) (lf 5570453523)) (node (lf 8486466157489772093634) (lf 1098959680723648520) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16980599019) (lf 8265069165716397735952)) (node (node (lf 86322065875085) (lf 14965735432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1089990970752647314) (lf 990868890815528972) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249018081) (lf 9298086838244058185752)) (node (node (lf 128655344099466) (lf 81370840555540) (lf 128655344099466) (lf 128655344099466)) (node (lf 12987084341976450695200) (lf 7453367409167124955186) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375425) (lf 9298275991627431346204))) (node (node (node (lf 13624369291) (lf 1117002671636545600) (lf 13624369291) (lf 13624369291)) (node (lf 12685107357) (lf 1098986074036666436) (lf 12685107357) (lf 12685107357)) (lf 16443662547) (lf 3391869)) (node (node (lf 10537312403) (lf 1135043453861691468) (lf 10537312403) (lf 10537312403)) (node (lf 1053962173398212802) (lf 103361072824328) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 114852565098911132447113276) (lf 9150287705672744402968)) (node (node (lf 86441664369572614215221262) (lf 860268902083624972) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 189122443132952) (lf 81370840236052) (lf 189122443132952) (lf 189122443132952)) (lf 3293449) (lf 9298239960631389061144)) (node (node (lf 1581231) (lf 122609640030246) (lf 1581231) (lf 1581231)) (node (lf 7047258181) (lf 107759119401016) (lf 7047258181) (lf 7047258181)) (lf 3293511) (lf 113261375242286))) (node (node (node (lf 10470162573) (lf 8855446067257749012544) (lf 10470162573) (lf 10470162573)) (node (lf 1581121) (lf 111057922941002) (lf 1581121) (lf 1581121)) (lf 16980582645) (lf 6715299469142098378768)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (node (lf 12249124504285601153036) (lf 76973062012940) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 974959) (lf 8855256894083166552088)) (node (node (lf 6509830173) (lf 945860934504169484) (lf 6509830173) (lf 6509830173)) (node (lf 68725987057755) (lf 882798990016725030) (lf 68725987057755) (lf 68725987057755)) (lf 3490077) (lf 9297996768450533867548)) (node (node (lf 16308986035) (lf 122606955855914) (lf 16308986035) (lf 16308986035)) (node (lf 1621361844068098148) (lf 990895279363031100) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342675) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 9298276005921082507318) (lf 1597579) (lf 1597579)) (node (lf 66524816023607) (lf 122610311200824) (lf 66524816023607) (lf 66524816023607)) (lf 7584211023) (lf 3539297)) (node (node (lf 1224996691971784716) (lf 15034024032) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953940561512599404548) (lf 134148204101727) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140754200477940) (lf 864770298393133072)) (node (node (lf 12550627475) (lf 105012755791880) (lf 12550627475) (lf 12550627475)) (node (lf 131956429357200) (lf 8117414146134136815628) (lf 131956429357200) (lf 131956429357200)) (lf 8658067521) (lf 1117002668952191000)) (node (node (lf 10846928735012479320070) (lf 882810540257738772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 138553297944732) (lf 1098971775351849002) (lf 138553297944732) (lf 138553297944732)) (lf 3195187) (lf 119857237147676))) (node (node (node (lf 1188963496369373188) (lf 136351925076026) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362575931) (lf 909834889686761540) (lf 4362575931) (lf 4362575931)) (lf 1657386792662171752) (lf 3539313)) (node (node (lf 14161191059) (lf 16107044940) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 97860293378056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315707) (lf 136349106503696)) (node (node (lf 121506572181645) (lf 122608700391432) (lf 121506572181645) (lf 121506572181645)) (node (lf 5839151127) (lf 1098955282677825548) (lf 5839151127) (lf 5839151127)) (lf 9482761497348356702400) (lf 131951596797976)) (node (node (lf 7315218445) (lf 122605479493652) (lf 7315218445) (lf 7315218445)) (node (lf 843877) (lf 882803390747803698) (lf 843877) (lf 843877)) (lf 3522881) (lf 9150404811357684154414))) (node (node (node (lf 1140957195) (lf 1080969471202000960) (lf 1140957195) (lf 1140957195)) (node (lf 16980123837) (lf 1004413780866187334) (lf 16980123837) (lf 16980123837)) (lf 16309182643) (lf 3383707)) (node (node (lf 5838675991) (lf 131955220676686) (lf 5838675991) (lf 5838675991)) (node (lf 8634058124478159274122) (lf 111057654333448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104664395965) (lf 7084333434206809341976)) (node (node (lf 1564833) (lf 122604942049292) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961242) (lf 7453331363877431509012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408145) (lf 8264925057125391384604)) (node (node (lf 1974465) (lf 14966161446) (lf 1974465) (lf 1974465)) (node (lf 7449944167) (lf 120953259130936) (lf 7449944167) (lf 7449944167)) (lf 3260747) (lf 136351119769646))) (node (node (node (lf 3154255887) (lf 9298239982621621616704) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705601568) (lf 122609640210514) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986667575) (lf 8264825971336519286800)) (node (node (lf 3825410057) (lf 131956428636256) (lf 3825410057) (lf 3825410057)) (node (lf 13893198023) (lf 801717703244398604) (lf 13893198023) (lf 13893198023)) (lf 2105591) (lf 8264979098121896673304)) (node (node (lf 4362346513) (lf 76972794044428) (lf 4362346513) (lf 4362346513)) (node (lf 68725718605853) (lf 108856349229094) (lf 68725718605853) (lf 68725718605853)) (lf 3522847) (lf 8265006121918684200988)) (node (node (lf 1466517) (lf 1099000916034355242) (lf 1466517) (lf 1466517)) (node (lf 7181262891) (lf 1098981670956924988) (lf 7181262891) (lf 7181262891)) (lf 3211609) (lf 9298023804341949300790))))) (node (node (node (node (node (lf 90117) (lf 12214435894) (lf 90117) (lf 90117)) (node (lf 16443220117) (lf 122607492726834) (lf 16443220117) (lf 16443220117)) (node (lf 15772246187) (lf 990899677409542212) (lf 15772246187) (lf 15772246187)) (lf 3178845)) (node (node (lf 9731956875) (lf 119860189937740) (lf 9731956875) (lf 9731956875)) (node (lf 614467) (lf 1099000918718709842) (lf 614467) (lf 614467)) (lf 16577880247) (lf 900805697044971536)) (node (node (lf 10738671766) (lf 138555109113976) (lf 10738671766) (lf 10738671766)) (node (lf 15101190345) (lf 801717706734059532) (lf 15101190345) (lf 15101190345)) (lf 2056431) (lf 7600923333064909127704)) (node (node (lf 12953329821) (lf 105013292875796) (lf 12953329821) (lf 12953329821)) (node (lf 12839492374438441861196) (lf 103361072824358) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3162411) (lf 963880281889751068))) (node (node (node (lf 1409392645) (lf 9298023806540972556346) (lf 1409392645) (lf 1409392645)) (node (lf 33539064487979) (lf 882810542942093372) (lf 33539064487979) (lf 33539064487979)) (lf 16175194343) (lf 3178857)) (node (node (lf 10805715085) (lf 1008923977697722454) (lf 10805715085) (lf 10805715085)) (node (lf 12027664488512300269574) (lf 882782497342062600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056315) (lf 109960827076624)) (node (node (lf 33537050976269) (lf 12818104328) (lf 33537050976269) (lf 33537050976269)) (node (lf 12470512453668972421186) (lf 8117450174931155845132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8657969217) (lf 1008889885857775640)) (node (node (lf 90068884532267569981440010) (lf 1004413777510744084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778327) (lf 9002893906963499352106) (lf 778327) (lf 778327)) (lf 3178809) (lf 8265105201110486532124))) (node (node (node (lf 9597722763) (lf 8855446063959214129210) (lf 9597722763) (lf 9597722763)) (node (lf 4362575901) (lf 1004418178778546244) (lf 4362575901) (lf 4362575901)) (lf 2105585) (lf 3309941)) (node (node (lf 10182728842672787832836) (lf 1008926169741606988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 58829979639883) (lf 111055640920072) (lf 58829979639883) (lf 58829979639883)) (lf 68727329366109) (lf 9150666003643397701648)) (node (node (lf 8117414157133615939732) (lf 120952655151112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1108007568553951382) (lf 1098959680723795988) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3285391) (lf 8265123213309972791320)) (node (node (lf 164933992415244) (lf 122607492284454) (lf 164933992415244) (lf 164933992415244)) (node (lf 1990887) (lf 909830483788398648) (lf 1990887) (lf 1990887)) (lf 3260741) (lf 9150449847353957941294))) (node (node (node (lf 5167620109) (lf 117660629778496) (lf 5167620109) (lf 5167620109)) (node (lf 516155) (lf 945866978798223434) (lf 516155) (lf 516155)) (lf 13724936103172250681444) (lf 10200834072)) (node (node (lf 14429659287) (lf 9150593980134220103758) (lf 14429659287) (lf 14429659287)) (node (lf 51132458688525) (lf 8117234002149041668108) (lf 51132458688525) (lf 51132458688525)) (lf 1139548161054572732) (lf 6863008534118911098904)) (node (node (lf 1237135) (lf 122604942196748) (lf 1237135) (lf 1237135)) (node (lf 138003407855819) (lf 882786898073387028) (lf 138003407855819) (lf 138003407855819)) (lf 3178773) (lf 9297978754052024352796)) (node (node (lf 11289668611578869858322) (lf 882810541734133802) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577781959) (lf 7453367414664683094076) (lf 16577781959) (lf 16577781959)) (lf 3408207) (lf 9150666020136072118318)))) (node (node (node (node (lf 90119) (lf 131953610063926) (lf 90119) (lf 90119)) (node (lf 93696104730989123407855638) (lf 105015977410616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389533805) (lf 990902975675990090) (lf 8389533805) (lf 8389533805)) (lf 3318163)) (node (node (lf 11745222791) (lf 138551887888460) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 1099000919389798492) (lf 1663171) (lf 1663171)) (lf 2039929) (lf 9150287701274697891856)) (node (node (lf 6107144219) (lf 9150666044325327929434) (lf 6107144219) (lf 6107144219)) (node (lf 15101190289) (lf 909804095509299212) (lf 15101190289) (lf 15101190289)) (lf 2023615) (lf 8265006119719660945432)) (node (node (lf 15100813465) (lf 1004400583371014164) (lf 15100813465) (lf 15100813465)) (node (lf 123709890977949) (lf 107759387836454) (lf 123709890977949) (lf 123709890977949)) (lf 3506477) (lf 1135017067730141212))) (node (node (node (lf 4764803079) (lf 1135017069743407162) (lf 4764803079) (lf 4764803079)) (node (lf 102816351084699) (lf 105015977771068) (lf 102816351084699) (lf 102816351084699)) (lf 16040911023) (lf 3244397)) (node (node (lf 3422724115) (lf 13825065036) (lf 3422724115) (lf 3422724115)) (node (lf 118211393167559) (lf 81367618715656) (lf 118211393167559) (lf 118211393167559)) (lf 8255332411) (lf 1008885487811264528)) (node (node (lf 85837127663781805736280076) (lf 4228317192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1089990970954113218) (lf 8117477196528920117260) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 17249050849) (lf 113259898847256)) (node (node (lf 102266259726474) (lf 990873288258060308) (lf 102266259726474) (lf 102266259726474)) (node (lf 1827031) (lf 8117414167024857743410) (lf 1827031) (lf 1827031)) (lf 3473723) (lf 9298167905236374257692))) (node (node (node (lf 11476787339) (lf 9298276008120105762874) (lf 11476787339) (lf 11476787339)) (node (lf 12953559227) (lf 122608700686404) (lf 12953559227) (lf 12953559227)) (lf 111830139851395719213236274) (lf 3187075)) (node (node (lf 1243008891927830532) (lf 1135030259721961548) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 99740291233316286277107722) (lf 134148203675656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 114852675792889672658419804) (lf 85772107743256)) (node (node (lf 221199) (lf 7248535560) (lf 221199) (lf 221199)) (node (lf 8120885273) (lf 882786895388934164) (lf 8120885273) (lf 8120885273)) (lf 3178761) (lf 9150593950447406153752)) (node (node (lf 11745452175) (lf 107758515421222) (lf 11745452175) (lf 11745452175)) (node (lf 133056612319426) (lf 1098981670956531768) (lf 133056612319426) (lf 133056612319426)) (lf 3211591) (lf 1117002670428586030))) (node (node (node (lf 85771571798154) (lf 136352327729216) (lf 85771571798154) (lf 85771571798154)) (node (lf 1564859) (lf 111063493050442) (lf 1564859) (lf 1564859)) (lf 139104933028083) (lf 837769590745808950)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (node (lf 59928551661581) (lf 882782497342275596) (lf 59928551661581) (lf 59928551661581)) (lf 1056863) (lf 100065759117336)) (node (node (lf 2214830105) (lf 882782499154460684) (lf 2214830105) (lf 2214830105)) (node (lf 9224371956382669815962) (lf 1098959680724369428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326229) (lf 7896044218846057807900)) (node (node (lf 12282388627) (lf 1004418177033715754) (lf 12282388627) (lf 12282388627)) (node (lf 1621357445551800420) (lf 909830486070214716) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195219) (lf 900825490804703286)))) (node (node (node (node (lf 1138823) (lf 9150593966940080570422) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161174) (lf 122609103093816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1957999) (lf 1098999263142936668) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 18143082815497) (lf 1117005970708299854) (lf 18143082815497) (lf 18143082815497)) (node (lf 1459208065340948484) (lf 134153237332072) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 8121131065) (lf 100065222246416)) (node (node (lf 10537361547) (lf 9298276029010826690656) (lf 10537361547) (lf 10537361547)) (node (lf 123159128375440) (lf 1098955282677432332) (lf 123159128375440) (lf 123159128375440)) (lf 8658067577) (lf 109961363947544)) (node (node (lf 319523) (lf 122605479067668) (lf 319523) (lf 319523)) (node (lf 123160135155868) (lf 882798990016839722) (lf 123160135155868) (lf 123160135155868)) (lf 3457327) (lf 113260167282716))) (node (node (node (lf 13745036271621) (lf 117660227125306) (lf 13745036271621) (lf 13745036271621)) (node (lf 9224227824150619963546) (lf 1099000917242314812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 62129856946281) (lf 3457393)) (node (node (lf 82814444134824463330082835) (lf 14362001484) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7896134315035445444742) (lf 3758407688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980599003) (lf 117657408552976)) (node (node (lf 88521223348365) (lf 105015977410568) (lf 88521223348365) (lf 88521223348365)) (node (lf 8929206034056095482002) (lf 990868891083964428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018049) (lf 117657945423896)) (node (node (lf 1053944579064422538) (lf 122605479460884) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 17248821469) (lf 7748515314347014651954) (lf 17248821469) (lf 17248821469)) (lf 3408193) (lf 6863008546213539004462))) (node (node (node (lf 13624500363) (lf 1135017070146060352) (lf 13624500363) (lf 13624500363)) (node (lf 16980091067) (lf 1098986069003329604) (lf 16980091067) (lf 16980091067)) (lf 16443662515) (lf 3416479)) (node (node (lf 10537345173) (lf 117661569302606) (lf 10537345173) (lf 10537345173)) (node (lf 981897982089117834) (lf 103361341259784) (lf 981897982089117834) (lf 981897982089117834)) (lf 114852675792886373586534460) (lf 9297861658262689251352)) (node (node (lf 1319067) (lf 666609717040283660) (lf 1319067) (lf 1319067)) (node (lf 1549304248956272664) (lf 81371108671508) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3326217) (lf 9298275989428408090648)) (node (node (lf 1433745) (lf 122610311200806) (lf 1433745) (lf 1433745)) (node (lf 7852630117) (lf 107759387836472) (lf 7852630117) (lf 7852630117)) (lf 3162443) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 9150593972437638709312) (lf 1171471) (lf 1171471)) (node (lf 11806208975238779568160) (lf 1098989367538212938) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 138555110105330) (lf 7084234350616960499728)) (node (node (lf 31337759285257) (lf 131956025983066) (lf 31337759285257) (lf 31337759285257)) (node (lf 12249124504285601103884) (lf 765688906225369100) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 909407) (lf 9297978751853001097240)) (node (node (lf 2214797329) (lf 945832893937762316) (lf 2214797329) (lf 2214797329)) (node (lf 53332555816989) (lf 882803388063301670) (lf 53332555816989) (lf 53332555816989)) (lf 3522845) (lf 900825489059872796)) (node (node (lf 1089973376620322962) (lf 105014769844266) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1925227) (lf 9003002003250161090620) (lf 1925227) (lf 1925227)) (lf 3359063) (lf 8043645207327418089526)))) (node (node (node (node (lf 106662426919046) (lf 900825491073138746) (lf 106662426919046) (lf 106662426919046)) (node (lf 66524279136281) (lf 12818645048) (lf 66524279136281) (lf 66524279136281)) (lf 7584210991) (lf 3162467)) (node (node (lf 1224996691971784712) (lf 16107765872) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 13423386818) (lf 134155384815724) (lf 13423386818) (lf 13423386818)) (lf 140754200477940) (lf 105562780467216)) (node (node (lf 12550627467) (lf 76972189384712) (lf 12550627467) (lf 12550627467)) (node (lf 1728595) (lf 846753702739410956) (lf 1728595) (lf 1728595)) (lf 8658034801) (lf 1135017067461705752)) (node (node (lf 10847144907794593103878) (lf 882786897200971796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 138553499295900) (lf 8117414162626811232298) (lf 138553499295900) (lf 138553499295900)) (lf 3277107) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 909834883244310596) (lf 35738222026781) (lf 35738222026781)) (lf 1657395039200723052) (lf 3424627)) (node (node (lf 14161207443) (lf 16643981388) (lf 14161207443) (lf 14161207443)) (node (lf 13490512069) (lf 1098976173398310920) (lf 13490512069) (lf 13490512069)) (lf 16846250203) (lf 138548129792016)) (node (node (lf 121508719730837) (lf 108858027065352) (lf 121508719730837) (lf 121508719730837)) (node (lf 103367511432038389123694614) (lf 1098955282677858316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162371) (lf 136349643374616)) (node (node (lf 7315365901) (lf 1098983322371915796) (lf 7315365901) (lf 7315365901)) (node (lf 942181) (lf 9002893911361545863218) (lf 942181) (lf 942181)) (lf 3547567) (lf 7084387489496965791790))) (node (node (node (lf 1140957189) (lf 1116998268757835840) (lf 1140957189) (lf 1140957189)) (node (lf 139101174472861) (lf 945864779774967878) (lf 139101174472861) (lf 139101174472861)) (lf 9224480056519836713138) (lf 3473791)) (node (node (lf 5838921751) (lf 136353267253326) (lf 5838921751) (lf 5838921751)) (node (lf 51132458688581) (lf 120953527566344) (lf 51132458688581) (lf 51132458688581)) (lf 1153060609606975708) (lf 95667712540696)) (node (node (lf 1826977) (lf 765688908842614796) (lf 1826977) (lf 1826977)) (node (lf 104576584825608357357895706) (lf 846758100785922068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457297) (lf 9297942725255005323292)) (node (node (lf 1974417) (lf 134153237332006) (lf 1974417) (lf 1974417)) (node (lf 7047274567) (lf 120953527566392) (lf 7047274567) (lf 7047274567)) (lf 3293515) (lf 138550143057966))) (node (node (node (lf 5301739535) (lf 9298276011418640646208) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705568800) (lf 115461539594322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712130803) (lf 8855121781696298680336)) (node (node (lf 87971199107220) (lf 136354475212896) (lf 87971199107220) (lf 87971199107220)) (node (lf 16040714443) (lf 6936777489418304241676) (lf 16040714443) (lf 16040714443)) (lf 2105583) (lf 9150422813661565763608)) (node (node (lf 6509830161) (lf 122604942589964) (lf 6509830161) (lf 6509830161)) (node (lf 68725987057741) (lf 7248216102) (lf 68725987057741) (lf 68725987057741)) (lf 3162407) (lf 8855301932278463594524)) (node (node (lf 2007219) (lf 882810542271004722) (lf 2007219) (lf 2007219)) (node (lf 16040943819) (lf 8117477227315245695044) (lf 16040943819) (lf 16040943819)) (lf 3277145) (lf 109963377213494))))) (node (node (node (node (node (lf 155653) (lf 1116992771199696950) (lf 155653) (lf 155653)) (node (lf 2007189) (lf 105015306715186) (lf 2007189) (lf 2007189)) (node (lf 1126030764498567338) (lf 107759388131396) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244381)) (node (node (lf 9731956871) (lf 123158724870220) (lf 9731956871) (lf 9731956871)) (node (lf 680003) (lf 122610311299164) (lf 680003) (lf 680003)) (lf 16577781975) (lf 7600761199080276983824)) (node (node (lf 10738671764) (lf 9298167937122211463254) (lf 10738671764) (lf 10738671764)) (node (lf 16174932169) (lf 9002812825677532119052) (lf 16174932169) (lf 16174932169)) (lf 2056415) (lf 105563317338136)) (node (node (lf 15100813469) (lf 122605478920212) (lf 15100813469) (lf 15100813469)) (node (lf 12839366271999406604316) (lf 103361341259814) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3326251) (lf 981894680399265820))) (node (node (node (lf 4630618117) (lf 109963645648954) (lf 4630618117) (lf 4630618117)) (node (lf 94905178124558541550665770) (lf 882808887433527356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040943823) (lf 3211625)) (node (node (lf 10805715085) (lf 1008926176720978010) (lf 10805715085) (lf 10805715085)) (node (lf 12027736546106338197510) (lf 990868890009567240) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8389615707) (lf 963880281084444688)) (node (node (lf 51129237020685) (lf 14965587976) (lf 51129237020685) (lf 51129237020685)) (node (lf 12470404365078690807826) (lf 882782499758440460) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8657838145) (lf 1080947480969445400)) (node (node (lf 102816082649227) (lf 945860935041040404) (lf 102816082649227) (lf 102816082649227)) (node (lf 778319) (lf 1098971775352274986) (lf 778319) (lf 778319)) (lf 3309881) (lf 9298122869240100470812))) (node (node (node (lf 10403029131) (lf 9150593969139103825978) (lf 10403029131) (lf 10403029131)) (node (lf 8389140541) (lf 990899676537126980) (lf 8389140541) (lf 8389140541)) (lf 7852679251) (lf 3342709)) (node (node (lf 1243008891927830546) (lf 1135026961187029068) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 99740291233317385855918146) (lf 115454224302088) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 68727329366077) (lf 9298275985030361579536)) (node (node (lf 8117414157133615939724) (lf 12818645000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1108007568553853078) (lf 765693304271880212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293443) (lf 9150566928849641881624)) (node (node (lf 1433647) (lf 12818251814) (lf 1433647) (lf 1433647)) (node (lf 1892547) (lf 990895278289027128) (lf 1892547) (lf 1892547)) (lf 3293509) (lf 9298023799943902789678))) (node (node (node (lf 81000833945388945089052676) (lf 119859653066816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 516151) (lf 1004418179181199434) (lf 516151) (lf 516151)) (lf 1675405039932162148) (lf 963853888912646168)) (node (node (lf 12282159251) (lf 9298276019115222040654) (lf 12282159251) (lf 12282159251)) (node (lf 59928551710733) (lf 666609717644263436) (lf 59928551710733) (lf 59928551710733)) (lf 1153060609204125884) (lf 900819991233216536)) (node (node (lf 1564823) (lf 860290892316508172) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675210) (lf 9002893894868871446548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157) (lf 7084387479601361141788)) (node (node (lf 11289920815357227327522) (lf 882798991828877354) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135255904018630) (lf 882808888037507132) (lf 135255904018630) (lf 135255904018630)) (lf 3490127) (lf 9298276001523035996206)))) (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (node (lf 93696104730989123407757334) (lf 107764957872184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584194637) (lf 990902975944425546) (lf 7584194637) (lf 7584194637)) (lf 3375457)) (node (node (lf 13892968591) (lf 13826064462) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 12818677864) (lf 1728707) (lf 1728707)) (lf 8121147497) (lf 9297861653864642740240)) (node (node (lf 3959644179) (lf 9298276025712291807322) (lf 3959644179) (lf 3959644179)) (node (lf 16175079625) (lf 990868890009927692) (lf 16175079625) (lf 16175079625)) (lf 1958111) (lf 8855301930079440338968)) (node (node (lf 15100813457) (lf 81368088772628) (lf 15100813457) (lf 15100813457)) (node (lf 139103053766813) (lf 7231925411090868355114) (lf 139103053766813) (lf 139103053766813)) (lf 3359023) (lf 10469605404))) (node (node (node (lf 4765048839) (lf 12482871354) (lf 4765048839) (lf 4765048839)) (node (lf 7010609527555859234970) (lf 122608163815484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040714415) (lf 3285391)) (node (node (lf 5570207763) (lf 981897974504865868) (lf 5570207763) (lf 5570207763)) (node (lf 127008023060679) (lf 846758097832804360) (lf 127008023060679) (lf 127008023060679)) (lf 8255135803) (lf 1116971880478769168)) (node (node (lf 85837127663780156267462668) (lf 12818251784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 981902380672499858) (lf 909804097522712588) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249050817) (lf 8265069170114444247064)) (node (node (lf 128655344124075) (lf 1004423673115541524) (lf 128655344124075) (lf 128655344124075)) (node (lf 1827023) (lf 9002857882564526833714) (lf 1827023) (lf 1827023)) (lf 3506491) (lf 9150666010240467468316))) (node (node (node (lf 13624270987) (lf 109964048302144) (lf 13624270987) (lf 13624270987)) (node (lf 106115557187741) (lf 107759388057668) (lf 106115557187741) (lf 106115557187741)) (lf 16577896691) (lf 3219847)) (node (node (lf 86321931657363) (lf 1117024657037197388) (lf 86321931657363) (lf 86321931657363)) (node (lf 99740291233317385788735498) (lf 882808885621522440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 114852675792889672658419772) (lf 8264843990133075312664)) (node (node (lf 188431) (lf 134153237331976) (lf 188431) (lf 188431)) (node (lf 8120967193) (lf 909808493555810324) (lf 8120967193) (lf 8120967193)) (lf 3211529) (lf 9298167903037351002136)) (node (node (lf 16040452267) (lf 122608700391462) (lf 16040452267) (lf 16040452267)) (node (lf 7315726437) (lf 909834881834975288) (lf 7315726437) (lf 7315726437)) (lf 3227975) (lf 11677564974))) (node (node (node (lf 9664831626) (lf 138551351017536) (lf 9664831626) (lf 9664831626)) (node (lf 1564855) (lf 122609103339594) (lf 1564855) (lf 1564855)) (lf 16712114419) (lf 1638595)) (node (node (lf 14429905047) (lf 136353804124246) (lf 14429905047) (lf 14429905047)) (node (lf 59929625468941) (lf 990868890009780236) (lf 59929625468941) (lf 59929625468941)) (lf 1007727) (lf 8043600154838469885976)) (node (node (lf 2214830097) (lf 891789698409218060) (lf 2214830097) (lf 2214830097)) (node (lf 1810525) (lf 93462246801446) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 8264979100320919928860)) (node (node (lf 16308953267) (lf 1004423674591936554) (lf 16308953267) (lf 16308953267)) (node (lf 1621361843598311524) (lf 945859282820808764) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227987) (lf 864791189114060854)))) (node (node (node (node (lf 1204359) (lf 9298167919530025418806) (lf 1204359) (lf 1204359)) (node (lf 135252682399894) (lf 115461539381304) (lf 135252682399894) (lf 135252682399894)) (node (lf 7584211051) (lf 134148204101736) (lf 7584211051) (lf 7584211051)) (lf 3490145)) (node (node (lf 10035172900632860393480) (lf 14362935382) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940561512599404548) (lf 134155384815720) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8121032761) (lf 9150404794865009737744)) (node (node (lf 12550643867) (lf 9298276037806919712880) (lf 12550643867) (lf 12550643867)) (node (lf 131955221397648) (lf 7231970430594467725324) (lf 131955221397648) (lf 131955221397648)) (lf 8658067569) (lf 927851484602286104)) (node (node (lf 352291) (lf 860290892853379092) (lf 352291) (lf 352291)) (node (lf 1135030266232520860) (lf 93465468141610) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3506479) (lf 8265069172313467502620))) (node (node (node (lf 9739988966106397196292) (lf 123157785346106) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9224227823600260169882) (lf 891820484734795844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 70926084186217) (lf 3482023)) (node (node (lf 10134659219) (lf 14630469708) (lf 10134659219) (lf 10134659219)) (node (lf 8486430125394151096454) (lf 103358119854088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980598971) (lf 123154966773776)) (node (node (lf 121506840682637) (lf 107764957872136) (lf 121506840682637) (lf 121506840682637)) (node (lf 1761367) (lf 9003001976861882023948) (lf 1761367) (lf 1761367)) (lf 17248952545) (lf 119856968712216)) (node (node (lf 4093992973) (lf 105013293449236) (lf 4093992973) (lf 4093992973)) (node (lf 15101304993) (lf 8117450195821876772914) (lf 15101304993) (lf 15101304993)) (lf 3473729) (lf 7084369475098456277038))) (node (node (node (lf 7453250302387237781643) (lf 12885524544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 139100906021021) (lf 1099000917779185732) (lf 139100906021021) (lf 139100906021021)) (lf 16577880275) (lf 3506557)) (node (node (lf 85772108734610) (lf 119860592590926) (lf 85772108734610) (lf 85772108734610)) (node (lf 1053955576127045770) (lf 990899676335603720) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139105067245789) (lf 6715398552731947221016)) (node (node (lf 1319063) (lf 1004384090159480844) (lf 1319063) (lf 1319063)) (node (lf 1794139) (lf 1098959680723943444) (lf 1794139) (lf 1794139)) (lf 3326221) (lf 7084333436405832597532)) (node (node (lf 1974447) (lf 12818645030) (lf 1974447) (lf 1974447)) (node (lf 7315693637) (lf 990902974870536248) (lf 7315693637) (lf 7315693637)) (lf 3195211) (lf 123156980039726))) (node (node (node (lf 1140973579) (lf 9298167925027583557696) (lf 1140973579) (lf 1140973579)) (node (lf 11806492703664705601592) (lf 1099000918181838922) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121147479) (lf 900803498021683216)) (node (node (lf 1677893641) (lf 136354072559706) (lf 1677893641) (lf 1677893641)) (node (lf 12322920488879339945998) (lf 765688909446594572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 115457138689183988937637950) (lf 7084387477402337886232)) (node (node (lf 4362346521) (lf 990868890211549196) (lf 4362346521) (lf 4362346521)) (node (lf 68725718605901) (lf 1098976173398310950) (lf 68725718605901) (lf 68725718605901)) (lf 3473695) (lf 864776895462899740)) (node (node (lf 1548467) (lf 122606955888682) (lf 1548467) (lf 1548467)) (node (lf 7315742795) (lf 103361341620284) (lf 7315742795) (lf 7315742795)) (lf 3408215) (lf 8265006136212335362102)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 66524816023577) (lf 12818677816) (lf 66524816023577) (lf 66524816023577)) (lf 7449960527) (lf 3195235)) (node (node (lf 1224996691971768328) (lf 16644636792) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1614018) (lf 666609712007053320) (lf 1614018) (lf 1614018)) (lf 16712122612) (lf 8265006115321614434320)) (node (node (lf 14698111115) (lf 105013292728328) (lf 14698111115) (lf 14698111115)) (node (lf 63228026216531) (lf 846753703007846412) (lf 63228026216531) (lf 63228026216531)) (lf 8658034785) (lf 927825091357147160)) (node (node (lf 10847144912192639614982) (lf 1004410478975811604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1826911) (lf 9002857878166480322602) (lf 1826911) (lf 1826911)) (lf 3309875) (lf 131951865233436))) (node (node (node (lf 2885787659) (lf 9298122885732774887482) (lf 2885787659) (lf 2885787659)) (node (lf 4094124061) (lf 1004413780731969604) (lf 4094124061) (lf 4094124061)) (lf 1657395039200723048) (lf 3178869)) (node (node (lf 14161240211) (lf 16912449612) (lf 14161240211) (lf 14161240211)) (node (lf 13490503876) (lf 103358120001544) (lf 13490503876) (lf 13490503876)) (lf 16846250171) (lf 9298122862643030704144)) (node (node (lf 121508719730829) (lf 111057050353672) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211661586583) (lf 81367618863124) (lf 118211661586583) (lf 118211661586583)) (lf 3187075) (lf 138548666662936)) (node (node (lf 164933992415274) (lf 1099000914557960212) (lf 164933992415274) (lf 164933992415274)) (node (lf 942183) (lf 1098976173398753330) (lf 942183) (lf 942183)) (lf 3178821) (lf 102266258800686))) (node (node (node (lf 1946296333) (lf 1135012667535753280) (lf 1946296333) (lf 1946296333)) (node (lf 16980091037) (lf 108858631249990) (lf 16980091037) (lf 16980091037)) (lf 2007157) (lf 3506559)) (node (node (lf 10268893331) (lf 138552290541646) (lf 10268893331) (lf 10268893331)) (node (lf 59928551710789) (lf 666609714423037964) (lf 59928551710789) (lf 59928551710789)) (lf 1153060609606975676) (lf 8264925054926368129048)) (node (node (lf 1269911) (lf 801717705861644300) (lf 1269911) (lf 1269911)) (node (lf 121510733439179) (lf 846758101054357524) (lf 121510733439179) (lf 121510733439179)) (lf 3490065) (lf 7084369465202851627036)) (node (node (lf 131954281660560) (lf 134155384815654) (lf 131954281660560) (lf 131954281660560)) (node (lf 7047274535) (lf 1098999263142838328) (lf 7047274535) (lf 7047274535)) (lf 3342667) (lf 8855446057362144362542))) (node (node (node (lf 5301723147) (lf 113263120072780) (lf 5301723147) (lf 5301723147)) (node (lf 1153027620231151776) (lf 115455969452114) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16712130791) (lf 9150269686876188377104)) (node (node (lf 87971199107220) (lf 138553498501216) (lf 87971199107220) (lf 87971199107220)) (node (lf 13893197967) (lf 7231925394598193938444) (lf 13893197967) (lf 13893197967)) (lf 2105567) (lf 9297996766251510611992)) (node (node (lf 6510092321) (lf 76973062479884) (lf 6510092321) (lf 6510092321)) (node (lf 53332555702301) (lf 882808885621522470) (lf 53332555702301) (lf 53332555702301)) (lf 3211559) (lf 9150449837458353291292)) (node (node (lf 16443138197) (lf 882803389875388466) (lf 16443138197) (lf 16443138197)) (node (lf 16040943787) (lf 909834883848290372) (lf 16040943787) (lf 16040943787)) (lf 3359067) (lf 13423263798))))) (node (node (node (node (node (lf 286725) (lf 9150512902146787754038) (lf 286725) (lf 286725)) (node (lf 134153036513428) (lf 122607492759602) (lf 134153036513428) (lf 134153036513428)) (node (lf 62129722712141) (lf 1098986069003403332) (lf 62129722712141) (lf 62129722712141)) (lf 3277149)) (node (node (lf 13892722831) (lf 131954818023500) (lf 13892722831) (lf 13892722831)) (node (lf 1614019) (lf 120953527591004) (lf 1614019) (lf 1614019)) (lf 16577781943) (lf 85771570872336)) (node (node (lf 1269787) (lf 9150593986731289870426) (lf 1269787) (lf 1269787)) (node (lf 13893181585) (lf 846753699786588172) (lf 13893181585) (lf 13893181585)) (lf 2023663) (lf 7896071238244798824472)) (node (node (lf 10805780625) (lf 860280997248581652) (lf 10805780625) (lf 10805780625)) (node (lf 12839492374438441861148) (lf 1098981670956531750) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3391789) (lf 1008916278163537948))) (node (node (node (lf 4630683653) (lf 13423296570) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558541550665754) (lf 945860937725395004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943791) (lf 3309929)) (node (node (lf 1187981) (lf 1117012567778066522) (lf 1187981) (lf 1187981)) (node (lf 12027736550504384708614) (lf 76973061799944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389615675) (lf 1117002668415320080)) (node (node (lf 85835946946058649289785356) (lf 105014769303560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12470512453668770955282) (lf 882782500026875916) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 17249050873) (lf 1116976278525280280)) (node (node (lf 129205167055019) (lf 945837291984273428) (lf 129205167055019) (lf 129205167055019)) (node (lf 1843423) (lf 97863783088178) (lf 1843423) (lf 1843423)) (lf 3359035) (lf 8855446047466539712540))) (node (node (node (lf 11476770955) (lf 9298167921729048674362) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311901) (lf 107764958167108) (lf 68723839311901) (lf 68723839311901)) (lf 7852679219) (lf 3252619)) (node (node (lf 1243006692703223812) (lf 1080987063388209228) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 99739700883462732043010058) (lf 6979780616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727329235005) (lf 6715317487938654404632)) (node (node (lf 270363) (lf 6980100104) (lf 270363) (lf 270363)) (node (lf 8120967255) (lf 9002812830075578630164) (lf 8120967255) (lf 8120967255)) (lf 3318163) (lf 9298140881439586730008)) (node (node (lf 11142328850567594852366) (lf 14965735462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990891) (lf 103361072824376) (lf 1990891) (lf 1990891)) (lf 3342661) (lf 109962840342574))) (node (node (node (lf 86321394720907) (lf 123158187999296) (lf 86321394720907) (lf 86321394720907)) (node (lf 516143) (lf 990902975072010314) (lf 516143) (lf 516143)) (lf 1675407238955417700) (lf 1008889885857439768)) (node (node (lf 14429642899) (lf 119861129461846) (lf 14429642899) (lf 14429642899)) (node (lf 59929625468997) (lf 76969572352012) (lf 59929625468997) (lf 59929625468997)) (lf 1056891) (lf 819738700165857304)) (node (node (lf 1826967) (lf 846753702135431180) (lf 1826967) (lf 1826967)) (node (lf 9224371956933029675162) (lf 909808495569223700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077) (lf 900822190524940316)) (node (node (lf 11289920813158002606098) (lf 1004410480452206634) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66528037642341) (lf 882808888305942588) (lf 66528037642341) (lf 66528037642341)) (lf 3539279) (lf 8264979114614571089974)))) (node (node (node (node (lf 155659) (lf 138550679928886) (lf 155659) (lf 155659)) (node (lf 104465887019158) (lf 107758515421240) (lf 104465887019158) (lf 104465887019158)) (node (lf 8389501005) (lf 111057923014730) (lf 8389501005) (lf 8389501005)) (lf 3408225)) (node (node (lf 1187857) (lf 963883583377424462) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 7248609375) (lf 1613893) (lf 1613893)) (lf 8121131113) (lf 95667175669776)) (node (node (lf 6107389979) (lf 9150666047623862812768) (lf 6107389979) (lf 6107389979)) (node (lf 15101141137) (lf 76972793724940) (lf 15101141137) (lf 15101141137)) (lf 1958079) (lf 9150449835259330035736)) (node (node (lf 15101075617) (lf 105013293023252) (lf 15101075617) (lf 15101075617)) (node (lf 139103322218653) (lf 9002812842170206535722) (lf 139103322218653) (lf 139103322218653)) (lf 3408175) (lf 1008892084881031196))) (node (node (node (lf 13355835527) (lf 1008908577555447866) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029098) (lf 105015977803836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8855513644349823500462) (lf 3375473)) (node (node (lf 3422773267) (lf 1008919572671742028) (lf 3422773267) (lf 3422773267)) (node (lf 127008023109831) (lf 81371108376584) (lf 127008023109831) (lf 127008023109831)) (lf 16980599027) (lf 113259361976336)) (node (node (lf 85837127663781805736230924) (lf 6375800840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1089988771729391762) (lf 909804097791148044) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249018097) (lf 9150512885654113337368)) (node (node (lf 128654538793098) (lf 105013293416468) (lf 128654538793098) (lf 128654538793098)) (node (lf 1843297) (lf 7305793456577180106802) (lf 1843297) (lf 1843297)) (lf 3350935) (lf 9298239962830412316700))) (node (node (node (lf 11476885643) (lf 13423345728) (lf 11476885643) (lf 11476885643)) (node (lf 139101174472891) (lf 122608700719172) (lf 139101174472891) (lf 139101174472891)) (lf 16846332147) (lf 3375485)) (node (node (lf 10268876947) (lf 1135039055815114828) (lf 10268876947) (lf 10268876947)) (node (lf 129207314800843) (lf 909830483788398600) (lf 129207314800843) (lf 129207314800843)) (lf 114852675792889672121417788) (lf 8855139800492854706200)) (node (node (lf 516111) (lf 134148203995144) (lf 516111) (lf 516111)) (node (lf 189124053827670) (lf 990873288056438804) (lf 189124053827670) (lf 189124053827670)) (lf 3260681) (lf 9150666008041444212760)) (node (node (lf 1071961176664260750) (lf 122608834625574) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852597349) (lf 990899676335603768) (lf 7852597349) (lf 7852597349)) (lf 3260743) (lf 1008901980485681198))) (node (node (node (lf 10470137994) (lf 9150566950839874437184) (lf 10470137994) (lf 10470137994)) (node (lf 1564847) (lf 111063493083210) (lf 1564847) (lf 1564847)) (lf 16980549875) (lf 5756068777307456864272)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12249124496039062568972) (lf 76972793577484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1007711) (lf 8264961083723387158552)) (node (node (lf 4362346525) (lf 909804096918732812) (lf 4362346525) (lf 4362346525)) (node (lf 53332555817037) (lf 846770192460890150) (lf 53332555817037) (lf 53332555817037)) (lf 3473693) (lf 9150422815860589019164)) (node (node (lf 12550824083) (lf 105014769811498) (lf 12550824083) (lf 12550824083)) (node (lf 1621361844068098150) (lf 990895279094595644) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3277139) (lf 7600923349557583544374)))) (node (node (node (node (lf 1204363) (lf 9150666024534118629430) (lf 1204363) (lf 1204363)) (node (lf 35737953558553) (lf 122609640030264) (lf 35737953558553) (lf 35737953558553)) (lf 7584211047) (lf 3514795)) (node (node (lf 1224988445433233416) (lf 14631370842) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1459221259480481796) (lf 134153237332076) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 140754200477940) (lf 102264245534736)) (node (node (lf 14698127515) (lf 14965792806) (lf 14698127515) (lf 14698127515)) (node (lf 131956429406352) (lf 7453331359479384997900) (lf 131956429406352) (lf 131956429406352)) (lf 8658067553) (lf 13423018008)) (node (node (lf 417827) (lf 1004406080929234964) (lf 417827) (lf 417827)) (node (lf 1135030266232520860) (lf 93465736577066) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162419) (lf 117658213859356))) (node (node (node (lf 1188959098322862084) (lf 131953878499386) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1548349) (lf 1004411581708681284) (lf 1548349) (lf 1548349)) (lf 13577380161132323242088) (lf 3506545)) (node (node (lf 10403094675) (lf 15033172044) (lf 10403094675) (lf 10403094675)) (node (lf 8486466154191170060422) (lf 93462246801416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846315739) (lf 131951059927056)) (node (node (lf 103914386137229) (lf 107758515421192) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839151175) (lf 76973062553612) (lf 5839151175) (lf 5839151175)) (lf 17248821441) (lf 123155503644696)) (node (node (lf 7315365931) (lf 81371108990996) (lf 7315365931) (lf 7315365931)) (node (lf 1153045214564941984) (lf 882803390479368242) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506497) (lf 100067235512366))) (node (node (node (lf 1155085) (lf 1008911876090331200) (lf 1155085) (lf 1155085)) (node (lf 12953559197) (lf 909835982755938374) (lf 12953559197) (lf 12953559197)) (lf 16846315731) (lf 3539325)) (node (node (lf 3691192343) (lf 123159127523406) (lf 3691192343) (lf 3691192343)) (node (lf 1053962173196812426) (lf 107759387836424) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141304224719069) (lf 6862972505321892069400)) (node (node (lf 1319055) (lf 105012756004876) (lf 1319055) (lf 1319055)) (node (lf 51133398278219) (lf 7231970434992514236436) (lf 51133398278219) (lf 51133398278219)) (lf 3375377) (lf 95667980976156)) (node (node (lf 1581201) (lf 12818677798) (lf 1581201) (lf 1581201)) (node (lf 7852564549) (lf 111057922768952) (lf 7852564549) (lf 7852564549)) (lf 3244363) (lf 131953073193006))) (node (node (node (lf 1140973575) (lf 9150666030031676768320) (lf 1140973575) (lf 1140973575)) (node (lf 96718788228421268288241696) (lf 115461539561554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121147447) (lf 83572547584016)) (node (node (lf 3825410069) (lf 138553095848026) (lf 3825410069) (lf 3825410069)) (node (lf 12322920488879339913230) (lf 9002776796880513089548) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2105595) (lf 102264782405656)) (node (node (lf 6509830169) (lf 105012756545548) (lf 6509830169) (lf 6509830169)) (node (lf 51133398229021) (lf 103358120001574) (lf 51133398229021) (lf 51133398229021)) (lf 3490079) (lf 105563585773596)) (node (node (lf 16443220147) (lf 1098971775352168490) (lf 16443220147) (lf 16443220147)) (node (lf 7315742763) (lf 1098981670956892220) (lf 7315742763) (lf 7315742763)) (lf 3178841) (lf 8855301946572114755638)))) (node (node (node (node (lf 1409359877) (lf 8265006138411358617658) (lf 1409359877) (lf 1409359877)) (node (lf 1405189058262908952) (lf 134153237332024) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 7449731119) (lf 3309923)) (node (node (lf 9731956877) (lf 16913072252) (lf 9731956877) (lf 9731956877)) (node (lf 1630279) (lf 76969572139016) (lf 1630279) (lf 1630279)) (lf 17181909238) (lf 9150449830861283524624)) (node (node (lf 14698373275) (lf 81370235961352) (lf 14698373275) (lf 14698373275)) (node (lf 50033618214931) (lf 9002857861673805905932) (lf 50033618214931) (lf 50033618214931)) (lf 8658034753) (lf 10201169944)) (node (node (lf 1400875) (lf 891794096455729172) (lf 1400875) (lf 1400875)) (node (lf 794719) (lf 7453367404769078444074) (lf 794719) (lf 794719)) (lf 3326259) (lf 136349911810076))) (node (node (node (lf 5033271307) (lf 8265123232001670463546) (lf 5033271307) (lf 5033271307)) (node (lf 8389107771) (lf 945863686705791044) (lf 8389107771) (lf 8389107771)) (lf 1657395039200706664) (lf 3195253)) (node (node (lf 14161436819) (lf 1008923970718318668) (lf 14161436819) (lf 14161436819)) (node (lf 1663051) (lf 107756703383560) (lf 1663051) (lf 1663051)) (lf 16846119099) (lf 9150593946049359642640)) (node (node (lf 6936696433977169445004) (lf 115455096930312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 135804116066455) (lf 846758097832951828) (lf 135804116066455) (lf 135804116066455)) (lf 3195139) (lf 8043744270026546003992)) (node (node (lf 164933992267788) (lf 105014769303590) (lf 164933992267788) (lf 164933992267788)) (node (lf 106994141370981130044981282) (lf 1098976173398786098) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205) (lf 105564793733166))) (node (node (node (lf 42333143965709) (lf 113262583201856) (lf 42333143965709) (lf 42333143965709)) (node (lf 1135012671898730652) (lf 108858899685446) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 68727597867123) (lf 783709901133471768)) (node (node (lf 10268893319) (lf 8855419053356566134862) (lf 10268893319) (lf 10268893319)) (node (lf 42336231399437) (lf 6936642381429482881036) (lf 42336231399437) (lf 42336231399437)) (lf 9445872513900345000124) (lf 9150368770466037219352)) (node (node (lf 1269903) (lf 1004400582834143244) (lf 1269903) (lf 1269903)) (node (lf 138003542139083) (lf 7453367392674450538516) (lf 138003542139083) (lf 138003542139083)) (lf 3522833) (lf 100066027552796)) (node (node (lf 1466419) (lf 105014769418282) (lf 1466419) (lf 1466419)) (node (lf 6912794663) (lf 7248609336) (lf 6912794663) (lf 6912794663)) (lf 3391821) (lf 9150593962542034059310))) (node (node (node (lf 5301723143) (lf 1638476) (lf 5301723143) (lf 5301723143)) (node (lf 565315) (lf 122609640243282) (lf 565315) (lf 565315)) (lf 16712130775) (lf 9297843639466133225488)) (node (node (lf 87971199107220) (lf 136355548954736) (lf 87971199107220) (lf 87971199107220)) (node (lf 16040714439) (lf 8117369110137863028748) (lf 16040714439) (lf 16040714439)) (lf 2105535) (lf 900825488791437336)) (node (node (lf 10805813401) (lf 1098955282677751820) (lf 10805813401) (lf 10805813401)) (node (lf 68725987057693) (lf 891816085010481190) (lf 68725987057693) (lf 68725987057693)) (lf 3260711) (lf 9298023790048298139676)) (node (node (lf 1548437) (lf 1004423675128807474) (lf 1548437) (lf 1548437)) (node (lf 16846250187) (lf 909834884116725828) (lf 16846250187) (lf 16846250187)) (lf 3391835) (lf 1117002670965456950))))))
set_option maxRecDepth 524288 in
private def p17953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19642d3461d8c5a1902303c62d0c0d17ee31685fa8c0b191c30245d78c8e175a2fcc64d0bf115e632585788a77192c29d45e98c9617a227ac65b09e9186e32e84f4889718ec22543bf8c3a0efa2bcc61b077d15de31083be8aeb187c1df41518aee05422b0c57502a115262bc81508167158405940118a9200422a2c545002114fe29f80108a7714ec008422784c6089a114c26304510d661d0835886770e8c19d42f7874a0bda163c283058d0b2e14182ca858b0a0c1624327850a0c9a642c26b190931ae1348c6a98f30e9c63c4c6d84d631b263bc28d18ed30c60bd8c4296c714945b1428b851630c2619c28b18652e2e1458b8a8bab09fc2ea42d585160b52153c281054d073e13781ce86030eb4180436587520d9216cc28b05b10b4e14582d285a30a2c168421184da084210ac26d042908d61358234845f09ac117422d84d608b2199c28d06650cb6146832c856f0a2415b434587560d121a1c3ab0685083e136820e842709b410942b985120ae215ac28905690ac614482b085670a2415942d785160b5a198c28d06610d061d5834084fb09a413e43b7874e0eda1b5c3a906d50d9e1d4836686d30ea41b4432b851a0caa2ccc3ab0b3117be13685ee96db2b9c5bd81b916d9324601382968b4319242d04c8f88ca323614b85c50c852dbe5c28b6f03722ba2645c5690c8532260c58102990f12d425781f28117022c044801a852f09fc14b432f851a0cba2b9c5bb0ae5321625a822e8847069c1174421884610841e54c8384da03841074c8189f2140426d4c7f84fe009c0638c4d052d0cbe22c80bf065d31f638782390df531ee1d3818b0a560eda118c26b046131e60c583b68b0b16bc2c24c7781720cc2195c3a907560caa0f3c19703cd31d60bf80fa98e71e7c638c839047621aa637c28d01720cba636c4b5046131ae296827c98d30f6c01583ed18cf00e4313c6270aa3182c2a84b2984d2062412c827c8b1b2ca42c64c6580f20722119c26b0465318e08a814498c3100c02981b098bf0f441f64c5d8856109c1e542ff857a0bfc15c4b2b8d4601743c04b278da2017433e4b2381f203d456e4b2196422c9c59182dd16652c9e5908b2b05b62c9a597c3d1052d2cae1708b21965e2cac1738b2098b72adc07a8b4498b3140427b849e98070b8c16f8c0298af00946284c5582a6314e0ae80fc98a30f5414c45c58c161712627c15302ba040a2b4c60b0ad131362e3856b8b5e15aa553c2e705d22a9a625c2690a6e063c13e4c498836099c03c81c6988f19443298630988b106c205843a84ef146413b4c43873e14841d84c4185120eb41d582b8987f03e407a8b4a987b03d406345978c96165a082c40b081a232a080c10102aa0412105c265041530ee2a685be98730d2438f4b6384c22d8a14ac021052930de144802f011a0ae261ac3490e7930ce02482d29863045c08982d2985f19642c64129873e0ec40948c2d8c1e15b6329856c9853038c0814bb996521782258c4b1095e0f2a16ac04905a92ede0a58098974712cc1c684e09743042c1ad4b8b80920b5a5c4c39f02fa2d8c1d88b718b6e185630b861496c705f413d4b6181c2062408142a787be00b4153454d8c9a1532250c0a700d9127625084f909392d7e2e485bc9683130c2334ae582420322315c6470c552b8626284668bdf122407682128ba7174c32585bc8bab0f5c01382988b33122407683428acf18b42b3457b808e01a229ec28b0806014c16a4199969208045aa4007800e001429e4033816e02d40b44009806601e4004829d0332008400f857b16c515f62cb864b0c7915ee10281f918122f4c5dc8b8b092230a22a0cae50af50666010801f16c206645d0400980f201ec04780090b3113961d6842d0601138e27184f709c900265c4829d16e2002229ec44703cd0026010801f00da011c0248b5f0bde2d041e6800900060f74570857b0afa14f42a086230baa0fac20682c896e300840ff820500da2e8c0238bb716e206dc5be4ba380e201b409b804717d206dc5d14bb7879a0f74570857b0a7a188c1f68491178206dc5c94ba1840a301a5c4c29d1741174630585d0833307e45e88007000a00045db819917112e8600f802116c20084038806d026e011c5f28b9f836e2e822ccc0790b312ca632c862e9603192c2e94599806616622e4c53d0b912b86003800107ba066a2ccc599053a2b82575c5c915cb192c3114ae1804200745708aea8b33166457245838c96160a57ec0e302d117be1fb83f5173d150e2a185ee8c4b15043124aef87da0ef42304ae5803a2bba2cdc5430b35172e2a085ca95c3008400e801f15c22c2457e82051852124459445db8bae191c2f6429b850e0a6a2ccc01d003e001c00280010bb62b941028b0f1672066610484470332079c2be864d0b312bf657081f915f90a76143829c8bb72c040fc8ae48a8f151c2ed4c29800e0004104821f18520662615c64b0af530a62bd864b0b45309e1ee83ec984b0274611c6130ab718d42ad4c2181d2039400d40dd81be037400d414f829e052c2538229099e169c32c864e84f3098413c409580ba025260fc6b90d6a0d1c35948c18e4e23241a488c0983b05fc07081029837306c5eb82eb1799306e17282df17a52f8e1758be29833306458e82e917e1306617582e71631305e27f84f7022a08c2149c27f0525) (ReplayFast.packedGroup 6 0xfb2540ca81004200744b44a81926a009448c47eb87b60faa229c7eb043621420f9c0ad04d609b441081f308a62a0201ec03d007e278c3908a3893b700842e385bf0aa6189401c821b18bd230630e84648e4309ac13781b38806014c0d940bd866a22fc05e87208e4f1c9c391c9db10090cd619a88c1068e0d2c39149db842e086c42d463b8156276c645863a93b70f3c4ed46718ce2086433949db888e260a4ebc0f90071275617c853c93930cdc47649c587b609924e0c35d171526fe07b80c69307123c23249238f6a086c36c482184d609b43fbc0bf08b207ca371c87704361fda2cec59d12ae26fc4e2826b09fe09b4285826913aa1b8c4c1820503f207fc4ed8499138227242488c7304461fa40698821042e31f2371c59d12ae26fc4e2816504d6056413682690182275c68781fb040227044e48223124603ec07986e30432091463e84710df9343e06089d50b3a255c4df89c502ca09ac27f81590a1609bc4ed84990922248c07d80f30dbe068437d49d7818216744ab89bf138a0594135815904de09a449180fb01e61bd40d086d892af09ac1378d0c8b3b27140b284ff02b2142c13489d703fe08044c189db0b3a275424c8491124603ec079870e8b3b27544ab89d703fe260c011820113b607d44e089c5079e16724ebc957139206ec4eb459d888e02ac68781e70b3a165c2b4863d018e08742324d0f8432085c0638c8b08c9343602381aa9a170f6c62f4d0984de09a40ee4d078a4632860bc8ca08ac714ec2b180c6999f0204667408581c603f2041c083010a006a682cc5704f532f60c283b68c9f09240d08cbc848309043274d03883210ea680cac901ea2d4a256c171095904160828911081e231a606cc0d17be124c60a4c0d891e12545f048e9869623a25fdcb210c5a2fec1758c0c817b0d3446040bb817a02ec0b44cff881a1d4265cc37b06fa1e82252c519094a0dd465c4cfd84d604540b44cfb822a08ca67cc18318d5327611c81a1193933de114827919eb16a42d94ce999d20a62622c17d188916b608a8c6c895b04242568373045216b40954bb782da15742b88bb699833304611cc2301313376290817b19b915862b0809899e700a40ce4cf182e2330204dc079013618d2677c0ed0689053e0d0814e8cb3145c32c4ced8342312232bc51502da102c2f3c05d0c9915262a485e68b5b15c42d6464f8212129c32b812a844f102c327410d821a089a675c5550b8d33a61f68ce78c4a16fa672c24319c10ade1f182b699c7045c1c581448bff17fc3074ce184f2337e09585710b6d337620c807b0c99336e2048cc68b1b185414041138b1a10ea088c1110226006a66cc45118dd15862ad85608bc717fc2f14cd78a6e0eda665c41b00f218343098c2f0ab618846248ccb0131335627c850109c1334e28c8245196d33461608ccf883e0bd2666c41f038d332e0dc843a999312cc1c484e0998f01e420d864c998b042411d812a965f2cbc04c4cc380f20262660c37f0a2e0a0265fc19f189132f608484a704512bf61d58afc9977146465cc279099e187c2d94cb782f2018465040cd819a006a65ac1a104512dc60be8b709967017403c81a101323124658cc2f0aad32be25682c106b532b604082f6995705b402e807908361454654c40b0c99329e1bf8b88994b12fc1b54b8982e201746188b890c26052c2ad8098994701e4650c27918ae026264fcc030875195e26785738ae6195a64ec10f095a08a264dc19f038d196632c8280976f2edc0954c9998ae09e264bc11706d1324e20c82f4985b12941ad4b8982e230b2327c515192630c221fc4a70c6a106c0d0862f185e169c5c481c6829f129c267814f0c9e30bc0e34439887e13a421c4c9582de323a649c60f0c26187c3108c64991f148c13c4c65899e13b421d4c578aba16da628c279038616242da4c458a4a09e2616cc31185a04aa5b8c52504f22dc41404c3d821204aa612c04900dd300e2dc86389743018c20681c29713052c1144b418502157e30a86368137157c04d4b2f8bc2155a577c5430b85197662384ce8cb7058c0814659899e187c30746538b8a15d2328c17b00c23094140464d813210ec2afc55f0c71192e1eb8c8e8c930aac1a24647833e08a2320c3cf15dd04a60b881288c77007c61e46358a2a3112319c3d3168109861308b88812b05b404a442384de108a316c2e51805185e1758c568c170084597460184ce319213bc26104ed0ec613f8c50852b09fc14a42cd87422e820f1c19703c509ee130827a838f099c0e341a3832a068a150c28305990a061cf83b084cb0a04150420d84ca08320cec1930339066e0c9819a8393099c0e442c985060b22112c263044907960cb81e484eb098413a427384c209ca2ddc02705250a4613f8290853309fc14c42a385020a8a152c28105490aa614082a886470a141914329850a0ca2192c28506490d6e1d0835a85eb0e9417a45498b761522059c5bb016516e62dd85b88abf16ec2af41518c2e05422b8c6170ae1179630b85e48b5f185c300455d8c2e1572008c5af002115562d785548aa716bc2a9459f8b5e167a2a2c60b0a89182630586088c4318d431945938c6a164a2c4c6350b11112e324844a8c3f194c32845ff8ca617fa2efc6530bbd16a632985a88b0f194c2c345fd8cb217f22f9c6590be5178632c85e08b4f)) (q (ReplayFast.packedGroup 6 0x130c28284fd09b6000c284899309320c86248890285c726e416c8955135a141427e83a702b605841d481fb0402262c1188143132e138426485690446262402381ab03a615ea16cc32107220b8c16c81b913110e460018321079a0b8c16c83a9075a0a7463e84110722279c4748a43032a0fdc14283bf0b960b4c16880130782310451b8337054e27321c8c00305c60c841c884110c560b6410289f9079a009417582990b86187416c83a70752123c23084c5098231dc4f0462b83720c82208cc7d0c5611142248205082118ae16c81b913d50fce6738c5e87230a7400183cd05b20e440dc89ed13ce09fc63e89eb0c2e170c2df861d0c4a0fcc222862a87e7000c1f98c5e8c57130c230441183f228221f9c00307ba08144ee43918006123c16c8205037227e2190c00313720c841e783908643000c17189b918fa29fc16c89f506420ea41d682d107e60a745278025082215562de829688230a140ca8579089207e45034391840a2a6a190c3dd13b10b8e1908d2d05c50cd65418491142d0c8617189a3053a2674012800307a20b7c14c85c10c56171c2aa803f074e0ea41d683930722048426089b900ca0fd44108410863714ec190857885c7015c0ad816106360b8c4d68141066911a61ee8984866b26f400184fd074e142424b848f11ce23ec1b9879e85c70c6c19a846911ea234c17184fd0a12125c45d48d3866a0c6c23488f518fa0e9c1d583a911a6123c00148f5800629d44bd848f11e925ee27e8509092d23d663e8a65113a0eac15d89c914b115262a482f491d30f744e64469866a0c6c00184fd0a12125c2348a3d14aa123c473835718fa290a473c3a911e911a6284831b09fa125c19a800311ce123c23448e78006142427e849708d2125451048d395060d5c478834711cd11a62348a7518fa0ea4541835711e911a601283d1074e0ea469185c30c3a23d447d837108d10cd618d83349043023c2188316866b29a454482e51516000c27e8509092e123c45d432d83f227fa18dc205134626b464589a90a0a0c6a152c3a9075a30ca03fc02d07be0a92001c50909fa01fc1d383ab000623a424f88fa80ff000c1d383ab07520d24473807f11de0dc41c88a8480ff000c1a483ab069a23b4238807e864f22541a4889880ff01fc193432b91b60d2c4694327800603c41d58335116500561d583a9065a0cac00a83c318810c4e18981db06210c7e1a688e8800727c45368a9107ea0a7452582dd063e2a146948a7906ae000c4108a95088a0c9c00780050596174c1d848219a5229e418f8a8513e229b41ab829d14962a440018821140625ec0fe89b280070b741fa85ed0a86175c2e182cb00060ec24bdc29d149634a453c89f114da2a4416e8027015a031c1d8431f952227c4536829d14960b74690850509fa0e9c1d4839107260484516897b027204f44d984dd004e322c1d888b514f2171c18f856b018528b61d483a707260e441b68a91053a292c4f88a6d05ba06ec516825b116e2dc442a4d2998fa34a40b3815b01f934c616f8298818f031c2e349f187520eb44f88c3312f527c616c89f103722a42696c3a7075234c4696850509fa081426e4d3182760e4a16cc3a9075a014c20182d89a5f0e9c1d483929a5b0e9c1d483909a570aec14d4d2980fe1c7a646c25d09b901fe548807f053a292a03fcc8d05ba29b203ec07d00fe14ea19ac4fd074e142424b83349a4f187c2664d25840a136a691c2e9053133360408ccc9a43059c1d5815b02061cca626cc4d018533861a885f98bf216fa646c3a9075a30cc4bd82eb152131f61d583a918f9322e228832a98fb02e41964c7782760e52638c52b071e32f23ccc7a106e21e62570c4bf023e08ca54bc3b9052d29ee1298c6c8a5f14bc24f4a7799ce0faa513c3d11715260e1e7898286cb00b40cd431b86360db41b2835705c622d250ac71f14170d3445b49ef88060b5a4f4c3dd0052066a164c03f07ea0b224ddc2e510fd26d625a84dc934b0f7467943db87b60fb2164c2e505912656204889a818f15ac063498785d60a624b8c35d18ed25960b78ce092a3029c038484184122872410c0b108920c9a31fc0f5007115a6420884706e61dc2232c2f900920d741694407802e12820f9c9b503f2348c41081f503e6101c506898f142a282c0138c8d15c1101e0f981f5136a07e469188210b3a064c2038969147e288c4ab8285088a2b844f1863d07ee15e41ee8a46880f16740c9827f080e26944a88995088a255c262898708ce0fdc31e857907ba26ba203c40714ee11944ab89ef036e28aa232c0ad004e259457086430ad226fa203c59d03260f742488407088a25c45138957036e27a2203c27f08ca18f4321863f0af2171431285d5080e0fa20f9c1fb03f2348c69089bb143e07cc4a680f318fd26d60fd8a9703f2348c410826b09fe142c134845d18fa26d453d8027015a111450e81f5145e1264546849118e2119464580c898fb11740b2826b09fe0564285826903f207d44cc8a23141a291c24c893501f612440798c7c9a47348c1e783d7148d348e69083d103f62a4a690c1fb14a1347e009806c9a3b04840384d1b802e01aa0f9c0a903e51fc610d821d0fe100d601480f300692b862228ae09a33086410e86d49a2f12442324d15802e344e053806a9a23029c6844d0f806e189c1f54b8b892a) (ReplayFast.packedGroup 6 0x29e424a840d04c222da3b6c6370c7218542dc8281191e18ac3b641bd881a06f2377c11f03f629ea363c30f025d0d0e10e86c6825f234c0ed81d309f6141c0c6830b078628cc1c4812f06862084287c717149622721a1c50707c20d0c51b450d8ec20a2428f8278863b0c74409821d0ddd04be287850d025d29fe291827a8dcf086410e86e68abf157c21c48119022085c3a44a19883a094c0f88a02941321ac50487048edb08e43b648ed81ea2d223efc8ed06921cea0dec7df108a06840de473388e2126a18fc31f0e661cda3a1c6dd0e86327437c4a03990a280c63642898ec20a2453f8a1918e63114647890e94ff1b444098243188929e6291843a851309cc13d852304861eb2143c289050e0af23b0ca4f02ea05bc36646d18ec2085c3684333866620e253bc2f10bbe183a409c31d102529d63d48333108920663a98217103129b61bd828094d305740b1805501b929961fd82fb05a118b65908bfb0c5a0bb41748bfe942f05541db49cf97822f2416e8bc28c5315ac314469f82ea05ac34046958c3e132a05fc0bf06611a461c484da8cfb07a450b8230805b00b44e746718cfa19c410e821b0d2119f634f867d042e1a52469c8d311311b1e36482190d8d29665ef8b0f05d62f4240bc0b901a91bc637882190e191b8e40b86e294ab102442d4a4f82fa05c40bb86c894970d2c44a4a3d86e6225a51bc3e1056128ce0c683b694631c2c0b5877885ff0bfc1f082bc87930e041bc88c2878b0f141e44a2d808a010c0b44a2987fa06ba513c04f02d128860fa82348e670d1c3994a1983d229ec50bc15d0425284e00b80d494130d344334a0787fa06b24c4c46f073910be12881f113110f0e1e183c7085d27e608a89f89407046c0d743c9879210ba4fcc50304a233ec4fc813e93ff045412881e9046127e61fe81968853140c27d8c8c883b10a420e49f583e208c24c0cbeb13022f9a4f8c1ed042127b627d850708da12621a1c343068203ac15a49eb80c60cca4eec1710d0120861a289dd0681043e08785e310410896253822493cf0e3464b4573881e0e04096857309a527860f485ee8ba317441b24817843a085c40b49dd81ce0cc22a6c06306fa277229fc54d0a7d27760b8823d187908362d0820c93b30d2447549d38056265c3f549d198362c4458482dd1615273e1ef82a8939b0b741d849c9823e046419840ed81da08521b2c3df06c909de0b7824704ed04be05d8330825b04b40a3812e938f1c4c426821d1111270e47f88690432202a4dfc8b9081622f24dec40b10b926e64d488fe9367047c11a49ad8052264a4d4c739069a23e2469c8d30e2d0a5616e82948ba316042e882a693470b9417a499d827a01c24cbc627006d264e0108037131730ec14a4989822a08c22e2c5c50a11261658b82dd1629260616f8b1c92c7011c036495f804200a44f48959854a00da4aac4470c95249653b8298924302ac161491787a233a2486c3cf1a2d10fe11f843e91eb05e4651441182f61042474c0251a61239e1e88c9091cb0f7451348d3869a2272410c08119a1043e0878cae8f3305e4661466f8492329a331c0e9042918ae1218c948c2f095c67c460b830a338a2b4c18b1851108e25e84228acb09fc30b454984fe182a171c0c105c515062968b288a130f4414a450587ae0a5a16bc35d05ad04d62448cee814b005c052813500d513f608b8366899300c415944c782ba05540a044c1805e05a224bc16f02f205d433744698fbe01e435f44618806014c1c682d6883b10941e5441180f2308c61843f782e2149467242618a4a09821dfc40b0a2a10ea1d6c07b08320bda1d4c18f19ad06c602381b0873b13ec28184da8723149c24b435786de30c219cc18304f90cce0b78cc4863b086410b874a8587111c0f340c38f321e6a054c16702b6030c0b080c1124a03f4054400180020a5a061c29d002a0a7c15e4015802a0f441994015802a273a054c0f50e2d00560b0801513a20a1449283211a56273430585bd0b8e15ac14280a9124a007c060891702ce0e9c1d5815b073a0ea41d680fd01ea1ccc39b872b0e6a198c061831d067201f42bc810b02e20b0c20e854886670a744e640a9815a02ac05489d108b2270a054c3ab075202a4056833313a10cd605689be865b15342b2432182c2059c0ad80c101fe0f744e380f70a1213f424f84950e750a96615854a833700a41f685410335065e02381ae82c30b8c00182a502c226e414e899d07a2322c4d4846907520eb461989a307ea0b7414281fb1316065c22485750b8a0a54490416180060b8c152816109fa142424c89bd132612441d383a9075a30cc4d18321027a0e4a190c9b9137a141427e83a9075a265c26e84c511ca243416088d085c7058415281391a5d0b661f98290854b0b644aa800302ce13f42848963042a2564102849913021244406820903f2257a0b0c50509fa0b8c69282e302c208140ff82a515362a2c2648a32854b0a9426184c703fe28c2152ca89098a07fc514416185c60b6400184fd0a12081424c8161151628642488a1902ce142410a89d310320824196416183fe13f428482050932000c0b0839118fa0efc152833512050a961ab800306420a9453a43bf942e0a941ab8a1287230ea447b4161874e056c0b083a91302258c0a28491122624341b987b085c726b44dc82e3137a))) (q (q (ReplayFast.packedGroup 6 0x336c37b817b049a312c39b44ff8a421632231c1ab0096289a1f4c47109390b0e240849e850b05b4659406599d60192134c245047220c20f5c3d507a20f5c60a41e5881a103c48041e3881a103c48a419d8e3e22cc1a588ba822307ac10740ad822204fa01ec59d015a27ec5238935141a0f740148209033a15fc2cd803d03c60794055844713320814528403d807a255c4f1859d148e0f7405689fb141a082449a8029033a15fc2cd83e90446288c10082c314a100f62ce8a4707ba02b44fd8a0d041224d4014819d0b0209a40c98969150200f414283e90a8a0a0c51c81a10e42278a1f4c59d148e0f7405689fb141a082449a8029033a30ac311857f0c3a09a40f080ab133208145288491079e118c21f83e8850b25a401e8a810b3a291c1ee80ad13f628341048935005206742c0819304d613fc136850b0cd615140558999040a294424c84910fd102b60568a0c84d31674136826f04d2283436b80ad13f608243da8239144607fc49a8a0d02ca0564136826f133203ec07986d4815b1674135826d0fee07cc0fc8a3f007a266414280ad004624d40c9802901e6158a36bca0d0b3a0594135815904da09bc13487b30f76082410b89fb0dae07e407d467982ea05e433c4a7b8f1a22f41bf88b6899b0f7410483ed0c4630ac2cb819d001a079a062c5190816133406247f3822e06141c581428ac301e42b0434188fe0d02384c1f70bdd1bb60718c748b3307ec11844fd8bde02fc2cc436986d2087410c86ec86d31c2410d87f2859f12dc1e582cf06d1113e227845109f90cbe08f8a7b065e2a12544c11f150b12fc1184a83831209f2408c81110e1265644f899510fd29ee08f8ca494f3096413e44bb8da2298a25bc4b709760f2a518c3d7146129d60ed80708d5f076c3574a69874a0e7c46b43f9804a0b1c2e9829880830e941d0804107f20a824f7c2c513de0e0a527ca7d0da226da525c04900d90b1e1d283a1058d0e0e1d0839f070528ce577829694630a5c5778a2987420e8c22283228707130c1c14a1987460e7c07a835113e217a42fb42c5874a0e841fa82c4938b0e941d189c4940f17ec1a842c7807e0b1a4fcc02705262bbc4f8c3a1074602b419249ef9602180a4f5c02b0545279e24a83f085970fd416549db87ba00a42de89db185633ca4ecc26d090214424d4c05313dd174612e84e2866f0cdc2e8445588ae1154288444d889e1134288495582da092402e812a920f05e413cc24504f1179e0b685e691d3034404548e382f208e413c48c988fa11ec1e544cd89da133244ac533102520be1b682609027095c19c44af896612bc2808821055a12c226dc52709b51fbe1288cfa8fbf0f8c28842b38a620eda017c02f05651db60bc82788ecf341404c47618832104a3a1cc99013916a603d8d06828f129c0a3458f87fe0b42114c2591895051e11c81a10a46106c0a381c70292052c67b41478b1e30bc2d485b10452051c64740cb999a333c2f28594818b148c64f8274800b032c00280c485eb052c17a47338a42145c43c46ef803e0a5a374c3d111d100d600f80348da304e440b4289896a0a2234fc1730d3d1b3624189f08d8f107c656464b80421412217c4b9085d18e625989e681db122407645ad84aa16b218dc28506350bfe14382fe8b730c7c3ef88fa8a1b226444e8347112910a621488f888cf18142e0445990aa090c3c6443d82de0f12214c9d90e7110962908b4108750f161e28a7e8827323c1e2cc0314f10dae0568c7e866700844aa43118042192a146c44508cd015611d8054840711c41c8411d84321ba205fc459017d028608e8773047a206a043c7610665006600c842908e2028412e818101a63154053813e803313ec283873303a6076c00c80a1030e021c1888c29078a040c06f829d05fd021e0e981db0032028428184fb010e138410084da810f061c1e28389010e281c0538a6514d2040a08ec24304721d9a043c50309f6094c26e8c4f020207f453d40198a0613ec209801909c2136c101810080ab04244b2401983a60c2c00c8a070826061c04380a705f60154097828d0a060e4c627836a80ab015408e8392825f03740814019884a04bc51480191431104e185830711a504be28184fb04a62b841c984e081430284097434384361fba144c253046506f61a186d0825f076c0e981d70d8e04bc11b825304ba10f426c8a090826141c28685b50c4206f414485b911760d3438f45b986fa1e7c1a686ca851323e414488b6837b2dc4283850d0b66161c2db8571116e16e40de88fe8b7326a441a840d13d62b6c5ed80f90d9910f612e8253046e075c50484fb0a06136c1b681db03ae141c28685b70b6a15c43108b71087a1e7c464806314e910f64d488b708260a262068a78825f1b1c09781db03a6075c28184fb08261374270836d051206045d1843d060e299450485b911fe18e45b88239107116e64d485b916e20d3411c86f68c73241c471884511920b0411c840d17d516e62dc8a79081a230c41788af0f9e32740d085ab8b56164c66645b98c5e18e42d385b90e8605d410e8a7e887b27e40fe85ac85131b1c0eb828914110cce5278a308513076c28184fb09ba138436383930dde0db40eb8507087a0a242db879f0ae20ccc03188ba887b075c363876103b6140c27d84dd09c20e4c377836d0826147c4d4876d087a) (ReplayFast.packedGroup 6 0x86c385490d84921c42378c0f90de10ade01882b6899b133424a849317ed1ee63dc82170dbd23b62488be891cb04540cb480780420f444e9468380c6018434144cd9796123c5e344bd89220f3c2664321846612f419046e38dc614041014805896a1b8a0cbc047032e06aa3fcc7f904361c423c2c7b502011a3602e87748c831a3432046f181ee2ab2377c8ed15791b8e238852709b9069e0d383208b371b8c2cd87728dc70914121878a8d431a8412282430f411a36122868c8d4321b412487768d0303d43778a6f0b8e00342a9846a8c831a0412486a0867f192c247833f0b7d18a624786410c95166e12488528afb0f44492456780520f7468740a3863e01b204fc0a3013e03ea04ec6e30de20272288c861042e201a1dcc5fb069d0dc61bf83710f090cfe31283b8856f0cfc15b44c1842e0874402449b849e1d0c57040e184da038407d415383d2092c0a944638a560e241db44558496312a226cb410117022c0e743e1879e309a1d5c3d71921013e02780fa8307060c08a824d027d0e9e23f849e8007000c260436380060f8219bc00306c50cd60018462863f000c51642e3800611520b4c0030899059e00189d882c3000c67e40bb800602ea019c0030065056e001851081f7000c0b440a99192126a00ac447041224842be890c8007059c1d383ab02b6000c17180fb0b71000e4bd800302c20b8c0548a1105c60584054831f1916005414e8a42802b05840798015003e00e42a7856706690c7e0b082e301520a7449c40a98152322c19b83d1063d0cde01389311282239431483348643166c1e5431f800600541908167074e0eac0ad816101fa11ac18f833694230a7450848c193b61522063c5d50b7a165c055844712420f5c2ea80c70b86086c46040c78baa009c0634b9d8f2e0d1c3cf4b9980f610646544a9191fa30d4477467d8cfa22da462cc39116519f645e837111690dce1b9837f11890056014802b0029133e1bd826084271454124840b099d054e0a9867d042613dc548459984021662236c46d0795238e36d834d0fb119062e185bf0c3a189432044e9834201e42ca85b7038e13a44714b8d838e13b465a4b8b81a604025b9c05d198125561bd8b708adb15b44aa45ab834216ac32744c180621302577c05f176d27fe1bd8c428fbf0174650463f93fe07a45948aee8997106420684128933090c5b843758966137217ac37508320bd21f8c17109950fbe28384fb09310ee61f883b907dd11ae00f863e87c30f843ef4287850e11aa167c287059d12de14384b6815b0a1c05644af850e12ba464c287119123a614388e8825f0a1c097441d850e1072041c2870105033614380cc96830a1c62e4421850e1082258c28709612ca61438c2081bb0a1c06e401b850e006a1e5c28707952c861c583a887ef0dcc1fb4b1788fe14ba2b9c2490ae52c2e28a8cda94f305e413d43f985be0fe233cc53314f104460be867881cb039408847338a4a1cca045c287011515ce0318572837b09c40de4aef8a02084a326c061081a1932523c521148d2bae2958cc89537106c2094113883614840898c48952b084410784f91523055413e4a8b831231aa483c519120d2a160bc8a7e9507058c0e7476182f21d82166c07b19a50b0616082cc89a710640be841289a30df45b8423189a6139c26841538a0213e412581530461065e118822d0802065a454c139009201aa1bcc8a90f0e0de44524a6f804e29ba540c47d07c929be626829694a305c40b7816d0d39133e1bf84ce948f05ec6634a3f8a62127a4c5c48104291a5612683388b5f00844c5453f8a7e00e21edcaeb07b50bd62f285af05820bd4616466d8d2a183a27fc4ff0c6d05fe0bf8c53027d0a1e143866c947301e432b496580ba2592513c48104210ca61d183a10651288e00885dd054115160f48211041e14042a24a0d93b61422503c4810a5d0a561ea829493f72d7c14b498b931600e24fac50109b9278e03c817b0131275e0bd89b598460a020a7c23f029d266620d84248bc705ec212415382a609f2166cc930bc60b322e7c18b0565139604684e486c714441b185ce92d30e5c3164935951a0bac4bb483185d60b7c537465986fe05c432c468d84861a3222dc4f708b51fde28384fb093d11ae23583ca8fd314cc16147bb8a5a26d20d7c1af0356100411847b5840a12723d9c02705311d3e1e883dd12491c162858704899710341be8424886f132c6238436899b111c26643f387e61422390c35d017d15fe5f0857f1625100e1ee8b8a85af00a44eb4053853a0bac1728bb105ae014c39043378c4e0fb216bc29d05d62dcc1728bb105da2ed4390840313aa0b5c5d787431766071419b474380a6100c0d745cf88aa0cc217eca070b9d013602682fd05a51c860dc8b8c86bf0d7c2c746d788a20d7419846d582f2090c02e87428cd7315c04b4623842e0f122ffc5331505059602484a0813b1b8c3a74097812e052404e415982b2059407e454582ba08c21adc2810bfe0d6a285c54503ae19dc28586cb00ba074436d86230e6e10441be871e8c47074436d81d70cee142c365805d02da312c1428cc30dee157412786370c6a1cf22cdc4b913e91636031840f0385157e2af8c308a170744285457f83722e622b1cbf903722e722a2c1d90e71142e38f86db0c2e1cf40eb81d90cee1ce40308515087e)) (q (ReplayFast.packedGroup 6 0x1a8c444851f0d8d2036406821710d51a6659b8b3b15e212f4581468d8d1a1a62400caff15da2cc425e8b348e37214c38d8217100125a643a8239108d239612286d288f711f423d457b9a1a23942bd49578e36091437f48d385d62b5231fc63f1539201e01083d1100e159c5bc47f992ae2bd40d8479997862a7a3aec05d037b06f43ae86c904361df237ec1fb136518fe023857b0c7e34322f0c5e1161d1b1e53c8c570f31184e12482430d35178654f8b0900422b9c1ee8b0f0afa2c221b4cbeb06d20ba41758bda86d32c441738b0c8233046412f43278e4e0dd42c7431195c225a411942db85b62f341738bd485b72f4c5ed82db17ad02f605e832711a502f618881d903b602f458b852f093a28b423e820517d208042388be30ff2044439b8369048a2d8a1b4c6fd16e201841bd86ba817b0af414f8443060a0c440ec81d503b602f450485b9022203b418e86710a4a238c0308079198623d43ef85570ab608dc0de85e10c261b1c140836f1762236c5d1836891832c5458d8ae911822a8237ec525162a2dc41738c50817b130407680bc86230c4437e83278a5e11fc19346fd91a60c4615e8311145a1bf4297849d08fa2fa41008bf68dfb0c442dc442194b2277c58443338dfa1c4411f86f48623110422182bd03b20ab458b8311141228540ed81ff149610845fb82450472258c0388131064220ea188cb1708820ab422182bd03b228240ed8311084208040fa825d00e2257c199442183b612c426e84e108de0db413088b717ee258c036804908410c460ed8a23040207d450a8311065a103c39e4a2383b62854525832d048a1cf2196c32d10c6288c16e82eb12f601c4036804902422d343408ac297ef27444ea87709497273c5258892979f319c1f54bcb97962f1c5e0833f15792f365e782e117992fae5e98bcf05da2c224efca230e520a5c2df862507d60f745f58ae680ab017c02a496192c2277c0dc8a1c97d70bac5bd495f92be018c030868692bf1e3402e86a88cb70ea42e2c0a71339140607182bc856f0adc18044c989b20e6a23dc50108f610821f1c1570cb506a60d481ce856303b415884c907c608522c0c9e912be160403085c4811b10b40464be983b6347c5f4408d811a073a243c0ed02c630dc243821497d30af418282b88dfb091411c86fc97c703e407b886312f606ec5564aa9892a13345548c0c9773120c1084b63986a1d02597c0a712c5288e1e883d517bd1ca6010802715551c96392840b0e51229e5a281b915b90cce5878b13153e2c2457c848f06651dc64538771162126f64de88589117057c0e7406f808e01ba188cc0d15922f4c1888be08773170c24783b890c7276468043118622111c5d3432d987e2afa002c32d00090eb66818bb907591fb63f68b128e2f0eb403d8b2e89ff13fc21c46b989da349a359cb630b66187c06243998a660ce208fc399023e1d9225bc88b109a091c3c0434b8d6619dc1a586b887ff2d040e7401988fe006429384af02b50fee431886b06961c120aec15d14450d9e25b8366858714c416142d187f60b421e1c40911f905a61e1816887f70fec1ff4327864e1c5a26fc4ed197511b629384de87df11b41f747978f361e5c1a486ca90b7234442d82470f21288e0aa813e8fbf090c3ef462382ea188a1b9c37d06e51636124858c897312e45f145138a36144a4b2c2831445217628a84368c47106c31140c5848a03123fac24312c914765da851d0f351dd642e837f0ee91bce10e82190de50c7618e87f497ab0b745ea4be383e208ba5e8c347116d2f0e55f82eb159114761c088fc8843108428e4bb5875e32e453d4bb386f60df43bf466d8a2e19b41404bb186f62372028c05105a52e5e033801a947b140c27040d181a2006a13ac51f04e9033e067801a903b207411e87768f172b345e080f316ad00ce01980d480ab147c02a447382d211ca1bcc48507c90ab624282ac86e30de41b88a3d0f15038e01880e30571285650a88ba97270f0415c4af3848a31423ffc59b022a1b923b8caf3036e2c1a200c40103591d963ff87710eca08fc3bf4b9197a62c240dc8b9295eb10040ad49698b1e25a24c2c98505ca2f8a554c1bb036e2bd2453c8a7037606d45cb48a7979206e45c8489397922c1c1758bc0905729ec380482386fa098240dc88511161e041bf888516e221323b8c239048a1dc23ffc243049208f441146e58dca214c11f881a8e4f14a426e46e5848a08e4415445388a61c6437282190dfd1c8e23f80ee88a7114c10b821d0ffd1c0645b826110a91b9e41487cb114e043c44944c18e4e130437387008983130439149d381ee03e4554497b93a625ea510ca2104bd2ebe0ff81008a3b10141e545138a3a144c4884aaf88fe080a54ec0491367084411ac501080a120a08dc4bf136504660fa82350236046400d4a6f8a660e9a492c0131249290e00182b8945b231445b49218902080a3fcc70510c60d24433469b8ff221ea156c2ad07c91a4e349869a854b0a9401c46938d72086434947f58fea24844394a1182ee19ca143c28707dd019601f806493b303e407b8aae93a72c8c07b8a9c92f72c8c54f47ed891e2c3a260c4c104361fb24a0c40f19fd202e4348739042e202a49cc8fb12060dfc3cf49318d720d3435a42b586c60ad2241c48709060f2a1ffc3ff02b5249600b80ee9243) (q (ReplayFast.packedGroup 6 0x1f0e05387bb00e21f0c103825703ba2d1c5d48abb003e03cc5ba8029038a2ef415289e88f872efc0ff8bad036e258c5c747bb853a013a335c66b15091ee627e85b889f30be415e446789f227d21ffc3ff03b902d62338298813f02d404f42b78c2e07720b1c163056d1e4648986570f511df642b80630ef11dde07685b88e47232451f416782ce1c8a3bac5cf09b212723afc3c50b6e15742f289a301311c9e0d581db10211c9627d8a3c8daf02ec36b471b871632f21a2c2af0689001600f8004866b26f420783348b1f2e142c08be688b713e422d43918b1e21ec124877c83cb07944df4335881a21e20b0cc81072105760ae833502ba0582389c34d02091bf60f188d108162332373c1ab03b625040d581db0e491b260d5850e8d8f25644d244b7932e0fb21b0c1b5037627ca0d5cb8b0141061e27d850309b9040e25a852b09b90286053810303ae040462781f903fe081424e80a1099a2272081c1d7030e074c0808c29061e0c1c14e8103057a1e140fc81ff040a0f040d58a0315120e6c06186a106c106ae0d58771155212da355c02915791a8e436880f0432240a34ec8031176086442a468d909e1ff410c889c86c32f145d58b8117e612f45f742358f92209c44d843f113d07ae0f58235180e0f4c6024235879a0f3c60440a1814231b42cd405186c201420d6c23505ca2ff20d5c1ab035a004c5c94683839e023451b4675930a260231fc63f164a2cdc1738b308c7f18fc60282e9182118fe17682eb1801163e12282430f610fc620d83f0822304442c746138222184c0b9869c8c2704442c7870a8bc30f44148458f82f628422bec2451975158602e87b0892f125c364411d823a1c0a29ac495122d030e1b880c28a230dbc1bd88f686870d0c28843738a2a2e621b8c37306e10cb61d7832c84f314c41d341a98a3209e2044c08903510c8612787ba834f069c190452f882a105c2bc44838c2606f20f6c1ed09060854294cb4115050d0e10e83428a3b1ee43e1431184721da20f8c1f1062114063ec8839120610fc47f415995060852042c159010913a64768be4897f018c0308688810b315415e8085148512de639879f10d623ec26888ba88af05ec4ee444d8ebe1e7c10c87768793084410784f9142d0ae615e830305710e4e5ee848f17b1040e280810286e30f241b840fd831603f21bcc48f07c10b661e882d886e3232c1bb8908800b001401c433f89da10920afc8bb17a222ca0abcbb30ee904fe0af8157027d0cb628985170a422452130c41d055e0de2117c26114fd08b657080bf045e08b422b89c8864f12e41168b4111150c460f7844c85b7147453d426784ce1582130cc030871097e25b881a846b0b7c1758c0e80b72a9c56b82ed1545013e027878500b5013e02d804f01a60b6a05ecb9b03722fc2027c26114ea076c05e81c903b208d4027805b04be028446040bd817a09865d7805a817b013c02d80bd009e14a402d830d07260dd4102810084bf12d4393820518aa166211ac04f14ea016c07881db0862097c0e48305046a27442948101040a07fc193423583b629d402781d90862016c078825f03920c3411a844104c21a3212fcb0f16122a7c57383d1004200a41ee8bce846b0db405ec101040a0cb2027c05b14ea0cfc027830d03b607240ec859b020207fc460404f83b20cfc53a805b03b6075411a81c90b36013c05e81f504020e6c31688010e86097c1b840bd962a0e6c60c404f809e02f40fa8c82846b076411a830503aa29d402d81db175e04046278205062201840318641099a1a2a188c39b0c5a1d0c188876518322c5211ac05b175e076c02d8a75067e076411a44418d5601743c7423582020814220823508f730340dd84cc846b08d43564441817a216c1c7c493092a2ce212fc25f097e0e3a210c42110ea09243bc4421848a090c3d543df82f62dca1c7c1ff18aa288219fca7503b610c419f83690bc20e3c18681c8871f0cfc0ec8a7506d220aa19fc1d900b610c41cd830d020207fc102859b17950cb60ff84e285b7040402d42cd90ce202410c88fa8517009c0108aac84f712c426e404f8ff6213410c88888097012c027426d863e01aa0e4c6831655050e0a188e50d91050e121890c817b2c545748b1b141a2a8202dc0bd00b607241868309028607640ed8a07093a11c410082050e362f8c38a87130dfe0b3433a423580ba1e420e4c0bd03b2016c1868453038f03b4287414380ae016c05e853503b60c2418681d903aa258c220807100da01240e3827b009201140c2845304da0ac437e863f046a07e40fa81e902b60f943f9814309620db437284cd0dcd071e35187130f8e21344e381731986085c2ae87fb09d2289c0f4882480b7016c05e81db08620724184830d05b60da44e883b50a7a127410281c70d060a2c100813e85b7016c0ed896300da012413dc47b0a5d072605e830d10fd016e0ea80bd03b214d40ed843105b60cb4184805b13a229641b4874312c2071c5e1868307160b4c2c7801300c22e4415a8806838f29645848a9f067e15fc102842080b7076c21885e1109a1f1c351888910fa147c0bc827b00f2016c20f85b70b62179461782f7038e07241ef819f03722e442be8bde865b0c3405e42db83aa02f40ec81db00ae01c40368049061a1b1c16d899d071e04e44e7832d12ad1b1e0ed884d0f8e) (ReplayFast.packedGroup 6 0xee21fbcb5f13890ee61dc850487df2a641f783f714e605944bf89d5037227da1fbc3f714a60f541fc82dd048225fc2eb85c10f66029c036826087ef34ac1f7ca61129e0e941d1802b054617342eb83f712fe0fbc120816514e50fde1d283a300560a8c2e485bd003a0f941f7c29d14a50f961ea8986858b0e941d189ea84830b74162420d841a180210cc1790ecd02161818084827709043df83ef0fae148c1f282190db6085c3db83370d1e05cc09d89210fb60914483840b07ee16cc209845d0d710fde24e813a87df09043df813b04321b6c1f28217140e1eda120c24107d204ea120c13b03b222543ab87db0fae14541f782410fa90fbe19b866f0d1d0f961f787d502760f943df853304321b6c1a483a70fa50fbe1f287bf0276063c1f786790fb50fbe1f787c9066e1a3c03d82190db605cc18687cd0fae106428a864c87df1f4418187c887cb1f241f28303061a1f441f787d687cb1f5419b868f07ca14941fb87d100f632dc3e643f78f920cdc138830503b90f9611b813b048a08e41f287db0f7a1f5423884b5105e11b21f7c3370d1e07cc3e6411d8bce139c08e42198f0a04ee09d83ef0f9204ec10c830d0fa9086647187cd17161d5c411813b0fb208641fb86da84331f3409d87c90fb20c343ea84570f7e08643db8c1d0eae116e1be849888af076409d43f7843a0fba09dc13b066e077209dc7d702761b6c1fb88e30fa90fde3e483f706061f421fbc3370d1e05cc3ec851b00f6106432687cc82771f5c3ec851b0f920cdc34783f70a6e1f341818c790fa201ec20c8c4b020204ec3ab816d0c990fde3ea81890fb230a41a387d287df07643df43e5848a090c3ed8c710ead090629b83370d1e204c625875704b2092c0b687db0f7a0174205824107021f3219bc1d3066d0f864dc840d14290c461218310866f0cdc3e683e50f910cde19b824507c21f6a1f2c1db0fae0cdc0d586db02ea132c18387d087c30f8411b86e287c31f241f081ab11c50b460ad84b305a10f8618787d4878f091420943418816109219bc1d703a61efa073c47f085a192415584e501ce0cdc1a040b799aa0f9405b43bf97c22d4c5d38ac90c762f7a1bbcaf915ba2c3c31d8b1282b31d7433840a582b2077200ac015014900ce00a803280970054025413f802a04fa1b1c0150dad028e00a80a28033005400c42d1802a0b420b4c01502d10d8600a8472856b005415a4003802a000a1aac01506c50cde00a833685c700541714343802a2bf20adc01502b503ee00a80fa8583042c1fb40d1802a04c40688133000509be08a859884d707fc13e41f382f2106403d875f150906d621383ee836711bc1e5416f82de0a745ab416f955a2d6c5ae81b315be0bac0b741b396ba06cc5ad8b3f13b62d220d9c29502ca2d620b7cb49141a2cfa0aec355174a06d459d411d86ee0b02063c0c70fe21bac10c8704818f203439d405389220982027c343023a1cba00ac29d002900d60b7869f092d005601a8015128900f61ee8534806f0bac29a4015806a057449681ff123a167410081f5129a0054494403582ba00f42ce80210052013c684808f03e600d40d980370a96154c61585c7134a07d402940359a12023c2ce8a1b04d607fc4d78035018e154c50085c703f6175454940c7818e080454941f382ba013c684803d03e609bc053897684df023c2ce8029004206cc01b854b0aa630ac2e389a500a7167410081ff04de014c50f426f875612444c7426b80ae24d20d9c02900420f441ee84b682bb0f840278d09011e00f42ce81b303e605744a483bf004200a4363415d87a21674135826f02ba24644998d0d036e249a0d9c3d10b3a06cc0dd815d126506ce135826f145e0f1c1b081b310610f865468a2b009e342405381bb12ed0f1e2ce8949141a28721dfc59d108228121dbc02908d6123c31383e086ab06dc0dd8af6868b012417c806b06261fcc16942d585f20b52172c35d1351057601480210ace10344c9413f827e0572106c20d0b2106b61df840b0a2a197205bc4b109c1027e04f82dd05c202dc14e8c00816f0a7405b40d5814e01b205bc09f05ba0b9459285c517ca02dc4b18b9e816f0b7417280a71649027e04f8b2d053a06b204fc0a700e20a745fe82e71816027c5b383d502421a0456c409f94d604e41a280d5016e027c68d434582721f0a19ec3d10fd50c7e295831e82c7141c0b14339890a0d12088c613075e0442044c42701110cc60be83af010e06ac22b40a1814201aa136c35504d90c7e259869082df05ac0b6816f0ce50c060d0823d09590ab63e688b9117a10fc41640bb98b21fdc20240a593820d741e3804d0662029405d426184c20a745b28b6b07aa2ac45a18b69032e2d52130c29d16ca008455841978806189c16b40538412014a017c08d005e1a0a036c07103f207fc1028355026204cc06983b7032e0a7402781dd06722a5427b84fb00da010c024831f124a1014180833d08b60f2c156826106290c0615e830106290ede0ea81330272201c27d842d076e0c5a403c8e912c6073a074c0e9041d1f9e422821b0fcd20061ea85ae895704e44a843558f763442086c4ab03c2043205fc355017d1aae3558b768ffb0f2c5a080888097249402541a5802e069404547c3835601c209bc13712a1014e5de8ba915762efc3e18b0500a62dd4506829d1775))))) (q (q (q (ReplayFast.packedGroup 6 0x504455422d82460e841cf8141150e0b841544125805a08b41628125058e2c042de8123004a0a4a092c22d058a04e4091802d07420e7c53389a1024a0aa61c286070b8616ea116c049045a0e241b68123005a0aa416f82c7160216f4374802d02460b7c02480250002117427984ef074a0b8c45588bd10ba0c2445c42a9809208b41c48123005a0e9453882eb11560c241818994845b048c016822d074222d2024c2a9005a0e941cf8049115e0b94183844085cb0e7c4428049805a018c15483a5073e1e540248689060e1e1a024c02d02460e7c154878f05d60e943ca83a30f4604e404782e506320aac4db8a5f00922a3a172c2a9073e0e943ca83050f0d0b8609c802d136e049454342a994d2048c14783a3073e0aa40a088bf110a0aac15e42a985520e7c44c42a987420e7c4788a69060a0db4091802d0002117427984ef073e0e3417082a9118e232c2058a7110ba0f441fc42e1871a29a4182836d073e0be408281390246000422e84f309de13ac1cf89b714be012447c843711f90b3e2ed80fc858b048c01682df05d2299a154c123005a08b616f82eb14e10726175887e8283048c01682eb05d22a1a091c29d149a00b414e81390392048c0a0822d060a0aa416283a1073e23c447c838d07850b161d0839f1186231c1c688cb08162932154c29d028200b41cf8a45149a0bb445b422d828200b40e4822d08da0c5a116c139053a0e7c0a083a5133606ac39680f5126d05060168139053a072409183a507420c0c1868c71149a050446f88ad08122382091c99b074a048c181830f11560e9403180610d09048e00083a5073e08b40918794845b00041cf822d0f1e048e0928123058a2912116c307073e12fa0e4c139005a0e941d083a3073e072445088a3111e0c2c44086a500be1e0c0a0c38b022e06140a041c982720a744cd802d045a0724522812505521e020e4c22d005a0e9416781c906162232167c22d073e000414e8139133600b43c38123058b1324512422d873e08b444c83a10716225a116c29d148a04e401683a1045a06140a0811711060aa61768a4c845b04e42638001074a0e841cf88a51122113c08b8339059d04f64e282c5128d00b601689530273081400040fd889202c419440e387a20a5a05ac3d1146627c2016c02d123501261fb88e6805b00b44b583a3073e03d41a885fb0b8615244bc402d85360aec48d896d00430e8c1cf80f505fa0b12000c29d01fa038c000802d004202d40368001005a03f401083ef05ca0fbc4d58049136d00b60718001005a0fbc1d0839f12d6293452284c30272180c09e4139805a25ac1f78a4d0002291426180e307420e7c09c813d9a3a0e1a09cc6090c860fbc2e48a4d0002291409c8a3b098603f41d283a1073e04f451a82f911ae235418f88dc827b0e941d1802b05520ef431940fd81fa24da09cc2e113dd03f6000894312960fbc1eb82e70272181c2e1829081c7038c053802d1235038e000802d01c603f2024c3d70091038e01080e282730b9c1c140fd814e25aa071c0a7016b0fbc1eb802d12fa25d4024c2e7016a0e0a000c39f000203f44cd8049035624dc07a873703560e94185872a8093038c038822c80830124023804081fb03f411686d1035601b207ec3ef0002290451485e90c7a11144c18a4881c70004526822d027a28940db89e5165e08b2000c22d07de00040d580e301fa04e43688c25127a298c0108a3081fb03f416ac021004e247a07ec3ef07460e7c28285c30bf60d3c24982d505ca2642000c22d0002038c07e893d11520b5648f83ef004e0ee44a340fd87de008432582e50b7a28c42e482c5062603f44d08465134d03f645484ba81c70fbc071802105ca0b8c5188a4e81c70fbc071894a80030fbc07883db12960004071c2dd08ae251a000c3ef07ae03c400083db127608b41d2839f127a22a417c82d50782038c07e88d687b70e8c1cf8ce10c950c4e52b88a9133d00061d283a3073e0d442fb85fb0b92170c000422d805a0fbc4b5822d12a6009c1dc897885cb0e8c1cf864b01ea3382171c2410ba62732116c02d07de08b44b98a290a86170c325891a845b00b40ff822d062625ba116c02d12ce0e841cf835d05ca1c844b88a6512b608b44ae82e304460ecc41f431387de00b44be8967098a0e841cf82dd116a22f457588b6805b00b424282eb07b621fa016c4b509ce0fbc1ed8a3b0a6a290451485eb0b9611fc18982f9146a00b44e5447f87de121429a8a41145217b4302847f148a0f6c2b3831f096d159e1ed83a1112d12de1d2838b10fe12dc46e87930812017c35788d88a6b139c51d848507de14d452284c305da06e44f2856713520c7c45e4567873e22da29ac4e714760b944f281b90909139e24283db137512de1c5830b12bd00b61d283a3005912162428a4d096b0f6c14d4485804a0fbc1dc8a8e88ff0bb41c143db88fe0fbc2428a4d0576297c54789c5079e123c1ed448588fe121414e8a48895b0aec5244485890a0aec1f7847f091e0e941d1839f069e17dc58082c9147627540dc89e4890b0fbc23f8485092f0a7451a4485891e0f4c1ed89c488ff0fbc01283b908fe0bac547447f873e11cc18188b688e70e94455446d874a0e7c0ed8305061a22bc03086b0808327940208a3a88af0e8c1cf848f069e17e42f0400180020a8a1dcc3a3073e) (ReplayFast.packedGroup 6 0x149462287df0b6e04040a585710182049a12bcb8b04831c7c10b821d1006281c45d422d845a1e345c5871f042e087440188bb090228fc45b80ed118908b629181790daa18ac02e87df048616dc0a58571024e0304079821f82021c7a108c8bd03ca0f1a106c0d30dd90576106815d163d08360ae856282670dfc09941d5843a217a063c0c70f76270a08ec17903a9031e08e80c703561a4c0bc8b8b089a075602e862b048616dc2b8855d0132052c09380c1020104b631585b30b0e090c5d0411d818e06ac349886b0a3604b45c5811d089a04ec0b680790836193434e412d818e06ac34982cd10d604b4226869d081a0df424a855e825b2e2c063411d825a1a340638b8b089a062c0d586930606118c34e885f10ca103408e412d818e2e2c34686a3089a031c0d5869300ba0754080830d138604b41c0869c825b102c06086a1025a15bc2c481c283ab031c0d58693089a1a8c166866f03aa270a105cb8b0e3d082637886ee80cf06ac0ed80670981079e50588ba839309442a2419987022bba0cbc1d10275063e34a82ac82d3063c29b826b0202063c29b826b03ae312c32d82570a16257c4bd4041989e0f8c0204167870209dc1238cde80b7016c55288d315b501ce039814b0c8e073a003c007163d056e57484bd15f502d629180b482a305a41e5414182ce056a09ec37f0f19018e03080630d15047620c807b023904e626f841282670f7c678814b0ada183a098c51714d90496124817106fe102c1a084ed0cb1048e02e8bb68033006451640fd81ea0242045c3dd0419011e00b8047011503ae1e08bb8809330bc2d3804881c71dc4071820103ea07fc1bb8a9e81c71dc407182010afd038e3b8845d03ea07fc5b68091077e06e455b83b71729001e0038aa102de2c1c58d83cf003e038a003cb0703f22bec550800715d1038e0cb8ae8800f03e42498209043e168c2d285970aa2001c16b40218bca0082070c33114a21de206ec8f302161fd206bc07b01a3226c066c30311b102e61c0858d15de162a05ac51f0a322452058c3111039019e03381bd013a0fc418e40af86aa0af2011c023003e2a82050c37b0e6d024e3a986df087e1bea048c091053a2d2a048cb530142024456e8093008e2d14053899d036e2d22049c09109422b72048caab16a20bac01283d504fe263428485bd0b8e30ac2a980b50126024459e819307ba1d3c01489a513d20fcc01c80d708ee0714058819f0e8631245a685910b2a00fc2d0802d0a7602bc10540b180ae229a050c0a115ba2d4c05881bb169102c65a980a115ba0a745a5802516a20f942df862507aa08dc59e83dd07da123c0cc40a1853a2d2c5a98b510e5202842df8625016209845a9829d16962d3c17383d50522029c2de8c2b040207ec5a48b3d036e2aac4f48b45038a15ea05ac9ad167902c65a88379167902861ea8296810b094c402406b87d20974638808500d633542e881fb04210216035838d0f71020e26a84d702b501ae30b80c680cf147468c8922809304240d08b8c808b102c2be4043853e1392020c18b01c100060008266805b00040a84027800213d2010c0010c350036237841c80171f7c0a587f48003002c0168001004e0e8c1cf800d01ea0d442fd85c3052e0f54547400d928e002e016800b01ea03dc497400b805a000401383a3073e338407140018042125c69589371a56292401680f5008234ac060800d00020e941008043001628ec17c834503561c52020cd2b005a24dc25680c1001a00040218041001628ec17c8c3314d20c3c10087f300d5010e01680f507460e7c02185d88017293401680f5074a0e841d1839f07ea0a84005846b0a9e010e2fd8353092a283a016c021005a010c4cd8d2b133d010e016800d008604cc02287c31425011600681330092021400681330141010e0168049001a019c02180450262000c0664045805a019c0d5800d008603741364043801a00040218045068607f466c829d0082290416789fc80cf00340418a1300ce01b2041c049010602166958001102e29040fe89fd141e02c422480fd0be2167c0f382091395020e02480d1001901260108496805b0124016800d00021144637806d017206ac40b813102662e5c04180eb01f500b6024891f136e02d41b68085005902d605a8123136e0c0c4d582e708e5048e05a89b714d200844cf83a3073e0be415589a105ba22fa05ac91f074a2234010899f05f226844db8085852a174c12040498272247c16a89a7009203e44c8404987460e7c1a883a1074617dc2fd85e90b860c8c1dd8296804304e402482d5027a17242de80e3136200844a34049853a24dc0108139133500b600689a1002a26aa006c049010a02d40168123004a0e941d083a3024a0c94191800d077627ec15141258246021405a802d004a0e941d185eb0a86172c2e18a9704c9012604280b5000204940a08049076a072409c89a7004224fa042c001024a050402483b503920ecc09c8123051e00b41d282f900a20d7c0018355056a021411689a7127e29f407a82eb0e3908b609282f90272048c01683a5045a26dc17588aa845b048c01689f914320bac4a540b5800204940a08049076a072409c802d024600944cf8a5b016a29720e4c35d009a0d8a0a0c02d024604e40e489ab05d2050443f41c9805a048c0a081c90459050602483a50606)) (q (ReplayFast.packedGroup 6 0x76c1af8051002e118c24e85990469039e187829b03ae029c18581ab01ce114c4e8853d01c5039e187830b056204d4364405b861e029c0c682b30536016c1b481ab0c7e03e424a8718802f0d7c02882d314ca013407d8013002e050202fc1d700bd03760ed87af048621e206cc2170ec5035e221853881a30dec38f4095814e2742045c2090cea1c7a03dc7050dee08ec365405f832e01ec045805f0f36025400080d1195623f2068c2590dc5017e04a800100f6017c04580d114de065c13887050cde0a145488349106611c419040d194de1e5a04ac19701161a1c03d86b500020fc400c408b80f6017c04580010732093412d82710e0a0744537813b06922a4421f8832811701ec000853303a21a5430b813b106a10fc47e407b845201ec04581970a66227c18183a900322c8446e836d11ee043c34a883a8117022c000805f0129033617a86371a05025600c82710e0a05cc0308b0b032d022e03d853301161a5434b408b812a000203dc2290002312c125807b0d76025434b407b800209c402f870500f6312c1258229011620ec1428196811705ac28a805d0816331c0cb407b9896092c11480010f4202543b4405f8bfe022c3ba805f01162e2c2ff81d100f61e82045cb8b0115025621f81968117017c0e886870f3605ec00085210276106c03c864d0031017e02f800102d2150409085ff046e23f435d8bb51711017e2ff805f03a201ee09d80010816173c1b682370c6a18c430f820d0461017e00081d10276106c02f8a390d69017e092800180f61e74066800101161ce404a8869093a0b0c1f4845d1016240428c805f01ea15cc00c4095800201ec3ce8c4b045207441258901027620dc2d580d081170334000807b0f3a022c35b805d0b9e0db404a886908aa054c41b81090255025600080cd0b9e0db403d879d01161adc005851907d22402000c0d7120201ec3ce808b0d6e017447c800110d20b0447984b30a4a090c3b685b70ae20334293847109ba094c41b854d003100060e880d71202033453785410e7223ac06c807b0f3a022c35b805d02da04ec0008109021620dc479849b049e0cba02fc08b0d6e21a448385b70aba01ec3ce816d012a052c02f8018819b01ec3ce80cd0492022c35b805d02da035c06e886903a204ec03c8cc30aae012422a883681bb033403d879d01ba0e0400c40dd819a022c35b89070b6e01ec3ce82490245035e03d879d01161adc09988f8819b23fc03d879d01161adc48080d70a8221a4121851f0eda16dc30a80cd11f203741be801881bb23e404586b700f61e740b68280819b033463d40d7920223fc4dc80d7045221a206bc07b0f3a022c35b805d02da090c28f876d0b6e157406b8098819b01ec3ce808b0d6e0db41c480dc80f7226c09380e710d2041c47c8c711202022c35b801919a601ec0664107820e0ebc07889b914de10a2083c3af01e20d3447f81070851054e1248541120104ae04586b702da04ac2b7855b1986065a073c0e7024f2e2c39c40e78032074404586b7027601840b98cc300320744073890101161adc030813b00f205cc08e88f9024e14dc0f285590b0e07040d08695106d049e11b8c4a823b145c1bd89b481cf0adc045c1d7023a21a40a9808b035623e4073890104ba1b8c4dc408b8356049c0eb808a824f049c3ce801902a6208c47c4153861e226a093c1d710d104760d5808b8116202a083cb8b0e722abc480849d10d2041c40580f70bde1c2412281fd02dd041e557827911f22404073c4cf0031017e02f816681171ce419b81d710d2087447f80e70f3a022c46c810712422402083c5ab106e07a451340e78e72087447f8175039201ac41b8901047206840d485b10b4e08940ef8a268117075c434873902ea0cdc4908901035216c42d3864f106e2784185842880e3034c0bf401990fe1eec45c81530f1a057c45b8125117a01c40d5871f0032079a038c7bb1172054c3c6815f116e041c354807112be022c073885501c607440cf813b189232c44f140e7823a2852045c78d024a22f40b8852110fe149c045885508b218ac3ef85a911ea16dc0a588ab027615c409380e701820404462408b89161fa414e83a7161e200c58488b303a211e416c80db02760f64045415f90fe0c3c0a987bb02be08a422c8855117221fc354895f0b52063a0afc15f10aa1eec625824b0405057e0a9878d0f7622e40f2810710fe084421e41538f7622e443f815310aa057c1058c7102ea22f40f282450826084620c818f860622aa0afc15310aa1eec45c810710fe22dc380836d02be2e2c462818f117a1acc106c45d0939063e257847109b5057e50a820d02bd054e3dd88b9031e084450a861703a2054a108c7bb18e214dc34a820383a20ab20c7c7bb0a66074430b818e820f080c42a810703b222e2083c20310aa041c0d586a903a204ec0a9861715161e3412782851059054e09d841b03561aa403c88bd0cae2e2c3c641078406215438f81d70d5205cc0a988bb0a660e9c45980d9112a1e344af819700f2106c1428cc30002195c4168557020e22f46178cbf0511054e101885503ae1aa438f84310436200c0e88153027620b415682850c2e1e32101c22d0d52076c0d5833711721c7c20d8175042e087440188bb0902080c108422d84e2023c11688b904ae1e344af8459048205e443f830d116e) (q (ReplayFast.packedGroup 6 0x2a7c2b285bd158e2acc01281890f320f740c9818d086610d448b848d091e2b2c01081bb006d00861028091053e2afc49581f7157202ac01089d515850086580802507aa09fc01f83f505920b2c06e807d0952008417b418d95662b1c1ee85bf0c4a2afc1ea83ea83132a7c0dc8ab682c311c40b0412980ba1484094405f83b2017a0c0c9d318b5054e1eb828c80b705e402d40e183da2ee205bc153066202dc070417f892a00520bec38f0fd9048e1c984950926304a031c0630f1a017409141779112018408f41298252052c4eb4175885606d2029c053012105c60b88140822f062461440b782f2045a053c725016d01ce67a8072802f005c053400f802e003a0b8c0171261018e00b806281c3005c0704159802e0562052c017014900d600b803482d7005c1ff4111802e0442051c0170145059e00b8d1e82bf005c4af4157802e19020a9c01714a1054600b8670829f005c2344149802e2c9a0a3c01703b9051600b81908283005c33b413f802e19ea09ec0170cfd04d600b86be8257005c35d4127802e307a091c0170d59047e00b86a6823b005c3624117802e1a22087c0170d85042e00b83148213005c18b4107802e1b0207bc0170d7903b60d883fd0ff102ee1268c170d2901b646d81d50e5500f62068018805b098c01640018b72143c00b80bb06060d2c0ce803d07f600040f9832b0e5500f60b485b8806f01b455e803d1542009400a8ab507ba00dc569403d95a603b414e803c81db059456782dd00db0a74566403d959a005c036828b157a005401e8ab481cf1eec00040dd84fe194c2b240d9879a15942df862501b22af42018ab481b303c408085650b7e189417583cd0b5e00a45bb89e7081608143148b8681a3020c168862c817716e4186850e814f09d413981790d4d016e0b9805b17161bfa04fc061023902565718b0d01e62a92047c5ad04aa07ec2714069802e0c6201dc0d90efd00565e38015007605bc07b821e802b00ec0b7829d17ca2fd41758b1b013e0b9c5f783d501ee00541b58bec80772b445fa8b830052005c0368b1b053a2f9417580f91001003e007803b15ca01a2033c01b03f203a2020c04100cd022e0fc8bb8810f006c0fa80e88083031c02081c680cf031c076850c80cb09144aa405b82da05e43b9405186f629dc098402d821200b2024c33f0cd9011620684fe802f01140e981d70092005c0d580510eee019a028c0a701c6074c14e801703561d0c04a8a14808b0fa4022404b94aa21ea022c1d7009206ac00b808703b6014402289110f4e21c40d485b30b0e16344634045802e01240288421009606ac043804510ea1df428a805b087618c42c381c280b7106c0e987c0808b005c2098a9b09da074c3e787e10eb20e0402240518092012c028805b0356005c04380650116005c12184d309a2097c18388b0811701240d58017010e012c028805b00ca2ed4212841b03a61d6a032c0650f1a09141bd813880cb0dfc123813880b7076c39981ab002e021c0ab8281084a183c276841b0c3e016c10981d30ea9016e0e987c480a3076c02480510ef621e4678860f10b2161c2c6405180a209145b8837f06f61e32028c1db0115012e02481db0096014402d806501171ebc06e84d1119d01962078245027a2dc202dc1db06690146025804903b6103419a878d176a1262025c01703b60412024c04b0356012403581db03c9012e028836d00b6012c0bb81db0002266419b405b83a601441b6804b00b6075c00b886680b7075c0d5804900d6005c0ba821700b6022c12281c91029016e0eb81ab009201ac00b805b153604e43f0405b835601ac0ed87270fba24440e485191976210c276814e80a3012c05381d7035601240358181002e076c032805b03a601440ba808b066e2a6c000408b848a25a2028c05110e1016e0c080a7009606ac024806b00b608dc0a2811702ee005c0ed83370002106c21285110cf9016e025804901f227640ff8ad28097029c0eb81ab009201ac0c0805b06da019404581d30095016e0e981ab009201ac0eb80d100b6005c0ed808f0e1a1b64388841b0c6a0d043178149141230bc62c80ba811f06ac0ed808e81a306ac024806b03ae005c0ed87490e9a1c2c04581d3048a1b7409c841b0c6a05240d6862f094630bc05dcc9b0fdd023e0be8b71048a1d444cc86e080b7075c0d581db06662dc40e9805b0e19022e00b81ab03b61d243a6870b0df2074c0a386dc80cb0944631404b83b600040d58181009201ac0eb80a700960194068871080cb06ac0be8a9b01a21b82025c23718c60cca024c049014e038a024c121053a023c05381d30e8627440248bd317be2c445eb802507a2019414c404983a6029c0c0804b027e1ed4024404b802e0974025808584021272040c20503d5016e36c8711087e1bd2028c8750f8210fc40f404b83b61b9c38986fc8093005c0d581db07c1005e0eb830f014e074c00b87c7061621f420f80810096076c443884d03562654638878d0c56090c2d88c2f00923334412819f01c602144e3404b83b6221c42681ab0e3e05d431183c508261fec4e382370a8a1b8c134401781ce016c1d98017009611f424f404b87660c3c14d81d3014e06340eb830b0356076c13c849d058608140a880bb040207ec1f4804b011604fc08f81ae802f039c02d83b3061e074c0c6830b0356) (ReplayFast.packedGroup 6 0x341268950801b254408a869509ee2cbc11940058e3e001407340098a2a0e041248198800b00340a0801100c2103401e850b000a005c3828221028e071428d848b028200ac2da862108761054004402b8eda241c54282370a8a04fa004c1790b6e16cc2ae8587012e0264004807500ee00e42a585830059005e0008736800b142c01e851b081a05040308011000a000403586670cd2044438586f900b219ac54283c5045e086411c80090b620f9c03b80390a7e169c2a5810d0a5d001637b8011007a142c19980430a3610340a08061000a0444579870a800b00f42858333091610340028017028201b43b08704802f122c1818040800b142c008803d028e0ccc02184a709160504002842d06061bfc00b807319a50016064803d0a160ccc28d840d028201840908bc91622003c18181370122001403b802b196e0eb4381404382821c443a6817909961cc4181889e807b004401e8043008a09743a640458086000439e40438e7600f40228237009a010c382404d8a621c6a022c011007a013411b840d008901360e8825b049a017c049403d802200f41cc8c4b0e95010e206814102f2129439a403d802200f402186e30e79010e3a980010e9500f639d840d02820184008803d163a010c022c1110e16028409c4043828e14c413c804303921204366898b01da14a2021c18502ce101c07780a2807b09143824011828201840a0840d148e010c0088147007a185c370403d8282103452386610cbe05ec098837b013e0d04024860f008a089c03a8417082a0f3c2c3823f112a00f436f845f0aed010e1d78027081a00440a0817b008606d415584e5057e01c4028873c8087010c02a87410cca10340a08cdd002205ec290807b0e7e0dbc1ab80450ca2275c2f1860d0c1e052c03a8077001213b420b84150bfa177c1ad835905e60f44026405580ca07443834043881a00440a0817b036a010c2fa85f30bbe1834618835713fe0db402a84f9057e0a3c177404382820044021836d06f60dbc02a80710e7901561d7834700aa18e454840558e8e05843a24043881a33740bd85211862011432889d70bc6183c0a6807500ee00242788417082a161c2ef805505e60bc41e8804d057e010c19d4011881a0504365837d0cde004203dc0710c710046290817b1862178c2af80610ca21844306860f0c32332c27884ed0832105c20a89d70b4e17f42c385df0296053403a807700120bc4179828307a201540268359054225942ee8547007a15d40f0810d0022112a026c04d05422c042aa4055832a06fa026c31b0aa900461e88283009a00f40df81950446004402a82a10bb22c0430e85bd02a60eac059405586b20c6c31e8152809b177432282a102a60d6201ec585005b068c0df401982da00b2009c013019d000600081ff014a000400c86e3007a12ac638829d040a05a40478103181a31ca014c9e900520a9200cc04d0149000608080a5045200041b68c7100f6006403e86e3040e07a4058820902821bdc365870500aa1cea03dc22900020a74638801900fa1b8c06389510122224c007810301ea01ea03ec0a5003231c42e2815f12f6003607386cb025a1c12000c29d0202020c23882290002031c04180a5001a1354114807d01d2029a03ec1e918e2029403e84d9003225440588674810708a4052838918e2006404184fd0355020e03e80ae801b029403e847104520ed463880c9001a020c0b180ff0032143c24480c7015f25444e840a78a5602bc15c40a58a5631e405280a70dc6143c05380c9014a138c29584e1096211bc66a8aeb055e2082053c0a7014a138c2958cd50e4a31c4181895101a20062053c0a50a560a6c15d80a6814b0a740e08c7104b2094c4a88161018e070c640839d003218b463080a4838707dc1e441c198e200644a8829d06d106ae23880c68333066431b865518c904fe34d86f31031042e065805d0215023e33a801880e3059412e808f00e21dc2047c461011e3182038c07100d504f609e805d027d06260d8821d035504fe369840b031104f609e840b027d00f601e80e6825f027418e81bd17120542009c013025d06e60e2814680b3016403a8218836b0ebc03440b58f7602d20d8c7bb0df902963dd80a482d71eec0b541af8f7614020d6c7bb065906ae3dd833483531eec289409d8f7602720d0c7bb132906763dd81e283271eec4dc41058f7604120a3c7bb028d04fe3dd813e83231eec424418f8f761e9a0c6c7bb10ed06263dd86ce821f1eec3f1410b8f76043a084c7bb121503763dd890e81971eec3d640c98f76042a034c7bb00d103163dd88c6817f1eec43c40ab8f76233a03fc7bb122101f626c807f009b312c3dd807d00fe0e2402689a9039e051a03fc7bb021201a414e84f880fb1eec17d8a650712042201fc5610239009e3dd8108804b2ca41074021891e0312007c00f053a2afa007cac9051e2acc56383dd03262afc1ea827f00420354394816515860b741fa83b10b7a171c2bc856b004a2b2c223844515722b1416e83b10b8e15ac2de8b010122003c05f82ca804b0354048820103f600dc55c80ab036e032455b812100dd008655f8ac715662a7c0c4819f0f320f740c983d5125615942de85bf0b9230ac580862500422b04153807f067a342c1b28475083210d466680cb0b2600fc1fa82cb004e12a406e4021957e)))) (q (q (ReplayFast.packedGroup 6 0x96012813a8047008c09d401d838a00ea008c0110275006e0e281ae802b003c00a8bc911262f04355802c8033051c0fa803f040207fc24e8101004a001400c8041002500664bd8159002700dc048400b82fa0072004c00903a201740258019002605b4090813b00f2330c20d85570cae010c61780c1040a07e4624801b093a05f40cf811b00550026009812105b6004c02e804b0086081424e803101820064094800b020a21d400488568037004c02e812106e20e5c094810516650066090895100260174090801b026602ac1be801907362a9200cc13300ba02ac22d80bf008e074400c834d16461ed40ce404783a2006407c8b108037004c03f80c5049202e2009c01b0026051c02e802503fe010e080804c8037004c028805d0dc6011c0a38121004a006c0be897b0202010a023c12100ba0144009818709c60db437181470182011c00d817d048606340948872808f011c689401384b2004c54580048027014429684dd0642017400980150412074406a81f9080205740ad877080270144271836d0a5a137423383750dc60c8402e8121047a09f40e881550276100410a803500921f9c0be84110025014602e8121040a01440e8803b12f601bc1008181006a08240db89d880a30814080805d028e0094026c97b0009012e09089508093035468a8c87040d00ee00c854100090066002878501ce05a409d841b003200ec024804b0f56041c489807902da06a432688ca8097012409d841b020208140258135029e1e42025c40b18190126069800c807705a401d8117024e2e2c3378b9c8077045c481834711dd006609d8169003200ec09d811700922e2c02583470055012e3d2828501ed01264258347107900ee09d8169003200ec08b8b8b024a1dbc1a3876a807710fc09d401996c2045c00c803b108a102c080803d840a303201dc43f0033041c4828815108e01e406d8ced0b2a2e2c00c87aa806f03d400740358ee2003c06a803381f203f2018c1a9016a06b4439402d879a16ba014c87b009621bc4308515019900860c48004803f005401b858f163900765878ae716260f3c016401b828e00940088b06802f003c5898b0f15ce005c1e98b10802f051c0e2802d0052007c02940138196042c0c8810f06020422008c025038a005401b8011003a005c5c280130051005e01b8025002a004400e81c5079a005c00d8581005a00a427482050f15006e00b8025002a00dc00880070dc62df400980d9092a052200bc015079a009401b8011003a00840e28013005205fc63482bb16fd004e0128015006e004400386e301e203cc026815880232c7457483cd092a00b2003c0e7006a001c00b80110eca004c3c280d707220d8408081f915120e540618122802700d400887650a8a055c0038421016e005c01281450062050c00d83271512072c1ca80c30066025410381bb00ba1174024803a802300d400a803d00260044026c02302dd00f601a8037002a001c00b8025038a03c43c280d706c200f458f8b87003a00a201ec491079e00b45c2803d15d1004601a8037002a001c01281450022004c245816f040a00cc0e5815d079e00b45b7403583ea00fc0ff8201000e040424e8011837a054404e813f0cde0c72003c011009a004401182c3000e00c400a801302dd008e072808b0112019a009c037004a071401180f3005200d45c24011800e0094008820103ea12740ac809d027e102c34c4011800e0094009849d0e4607ec2118765002200da01ac13d15d1004e0ac809d027e00c42058b1c800f005c01281010f0a062c10281ff002606943b28007099a018a00bc0210a0e00d451f805500a20734213842d01c2005c644856901be0a7417f403580aa0e6c01a4055800210ac213828700a200d41b681cd09f603840d9827b046e07fc080812e806b07340128b411312038c5a089ed039a109c070842b085a13ec0128035002e12e463c8765002a00dc02a815d040a114402b8c5506ce030a02bc0bd163101561e78491005a24e45c04035839a10b42818507144207fc08c8c550cc6005e01a8159002d01460e680e3004b03540808025009f003c04880f50009009614e805103f6015402780eb004a1b343fe405582ca31640ba8b2f080a02343918026809f008415e829f03a203540808057013a0544020806f006a023438b804e80a3074406a8101093a01444a88041800a01044ec405180420af424381d10d9a2cbc0b5404d83ea00fa020c09d00d6102c09f403f81ca021c0448bb880430744001c84f000600fc44f4003809a039c001848b0082091413a85b50c4216cc30f80210871013601f81a080631d942a284828037051c0f8822b03de06940d381cb01f6006c0188a80808b1c3c12287528087090c387403f800201a201ec40b007d00be489843f1089003600681828007039c0348001113e000c02f8537005e1a5441481d1087e1f2a017c0690006017c08f8001113e0684073878900122222001c14700d2000444f803d046e166c12286e50ffe0614428842f034e09e42988b4107822a04054802f0006081459780ac807b01a400081a1007a00dc00a8b85005a0f4414d8be6807b039c0348001113e14540d08085023e214402d817718a100e65bd8bdf005b051c0e283dd033500ae3f287b110960a1408e401782a2013c04e8373027d004607c8004801b) (ReplayFast.packedGroup 3 0x2e2c0808003040a03540fc800518da001c0078015001611ec6394007805a0042002c001020203541028003171600640dc80f1000e003c00a800b08f60e42001c7850003000c0dc8017005600640138025001e0004009800b08f60a740d880810071000e00181b9002e00040158019004a001c305800500420a7400f89d9040a008c1818c0d013a04fc26082450051009e102804e802f000c01585b9053a0af415580268027004c00b801503763034022402d98e630340dd817c805700ac00780190dc606e424e8c59040a00cc0128015066609bc0a1402b803206e424e8205004a2f8c0024015853a0052003c0070275)) (q (ReplayFast.packedGroup 2 0x74003834d0012002c002801a80170d340b980cb0f62102c04d8113006603e40cf81ff0069001e0008009000e185c3cd40078002007407881930016001400688fd02e6001a006c02f01b9002e0b98009031e1eac3d480078136102c01e8032800b000400681f90175000e02f8001800206e40788019189e) (q (ReplayFast.packedGroup 1 0xc0028001032e000c000801d01e2039c095840b10c6081424e8170800b0fa42a08170800700040cb800900060074003834d000a185c3cf40058002) (ReplayFast.packedGroup 0 0x81690002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17953 : (runProg 6 (evenMask 217) (s17953,get4 s17953 0) p17953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h82 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s17953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5616 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6438 u116 116),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u113 Z2744 113),(R Z7763 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R u15 Z320 15),(R (R Z5755 u36 36) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6670,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3051 127),Z4757⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5851 u42 42) u106 106),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z2029,(R Z6968 u116 116),Z2029,Z2029⟩,(R u127 Z3253 127),(R Z5003 u102 102)⟩,⟨⟨(R u79 Z786 79),Z6100,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2368,(R Z7349 u83 83),Z2368,Z2368⟩,Z3505,(R (R Z5148 u36 36) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,(R Z6492 u92 92),Z1447,Z1447⟩,(R u127 Z2834 127),Z3774⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5774 u36 36),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1786 u36 36),(R Z6720 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),Z4858⟩,⟨⟨Z671,(R Z5960 u68 68),Z671,Z671⟩,⟨Z2102,Z6993,Z2102,Z2102⟩,(R u63 Z3272 63),(R Z5023 u102 102)⟩,⟨⟨(R u22 Z1025 22),Z6139,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7450 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575,(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5701,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1510,Z6547,Z1510,Z1510⟩,(R u104 (R u88 Z2895 88) 104),Z3847⟩,⟨⟨Z459,(R Z5805 u102 102),Z459,Z459⟩,⟨Z1873,(R (R Z6820 u68 68) u92 92),Z1873,Z1873⟩,Z3177,Z4900⟩,⟨⟨Z719,(R Z6008 u68 68),Z719,Z719⟩,⟨(R Z2236 u108 108),(R Z7058 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3320,Z5046⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z6242 u83 83),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u113 Z2530 113),(R Z7633 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635,Z5460⟩⟩,⟨⟨⟨(R u22 Z263 22),Z5730,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6599,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2986 u42 42),Z4063⟩,⟨⟨(R u79 Z544 79),Z5831,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1932,Z6891,Z1932,Z1932⟩,(R Z3227 u118 118),Z4965⟩,⟨⟨(R u79 Z750 79),(R Z6054 u92 92),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2330,(R Z7134 u116 116),Z2330,Z2330⟩,Z3410,Z5125⟩,⟨⟨Z1254,Z6308,Z1254,Z1254⟩,⟨(R u113 Z2632 113),(R (R Z7687 u92 92) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5634 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1343,Z6448,Z1343,Z1343⟩,⟨Z2767,(R Z7768 u118 118),Z2767,Z2767⟩,Z3747⟩,⟨⟨(R u79 Z340 79),(R (R Z5759 u36 36) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6696 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3063 127),Z4764⟩,⟨⟨(R u15 Z621 15),Z5865,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2064 104),(R Z6972 u92 92),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3258 127),Z5007⟩,⟨⟨(R u79 Z790 79),Z6112,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2377,(R (R Z7359 u83 83) u116 116),Z2377,Z2377⟩,Z3531,(R Z5155 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5670 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1471,Z6520,Z1471,Z1471⟩,(R u127 Z2849 127),Z3800⟩,⟨⟨Z406,(R Z5785 u36 36),Z406,Z406⟩,⟨Z1791,(R Z6733 u68 68),Z1791,Z1791⟩,(R u63 Z3136 63),(R (R (R Z4869 u42 42) u102 102) u106 106)⟩,⟨⟨Z693,(R Z5978 u68 68),Z693,Z693⟩,⟨Z2109,Z7000,Z2109,Z2109⟩,(R u127 Z3292 127),(R Z5028 u102 102)⟩,⟨⟨Z1065,Z6148,Z1065,Z1065⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7577 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591,Z5188⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5705,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1520 22),(R Z6559 u116 116),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u49 Z2932 49),Z3861⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5812 u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1894,(R (R (R Z6827 u68 68) u92 92) u118 118),Z1894,Z1894⟩,Z3197,Z4910⟩,⟨⟨(R u15 Z728 15),(R (R Z6022 u68 68) u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z2249 44),(R Z7107 u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3327,Z5051⟩,⟨⟨(R Z1154 u24 24),(R Z6250 u83 83),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2535 113),(R (R Z7641 u92 92) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3642,(R (R (R Z5466 u36 36) u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z5735 u42 42) u106 106),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6616,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2991 u26 26) u42 42),Z4107⟩,⟨⟨(R u79 Z555 79),(R (R Z5839 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1942,(R Z6921 u83 83),Z1942,Z1942⟩,(R u63 Z3234 63),Z4983⟩,⟨⟨(R u79 Z757 79),Z6062,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2345,(R Z7171 u116 116),Z2345,Z2345⟩,Z3418,(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R u90 Z1262 90),Z6326,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2669 u20 20),Z7696,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3697,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6456 u92 92),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2774,(R (R Z7849 u116 116) u118 118),Z2774,Z2774⟩,Z3760⟩,⟨⟨Z354,(R Z5764 u36 36),Z354,Z354⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z6704 u116 116) u118 118),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,Z3086,Z4827⟩,⟨⟨(R u79 Z645 79),Z5870,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6980 u92 92) u118 118),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u127 Z3263 127),Z5011⟩,⟨⟨Z810,(R Z6123 u92 92),Z810,Z810⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7423 u92 92),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3539,(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5679 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1496,(R Z6528 u118 118),Z1496,Z1496⟩,Z2859,Z3827⟩,⟨⟨(R u1 Z426 1),(R Z5795 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1812,(R Z6747 u68 68),Z1812,Z1812⟩,(R u127 Z3152 127),Z4879⟩,⟨⟨Z702,(R (R Z5984 u68 68) u92 92),Z702,Z702⟩,⟨(R Z2134 u106 106),(R Z7031 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3296 127),Z5035⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6159 u116 116),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2478 u40 40),Z7589,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3614,Z5192⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5715 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1532 90),Z6566,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2946 113),Z3874⟩,⟨⟨(R u90 Z491 90),(R Z5816 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1918 u102 102),(R (R Z6836 u68 68) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3202,Z4919⟩,⟨⟨(R u15 Z741 15),Z6030,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R (R Z7115 u92 92) u116 116),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,Z3357,Z5055⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z6272 u83 83),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u49 Z2544 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649,(R (R Z5481 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z5747,(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨Z1606,(R Z6623 u118 118),Z1606,Z1606⟩,(R u90 Z3004 90),Z4738⟩,⟨⟨Z565,(R (R Z5843 u42 42) u106 106),Z565,Z565⟩,⟨(R Z1948 u40 40),(R (R Z6930 u83 83) u118 118),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u63 Z3241 63),Z4988⟩,⟨⟨(R u15 Z762 15),Z6078,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2351,(R Z7297 u83 83),Z2351,Z2351⟩,Z3456,Z5137⟩,⟨⟨(R u90 Z1268 90),(R Z6340 u116 116),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7728 u118 118),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3706,(R (R Z5601 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1401,(R Z6480 u92 92),Z1401,Z1401⟩,(R u63 Z2814 63),Z3764⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5770 u36 36) u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1737 u42 42),(R Z6711 u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R Z3119 u92 92) u116 116),(R Z4850 u102 102)⟩,⟨⟨(R u79 Z656 79),(R Z5954 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6988,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u63 Z3268 63),(R Z5019 u36 36)⟩,⟨⟨(R Z938 u20 20),Z6130,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7433 u92 92),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3555,(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5691 u42 42) u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1502 22),Z6538,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R (R Z2882 u24 24) u40 40),Z3832⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R (R Z6806 u68 68) u92 92),Z1817,Z1817⟩,(R u127 Z3163 127),(R (R Z4887 u42 42) u106 106)⟩,⟨⟨Z715,(R Z5992 u68 68),Z715,Z715⟩,⟨(R u44 Z2193 44),(R Z7035 u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3316,(R (R Z5039 u42 42) u106 106)⟩,⟨⟨(R u22 Z1086 22),(R Z6164 u118 118),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u49 Z2509 49),(R Z7595 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3619,Z5441⟩⟩,⟨⟨⟨(R u22 Z250 22),(R Z5722 u102 102),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1539 90),Z6572,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2958 113),Z3881⟩,⟨⟨(R u15 Z519 15),(R (R Z5820 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1923,(R (R Z6860 u68 68) u116 116),Z1923,Z1923⟩,Z3222,Z4955⟩,⟨⟨(R u79 Z745 79),(R Z6040 u83 83),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2318,Z7120,Z2318,Z2318⟩,Z3393,Z5098⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z6288 u83 83) u118 118),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u49 Z2595 49),(R (R Z7682 u92 92) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3666,(R (R Z5492 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5751,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1630 u24 24),(R Z6664 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3037 63),Z4747⟩,⟨⟨(R u44 Z585 44),(R (R Z5847 u42 42) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u104 Z2004 104),(R Z6959 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3249 127),Z4998⟩,⟨⟨(R u15 Z766 15),(R Z6091 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2358,(R (R Z7334 u83 83) u92 92),Z2358,Z2358⟩,Z3467,Z5144⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),Z6348,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2719 49),(R Z7732 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3726,Z5607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5618 u42 42) u102 102) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1333 90),(R Z6440 u116 116),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2745 113),(R Z7764 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3742⟩,⟨⟨(R u79 Z328 79),(R (R Z5756 u36 36) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6672,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3057 127),(R Z4758 u36 36)⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R (R Z5852 u42 42) u106 106),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u104 Z2061 104),(R Z6969 u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u127 Z3254 127),Z5004⟩,⟨⟨(R u79 Z787 79),(R Z6106 u83 83),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2369 u42 42),(R (R Z7350 u83 83) u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3517,(R Z5151 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5662,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1452,Z6494,Z1452,Z1452⟩,(R u127 Z2837 127),Z3793⟩,⟨⟨(R u88 Z393 88),(R Z5775 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1787 u36 36),(R Z6721 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3124,(R (R Z4859 u36 36) u102 102)⟩,⟨⟨Z688,(R (R Z5966 u68 68) u83 83),Z688,Z688⟩,⟨(R Z2104 u42 42),Z6997,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3273 63),(R Z5025 u102 102)⟩,⟨⟨Z1049,Z6140,Z1049,Z1049⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7452,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3581,Z5179⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5702,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1514 22),Z6548,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u104 (R u88 Z2905 88) 104),Z3848⟩,⟨⟨(R Z481 u42 42),(R Z5807 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1885,(R (R Z6821 u68 68) u92 92),Z1885,Z1885⟩,Z3194,Z4901⟩,⟨⟨Z720,(R Z6015 u68 68),Z720,Z720⟩,⟨(R Z2238 u108 108),(R Z7067 u83 83),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3324,Z5047⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z6244 u83 83),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R u113 Z2531 113),(R Z7635 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637,Z5462⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z5732 u42 42) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6607,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2987 u26 26),(R (R Z4093 u42 42) u106 106)⟩,⟨⟨(R u79 Z545 79),Z5833,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1933,Z6897,Z1933,Z1933⟩,(R Z3228 u118 118),Z4979⟩,⟨⟨(R u79 Z751 79),(R Z6056 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2338,(R Z7135 u118 118),Z2338,Z2338⟩,Z3412,Z5126⟩,⟨⟨(R Z1256 u26 26),Z6310,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2634 113),Z7689,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3682,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5635 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1364,(R Z6450 u92 92),Z1364,Z1364⟩,⟨(R u22 Z2768 22),(R Z7812 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3756⟩,⟨⟨(R u79 Z343 79),(R (R Z5760 u36 36) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3071,Z4766⟩,⟨⟨(R u15 Z622 15),Z5866,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2065 104),(R Z6974 u92 92),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u127 Z3259 127),Z5008⟩,⟨⟨(R u79 Z791 79),Z6120,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2378,(R (R Z7360 u83 83) u118 118),Z2378,Z2378⟩,Z3533,(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5671 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1490,(R Z6522 u116 116),Z1490,Z1490⟩,(R u127 Z2850 127),Z3813⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1796,(R (R Z6736 u68 68) u92 92),Z1796,Z1796⟩,(R u63 Z3137 63),(R Z4872 u102 102)⟩,⟨⟨Z695,(R (R Z5981 u68 68) u92 92),Z695,Z695⟩,⟨(R Z2130 u106 106),Z7012,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3293 127),(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6155,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7584,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3594,Z5189⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1527 90),(R Z6560 u116 116),(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2935,Z3866⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5813 u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1896,(R (R Z6828 u68 68) u92 92),Z1896,Z1896⟩,Z3198,(R (R Z4914 u42 42) u106 106)⟩,⟨⟨(R u15 Z732 15),(R (R Z6023 u68 68) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z2252 44),(R Z7108 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3351,Z5052⟩,⟨⟨(R u88 Z1158 88),(R Z6255 u83 83),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7642 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3644,(R Z5471 u36 36)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z5736 u42 42) u106 106),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2992,Z4423⟩,⟨⟨(R u79 Z556 79),(R (R Z5840 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1943,(R Z6922 u83 83),Z1943,Z1943⟩,(R u63 Z3235 63),(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R u15 Z759 15),Z6063,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2347,(R Z7172 u118 118),Z2347,Z2347⟩,Z3420,Z5132⟩,⟨⟨(R u90 Z1264 90),Z6328,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7710 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3699,(R Z5598 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1390 u92 92),(R Z6464 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2806,(R Z7850 u116 116),Z2806,Z2806⟩,Z3761⟩,⟨⟨Z364,(R Z5766 u36 36),Z364,Z364⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6706 u116 116),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u44 Z3087 44),(R (R Z4831 u42 42) u106 106)⟩,⟨⟨(R u79 Z646 79),Z5871,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6981 u92 92),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u63 Z3265 63),(R (R Z5012 u36 36) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6124 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7424 u92 92),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3540,(R (R Z5165 u42 42) u106 106)⟩⟩,⟨⟨⟨Z152,(R (R Z5687 u42 42) u106 106),Z152,Z152⟩,⟨Z1497,Z6532,Z1497,Z1497⟩,Z2860,Z3829⟩,⟨⟨Z429,(R (R (R Z5796 u42 42) u102 102) u106 106),Z429,Z429⟩,⟨Z1813,(R (R (R Z6767 u68 68) u83 83) u92 92),Z1813,Z1813⟩,(R u127 Z3153 127),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z708,(R Z5986 u68 68),Z708,Z708⟩,⟨Z2135,(R Z7032 u118 118),Z2135,Z2135⟩,(R u127 Z3297 127),(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R Z1075 u81 81),(R Z6160 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2494 104),Z7591,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3615,Z5431⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5716 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1533 90),Z6567,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2947 113),Z3875⟩,⟨⟨(R u90 Z497 90),(R (R Z5817 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1919 u102 102),(R (R Z6837 u68 68) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3203,Z4920⟩,⟨⟨(R u79 Z742 79),Z6031,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R Z7116 u92 92) u118 118),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3359,Z5056⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6280 u83 83),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u49 Z2546 49),(R (R Z7650 u92 92) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661,(R (R Z5488 u42 42) u106 106)⟩⟩,⟨⟨⟨Z300,Z5748,Z300,Z300⟩,⟨(R Z1627 u24 24),Z6627,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z3012 u106 106) u114 114),Z4740⟩,⟨⟨Z579,(R (R Z5844 u42 42) u106 106),Z579,Z579⟩,⟨(R Z1950 u40 40),(R Z6934 u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u63 Z3244 63),Z4990⟩,⟨⟨(R u15 Z763 15),Z6079,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2352,(R Z7322 u83 83),Z2352,Z2352⟩,Z3458,(R Z5138 u36 36)⟩,⟨⟨(R Z1287 u81 81),(R Z6342 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2700,Z7729,Z2700,Z2700⟩,Z3716,Z5603⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5653 u36 36),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1404,(R (R Z6482 u92 92) u116 116),Z1404,Z1404⟩,(R u63 Z2815 63),Z3765⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5771 u36 36) u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R Z6712 u118 118),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,(R (R Z3120 u92 92) u108 108),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u79 Z658 79),(R Z5955 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2083,(R Z6989 u116 116),Z2083,Z2083⟩,(R u63 Z3269 63),(R Z5020 u36 36)⟩,⟨⟨(R Z940 u20 20),Z6131,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2400 u102 102) u106 106),Z7440,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3559,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5692 u42 42) u106 106),Z194,Z194⟩,⟨Z1503,Z6539,Z1503,Z1503⟩,(R (R Z2883 u24 24) u40 40),Z3837⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 Z1845 104),(R Z6817 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u127 Z3164 127),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨Z716,(R Z5995 u68 68),Z716,Z716⟩,⟨Z2215,(R Z7036 u118 118),Z2215,Z2215⟩,Z3317,(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u22 Z1096 22),Z6166,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u49 Z2511 49),Z7596,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3620,Z5443⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z5723 u102 102),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1542,Z6579,Z1542,Z1542⟩,Z2961,Z3884⟩,⟨⟨(R u15 Z531 15),(R (R Z5821 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1929,(R (R Z6879 u68 68) u118 118),Z1929,Z1929⟩,(R Z3224 u118 118),(R (R Z4959 u42 42) u106 106)⟩,⟨⟨(R u79 Z746 79),Z6043,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2319,(R Z7125 u116 116),Z2319,Z2319⟩,Z3395,Z5101⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z6290 u83 83),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2597 49),(R (R Z7683 u92 92) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3668,(R (R Z5493 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5752,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1631 u24 24),(R Z6666 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3045 127),Z4748⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5848 u42 42) u106 106),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u104 Z2006 104),Z6960,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3250 127),Z5000⟩,⟨⟨(R u15 Z767 15),(R Z6092 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2362,(R (R (R Z7341 u83 83) u92 92) u118 118),Z2362,Z2362⟩,Z3498,Z5145⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),Z6410,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u113 Z2738 113),Z7744,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729,(R (R Z5608 u36 36) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5623 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z6442 u118 118),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2750 u118 118),(R (R Z7766 u116 116) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3745⟩,⟨⟨(R u79 Z331 79),(R (R Z5757 u36 36) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6692 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3061 127),Z4760⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z5859,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u104 Z2062 104),Z6970,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3255 127),(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u79 Z788 79),(R Z6108 u83 83),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2370 u42 42),(R (R Z7351 u83 83) u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3525,(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5663 u36 36) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1469,Z6495,Z1469,Z1469⟩,(R u127 Z2846 127),Z3794⟩,⟨⟨(R u104 Z394 104),(R Z5779 u36 36),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1788 u36 36),(R Z6727 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3127 63),(R Z4862 u36 36)⟩,⟨⟨Z689,(R (R Z5968 u68 68) u83 83),Z689,Z689⟩,⟨(R Z2105 u42 42),(R Z6998 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3274 63),(R Z5026 u102 102)⟩,⟨⟨Z1063,Z6146,Z1063,Z1063⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7488 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3586,Z5182⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1515 22),Z6555,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u49 Z2920 49),Z3849⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5810 u102 102),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1892,(R (R Z6823 u68 68) u92 92),Z1892,Z1892⟩,Z3195,Z4903⟩,⟨⟨Z721,(R (R Z6018 u68 68) u116 116),Z721,Z721⟩,⟨(R Z2240 u108 108),(R Z7070 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3325,Z5049⟩,⟨⟨Z1129,(R (R Z6246 u83 83) u92 92),Z1129,Z1129⟩,⟨(R u113 Z2532 113),(R Z7639 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639,Z5463⟩⟩,⟨⟨⟨Z269,(R (R Z5733 u42 42) u106 106),Z269,Z269⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6608,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2989 u26 26) u42 42),Z4097⟩,⟨⟨(R u79 Z550 79),Z5837,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1934,(R Z6898 u116 116),Z1934,Z1934⟩,(R Z3229 u118 118),(R Z4981 u36 36)⟩,⟨⟨(R u79 Z752 79),Z6058,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2342,Z7136,Z2342,Z2342⟩,Z3413,Z5127⟩,⟨⟨(R Z1257 u26 26),Z6311,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7694 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3686,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5636 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1366,(R Z6454 u92 92),Z1366,Z1366⟩,⟨(R u22 Z2769 22),(R Z7813 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3758⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5761 u36 36) u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6702 u116 116) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u44 Z3079 44),Z4767⟩,⟨⟨(R u15 Z630 15),Z5868,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 Z2073 104),(R Z6978 u92 92),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u127 Z3260 127),Z5009⟩,⟨⟨(R u79 Z793 79),(R Z6121 u92 92),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2384,Z7413,Z2384,Z2384⟩,Z3536,(R (R (R Z5158 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1494,(R Z6524 u116 116),Z1494,Z1494⟩,(R u127 Z2852 127),Z3823⟩,⟨⟨(R u1 Z415 1),(R Z5791 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1799,(R Z6737 u68 68),Z1799,Z1799⟩,(R u63 Z3140 63),(R Z4874 u102 102)⟩,⟨⟨Z696,(R (R Z5982 u68 68) u92 92),Z696,Z696⟩,⟨(R Z2131 u106 106),(R Z7013 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3294 127),Z5032⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6156,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7587,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3595,Z5190⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5708 u36 36) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1529,(R Z6563 u118 118),Z1529,Z1529⟩,(R u113 Z2940 113),Z3868⟩,⟨⟨Z486,(R Z5814 u102 102),Z486,Z486⟩,⟨Z1897,(R Z6829 u68 68),Z1897,Z1897⟩,Z3199,Z4917⟩,⟨⟨(R u15 Z735 15),(R Z6026 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z2261 44),(R Z7110 u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3352,Z5053⟩,⟨⟨(R u88 Z1159 88),(R Z6256 u83 83),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2542 49),(R Z7644 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3645,(R (R (R Z5474 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R Z5737 u42 42) u106 106),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u90 Z2995 90),(R (R (R Z4564 u36 36) u42 42) u106 106)⟩,⟨⟨(R u79 Z557 79),(R (R Z5841 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1944,(R Z6928 u83 83),Z1944,Z1944⟩,(R u63 Z3238 63),Z4986⟩,⟨⟨(R u15 Z760 15),Z6067,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2348,(R (R Z7295 u83 83) u92 92),Z2348,Z2348⟩,Z3452,Z5134⟩,⟨⟨(R u90 Z1265 90),Z6336,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7720 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3701,(R Z5599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6470 u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u63 Z2808 63),(R (R Z7852 u116 116) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3762⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1735 u36 36),(R Z6708 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u44 Z3091 44),Z4836⟩,⟨⟨(R u79 Z647 79),Z5872,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6982,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u63 Z3266 63),(R Z5013 u36 36)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6126,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2397 u106 106),(R (R Z7431 u92 92) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3542,Z5168⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5689 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1499,Z6535,Z1499,Z1499⟩,Z2870,Z3830⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1814,(R (R Z6768 u68 68) u83 83),Z1814,Z1814⟩,(R u127 Z3154 127),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z712,(R Z5990 u68 68),Z712,Z712⟩,⟨Z2189,Z7033,Z2189,Z2189⟩,(R u127 Z3298 127),(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R u22 Z1084 22),(R Z6162 u118 118),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2495 104),Z7593,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3617,Z5432⟩⟩,⟨⟨⟨Z244,(R (R (R Z5718 u42 42) u102 102) u106 106),Z244,Z244⟩,⟨Z1536,Z6568,Z1536,Z1536⟩,(R u113 Z2952 113),Z3878⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z5818 u42 42) u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R Z1920 u102 102),(R Z6844 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3209,Z4953⟩,⟨⟨(R u79 Z743 79),Z6032,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2295,(R Z7117 u92 92),Z2295,Z2295⟩,Z3380,Z5091⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6282 u83 83) u116 116),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u49 Z2547 49),(R Z7663 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663,(R (R Z5490 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5749,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1628 u24 24),Z6628,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3024 63),(R Z4741 u36 36)⟩,⟨⟨(R u44 Z580 44),(R (R Z5845 u42 42) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z2001 u40 40),(R Z6943 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3247 63),Z4991⟩,⟨⟨(R u15 Z764 15),Z6087,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2356,(R Z7331 u83 83),Z2356,Z2356⟩,Z3464,(R Z5139 u102 102)⟩,⟨⟨(R u90 (R u82 Z1319 82) 90),(R Z6344 u118 118),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u49 Z2706 49),(R (R Z7730 u116 116) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718,Z5604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5656 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1413,(R (R Z6486 u92 92) u118 118),Z1413,Z1413⟩,(R u63 Z2820 63),Z3767⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5772 u36 36) u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R Z6713 u68 68),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),Z4855⟩,⟨⟨(R u79 Z659 79),(R Z5958 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2095,(R Z6990 u118 118),Z2095,Z2095⟩,(R u63 Z3270 63),(R Z5021 u102 102)⟩,⟨⟨(R Z941 u20 20),Z6132,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2401,Z7443,Z2401,Z2401⟩,Z3560,(R (R Z5175 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5697,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1508 22),Z6540,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R (R Z2884 u24 24) u40 40),Z3842⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z6818 u68 68) u92 92),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u127 Z3165 127),Z4893⟩,⟨⟨Z717,(R Z5999 u68 68),Z717,Z717⟩,⟨Z2230,(R (R Z7056 u83 83) u92 92),Z2230,Z2230⟩,Z3318,(R (R Z5041 u42 42) u106 106)⟩,⟨⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z6168,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R u49 Z2515 49),(R Z7631 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3632,(R (R Z5447 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z5724 u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1545 90),(R Z6591 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2965,Z3885⟩,⟨⟨(R u79 Z539 79),(R (R Z5822 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1930,(R Z6889 u92 92),Z1930,Z1930⟩,(R Z3225 u118 118),Z4962⟩,⟨⟨(R u79 Z747 79),Z6051,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2326,(R Z7126 u118 118),Z2326,Z2326⟩,Z3397,Z5116⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z6292 u83 83),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u49 Z2598 49),(R Z7684 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3670,Z5503⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5753 u36 36) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1655 u92 92),(R Z6667 u118 118),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u127 Z3049 127),Z4749⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5849 u42 42) u106 106),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u104 Z2007 104),Z6961,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3251 127),Z5001⟩,⟨⟨(R u15 Z768 15),(R Z6095 u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2363,(R Z7343 u83 83),Z2363,Z2363⟩,Z3500,Z5146⟩,⟨⟨(R u90 Z1324 90),Z6411,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2739 113),(R Z7745 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733,(R (R (R Z5610 u36 36) u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5630,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z6444 u118 118),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2756,(R Z7767 u116 116),Z2756,Z2756⟩,Z3746⟩,⟨⟨(R u79 Z335 79),(R (R Z5758 u36 36) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6695 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3062 127),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z618,Z5864,Z618,Z618⟩,⟨(R u104 Z2063 104),(R Z6971 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3257 127),Z5006⟩,⟨⟨(R u79 Z789 79),Z6110,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2371 u42 42),(R Z7352 u83 83),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3528,(R Z5153 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1470,Z6510,Z1470,Z1470⟩,(R u127 Z2847 127),Z3799⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5781 u36 36),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1789 u36 36),(R (R Z6729 u68 68) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3128 63),(R Z4866 u36 36)⟩,⟨⟨Z692,(R Z5970 u68 68),Z692,Z692⟩,⟨(R Z2108 u42 42),(R Z6999 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3291 127),(R Z5027 u102 102)⟩,⟨⟨Z1064,Z6147,Z1064,Z1064⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7576 u92 92) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589,Z5187⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1516,(R Z6558 u116 116),Z1516,Z1516⟩,(R u49 Z2921 49),Z3854⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5811 u102 102),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1893,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1893,Z1893⟩,Z3196,Z4908⟩,⟨⟨(R u15 Z726 15),(R (R Z6019 u68 68) u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z2248 44),Z7106,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3326,Z5050⟩,⟨⟨(R Z1153 u24 24),(R (R Z6248 u83 83) u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z7640 u92 92) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641,(R (R Z5464 u36 36) u102 102)⟩⟩,⟨⟨⟨Z275,(R (R Z5734 u42 42) u106 106),Z275,Z275⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6615,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2990 u26 26) u42 42),Z4105⟩,⟨⟨(R u79 Z551 79),(R (R Z5838 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1941,(R (R Z6920 u83 83) u92 92),Z1941,Z1941⟩,(R u63 Z3232 63),(R Z4982 u102 102)⟩,⟨⟨(R u79 Z753 79),Z6059,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2344,(R Z7149 u116 116),Z2344,Z2344⟩,Z3417,(R Z5128 u36 36)⟩,⟨⟨(R Z1259 u26 26),Z6312,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2658,(R Z7695 u118 118),Z2658,Z2658⟩,Z3688,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5637 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6455 u92 92),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u22 Z2773 22),(R (R Z7815 u116 116) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3759⟩,⟨⟨Z353,(R Z5762 u36 36),Z353,Z353⟩,⟨Z1712,(R (R Z6703 u116 116) u118 118),Z1712,Z1712⟩,(R u44 Z3085 44),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u15 Z634 15),Z5869,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2074 104),(R (R Z6979 u92 92) u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u127 Z3261 127),Z5010⟩,⟨⟨(R u79 Z794 79),(R Z6122 u92 92),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2390,Z7422,Z2390,Z2390⟩,Z3538,(R Z5161 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5676 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1495,(R Z6526 u118 118),Z1495,Z1495⟩,Z2855,Z3826⟩,⟨⟨(R u1 Z423 1),(R Z5792 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1808,(R (R Z6746 u68 68) u118 118),Z1808,Z1808⟩,(R u127 Z3151 127),(R (R Z4876 u42 42) u106 106)⟩,⟨⟨Z697,(R (R Z5983 u68 68) u92 92),Z697,Z697⟩,⟨(R Z2133 u106 106),(R Z7014 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3295 127),Z5034⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6158 u116 116),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2454,Z7588,Z2454,Z2454⟩,Z3613,Z5191⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1530,(R Z6564 u118 118),Z1530,Z1530⟩,(R u113 Z2943 113),Z3873⟩,⟨⟨(R u90 Z488 90),(R Z5815 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1911,(R Z6831 u68 68),Z1911,Z1911⟩,Z3201,Z4918⟩,⟨⟨(R u15 Z738 15),(R Z6027 u68 68),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z7114 u92 92),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,Z3355,Z5054⟩,⟨⟨(R Z1181 u83 83),(R Z6260 u83 83),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u49 Z2543 49),(R Z7648 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647,(R Z5477 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z5745,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6622 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u90 Z2998 90),Z4733⟩,⟨⟨Z562,(R (R Z5842 u42 42) u106 106),Z562,Z562⟩,⟨(R Z1947 u40 40),(R (R Z6929 u83 83) u116 116),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u63 Z3239 63),Z4987⟩,⟨⟨(R u15 Z761 15),Z6071,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2350,(R Z7296 u83 83),Z2350,Z2350⟩,Z3455,Z5136⟩,⟨⟨(R u90 Z1267 90),(R Z6338 u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7727 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3703,Z5600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5650,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1400,(R Z6472 u92 92),Z1400,Z1400⟩,(R u63 Z2811 63),Z3763⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z5769 u36 36) u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6710 u118 118),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z5890 u83 83),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6984,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u63 Z3267 63),(R (R (R Z5014 u36 36) u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2398 u102 102),(R (R Z7432 u92 92) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3553,(R (R Z5172 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5690 u42 42) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,(R Z2881 u24 24),Z3831⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1815,(R (R Z6781 u68 68) u92 92),Z1815,Z1815⟩,(R u127 Z3162 127),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨Z714,(R Z5991 u68 68),Z714,Z714⟩,⟨(R u44 Z2191 44),(R (R Z7034 u116 116) u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3300 127),(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u22 Z1085 22),(R Z6163 u118 118),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2503 u108 108),(R Z7594 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3618,(R (R Z5436 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5721 u102 102),Z247,Z247⟩,⟨(R u90 Z1538 90),Z6571,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u113 Z2955 113),Z3879⟩,⟨⟨(R u15 Z518 15),(R (R Z5819 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1922 u102 102),(R (R Z6846 u68 68) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3215,Z4954⟩,⟨⟨(R u79 Z744 79),(R Z6038 u83 83),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2300,Z7118,Z2300,Z2300⟩,Z3392,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z6286 u83 83) u118 118),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u49 Z2549 49),(R (R Z7665 u92 92) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3665,(R (R Z5491 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5750,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1629,(R Z6662 u116 116),Z1629,Z1629⟩,(R u63 Z3025 63),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R u44 Z581 44),(R (R Z5846 u42 42) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z2002 u40 40),Z6945,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3248 127),(R (R Z4995 u42 42) u106 106)⟩,⟨⟨(R u15 Z765 15),(R Z6090 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2357,(R (R Z7332 u83 83) u92 92),Z2357,Z2357⟩,Z3465,(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R u90 Z1321 90),Z6347,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2707 49),(R Z7731 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3725,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6490 u92 92),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u63 Z2826 63),Z3773⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5773 u36 36) u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1765,(R (R Z6719 u68 68) u92 92),Z1765,Z1765⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),Z4857⟩,⟨⟨(R u79 Z660 79),(R Z5959 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2096,Z6991,Z2096,Z2096⟩,(R u63 Z3271 63),(R (R (R Z5022 u42 42) u102 102) u106 106)⟩,⟨⟨Z1023,Z6135,Z1023,Z1023⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7445,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3561,(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5698,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1509 22),Z6546,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R (R Z2885 u24 24) u40 40),Z3843⟩,⟨⟨(R u65 Z452 65),(R Z5803 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1871,(R (R Z6819 u68 68) u92 92),Z1871,Z1871⟩,(R u127 Z3166 127),Z4899⟩,⟨⟨Z718,(R Z6007 u68 68),Z718,Z718⟩,⟨Z2235,(R Z7057 u83 83),Z2235,Z2235⟩,Z3319,Z5042⟩,⟨⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z6234 u83 83),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R u49 Z2524 49),(R Z7632 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633,(R (R Z5457 u42 42) u106 106)⟩⟩,⟨⟨⟨Z262,(R (R Z5725 u42 42) u106 106),Z262,Z262⟩,⟨(R Z1550 u86 86),(R Z6595 u118 118),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2966,Z4061⟩,⟨⟨(R u79 Z543 79),Z5829,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,Z3226,Z4964⟩,⟨⟨(R u79 Z748 79),Z6052,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2329,Z7129,Z2329,Z2329⟩,Z3399,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨Z1235,(R Z6302 u92 92),Z1235,Z1235⟩,⟨(R u49 Z2610 49),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3672,Z5504⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6668 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3050 127),Z4750⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5850 u42 42) u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u104 Z2009 104),Z6967,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3252 127),(R Z5002 u36 36)⟩,⟨⟨(R u79 Z785 79),Z6099,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2364,(R Z7344 u83 83),Z2364,Z2364⟩,Z3503,Z5147⟩,⟨⟨(R u90 (R u82 Z1331 82) 90),Z6436,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u113 Z2743 113),(R Z7746 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735,(R Z5615 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17953 ok17953)
