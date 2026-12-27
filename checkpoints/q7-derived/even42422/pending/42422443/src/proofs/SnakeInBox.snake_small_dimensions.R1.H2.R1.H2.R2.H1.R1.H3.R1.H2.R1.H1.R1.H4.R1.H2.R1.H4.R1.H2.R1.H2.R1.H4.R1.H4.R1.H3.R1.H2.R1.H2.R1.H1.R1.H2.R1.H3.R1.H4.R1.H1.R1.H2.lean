import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s25455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819734300642705424) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 8855301946572114755638) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 990900776048754758) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 909835981346619440) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 9298275985030361579536) (lf 9731940485) (lf 9731940485)) (node (lf 133053122240658) (lf 105014500835336) (lf 133053122240658) (lf 133053122240658)) (node (lf 134705007206611) (lf 846777889042399240) (lf 134705007206611) (lf 134705007206611)) (node (lf 115457138689183988937637950) (lf 891816087560699964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83418980732527781374738436) (lf 8855193845887406506012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 801722103908155412) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 891789699281633292) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 8117288054694580748428) (lf 9298239969427482083368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 111063492804656) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 7453313359374526644262) (lf 7584211023) (lf 7584211023)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 9297861653864642740240) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (node (lf 1513271052884099088) (lf 134153237332076) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712114361) (lf 134148204101680) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892722831) (lf 1116985074618007576) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 122608700391432) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1098981670956531720) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105473) (lf 8117513256112264724548) (lf 2105473) (lf 2105473))) (node (node (lf 3691175955) (lf 8855274910680699322396) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 1004418175557320724) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 81371108605972) (lf 942187) (lf 942187)) (lf 3408175)) (node (node (lf 1564833) (lf 8855274920576303972398) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1004410480989077554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 93465736511530) (lf 70926084186161) (lf 70926084186161)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 9150368766067990708240) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 138551351017536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 936830091722391560) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298289549712696230074) (lf 7305757431078695960632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072140) (lf 136347495333912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 666609717040283660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991257) (lf 134148204101640) (lf 991257) (lf 991257)) (lf 3285391)) (node (node (lf 6107144219) (lf 6715398561528040243240) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 882810541465698342) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 7231970434992514236436) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 2214797329) (lf 837769590141796404) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1099000916973879352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 8117459198623085019178) (lf 16846332147) (lf 16846332147)) (lf 3277173))) (node (node (node (lf 9597722763) (lf 7822284257551779889168) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 119861129461846) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 101158828245000) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664395965) (lf 909828287046959160) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 1135012667535654936) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 909804096918732812) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029609626) (lf 1098955282677366796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 33537050976269) (lf 8043618178033072422952) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 882810541734133802) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 9002902902068126203924) (lf 7315742795) (lf 7315742795)) (lf 3260741)) (node (node (lf 88859811084653856798556166) (lf 1116998268757737524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832771269) (lf 909834889686761540) (lf 14832771269) (lf 14832771269)) (node (lf 112434676543674628493180980) (lf 1098979471933243440) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963849490866044944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 117659958689846) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813078204559) (lf 945866978798223434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 990902974870536240) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 819740897712504856) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579221) (lf 6375735304) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 936849882931986440) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105567) (lf 936852083834486844) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371656237060) (lf 8855220867485170778140) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 1004403881905946644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763703452) (lf 9002758786880050085908) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 954858784151732270) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295801989) (lf 114355585286192) (lf 14295801989) (lf 14295801989)) (node (lf 16175194343) (lf 7231970444888118886438) (lf 16175194343) (lf 16175194343)) (lf 3211609))) (node (node (node (lf 1155205) (lf 7084306408210998558736) (lf 1155205) (lf 1155205)) (node (lf 15772115115) (lf 138550948364346) (lf 15772115115) (lf 15772115115)) (node (lf 131955422773392) (lf 828739301008310280) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615707) (lf 7231970451485188653106) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 954858784151683096) (lf 13892706439) (lf 13892706439)) (node (lf 31339772698647) (lf 114362027737096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 1098986069003108360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034801) (lf 1098986069003436100) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 8855301932278463594524) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 1098959680724000788) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 7231925398996240449556) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 1564827) (lf 9150449847353957941294) (lf 1564827) (lf 1564827)) (node (lf 663623) (lf 1099000916571226162) (lf 663623) (lf 663623)) (node (lf 13577380161132323012656) (lf 7231952432688632627242) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3260781))) (node (node (node (lf 891803995751956615) (lf 927820693310439440) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664260774) (lf 9298113889528636407886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 828753594659684360) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926889492573) (lf 9002857885863061717048) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 114909770817677) (lf 12214255640) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558581) (lf 76970042195980) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978123) (lf 7674512144379207122956) (lf 67626206978123) (lf 67626206978123)) (lf 3350935)) (node (node (lf 12550643867) (lf 95668786282536) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 936853736994242598) (lf 532543) (lf 532543)) (node (lf 16712081639) (lf 8117414150532183326740) (lf 16712081639) (lf 16712081639)) (lf 3244349)) (node (node (lf 12953329821) (lf 12214255668) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 1004411581171810364) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 936846584397054000) (lf 16577880243) (lf 16577880243)) (lf 3539321))) (node (node (node (lf 13624500363) (lf 9298023783451228373008) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 131956025983066) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 111055640854536) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609606779068) (lf 9002947957855609290808) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 105012756578316) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 6936804511016068513804) (lf 51133398294557) (lf 51133398294557)) (lf 3178773)) (node (node (lf 85835946946058649289785356) (lf 8855301938875533361192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197728441) (lf 990885382885965866) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 8117513229723985657876) (lf 16040943787) (lf 16040943787)) (lf 3260743)) (node (node (lf 127005338443943) (lf 14227767348) (lf 127005338443943) (lf 127005338443943)) (node (lf 120960239354052) (lf 945863686705791044) (lf 120960239354052) (lf 120960239354052)) (node (lf 139104933028053) (lf 936852081955274800) (lf 139104933028053) (lf 139104933028053)) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 1134986279256260624) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 138550679928886) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297806) (lf 945870277333106768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 990906273405468720) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 1134992876326060056) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 105015708942344) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1098979471933243400) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056415) (lf 7674737355146901635140) (lf 2056415) (lf 2056415))) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 882810540257738772) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 801722100888240148) (lf 778319) (lf 778319)) (lf 3424553)) (node (node (lf 221199) (lf 1135002771930906670) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 12818677808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 882796793678037030) (lf 16040943791) (lf 16040943791)) (lf 3178845))) (node (node (node (lf 1613957) (lf 9297915697060171284496) (lf 1613957) (lf 1613957)) (node (lf 1548459) (lf 8855392024062220468288) (lf 1548459) (lf 1548459)) (node (lf 102157552558725185994768402) (lf 990868890009567240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599019) (lf 882803390747803698) (lf 16980599019) (lf 16980599019))) (node (node (lf 26939175854093) (lf 1135002771930857496) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 122609640030216) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885333) (lf 1098987168514752520) (lf 8120885333) (lf 8120885333)) (node (lf 17249050865) (lf 990906274479308880) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338296188949) (lf 9298113862040845713436) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311901) (lf 860280998456541222) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 6936804515414115024916) (lf 7315693637) (lf 7315693637)) (lf 3375413)) (node (node (lf 1826967) (lf 8855392014166615818286) (lf 1826967) (lf 1826967)) (node (lf 5436383241) (lf 1004411580903374904) (lf 5436383241) (lf 5436383241)) (node (lf 140753663541456) (lf 9002839863767970807850) (lf 140753663541456) (lf 140753663541456)) (lf 3375473))) (node (node (node (lf 2751602697) (lf 1134986279256490000) (lf 2751602697) (lf 2751602697)) (node (lf 26941189333009) (lf 136353267253326) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206032956583854226) (lf 93461709930504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68726792364093) (lf 882806689282687032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 114359947894926) (lf 12482723864) (lf 114359947894926) (lf 114359947894926)) (node (lf 35737953558569) (lf 860288693293219852) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 765688905688498188) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 12550627467) (lf 954855485616848936) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1098983323579875366) (lf 1581247) (lf 1581247)) (node (lf 16644964582) (lf 7674728321559367811092) (lf 16644964582) (lf 16644964582)) (lf 3440961)) (node (node (lf 352291) (lf 864793387331960884) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 945860937725395004) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 1098976173398310960) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869))) (node (node (node (lf 1206980094371930122) (lf 9298113855443775946768) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 92487031301390908245950482) (lf 138554572243056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433477) (lf 134148203610120) (lf 7852433477) (lf 7852433477)) (node (lf 1056887) (lf 1098979471933669432) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 16643981336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 860278798225293332) (lf 106115288719529) (lf 106115288719529)) (node (lf 1567303803656110108) (lf 828739304498331660) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3326229)) (node (node (lf 103914386186389) (lf 116559507521576) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231119008) (lf 122607492284464) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1126030764498567338) (lf 1098959680724369428) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244363)) (node (node (lf 100617059360903) (lf 14630469684) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 107764958199876) (lf 120959836651660) (lf 120959836651660)) (node (lf 138554908754132) (lf 1098981670956531760) (lf 138554908754132) (lf 138554908754132)) (lf 14227767363)))) (node (node (node (node (lf 1089541) (lf 7084252365015470014480) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8855301948771138011194) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 990907373118521426) (lf 7583965263) (lf 7583965263)) (node (lf 136905775554745) (lf 115455969345584) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 864783491727163416) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299797) (lf 103360468844552) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098995421161226388) (lf 936852081955274760) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023615) (lf 7748569367438147846212) (lf 2023615) (lf 2023615))) (node (node (lf 116558702747780) (lf 7084369465202851627036) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150620029082) (lf 1004411578487455764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 909808493555744788) (lf 876645) (lf 876645)) (lf 3244331)) (node (node (lf 86441664369572614215221262) (lf 8855256906177794457646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 860290894866645042) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 909820588183650346) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293533))) (node (node (node (lf 2617319431) (lf 7084333429808762830864) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 828743699054886920) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 9002947954557074407474) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361882121) (lf 116553870114840) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 7248535560) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 1098992666072973320) (lf 8120885273) (lf 8120885273)) (lf 17248952513)) (node (node (lf 31338296188937) (lf 136349911810076) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472891) (lf 860288695038050342) (lf 139101174472891) (lf 139101174472891)) (node (lf 1958119) (lf 7748461254658811691028) (lf 1958119) (lf 1958119)) (lf 3506487)) (node (node (lf 1318945) (lf 136351119769646) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1004418177973239864) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 7674692304856976687146) (lf 7986896947) (lf 7986896947)) (lf 3482023))) (node (node (node (lf 1812045835) (lf 9150404794865009737744) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 9298140914424935563348) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933445) (lf 936842186350477320) (lf 5704933445) (lf 5704933445)) (node (lf 139105067049149) (lf 891813888537444408) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 981890277923356696) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 1004406080392364044) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 909804095509233676) (lf 138003407855771) (lf 138003407855771)) (lf 3260685)) (node (node (lf 1286173) (lf 7822239234749645635624) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1004400584847409194) (lf 1581121) (lf 1581121)) (node (lf 16644964520) (lf 9002893894868871446548) (lf 16644964520) (lf 16644964520)) (lf 3547567)) (node (node (lf 1368103) (lf 954868679756480564) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 1098983325056270396) (lf 14027415693) (lf 14027415693)) (node (lf 68727329169461) (lf 936849882931986480) (lf 68727329169461) (lf 68727329169461)) (lf 3359103))) (node (node (node (lf 10537246859) (lf 136349106503696) (lf 10537246859) (lf 10537246859)) (node (lf 133602945163411) (lf 105012755791880) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 891810587452260360) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007727) (lf 882808888305942588) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 756690502795198492) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897448) (lf 105013292957716) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053766869) (lf 9002857861673805905932) (lf 139103053766869) (lf 139103053766869)) (lf 3440925)) (node (node (lf 121506840682645) (lf 119858042454056) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 122608163455024) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 990883183661023270) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359055)) (node (node (lf 1035927981531660455) (lf 1135039055815114804) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929465414) (lf 1099000917779185732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896951) (lf 945863679390810160) (lf 7986896951) (lf 7986896951)) (lf 702640708586242064))))) (node (node (node (node (node (lf 155653) (lf 837748699420622864) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 9150449851752004452406) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 1004423676470984774) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 936857579513495600) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 756690501989793816) (lf 10537279629) (lf 10537279629)) (node (lf 133053390676114) (lf 122606686879752) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510330785941) (lf 882806686598234120) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105595) (lf 9002902924058358759484) (lf 2105595) (lf 2105595))) (node (node (lf 83418980840616371656237074) (lf 783712100559470620) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 32439015923739) (lf 1004400583371014164) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 9002947933666353479692) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 8117414157133615939732) (lf 819750793317351470) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 111057050353712) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 7674674288259443916838) (lf 7584210991) (lf 7584210991)) (lf 3162451))) (node (node (node (lf 4630618117) (lf 6420223621556246741008) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 119859250413626) (lf 11745452171) (lf 11745452171)) (node (lf 16174948559) (lf 134148204101727) (lf 16174948559) (lf 16174948559)) (node (lf 17249018041) (lf 6936804531906789441586) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745222795) (lf 95661001654296) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 108858027065352) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 891820483057057800) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067577) (lf 9002956971651933814852) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 9297996768450533867548) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 990873288258060308) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1098959680723877908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 1826977) (lf 7822284274044454305838) (lf 1826977) (lf 1826977)) (node (lf 5436399685) (lf 1004411580500721714) (lf 5436399685) (lf 5436399685)) (node (lf 62129722499121) (lf 1098971775351783466) (lf 62129722499121) (lf 62129722499121)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 9297942718657935556624) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9150666030031676768320) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 990873288056143880) (lf 133604958691475) (lf 133604958691475)) (node (lf 2072701) (lf 7674692312553558081592) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072136) (lf 138546787024920) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 1004384090159480844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248285167640) (lf 666609713886167052) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3293443)) (node (node (lf 3959644179) (lf 6862972514117985091624) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 882796792805621798) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 7453331363877431509012) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 4362346521) (lf 864791188308672564) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 882810542942093372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 828760191729549360) (lf 16443662547) (lf 16443662547)) (lf 3309941))) (node (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 11215908654132681310224) (lf 131955757547606) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 103358119936008) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606975708) (lf 9002920936257845018680) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 13825064984) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 936825694683004940) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 6789203536828359393292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 51129237020685) (lf 102265856147496) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 882798991828877354) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742763) (lf 9002920916466635718676) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 1135012667535654964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366541) (lf 909834883244310596) (lf 14027366541) (lf 14027366541)) (node (lf 139104933028083) (lf 882808885621522480) (lf 139104933028083) (lf 139104933028083)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 9663873040) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 119858981978166) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532684431) (lf 990902975072010314) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 111057922768944) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246853) (lf 864776894657298456) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 14965669896) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 945857082320945160) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105535) (lf 9002947960054632546364) (lf 2105535) (lf 2105535))) (node (node (lf 117108525670547) (lf 9297942725255005323292) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 860290892853379092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 765693303735009300) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 270351) (lf 963865983540690990) (lf 270351) (lf 270351)) (node (lf 116561454579844) (lf 115461539381296) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175194319) (lf 7305757421183091310630) (lf 16175194319) (lf 16175194319)) (lf 3277145))) (node (node (node (lf 13221601413) (lf 7822176171160722800656) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 9298239979323086733370) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 846753699786227720) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 9002857882564526833714) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 11677319192) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508519) (lf 114355585286152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 936857579513495560) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034753) (lf 8117504250012521594950) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 113260167282716) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1098983322371915796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 7674647256766074994708) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 1826971) (lf 9298023799943902789678) (lf 1826971) (lf 1826971)) (node (lf 5436399625) (lf 860290895269298232) (lf 5436399625) (lf 5436399625)) (node (lf 13577380161132188794928) (lf 7305739408983605051434) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 954842291477315600) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260750) (lf 117661569302606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 846767993437601800) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329366109) (lf 7305793459875714990136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170764) (lf 1080963973643681816) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772813353) (lf 105012756086796) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398212635) (lf 8117234002149041668108) (lf 51133398212635) (lf 51133398212635)) (lf 3178761)) (node (node (lf 14698127515) (lf 8855220874082240544808) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 936839988334166054) (lf 516155) (lf 516155)) (node (lf 16175128745) (lf 846758101054357524) (lf 16175128745) (lf 16175128745)) (lf 3350935)) (node (node (lf 12953329809) (lf 1080963973643681844) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 909832140706365500) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 945853783786012720) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 136354072559706) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241820741) (lf 114354578391048) (lf 6241820741) (lf 6241820741)) (node (lf 1139548161054572732) (lf 9002956965054864048184) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013756563) (lf 14362001432) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 76973062479884) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 7305739392490930634764) (lf 68725718605853) (lf 68725718605853)) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 9150449844055423057960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 105014769844266) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 9002956945263654748180) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 100616656707719) (lf 1080980466318344244) (lf 100616656707719) (lf 100616656707719)) (node (lf 990906280788394124) (lf 945863680263340100) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1135043461982863572) (lf 945859281344233520) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 138546787147828)))) (node (node (node (node (lf 1204359) (lf 6420169578360718196752) (lf 1204359) (lf 1204359)) (node (lf 1384615) (lf 9150666024534118629430) (lf 1384615) (lf 1384615)) (node (lf 8781650092566125265038) (lf 990906273606893648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131065) (lf 114356457701424) (lf 8121131065) (lf 8121131065))) (node (node (lf 1140973575) (lf 783718697226534936) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 101161445556232) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364932) (lf 882808885621522440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056383) (lf 891820485607211076) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747794) (lf 10469408796) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001260109995) (lf 882786897200971796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 828743699055116308) (lf 1827035) (lf 1827035)) (lf 3506473)) (node (node (lf 778267) (lf 6863008546213539004462) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 134153237332016) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 828755793683021866) (lf 16040911055) (lf 16040911055)) (lf 3195229))) (node (node (node (lf 1105927) (lf 783705503489703952) (lf 1105927) (lf 1105927)) (node (lf 1400973) (lf 9150539929242110165056) (lf 1400973) (lf 1400973)) (node (lf 102158438002440724053245970) (lf 76973061799944) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 9002893911361545863218) (lf 16980599003) (lf 16980599003))) (node (node (lf 26939175854089) (lf 100059182432280) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 120952655151112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167513) (lf 945870276460675080) (lf 5839167513) (lf 5839167513)) (node (lf 17249050817) (lf 9003002014245277368400) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759285257) (lf 117658213859356) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 105014500917286) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 7231952420594004721684) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 1564815) (lf 117659421818926) (lf 1564815) (lf 1564815)) (node (lf 565257) (lf 909828286174543928) (lf 565257) (lf 565257)) (node (lf 1990771) (lf 7231970447087142141994) (lf 1990771) (lf 1990771)) (lf 3408241))) (node (node (node (lf 2751668233) (lf 7084369458605781860368) (lf 2751668233) (lf 2751668233)) (node (lf 62125695688745) (lf 138552290541646) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056095482002) (lf 828755793682972680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 9002893914660080746552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114359947894924) (lf 1135009369000722456) (lf 114359947894924) (lf 114359947894924)) (node (lf 35737953558553) (lf 1004403881369075724) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 828739301008605196) (lf 121510733439131) (lf 121510733439131)) (lf 3178765)) (node (node (lf 14698111115) (lf 11274715176) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1099000915765919782) (lf 1564859) (lf 1564859)) (node (lf 136355549855912) (lf 7748515297854340235284) (lf 136355549855912) (lf 136355549855912)) (lf 3473729)) (node (node (lf 417827) (lf 954865381221548084) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 990895278490615868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 846777889042399280) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 1206980094170578948) (lf 117657408552976) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 92487031319405306755432466) (lf 138555109113976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704818709) (lf 828760191729549320) (lf 5704818709) (lf 5704818709)) (node (lf 1056879) (lf 7305793462074738245692) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 16912449560) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1004393986301149204) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846287716380) (lf 9002839847275296391180) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3424537)) (node (node (lf 121506572230805) (lf 8855392010868080934952) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 105015708942384) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 846767993437683750) (lf 68727060930667) (lf 68727060930667)) (lf 3260747)) (node (node (lf 127005875364007) (lf 16107044916) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960239304844) (lf 107759388057668) (lf 120960239304844) (lf 120960239304844)) (node (lf 138555110105300) (lf 891820483057057840) (lf 138555110105300) (lf 138555110105300)) (lf 14362894422)))) (node (node (node (node (lf 872488965) (lf 7822122127965194256400) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 9298023806540972556346) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5436465169) (lf 115455969452114) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 1098993765584617520) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956875) (lf 954855485616750616) (lf 9731956875) (lf 9731956875)) (node (lf 11363464596172608782356) (lf 122608163454984) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9003002017000365523092) (lf 945859281344233480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1958111) (lf 8117504248913009967172) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 9297978754052024352796) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 909808494965243924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827427) (lf 936830091722620948) (lf 827427) (lf 827427)) (lf 3309867)) (node (node (lf 1319067) (lf 9150404811357684154414) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 1004406082942500914) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 936842186350526506) (lf 1974385) (lf 1974385)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 7822203192758487072784) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 8855419045659984740416) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 846758097832804360) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 9003001997752602951730) (lf 16846250203) (lf 16846250203))) (node (node (lf 44533509398541) (lf 117653515960344) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968418983) (lf 134148203995144) (lf 135801968418983) (lf 135801968418983)) (node (lf 991317) (lf 115455969345544) (lf 991317) (lf 991317)) (lf 1157563659344281792)) (node (node (lf 3825410057) (lf 138548935098396) (lf 3825410057) (lf 3825410057)) (node (lf 12685107357) (lf 1004403883113906214) (lf 12685107357) (lf 12685107357)) (node (lf 2023655) (lf 8117396136133673811988) (lf 2023655) (lf 2023655)) (lf 3522871)) (node (node (lf 2214830105) (lf 138550143057966) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 105015709368376) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332435) (lf 7674728333653995716650) (lf 8255332435) (lf 8255332435)) (lf 3539313))) (node (node (node (lf 2885787659) (lf 7084387473004291375120) (lf 2885787659) (lf 2885787659)) (node (lf 35737416572945) (lf 131955623329876) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433491) (lf 990885382684229640) (lf 7852433491) (lf 7852433491)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570453523) (lf 12885426200) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 882810539720867852) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675210) (lf 936825693676109836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 51129237069845) (lf 100066832859176) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222010417) (lf 860288695306485802) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 30239724216359) (lf 963875879145439284) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 1099000917242314812) (lf 14832722117) (lf 14832722117)) (node (lf 112434676557187077582389332) (lf 945857082320945200) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3383707))) (node (node (node (lf 10537246859) (lf 138548129792016) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 76972189384712) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 990889780730806280) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007711) (lf 9002893916859104002108) (lf 1007711) (lf 1007711))) (node (node (lf 29138736029701) (lf 7084306414808068325404) (lf 29138736029701) (lf 29138736029701)) (node (lf 136351858475176) (lf 81370236190740) (lf 136351858475176) (lf 136351858475176)) (node (lf 16980353243) (lf 7674728317161321299980) (lf 16980353243) (lf 16980353243)) (lf 3473693)) (node (node (lf 121506572181645) (lf 131952670539816) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 107764957872176) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 1098969576328527910) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457359)) (node (node (lf 1035923583082487942) (lf 7084387493895012302902) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 936857586962661446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798647) (lf 990899676335603760) (lf 7986798647) (lf 7986798647)) (lf 756683904919994384))))) (node (node (node (node (node (lf 155655) (lf 864770297587499024) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 113261912113206) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858267791) (lf 1099000917913403462) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130743) (lf 990900775847247920) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537279629) (lf 783712100156669976) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 122606955347976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470319301) (lf 891813885987192840) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105591) (lf 7748569363040101335100) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840614172431630340) (lf 7084333436405832597532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67623924949035) (lf 860288693830090772) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053717661) (lf 990868891083964428) (lf 139103053717661) (lf 139103053717661)) (lf 3440927)) (node (node (lf 8117414157133615939724) (lf 837765192095268910) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6778691653) (lf 114354578513968) (lf 6778691653) (lf 6778691653)) (node (lf 7449731119) (lf 8117396146029278461990) (lf 7449731119) (lf 7449731119)) (lf 3227987))) (node (node (node (lf 4630683653) (lf 756683905725431824) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 131953878499386) (lf 15772016811) (lf 15772016811)) (node (lf 14027448465) (lf 666609712007053320) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315284664) (lf 7231952437086679138354) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706443) (lf 819750793317302296) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 122608834625544) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 936856480001851400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067569) (lf 990899677409542212) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 7822284264148849655836) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 105013293449236) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 6789203541226405904404) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 1269911) (lf 105564793733166) (lf 1269911) (lf 1269911)) (node (lf 581701) (lf 936846585403932722) (lf 581701) (lf 581701)) (node (lf 13577380161132323242064) (lf 6789203553321033809962) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 819734300642934800) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 9298239982621621616704) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 81371108376584) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727732019293) (lf 8117414170323392626744) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 82209907429036952849055752) (lf 864791188308672536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 860278797688422412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 6107389979) (lf 7084333443002902364200) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 1004410480183771174) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 7674692292762348781588) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 4362346513) (lf 954863182198259764) (lf 4362346513) (lf 4362346513)) (node (lf 14698537163) (lf 882808887433527356) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 846774590507466800) (lf 16443662515) (lf 16443662515)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 8855301925681393827856) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 136353804124246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135158341) (lf 107756703318024) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606975676) (lf 8117504242315940200504) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161191059) (lf 963886874261880856) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 945832893937762316) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 8117369110137863028748) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 51131384569877) (lf 7822284270745919422504) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 936842187357421610) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181262891) (lf 8117504222524730900500) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 100617059377319) (lf 13825065012) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832771213) (lf 936856481008582724) (lf 14832771213) (lf 14832771213)) (node (lf 136905641320661) (lf 891816085010481200) (lf 136905641320661) (lf 136905641320661)) (lf 1597464)))) (node (node (node (node (lf 1138821) (lf 1080943082922508304) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145800) (lf 131953610063926) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8781650092566125297862) (lf 111057922941002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 1098989367538040880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155205) (lf 10469212184) (lf 1155205) (lf 1155205)) (node (lf 33538661834773) (lf 105015306240008) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330671253) (lf 990893079265738760) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 990895279363031100) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670533) (lf 819740897712701468) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 846758100181942292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 6789167512429386874900) (lf 778331) (lf 778331)) (lf 3326247)) (node (node (lf 778273) (lf 11677368366) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 120959097602096) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 7674692302657953431590) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 1220741) (lf 92368640737296) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 113262583201856) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 882782497342062600) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 7305793456577180106802) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 1080959575597105176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508503) (lf 122609505796104) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 990900775847247880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969217) (lf 9002947965552190685254) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 116558702215196) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 1098959680724262932) (lf 35738221977629) (lf 35738221977629)) (node (lf 133056612319426) (lf 8117369114535909539860) (lf 133056612319426) (lf 133056612319426)) (lf 3227955)) (node (node (lf 1237135) (lf 113261375242286) (lf 1237135) (lf 1237135)) (node (lf 581641) (lf 1004406083345154104) (lf 581641) (lf 581641)) (node (lf 16175194321) (lf 7674674290458467172394) (lf 16175194321) (lf 16175194321)) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 9664102416) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 119860592590926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 882796790993436680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329366077) (lf 7674728341350577111096) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114358941237388) (lf 1116992771199516696) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339772813337) (lf 860285394758287372) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 666609717912698892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 12550627475) (lf 819747494782468136) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 990896932522786854) (lf 516151) (lf 516151)) (node (lf 16711999657) (lf 9002857866071852417044) (lf 16711999657) (lf 16711999657)) (lf 3375425)) (node (node (lf 105563922071696) (lf 1116992771199516724) (lf 105563922071696) (lf 105563922071696)) (node (lf 14698504331) (lf 909830485197799484) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 990889780730806320) (lf 16846315699) (lf 16846315699)) (lf 3219847))) (node (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 32439150206995) (lf 138553095848026) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852499029) (lf 120952453464072) (lf 7852499029) (lf 7852499029)) (node (lf 1153060609204125884) (lf 990893080339775544) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14161240211) (lf 14630469656) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 1098983321835044876) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 7674674273965792755724) (lf 68725718556701) (lf 68725718556701)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 9298023796645367906344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 1098983323848310826) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250155) (lf 990873289130475540) (lf 16846250155) (lf 16846250155)) (lf 3490121)) (node (node (lf 127005875314855) (lf 1135023662652096564) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362766885004) (lf 1004418178778546244) (lf 114362766885004) (lf 114362766885004)) (node (lf 138555110105330) (lf 990895278289027120) (lf 138555110105330) (lf 138555110105330)) (lf 13826023502)))) (node (node (node (node (lf 1204363) (lf 702640710196887568) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 7822284280641524072506) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 114356457824336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 1098992666072973360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154255887) (lf 92362466721816) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 122607894986760) (lf 64325524332597) (lf 64325524332597)) (node (lf 990909030104334484) (lf 891816085010481160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023663) (lf 9002902928456405270596) (lf 2023663) (lf 2023663))) (node (node (lf 116558232961156) (lf 1080949679992504348) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 1004410478975811604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 846758097833033748) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 188431) (lf 7084369475098456277038) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 134148203995184) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 846770192460939306) (lf 16040911023) (lf 16040911023)) (lf 3244381))) (node (node (node (lf 1006706695) (lf 6715398548333900709904) (lf 1006706695) (lf 1006706695)) (node (lf 1548429) (lf 9298113881832055013440) (lf 1548429) (lf 1548429)) (node (lf 102158438020455122562727954) (lf 765693303332175880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 102258474123288) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957927) (lf 122610311200776) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 990906273405468680) (lf 991319) (lf 991319)) (node (lf 17249018097) (lf 1098992666073202768) (lf 17249018097) (lf 17249018097))) (node (node (lf 1677893641) (lf 119857237147676) (lf 1677893641) (lf 1677893641)) (node (lf 11658900736126696718364) (lf 860285396503117862) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7986798631) (lf 7453313349478921994260) (lf 7986798631) (lf 7986798631)) (lf 3359031)) (node (node (lf 1826959) (lf 119858445107246) (lf 1826959) (lf 1826959)) (node (lf 663561) (lf 936849883938816056) (lf 663561) (lf 663561)) (node (lf 7852679251) (lf 7305757423382114566186) (lf 7852679251) (lf 7852679251)) (lf 3441009))) (node (node (node (lf 79790579942186610048679940) (lf 100065222246416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416622097) (lf 117661971955796) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 846770192460890120) (lf 1744981) (lf 1744981)) (node (lf 139105067245789) (lf 7674737348549831868472) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1204243) (lf 927847081589604376) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 860290892316508172) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 846753699786522636) (lf 138003542139083) (lf 138003542139083)) (lf 3195149)) (node (node (lf 14698373275) (lf 1080956277062271016) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 105014769352746) (lf 1564855) (lf 1564855)) (node (lf 16108011688) (lf 8117450179329202356244) (lf 16108011688) (lf 16108011688)) (lf 3506497)) (node (node (lf 1384581) (lf 12482723892) (lf 1384581) (lf 1384581)) (node (lf 14027415749) (lf 105015977803836) (lf 14027415749) (lf 14027415749)) (node (lf 68727597867061) (lf 882806686598234160) (lf 68727597867061) (lf 68727597867061)) (lf 3473789))) (node (node (node (lf 1206980094371930116) (lf 119856431841296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 105013293342740) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433429) (lf 846774590507466760) (lf 7852433429) (lf 7852433429)) (node (lf 1056863) (lf 7453367414664683094076) (lf 1056863) (lf 1056863))) (node (node (lf 29138736029715) (lf 1117024657037197336) (lf 29138736029715) (lf 29138736029715)) (node (lf 136901614297257) (lf 860280997248581652) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567320846287667228) (lf 7674692288364302270476) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3375389)) (node (node (lf 88521223348365) (lf 9298113868637915480104) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 122607894986800) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 882796790993518630) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 127005338427527) (lf 16643981364) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695823) (lf 1098986074036666436) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 909834881834975280) (lf 2023543) (lf 2023543)) (lf 14631329882)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 116560715481146) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 1099000918718709842) (lf 62127843434513) (lf 62127843434513)) (node (lf 17249018101) (lf 120953527566384) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 11274616856) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966136882) (lf 107764957872136) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098999269653250196) (lf 990895278289027080) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1958079) (lf 936856481880997956) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 7822257242551085383708) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 936830092729516052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 945837291111579668) (lf 876647) (lf 876647)) (lf 3326251)) (node (node (lf 1319063) (lf 7084387489496965791790) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 882810542271004722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946225) (lf 945849385739485226) (lf 62129856946225) (lf 62129856946225)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 131954281152576) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 882786895388639240) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250171) (lf 1098976173398786098) (lf 16846250171) (lf 16846250171))) (node (node (lf 44533509398537) (lf 426008) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 134155384815624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696345) (lf 120953527566344) (lf 696345) (lf 696345)) (lf 3162371)) (node (node (lf 84626873552489231146975240) (lf 9298239962830412316700) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 860290894061338662) (lf 16980091067) (lf 16980091067)) (node (lf 1892551) (lf 828743702544842772) (lf 1892551) (lf 1892551)) (lf 3178809)) (node (node (lf 2214830097) (lf 9150666020136072118318) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 122607895412792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 882798992701292586) (lf 7718199347) (lf 7718199347)) (lf 3178869))) (node (node (node (lf 5033271307) (lf 102264245534736) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446953) (lf 136353669906516) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 93465736462344) (lf 5704933397) (lf 5704933397)) (node (lf 141304224719037) (lf 7674755362948341383224) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 82814444134824463330082835) (lf 1080969471201902616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 882782499154460684) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191345281055680184474) (lf 990868890009862156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326221)) (node (node (lf 18143888187405) (lf 7084387486198430908456) (lf 18143888187405) (lf 18143888187405)) (node (lf 96716463925156082222497824) (lf 1004403883382341674) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449976939) (lf 8117459186528457113620) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 56628540203047) (lf 12885426228) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 891820484734795844) (lf 13624713357) (lf 13624713357)) (node (lf 112434676557187077582389300) (lf 990893079265738800) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3408255))) (node (node (node (lf 1155211) (lf 9150666003643397701648) (lf 1155211) (lf 1155211)) (node (lf 102266796662930) (lf 81370235961352) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135043605) (lf 97863783038984) (lf 64327135043605) (lf 64327135043605)) (node (lf 974943) (lf 7453376421863937851452) (lf 974943) (lf 974943))) (node (node (lf 46732801155093) (lf 7822176177757792567324) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261800) (lf 122605479002132) (lf 136352328261800) (lf 136352328261800)) (node (lf 14832853149) (lf 882782500026875916) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 121508719730837) (lf 136350717116456) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 107758515421232) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868452) (lf 9002812839971183280166) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490127)) (node (node (lf 1035927981128999046) (lf 7822284278442500816950) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 936857580520210502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 107759387836464) (lf 7986667575) (lf 7986667575)) (lf 783705503086870544))))) (node (node (node (node (node (lf 155659) (lf 954842291477086224) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 116560447045686) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 936859779543466058) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 108858899480624) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 85765396856856) (lf 1187981) (lf 1187981)) (node (lf 33538930286643) (lf 12818186248) (lf 33538930286643) (lf 33538930286643)) (node (lf 117112149942421) (lf 909828284765110280) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105583) (lf 8117504244514963456060) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840616371454885892) (lf 95667980976156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94902964506261946789871642) (lf 828743701672427540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353181) (lf 9003001976861882023948) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 864786790262145070) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 114362027737136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 828753598149492774) (lf 16175194347) (lf 16175194347)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 6715371526736136437776) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 136351925076026) (lf 12550758539) (lf 12550758539)) (node (lf 16174948497) (lf 76969035268104) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 864786790262095896) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508531) (lf 111057050353672) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 107759387836424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658067521) (lf 9003002007648207601732) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 105563585773596) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 81371108990996) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 6936777493816350752788) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 1269903) (lf 8855301942174068244526) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 105015306715186) (lf 4765294601) (lf 4765294601)) (node (lf 13577312605488510795824) (lf 9002812842170206535722) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 864770297587728400) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 116562057658446) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 1098959680723648520) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732019261) (lf 846777892263657528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114908697059469) (lf 954863182198259736) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 860280996711710732) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 6936642381429482881036) (lf 51133398278219) (lf 51133398278219)) (lf 3326211)) (node (node (lf 10537361555) (lf 7822203205952626606120) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 909832139229970470) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 7748479269057321205780) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 10805813393) (lf 963870381587218484) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 1004410481660166204) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 882803388063301680) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 11476885643) (lf 9150449830861283524624) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 108856349163528) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345000124) (lf 936849884811231288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013723795) (lf 14227767320) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 990868890211549196) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605909) (lf 9002812825677532119052) (lf 68725718605909) (lf 68725718605909)) (lf 3391763)) (node (node (lf 51131384569869) (lf 105564391079976) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557171361) (lf 945860936517435434) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943819) (lf 9002947938064399990804) (lf 16040943819) (lf 16040943819)) (lf 3227975)) (node (node (lf 96218610196615) (lf 963886874261880884) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832672909) (lf 1004417079266902084) (lf 14832672909) (lf 14832672909)) (node (lf 139104664576213) (lf 909830483788398640) (lf 139104664576213) (lf 139104664576213)) (lf 11677319203)))) (node (node (node (node (lf 1204357) (lf 1116971880478343184) (lf 1204357) (lf 1204357)) (node (lf 1333096279248805896) (lf 136351656640566) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8191291231262545068174) (lf 1098989367538212938) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 945870276460675120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286285) (lf 1080949679992307736) (lf 1286285) (lf 1286285)) (node (lf 64325524299827) (lf 122607492284424) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206549) (lf 101162317971464) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056431) (lf 7453376426261984362564) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 864776894657495068) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 1004406080929234964) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 9002776801278559600660) (lf 778327) (lf 778327)) (lf 3375401)) (node (node (lf 221207) (lf 1080959575597154350) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 120952655151152) (lf 5839118407) (lf 5839118407)) (node (lf 16040943823) (lf 7674728331454972461094) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 8855193839290336739344) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 116561118134336) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020456222141603906) (lf 909804095508938760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 7674728338052042227762) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 1116988373152940056) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 115455096930312) (lf 65424633258023) (lf 65424633258023)) (node (lf 712789) (lf 108858899480584) (lf 712789) (lf 712789)) (node (lf 17249050873) (lf 990900776921169990) (lf 17249050873) (lf 17249050873))) (node (node (lf 963870385950048390) (lf 8855392004271011168284) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311925) (lf 1099000914557960212) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 9002812830075578630164) (lf 7852630117) (lf 7852630117)) (lf 3309875)) (node (node (lf 1564823) (lf 116559910174766) (lf 1564823) (lf 1564823)) (node (lf 663621) (lf 882810542673657912) (lf 663621) (lf 663621)) (node (lf 17248952529) (lf 8117396148228301717546) (lf 17248952529) (lf 17248952529)) (lf 3285391))) (node (node (node (lf 1677860873) (lf 1080943082922737680) (lf 1677860873) (lf 1677860873)) (node (lf 35737416622121) (lf 131955220676686) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929188018558074372242) (lf 91266713174024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329235005) (lf 7748515317645549535288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233932) (lf 864793387331960856) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136309) (lf 1004400582834143244) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 9002677717688710758412) (lf 121510733439179) (lf 121510733439179)) (lf 3227913)) (node (node (lf 14698111123) (lf 864783491727261736) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 105014501408806) (lf 516143) (lf 516143)) (node (lf 16712081577) (lf 7305793440084505690132) (lf 16712081577) (lf 16712081577)) (lf 3408193)) (node (node (lf 319523) (lf 1135007169977434164) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 936852082962071612) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 97863783039024) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 1206973497100812292) (lf 8855391997673941401616) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92484965266054652776169490) (lf 136355548954736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820693) (lf 7248150536) (lf 6241820693) (lf 6241820693)) (node (lf 1056891) (lf 9003002001051137835064) (lf 1056891) (lf 1056891))) (node (node (lf 14161436819) (lf 16107044888) (lf 14161436819) (lf 14161436819)) (node (lf 94300641405253634983526424) (lf 1098955282677751820) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1567320846287716436) (lf 8117396131735627300876) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3293461)) (node (node (lf 86322065875085) (lf 113260972589096) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 105015306240048) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 9003001981259928535060) (lf 15772246187) (lf 15772246187)) (lf 3162443)) (node (node (lf 127004935774343) (lf 14362001460) (lf 127004935774343) (lf 127004935774343)) (node (lf 120960239353996) (lf 990899676537126980) (lf 120960239353996) (lf 120960239353996)) (node (lf 136355885498580) (lf 103361341259824) (lf 136355885498580) (lf 136355885498580)) (lf 14227767331)))) (node (node (node (node (lf 873778601320824964) (lf 6862891436130552741904) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1515689) (lf 105565599039546) (lf 1515689) (lf 1515689)) (node (lf 1712209) (lf 1098992666073096272) (lf 1712209) (lf 1712209)) (node (lf 16712130805) (lf 990907372917112880) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 819747494782369816) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 105015977410568) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 909830483788398600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023647) (lf 7674755369545411149892) (lf 2023647) (lf 2023647))) (node (node (lf 954848892909928580) (lf 1134992876326256668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 891794096455729172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 882786895388868628) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 778255) (lf 100067235512366) (lf 778255) (lf 778255)) (node (lf 127008023044231) (lf 860288695843356722) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040714415) (lf 882798990016774186) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 1543577607) (lf 6862972500923845558288) (lf 1543577607) (lf 1543577607)) (node (lf 12617859212) (lf 117660629778496) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222074355730) (lf 81367081844744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 9002920932959310135346) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175837705) (lf 105557411659800) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 12818677768) (lf 135802102669491) (lf 135802102669491)) (node (lf 712729) (lf 114356457701384) (lf 712729) (lf 712729)) (node (lf 17249018049) (lf 9003002015344788996178) (lf 17249018049) (lf 17249018049))) (node (node (lf 3825410069) (lf 131951865233436) (lf 3825410069) (lf 3825410069)) (node (lf 12953559227) (lf 1004400584578973734) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 7674674278363839266836) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 8191210140627507527822) (lf 131953073193006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477224662940811272) (lf 1004417078461595704) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7852679219) (lf 7453331375972059414570) (lf 7852679219) (lf 7852679219)) (lf 3457393))) (node (node (node (lf 1138699) (lf 8855256889685120040976) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 119860995244116) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820755) (lf 882798990016725000) (lf 6241820755) (lf 6241820755)) (node (lf 139105067245757) (lf 8117459206319666413624) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 954868679756480536) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 846753702135431180) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 882782497342357516) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 8043618171440365453450) (lf 7084369471799921393704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 860285396771553322) (lf 1564847) (lf 1564847)) (node (lf 16644882600) (lf 882786898073387028) (lf 16644882600) (lf 16644882600)) (lf 3522881)) (node (node (lf 1376388) (lf 1135009369000722484) (lf 1376388) (lf 1376388)) (node (lf 14832771275) (lf 103361341546556) (lf 14832771275) (lf 14832771275)) (node (lf 66528305913909) (lf 909828284765110320) (lf 66528305913909) (lf 66528305913909)) (lf 3539325))) (node (node (node (lf 9731940491) (lf 131951059927056) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 12818571312) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 882803388063301640) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007735) (lf 7674728343549600366652) (lf 1007735) (lf 1007735))) (node (node (lf 29139004497941) (lf 6420223628153316507676) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184553) (lf 1004396185324437524) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832853205) (lf 846753703007846412) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 103914654638229) (lf 117659019165736) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 105015977410608) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 936839987327270950) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342667)) (node (node (lf 819750800968704134) (lf 16912449588) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 43435743043599) (lf 1098986069003329604) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 936856480001851440) (lf 8121147447) (lf 8121147447)) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 8855139796094808195088) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 9298113878533520130106) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965201) (lf 120953527591004) (lf 7583965201) (lf 7583965201)) (node (lf 141303956283577) (lf 1098999263142838320) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745239183) (lf 1080956277062172696) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136852) (lf 107758515421192) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5839151175) (lf 103361341259784) (lf 5839151175) (lf 5839151175)) (node (lf 9445859000902036996286) (lf 9002947964452679057476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838675991) (lf 102265050841116) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 945837291984273428) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 990873288056373268) (lf 942183) (lf 942183)) (lf 3359023)) (node (node (lf 1319055) (lf 102266258800686) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 882803389875388466) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084186193) (lf 990885382684278826) (lf 70926084186193) (lf 70926084186193)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 8855220860888101011472) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 136352327729216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 891794094777597960) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846119099) (lf 7231970454783723536440) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429028706310520840) (lf 131948911951896) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 860268902083624972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120868889) (lf 1098999263142838280) (lf 8120868889) (lf 8120868889)) (lf 3227907)) (node (node (lf 3959660571) (lf 783718697629237288) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 1004406082137194534) (lf 12953559197) (lf 12953559197)) (node (lf 1892519) (lf 9002839851673342902292) (lf 1892519) (lf 1892519)) (lf 3359035)) (node (node (lf 4362346525) (lf 9298239972726016966702) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 1098983324787834936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 7674737340853250474026) (lf 16577896691) (lf 16577896691)) (lf 3228021))) (node (node (node (lf 5033517067) (lf 8855274904083629555728) (lf 5033517067) (lf 5033517067)) (node (lf 62125695639569) (lf 138552693194836) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995625029) (lf 97859890708488) (lf 51132995625029) (lf 51132995625029)) (node (lf 141304224522429) (lf 8117477220718175928376) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 1116998268757737496) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 891789698409218060) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 76973062094860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375377)) (node (node (lf 51129505521685) (lf 7822257249148155150376) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288241712) (lf 860290894329774122) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8255283307) (lf 891794097328144404) (lf 8255283307) (lf 8255283307)) (lf 3227973)) (node (node (lf 88858040197222780681601030) (lf 1080969471201902644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722061) (lf 1004411581708681284) (lf 14832722061) (lf 14832722061)) (node (lf 112434528969722038816768052) (lf 101162317971504) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3473791))) (node (node (node (lf 9731940485) (lf 9298239956233342550032) (lf 9731940485) (lf 9731940485)) (node (lf 133053390700723) (lf 122605478772744) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330785989) (lf 1098976173398310920) (lf 121510330785989) (lf 121510330785989)) (node (lf 909407) (lf 7674737350748855124028) (lf 909407) (lf 909407))) (node (node (lf 46732801187861) (lf 92369446043676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 860285395295158292) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 8117459182130410602508) (lf 139103053766813) (lf 139103053766813)) (lf 3522845)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 122608700391472) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 7231952430489609371686) (lf 1957999) (lf 1957999)) (lf 3539279)) (node (node (lf 1035927981531652230) (lf 105565330604086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858300615) (lf 1004417079401119814) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 1098986069003108400) (lf 16712130803) (lf 16712130803)) (lf 79168327057424))))))
set_option maxRecDepth 524288 in
private def p25455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148e3d085228e031e8c29141998e0e0662373c70503311b1e380819881bb1b9c06e40098d8e0022361c6c300111afe35f80088d7b1af4004430786960c1a185c34b06150c361a5830c899b143426643f98a220fe21fec51107f90ef61bb83bc87830ddc1e043bb86ee0eea21ac37908693ae62398eb89f070d4c7cf41198a2604627bec3531ef93d861c08f829e5315947b0434d8b9e0d32781c3731e053c8e1a58f229de3144c7944ed386ae3bc227fc4ff1da509261ab8248882b145c20a44db8a26136a1e9c37f07a5103e28b840e881b145c20644138a2e104a15fc355057d0b0e1aa82c2858b0d54162444b8702112a18ec35306390c5e1a98316862b0d4c18a44538702114a226c38108990e7e1be839e895b145425644ab8a2a12aa254c51509510af61aa82bc85830d5416043a186fa0e821cec37d07390e661be839887370df41cd445187021142252c5150949129e28a84a686db0d441b6436b86a20daa271c51309c5137e28984de89bb144c26e44e18a2613827d4c37d1f513e061c08f809dff145477f4f0786aa3c1a7e0c7d30fa2194a7a3c0d704e23d1c0834fbf8f7a177a379c7c70de53ef607281168e071c0c0cc4fbb8aa63ee629385ec8e231f1c38847378f8e1cda7dbc22106293ed60268c609f6705240bf4fb182c230ca7d7c00b03ad3eb63b187c29f571bbc3e14fa9808e151c1d04fa7814e028c00b4fa59a3e37b40b08cdc9d8305447604fa388b611d42388d52889f0e042274fa188d23a8237fc7590dfd3e7e31a83169f3b14fc2ab4f9b897e12c44754f998b12161c2964f959f2a3e640b2816718493e66621816118613e5e29f85529f2b30ec615816319393e4e6ac845d1d453e466b78ea708ce3ada7c7c6850d1a198a227c5cf089d3e3635886649f172cbc60e846717f13e266ff8d2308ce386a227c0ef089d3e1e1bf856f0a590c661a983189f0b158c02d8523043a1e8c38ec74b0e393e0e07284509f03144c28a844a9eff088418b427183a609c24d4c25913513df631a83189e3f1ac478f4f7b8702113a368c79d0da13b961be853d07391c7e29f81f88b733b9438f4535812a0902157c5350b720abc29181e30d921e8a18dc35306353de61a9863506353dde0a481849eeb1a8c2ea8652849b0d5c1264f7386a207241b54f6b9ed63db27b8c2491edf16542c8852c9edb074402d821e88030f4c20083f29ed73b843694d0d9a1a318405c8cd29a1b02ec05e8c2893c3344c09a8c60939b314c09a8d0c9183280c46089e113860bac4e649e185a60b644f048c19406230445982d5116d3da6016810e9ecf0d4c2e085c506393b6e1bb85651db63d827b2c0231eb93d8e1a985c10b8a0c5a7b0c1d100be087a7afc5f30b8612527aec531070d3d6e298856306e6074402d8023043e1c541c347638f3a1d8a7acc03103ad1bbe3ce86ee8de31d943a586f09eaf149429386409d9f151c7674f5581fe05aa7a9c6b30cd13d462c1834f04b2025411f4f4f8d660dba7a6c6a706c13d2e66b82351bc53c4e02d8f128f0f14bc3c34f498b6e11d406b810504e23d1e06986e89e8b3ccc357869e9e8704ec09a8d329e83186c311869e8e57017c10e40d38f961caa066c0d3033e033279fc1351a2d3cf601681d69e77094c12e8838869b03bc22942b3869a0aca3aec6cd0eb93ce600f801b19f53cde1be804101560e8213cc0171daa09e41604f358fb61c7a37bc7d30ded3cce318862f0a593cc62b3859886e30d4435b82f306e13cbe1a883709e5b18842a94f2b8396034a208c51701561042794c637087e137a793c09f01993c961a086649e4718b40a2830a9e430d4c31e8f1f8b0e1a7a78ec1d7006200b424e4f1b8b9e03bc14041898396032a0c3c18703360622366c7cd0d993c662c685b09e2f1ac43314f158c9615ea789c01b017201ba788c64b08f61782787c5610aed3c3632685789e1715ec784c75f0f4f1f143d34f058c9a178238acf050e293c1e307812d05811dbe3b78f058f961d6a781c533004a11f41c34f0188d203640834eff8c1e04b425446ed8f5e1bb277ec76f0f961b4a77dc6170c3a1a7a77cc16300e93bde2118ef58b1616c2779c19f033a093434a82c29de3163412641198c66137a089c119001e044a15cc53f042a0ae42bec04303f915e62be85190af13bbe774810e9ddb15842bd4eeb8a5a16642e0869e9dd3038406f81b68823165c208424b86ae092a336c5170b2e1052335c66b0d0619b2386c51708211b26364870c8eeb1dd438a4ee78d0216a43ec8ee58fb61ec2771c7cb0edd3b863e587149dbb158c76e47878c9a15ea360c6c10f0d3b7e3b887c50f093b763d2857a9db70efc362c6c50e353b662bd876f0eeb1f2c3d2470b8d4a16a2123c357048d1b1636287748e131c2c3e6871687171f2c384437b86f60e2a38cc7c50e311b863dc86e09daf049c09580169dab04a4092801686df0d441b74ed38c66052c26f4ed1812a09540614ecf808e07f21b1c34906c53b36071828094073b3450182e5059e2312501cecd14060b3446f4ecd85be0b2416e88cc9d9733bc05b8c8c9d93038c2e282809d8f06740d281849d8b067c0d381849d87149c13b81fe9d831a2c341822706353afe345868302920c6241bc25704c220da420c25704c2210275eca6b0962298275dc027022d3ae622c846b1ad1) (q (ReplayFast.packedGroup 6 0x3b8411a8ac500b62d3c2b1821d0dba1eb485190a50aee14c47ff8b40a14b2ce459981b303420d4412b82591502032c09d8804a147085c84450a1968e15bc117509f805e3ffa75dc17b1d75427616a89d0a13714f41cf44338b7a036c21950998912425e0728114a12b0d4c1a8857b00e6424e32181590689422e017837aa113424c1aa835706a2422c4e1894d2112260a849c35506a20be48458351211e2ce2848c5c31ec1423e84782d105ae22da847c89505a6253a846c35506a20be2845d087166a0d541a88f3d15e20a2417c8b38a113093c599508786a60d5413e800f03ad173619787b881831ab40e28261018117262e685c8a047005c7d39022a10b092c126822503d214b2841c583083e09642d45081833e1c3283fc1a509c541f60aa863f09bd41ee35785e90c4941e604d809d002d41de7c98364a0eb04fc839c62b061541c630682c4a0df0cfc1b7506d839641ae17b9066a0d31cdc3a150678d6e3cba832cc8f026a34f2831c4eb09d2297a830c4b9097e295282fd05d11e212d4475505d896e130453240ed825a12b2074c0ed01d206da82dc439094940de0a4831a828f140c0458147002d3efe0528fbe8247048c81b50598e821d3a82bc5070cd141560e28f510d5a3cd43a68364a0a705042748f548df3088418d46e7824617f40cc873905651b1e05381f1049902ce21c84a8816304fc1a581bd016605a405880b70dce1bcc09e40b38df21bd437986c7016604f2825d04b029e09f2828c03903c540e62cb9038a09f06b4162504b9e36412c13f504d81ee06ec0b5502ba05605aa825c5cd09bd412609282bc9eef023c19d8f76828f051c0858180a08f0644185504584d23c8a821c26906151cee091873aa083038c13e503f825a12aa39dc50f069617f413482b30e761e8a81ecfa704990f361e684390d1a137a81dc38106fe137281cc0ab049940de2fe82b2879b10e426e84a9079a3b5a81ac013021d40c61e29030a06708c47a650318d061a1c817c4e1205b069c38646fb81861bec0b5501b85e23cbc342868720353ede27b8fb6a0571bf43a250298e821c8214fc733053d409e0fd82c2a04b18b432950238446092a810c34b0e7e1b1c185811b04ce0b0280fc1a709c140660f28249048e1a5480c501d87ae138a80dc1e5049a40660d682c2a02f10e477f50158a8e011c1cf4fd5866e3f52809c2211e9b02ac7a6501180de403e36e87648d871b0c38d500d8ee21afa805c231049540261d88e3ea00f1a4c33450058c7a08a418d5003834e0342800c545073d3ffe248837a9ffb038c08a4ffb8a5217ba7f8c2271fe105b61b1816d1ff31bf43aa4ff78d623c627ebc2171e793f567eb822106de066c0cf8fd49feb1a3c37f4ff3833e0dba7f8c275002d3f4e09f832b1fa53d260288f489fdf1a1434686689fdb15ec7f5c6dd0f593fa61098f3c9fcf181c34f45c98b921a7a7f2c6b906dd08fe2c2823e9fc71a1c1264fe18ada08ba7efc63d06353f7621c84df0d1a12a27edc219046d3f6619886a706c53f5e11086830d0e0c6c0d386fe9fab1bfc347831a9fa718ac1864fd1809e030a7e1c14b1f85022e045810d03013f3e79a86de9f9b3b541614fcb81320ff203fc63f09c501de03f8077002d03061b18f93018109ee31c814d04f60c723ebc09f0dff0884125462d8dfe1f5a0a2c1450c5a0c327e4c1fb05893f1e29f81fa9f8b14f42064fc3878a13827dfc3c900d53ede1e2867382aa18fc27045ab81f205aa067c087019d169e2d586730b4d3e7e35683629f271b8c3aa4f85813e092a7bfc7b70b511eee3ab87ba9ee31b940614f5d8b1a092a7a6c59704953d2606186e50b511bee37086fa9e771b043b04f1f8f063efa78ac62909991c0638e87009e23377c6c98dd51eb6334a383c1990e0d1b9637287ba9df3119468b4ef38b1a092276dc0ef0b9e0a0a768c00b0026045a3f1c1d11f0910061bf840084f30d5413c42af839e0aba3f0c3571ee11f7e0e98f488fbb3e8c7c947db80423be23ecc52f1e211f4e2978f148fa30d4c7db47cd8c623c7a3e5c05f1db514d61a785348f8f0d5c7bf47c584be3cea3dcc3491e991e7e1b98f5c8e571594395479d8d7216c23bec1a11de509be0e9826e86cb0d241b2423f869e08fa10dc1d10435087e0e8821e843b074410e43c386ee0f0a3acc1c51da1078e0e781e283c3073c0f041df839e077a120c34f04810efe1bb83be86130d2c184427383a609ca1b0c34906c10d7e1a4835e86bb0d241ae438786e60e1a219c37908650e461ba8390885f0de4217443786f210da218c37908610fee28883fa8eaf1d643ab47478eb21d1a39dc7590e751c9e3ac87268dcb1d6437241998f3e066237ec79f0df91db63cf877c8dc71e7c371474b8f3e1db2004c74b00111b763a586dc8d871e7436147998f3a1e6236dc79d0db51ede3dc87b68ef71ee43bd47238f721c8a399c7c70e6503763e980dc8f831f4c3e8478f8fa61e3a3a0c7d30e811c163ed87048d8f1f6c363478d8fb61e323bcc7db0ef11cfe3ed873e8e6b1f6c39a47af8f5e1f023cbc7af0f2d1e2e3d7878a8f2b1f143ca47718f8a1dc23a4c7c50e911b5e3e286d68f131f343c447818f9a1e02394c7cd0e51148e3e585228d7b1f2c35e47838f961e0a340c7df0d011e8e3f186808f431f7434047078fc21a02382c7d90d01) (ReplayFast.packedGroup 6 0x42fe85f88bca1ef05f408950f5811e044a879c64b0bb543c61b98477215e3c247b250ef84023d62876c15900e543ae071810ea01f0e1c80780728df706f437d50e982fa144c24790d8a1cf120c85d4abf898e2afa872c0e30505438e50d900f0f3d3eae32885630a6215ea780c5b51f563c0235fc6bf0ee20efa870c36f05f9437e3b7879ea1bb158426383baa1b701a42b783d2a1b3198428450d78b8a0a0a378c02101b20de423386f11ec906160d181ab011e061286ac5150a260d327d5cfab0bc1434e47988bd0baa23c211fc88d11da13ac4794183834606ac0c082350305026604c823ea1a30b0c13f46f18de20402867c6d70d9d43367bf8364a1971e7c8078b66a1931b5c35f50c78d5a0d7a7bfcf7f0ea5431625a84c111d5430e11d81e0a183039422950bf897227ba85dc5150a2642ea85ec0e31ed13e062e18f80a1770394226434d87020d3285cc63f02aa0c6a858c5611e4714c485d4f0586420a447914b39967221e276cc03d03c1308629f8b5e97a31e843a0830a886b148421a45bb8b7616f41854bbf8dda1b6215ac59701560ad41264b6d8f061ba25b3c05d00dd0efe02e8561077d1bbe14c8f0502c21f0c3778f0096bf0ad40fe4b51856a0a02076c60f01d92d0602e85611db20efa595c22702a20c52563c35306a205f45634af585462b42576c4c1127105b60df816c95d30a8c5dd4abf81b62afa563c66106891fae29e87ea957f16f421a4273800e09ca4f1c5630af5275e3d787a88fd70ffc1cc45dd820e1bb43b083868b67131c21a42d58a3e09c210dd0b90f5615ea06ac05706a60d541ab90b3216e09f413f9087002a14a411780d516562bb45b6823517b22e4c11d81dd042e2efa0eec35706a20a4c85e40d586a60d5413e827f0a520d5c00a822f0b66035457490b721662d4402b8b41157e077411a8adb158e2b2c11d821a83bb42cc85b8ae906aa0d4c13f852906ae09f400a822f16822afc2d980d516a22a04349868b0cca07745b08b6713ae2d7a0eec29700ae158c0ee864d1786086c11d8b76843711f4012829706aa0d5c1a889830436261a0eec057039e0d541ab83511322278c4e787eb03ba0b5429187bd0bb92afe02b86930d160d5c55f8af5046a19945858af9052a2f425a0d08721662d0410b8b0496830d4c1aa827d04fe14a41ab8015045e03548438ae9216e2d4454080570d261a2c5a08adb16c208d43328bc321622dea5e8c64d047626425a0c0570d261a2c1ab8c21046a19945a08b8b17a22d9c858c23b053219344c84c21842e2b425a0c6930d1619944eb82171755275e23e802506a60d4414c864d1e0a275c4f187c306462d025b5d0b90f852ba685b8c2121662c9457490c117760a5c02b835306aa0d5c1a8827f0a5242c411a8b6b17aa42fc5c850c1842e421a85fc23b217b0d6c4c34b5196a214cc2978bf096a30d4c1aa8b510a62246c61050bb870e3c242bb50b98ec63c0a85bc35306aa246a85ac03902660152782c4690b6a3c125a8c26716a142ce1a98355208142c61a9835700c942be2b187d2a15b017426383c0a15704dc0824a7994f2007c00d8ada94f32a740118a78a1531c6c36d8a1aa14f096413088a680af015c1aa835704261c7a851c35111812d3602d805d16c22d345f050a18c22154284ac17d0221423e130825913452536847894ca11314a42f64fff8b8603942448f7a9edb002c009811496a30d4c1aa8bf512362e72032c065045d2d3e02d806e969b0d4c1ab8b498ade01a41174b418dde041a59ec565077d2ce625c8872966b200416a88049667017c2b283c095e301740394ac58b8617aa540c35306aa0a1607785cf0509177e018837a84370b5416981051f56177a02bcb3300ae422434e81b30d16068410b8b391502007c00d8b41158a0f8c5a480d10b622d3c2d180bd0276203202bcb3300ae2bc410d8b3d166a422410b8b3915020d441ad8b31826622da10dc057046a086c5628b33169a2cc25a3c9df04aa263a598d0a316722bc40d981a11502032c09987fe84372bc4844821b06a60d54144829716612cd61a9835505320a34598cb51166a246e2e2827e80af2d3c5a3805716a20d541a99041166a1a4c345835112362cf4332828f0c9a278c48b832313ad246e02b8b510a5e2d1c1aa835320822cd41a883450c86246c11a8b3116662b142b1805b0af61eac36d806f169b02dc5404b47969e0d541a99041166a015c48d8b3102b22d442b18b47046a05f45628b4d00b61f4c7f58072968f2d4434983530d162cf4332828f0c9a0c044eb491b96a24224349868b06a208c45998b4f0cca2cf4147864d13c60d6c10dc2171671015e1a983571236086c0898159168e2cc41198ac500e6015c02e90a0968f056450d808f1589286e02d807284372d3c48d845509222d04298879f0eb61d7c77087a7043608d41188ac51662016c2b1909492372d3c7ff86dd0f5a1b4c770821b967a0d541a99041166a0d4448d8ac504662ccc59883010ac63ca410d8b471eda429c5a686511436095c2bc50a7891e42960bd81129edb1a4c34583df0cd1246e59e835506a6410459a891b169a3db4598848f0226141c016835306ae17c4294822f002a04527b6c3011247158c7b6491b80da1a4c1a9868b034206a41aa84e502ce19440c286691236248c13489169fff00b41188b310da6))) (q (q (ReplayFast.packedGroup 6 0x27ca409c25710254836077845090cf32441d38e52901f4834407886705ca2012407c2dd05be203a906c9f5108e0bac3ff4ead9d3e3ab41d38cb890a321445004b35966a464a905c929236f09644825165948a09644d550a7807a459241ac853106a215a59ac58b0a721a5485391bf20be462c8db918c90b3216459a82eb05b2214a42cc867101e0b4c42c485184b22652410c821065e0cc440a482190420cb4428499984aa266241ac257106948169028832a4130e540244b47968e098412c8986a40b213c12b884694df26e412c8a6ea4071a3c3438f249087210c12b887ea14f449c4058a4391b626f612a88aa935326e412a8a3e90fb21f44d48a3d04aa26da4d4c261241521f69028876908321f44208a4304aa26f2420c841135121f6901887c8ffb4824853880504ae1ff2905c2591349482646e880d04aa22b2903c8ab11de09644055121a242218a902c83d04ae218a901c84110cd46fe26091bea40312e44d951ff9e5e47f60ce82c2a3f709644da517f8d1e1a548bf51f984d240aa8fbc6ad06c11aae3558360a3eb249c50b832b148147ce12b89ae8803473c8ed84b9080147c612b89baa3df027402451eda17a0cec87251eb887a12a2893d1d7010e452c34a912723d312ac82f5127a286109c2a08403073a0e6489381cb239e13048ed51d5a3aa249a8f3d03f20bd4796254905ea3c715041cc514b833a452a8f0c28d1c4d477e5228929065628628eece491a620a4471151db91de236c12b88aa84f3448c13c51a3833a468a8ecc8db0376249a8e0c5c52381100620089b2a3af021c0664427810e109a8eac93704ae241a0b4cff902d1264648183311321474e8e9825712170cb4197890aa3a70cb4197893ca3a30c741a251cf94de28fc12b89b8a39b27cc12b898c8803298c12b8a3680c710041f8406180c601840db40ad8016003405651cb80820e728e4c88d238f03fc45e50038336400a8e2c495093a170c2f651c38926039408751c1a03612628dfc4bd14b946f6096901b058946ee172894ea37313dc26d51b788763e628dac38d095946ce76d82c082d718a4275814102d546c6398829ca35f13dc83e51ad85b2260a4a8c0f912a146ae2e1918ca0a70cb482951a98a721552316c5270a5216620b5c16b0c5a3dd28d3c19d0951469616082bf025207ea03ac68f0d0e01d28d1c1ad01a1109e21380cca3431d1418540b1864e02c28cfc43b095146760cd836ea2ef13b48bb519b887e0f1426d5199804e043a8cbc503030d465629c8552a05741d4195813f205503b689480eca32714e42a8510d8b2644328c8c2dd13e9463e21d918d89521294095839ca3170e041be84a4a0370e042e7852c8efb0bc480d81e50ef9462602282c4a30f170c2f751858cc217ca8c1c0ad036d45be255916f094946062608a72a2ff138c0d284aca2fb03f447e517b81fa03e448151798c5205048bbc6530c5a05aa184c62b061145d61dc84e2a2e71cdc15950c9a19201ca497d173125e24528b9c0f701f227aa497c0fd125d45c62608a6ea233071c88c516f824e11428b6c11d226945ae27084db029e3dea8b4c6510c9a39ba8b3c23b1db21c2439551658a6e0e428b1c155029a11428b0c12d05853b6629b8ed89b7f36ec6df83a718b11ee60df83310f711e3e3c7874e9d2703a42284caf9d2632bc1d28ca69d270ecc1d68e92a2bf0ecc73c4a139426457c3ff82cf1001457e16c82e51089284e42c89f5059a203a47ac8f513ea272c16c88be91eb23d417282cf119523d650982cd11e9239625a84bb11c9417682e88eea2bb3b6c162515b887a005a8acc4fb0cc5455e0aa831ca2ab011c0fd473b8c561cea862cf9b218a29728a9c3e301a14546368871a9e133c243cf41e18e1207828a7c23b0fc5453616282f8a29706b4065514983963cba03ac5010cc501c603a800100e1432e01190caa28f071c04280caa28b09142cc51438336069c0655141838e05fa89fc4250b31443e2019128a10b071c065427181ae09c27bfc41f1efd1b9e7b790848a57143c37344018ace100213cc52b04f13c062318f00a1e714bc87950b5840e42d2377c52f0ddd1f7e14887de9f373e6c88745b388c616ca89ec023070d3bb62988eeca0ab098482a408b8a06022a89dc6b91e5d448e0949122a0eb0cac83a4fd9837e3f627e1c4fd1f853d961b98f648e57074439550918912424227fc51309fd44e602d8563043942560169094a07f183c81f51378a7214ec34f506f839241ba89ac5f7056544ce0a584dea26301141cd512f834a06740c0512da25a106c20f8a4ea25b21ac20c8876a257159c1e951298a820e72893c69d0d2a145409584ab224b01040db512383d60b0a890c41b1459447e52f84bd11e544760e3809d036d446e2e48282a233145c05081b6a22f06fc0e281c30ff144563ca8784a227143c53248d7a22644544ec80f711ad445607f80f9116d444e445890f01fa2492888c3210646244a887c8f1096629927bfc5811efd44362c7852ca2171a3c38651098d0e1a3c33140cf884a02840e580ce84e316dc13845b381b216ca883c5c308a5441612f80c2a20717142f6510191fe03dc4a950ff8422075a21ac4c7086a42b287ec4550bbd3c0614c8f00a1f7002c1bd50ab81b211748554f0182ca193c7804fa98a2a145c5d88fa9167543e60e8823b0e55) (ReplayFast.packedGroup 6 0x151c1ce524180a601443ff523f8c1612aa91ec5250aad31e62e4827e98cf0e946334c7798f20e9463b45c78b96171c34f523b9dca14f48e580471da548e629f81fca46f17042df869ea46b08547ce519b8c6e466a919c10b021a3e9a918c6b51e31180630085ff0a5941de0e29076a45f2d9c77e83bea45b0714026825b20ef41dc06147bb84c21eea915c6b7229148a63578662a44f15e47f58070a44b180c25552178892138a4b4c583012a3d224a5c02b06f52516009839c905f25144a5882f04aa25a2847d08f242d488e89b855090cf219c72d52059bbe192c6f04b47968e48124a2c94504c2095c4114945928a09644145221a02a09342cb91e2909327cc20f84191091441e24e91070929487e194832f14290d8e0e283629eff07143568f7f06c51aa635485a8a4371544908c5270bdd26a64d4920d8a7a1542905c527239545968b28dfb1c3e11f468f520788f237e2901c39f00821c328facdfb1c2e119c68f51d9868619aa8aec5010cd504b6096903f1dfe40ec8ae51d3811e061a480c68f0d0616c2084c5491e65040e2a58f3280070424001810291f714f42aa48f791ee240412b88faa37f058c0b38d14a36b0df48da495d91f625b4195895c927b0c9449e51bd8bee47d28cfca4109d628e2521ca6914e213ac49b47018e02290a85ac01d21691bbe01086eea22f15a488b4f3182f63cc28b6c1c124354586303919e9f970b648b645858b0a3f2a8aac60f22c140ee2a39154879b40ec1e64f49883e3d228dac5410a59134e26981569eeb3dd423884731a4546ae10687110ea13e8e8de8efe8b3314e42cc47dd8fba3e8c23984591ad545d60d284de9f1313bc5e8c7950ebd1cee5e8873b1f1145968b28d2308ee345a8b2c47b08f237fa8a2c24f04ba26c24b0c141027e258289ac09f019529962a181f88e032994127825d136d15962b287010e551de63bc8a3e9487290c4b35127913e226412b8892896712cc4bb51178a864512869c97b083225ba59ec05f1679418622e846f1d6d35a623a846d08b635a24a3c94712ca095c4b94fed9a6634fc2328d389f7b0f9c3314e4f9c9e11f42338e6a9c9f394c2348e4e9eeb37fc23a8d169e63009c2418fbc9df304d468f4bd19f1211a423e8df8966b16d42f049a9935237dc59a8c64935326a459a83a318cd26a64d48c6a966b0eac1d88df294df29bc1da83af18c929be63583b31bed229e12988a694cb28f412989a4948725ec12b894882db0c8c0b6497d913a13044be4a11880e3cc22e7c5cf241926fe2b1805b1fda01ba4d4c3a71c051a8e35191d882db04fc0b648e58d2a15048c691e290a335a42328d54901f46fc47384bb11e11eee35683648ef328dc25c88da8e773be468e4739826a34c2398c7bb1f3d1aae83088e48d47070c0df888c8bef17dc1928331123d17de514832312751336314814109d61332295c0e50ba113e664880b719e50ff61fd91d30666482a0c7d135031e0c2a1fdc9bf04c2459214fc4f90cc502c6058868720de0fec14f8a4287f7449c405829fa24e1a1c058906f053d02c6428858b0b121a3c34a80b1166a480c90985ef2356431214fc4c1243d047e67680b7191103b64348333108d02c6428858b2422449c3478687053e02c447888bd1016223447188f321a622ac91081bd066614441a7811f066e0db41b7819b06320fec16380ec87f702ec8818cf8823f22f4479888d06661a3c343857f0d2a234409f862b023e23241788f2f2042066c0ce87cf05823dd476d84e509be08fa08fc62b0d4617dc13487a10e8241d2076c34f0a2222f419986a30d1e1a1c2bf836d06de0bc40cd819d119217dc07688eb023e3c6c18c88d1027e18ac1348bd0823f1a5425440ed919222f4347857f01da0c6439d88d081db2324347857f04ce3c6c091852b0e7205043b688ed22ea0fea058c851053e203c076858b244213040e0858b1272294408f841b0161047e4fa80f70d1e1a1c34a82c7059a0db47978a0f066e066c0ce8a270582099c76d902b09ca13ac26f8a6a8163162c52885110d0e27d419980f703821a541fe82f106da3cbc19b819d144e0b0409f862b0162099c76d830b023e40ac3a28a6509d61db43558a6a87fb162c528851113ea03dc3478687141e04740588a27066e0dbc0cd819d0632099c78d83fd0e620a6a1fec57f0d2a1cd43bc812307fa46d453240ed8b1629cc49d89f714a60b9428880ed13ee03dc172868f0d0e1a54508811d016228a419b836f0336067418c8f1b097212a453340ed94a6144449d868713ee03dc34a82f122460db47978337033a28a416080b11db6047c0768a66901f449c2608878853f449c14f8a43224e0a7c26089a88d5715fc1fe83fb071a0ee48bf41e3807a078a14fc80f10c621e4405887b109a207488b88210d56175407b829f0ea1266619789988b5713b42d54817902e2064195885a90a3214489384c1240d21468938a6e906b214441a49bd937a202a910c097012a26b290fc9a910f105ae199816aa43b0ccc5144817864a0cc440b521984b226ba847d08f243228c290dc1c3037620624dfd16504aa26fa90cc255136147e60dd80f723f1485e430886f04ae20ea537ca6f10f1210e4218868a42b1a3c34382350cc926661948a1890a321441308998a4270d042808f52a4231a1c10b8b35046a0db2907c98d04b2)) (q (ReplayFast.packedGroup 6 0x1a0c20b83c5081a1024386437d8082105c27f8a7506fa170c2df838107a2442c25443d18082143452b85e51ff10e06020837d0b8629d4285841724ae101c8ad437f81ee27a21bec41714ea103c1be850b07a10df61c0837f06fa45fa1e8d10d20fe407c93b852d07a21c340d984a10d3d103e2078a7509fe0104286850b082e1fd452b848122b60e4c886852d087e1a3434c86031dea488a21fc4a9035a06bc386856b0d3d103e53a80410a1a142c20787f51ffe10fc1c9840724ae49e221fca750082105c21f85c322b510fe53a840f0a1a3ffc3fa8417221a104c0d683c7087d3ffe207850d09fe295c0208fff0bca2a227ffc40f0a1a1fd4886840f0a1a105c938870c881f29d40208417078a40b420783810b860e4c7ff9275205d3ffe2c791b494eb29d427f850f14aa14345308041082e0f14816848507d12c1e93b852d07a2138253ac50f09fe295428684f714c128262e085c3226513fe27f861108aa01042f9850d0a1e46e45308041082e13ec286850f14c218cc22a83c522d6170c81649db82aa18fc18c44ffa372143c47591b9222614342878a610082276c49989ef01fa2c1c53384ff1ffe29d45044b078c86143c8dc80412226276c499850d14c211542f885c11f85276e28789ef0a1e276c51b835101f2056422a85d30cf6064c0c686750226282453383332049282628787f30a1a298428586332496492434f8a090c320b3458349db81f2056428787f30a1a298422a867b0a16064c0c6867506b2276c5338633249627bc08982dd14ea2c1c30c869e93b7174c81283330662276a8dcd26923721434938c0a110ea107c77b8a6889431a342508408a4d311544079269082e0f14206839306fa46e40d9850b008248dc30192750d3d49a68dc81ad0d2a102c255502589da40942d5525f8b260e4c20951b98a1a4a1420b91b90821495e91b85c30b7e06bc25451b98082105c8dc85c30d2a462c88651b98d2a456c2548407221541fe2938393203d2a8e0a780168083010425d4081a4ee020429683cb09b512ee1d483b51545111625e88e28103111425d40418a2201042878a4b0a7a41fc04084bb8c0e4632040c51100821fb42878a4b010249dc296907f231a180c52884bb23470f2c8dc44bb8a2212ec523507f873a002c040843906f6282a80fd10d081a104c1e881ad087f48fc29640418082407c04084390bbe282a020ca0b07520ed45518081078a105c29e839f001601041bd843f0e19407e04083c50a1e41fc0409257082e407c8d184e3034e1c3421f8a550bb227ba8d1c4170102143c83f87f30d1e3f1493b510b834a06b488584e2a0ff020420b915b23461a54347840720fe12a28d1c4170102468c0d68410a347105c8ad808109521a342048411878a1c32204c1a70812138a040c5110a1a143c20b808114c22934208915b2346497c93484a901421a1443a841f0b6229a28d1c50d082e02042878a610a22293434a858b095229a420f91a310e949a628684170102143c5308511149a456c1c984110fea1c3492f84a90c0e49e292fc50d0fea143c5308511149a0e4c28581af09463d14544525d898229aa8adc4a7094a06b434a84128823495c2868a6d088e10449384ff98a1a2a2653584c111d91046040850d0a1e298430184a90a2229343fa83b51416104454483db092d2a2601783c91dad1046286850f14c2144452680810c0612a40d684170e1a10442c589b514d249a451c82571511282e1d783b5153d111e286927e83b73fe41b04081a4ae1444286850f082e2984526927b072a0e4c250808103660284052840910ea107c53481db088e02341f644478a1a143c53083810a16005c223843d01ca14b452b846d0f9a49741f6808f0a11076e286850f14c20e040ed915b06f5076e2868389005e295c92f804f11d90206288850d149a105c940870d0a1e298493d84a107260e541c0850b078e0f2429685cb088e005c040928714d61ad42a7869f249225e41ab80571416076c4da52878a1a143c530843b0976295a040c50d082e29a420f887501020332940c50d0a1e29842888a4d07024a02942c4bd11d94a0e25d8a6aa4f714342888a4d0a1e29841c0841724f6104c940d10d087649fe476927d897a295a93dc50d0a2229342878a61082e06b491f84ab0d2a181c2069279878e14b280fc417205a143c27d8a66881f1034207868f203d40b626d84dd0d1e40b203fc15500fd49c69388a6a887f143c2888a4b0a1a29843f9868f221a10fc8dc517fa2fe103293bc63724eb18ec29652738b161c32938c5d513e149a62868511149a105c534841f10ea02848368555235249a2937c50d0a1e2982936c5110a1e0f14525526ba3261544934c53d0825499e17289f0a4cb14ec303852ca4c71ac42d85261805e121c1bd525f88ea29f292ec4751645493e1dd924f24b54966288850d24b1496e286925aa22b143428785b5085d13be286850f0b6a11842779115085d13be286864b08c213ba79dc50d0a1e11942da8f3b0f3d496e32584ee9e773cec21743bb8a2214342b083baa4b301741de5257876a2aea92ac16309e1494e286850f01b210c2928c3bd249f3b8c3c851d98a0e4762926c6b306d90f062b083c08acb07442b2524b8bc64432924c3550c0a1a7a923c25b0d5a25a22a3c0470a8d49162a4852ca487209402788948a8f) (ReplayFast.packedGroup 6 0x45e22d5c1bb0b5509e63048278a31f149c8c7506188ea4182829c1bf20a54a1e1f984fd07a54a160ce82c4a09b13ac8264bcf80822f3a940c2f723bd48b609f91a69fe71a1c7f9519d848e1a1c0cf8f2ea19b025c83b4fa5864a0d8a37bc2e724590d7637b874f06b9128615f82bd0d0a128233bc1c1009a04f2159c67705653a8618a819b233a0c5a655cfa51d420ebc1d28caa9d571f9431c863d248932b665683ad076a3aaa656ccb5075232b27d2cea119460ea46524ea1875a0ed41d98e90945711c422d8ea093db11b423584571d45259627484ed14d917ae2f58fa4905f06fc0de88628f8b1f14417486f90de0cbc196893090df27b41988910905721bc4b28a2b1055227e35690cc8ff71fec44f51ef83ce47ba93fc7e50bca1b9a93ec04f20ed49ee12c8c60a4f30bdc54e4fcf8eb23f3c29a52758c0a0b0a938c6b7066e0db2934c695095929d60e38a74a4cf14041f4517385c20bb44fa4f4984be3d223a1d1730e852d863598b60a317117475047f788ae354a3f9c6ad04ae16a23f2d2670fe6462c3f284c10fed499e25b87e4a0b3416483a525f83561a7a92ec605057d495e0a48314886f143c2868436a3d73b8c85651df8d6e0db28dfc21303f946e624783f0a36b1a34341862483c714dc0f151b18d1a1992882c1c1009a44128d7c1c920d54676341836e9efb067c7ae4d078d660ce48ce8f7c997f341c65f80b71c3d462e301918aa34f03fc2ec91768cdb02ac3365183a1ae3b6c0758118a2ff0bcc1b6437185e61814160819d06e145ae2e5844aa2b728bc12d886ca28b130445e51138b8e1142885cb4907e13ece19d8fb2a08b41144bd507f89ae126a4a7d07f129d42a616e82cd12ad41fe4aa8257127d0f3627b83cca08b20b412c894880c301848c14fe5929e209412a893e9f473f941b74a458c1e3e8a4b9ca4512e51fee3fd825f04ba2012817c5c30be125ce4ef8973109d2916522884704be253a522c25d04c2209243fc87f04b62912515c25d10c122fe12d8a3c911f24bc44780ff117d227e817889e927b181483d4921a3be24f44908331145524f6191893ca063207c12a89089463067c343824a9197232c51882d3059a277a817c80d04b623723fdc7fb1132098444f502d824e3e4a80fc60323d540462f1852c91c30cfc7b948cf91c20ca44674a31917e0b2446e499b859a266a4b9c25b12a921be4378a3112e53ffe7ff8d4108e235327ffc47308ea39ea518c25b1461259612f826112c928061a282369197272c46582dd14013fe66ac846d1aa93fb67b28023202116fe2df87fc9fcf140424e4f938c0612a24d1d1451346094c518483b9076094412788609077268c12d883a907f123c87b47178a521c5a3e2c7c51f2620fa7f2c19f04993e4e128824f10c920fe41f825b134d3d7e34291a69dd316340584273860209cc10f4e939db63c1a727c09f0499388e26785ce980742a44914bf5845218f418e4717844a1f82091c32904d24114834812284cb1c5c394826497e30ffc2a34be98a4e15425f0c1fd0e3e00fc125470381ba1c0a4b6c3ff07391dd67c980be8af715ec3ba8f2890d314a42f8483190d220c4130896c90d3097412f886897873d7c2f64baf847644e25cec48b0bbd2dee23b913c96c30d041b74b4d84d2388a588c5151fcd2c36293855695b710e48d74307827e0c1a1e8c1c907a111060a7844109b9062e7748114818b364c6e183011ba502fe05f818b018919de33b830a956b1ae41b64aa38c6a3d4a54ec341249929e635b906e94eb020c89a418f8652063a505c0ab0b8e3a4a4c9c0950b0614d47e780c292871a3c34d8687226e3cb23face4f1fd91fb62928529050646923e4c54d0a59154e29285528e3740fc81d91548ddf1814160467d850e2702142c05706a60d541ab8b7b050a2d8433e86ef15b603545ce8a9d040a08d45e183011326250c1518217175d1bbe1428b6117e22dec33e91390e361b6c5a6806d153a29e4037c0b700dd0a161198adb16f60a1405b8a9c898b00840b08072850b0d5c1a98b4917c22fc41198adb0ac208c45e18285173a29e42628b6717ea1b743d68786850b0d4c1aa8285216e42cc5f48bf50dde2c42262c35706a62d245f08bf104662b6c5a6837700ae073c54e8a7900722d9c3698ee30d7a0f0406d80d7098a2fa48488b108e6b0054006810e8cfb015c11d8b608c2b070c0e2880a8bd746fc661816519a917360e8805b0d7916fe16688348a1713fc60183ad156913fe28a8517080d12ee400880304d21ffa0f0c1e10439063e16782690c5617548d887350e7e063a250c19d1e5d10fe30184a4881f179429644078a7a0e621bec5c3090a17aa0a9c15315450106505837d097601041bd800b1dc901061be85110fda143c525850d149a01042458439071202041e6860b034a02ca1e8c33f1fc90e065e98bc508f22c321bec41706fa0f441c080412062196c27b85f087a314341e8840724ce23b2204c1cb06d5101e1e8840f06fa14340c68409080e29a2204c6b10d7229b42048a38881f01042e9867d0cea1852204c7c90eae17344f844078a1a143c53083d10c22105c2cd841f10ea028492f855087a30df493783810d0e143420b87f514d61ad4534841f10ea028492f92790e190e061c080410a1a23b41e885e524b90f46286927c870301042e1837d0d0e)))) (q (q (ReplayFast.packedGroup 6 0x198431085ed05f6149c7e441ab81a206ac0e98b09100b1a6c0da81a3042e08c453f823515e6092c57b8ac315fa032c11d8205016e208a0e9c1d301a2048c28590e71fae2ee41bc80db1fd22a5411a8231177a2cec5698b5d16ea00e400d805b0d871b0c5d74801801640d2348cfd7178106ae0688bad1fae2c3a068c1230a162cdc0688a8b03562dc42e281fb15fa0a4c5bc86610be2122c18dc3b316fd07ee016848f1ff906ae0688b370246142c144828715fa43a45bc40d18d12068c1638f2f036a06c434b8859155a06ac06580d1058207ec53f8ac3153604ec05b82c9100107ee0d882c70d2e0b041448bff151e02dc099818390020b2440240d1966e1a6c0da80d10a7e084c0eb800b001e07ec37f90d681a32cdc2e281a3036a216455681ab019606c416386891e5e1a5c28b82c314060a04007801303ae2fb42a7818301a106ae59b82c70d2206c40d58697005208d411981d7161e0c6c10982890586246c5cd4aad90b22cdc1638691036206ac34b831f05260a1c1ad8b030b8a2a6c014823303ae0c6c10990d0953729fc0d182c70d123cbc0da8ac301962ab242cc68903460b1c7978b370246142c0da802d091e3ff442c828706b62a3c54d80cb159e2ab605b8862953700b4091850b091e3ff41f38ebb00260f945f68aad174521660168fe90246142c2478ffd036a1a6c12682c70d2e06c416190e91e7a1a240d18f2f167e2e6c15188591f020f942d8883490b32a6c34481a3058e3cbc0da80cb15b220d405b854f10b12cde0d181b1058e1a5c59b81d905861a24797862514052c6655e8bf9074e301258acb1514fe0e9c58c4b378246142c5a9829705160a545798fe9166e2cfc071817d1ed12bce34d81b515e62c3c109853f0462075c125800b03f52d4e34d81b516a63fa4109853f165e075c149800b17b6402c0fd4fa9852e27d25ffcb9b046a2b3a21acee30f0610d25f6c5150a2e0e6a590c53f237d048e5ff8bed0a9e048c27285150a263cf45904bff89fe145c7c0842901a344b406883ad17fd3e060da81a3010e032a5dbc429225a2eda4ffc2cd13fd3dde1d683a515413af629f855497cf188482f4bc995360e9c5e44aad9d7a2f9c1d38aac9d7b0e8c1d58aa0983b1784290878681a306d40d1851701a244b45564bed8a2a417a590cf5903ae003c883442d810e06220c2c6210ab1048e0c28123022610b44f8c515218a18844f88b09027629fa4f8c135026e2a52216c42d11cd12c69518a46885b115c0c28f81024610b45f6847902262c82216c1851f0211bc8458b20830b1a2434884e50cc6048c216818514bd10b62898965085a139c49d442d8a26259449a4185824624b428984eb14ad060e28b854f0851048e09184e50305048e0c283432176061409189f109ce10b44fb833f1d7a2ee428a8a67096211b460e8a729d7b290416e88f293e3048c0c284e5034606ac289808f067e0d0c0c089f114723af416e88ec9d7b144c4f88a6d0bb242ec75e8457177230763108c1c9d7b14542898ebc8247144c52b818502460d0c52f4123830a139428a81a3035629540478f77067e060450e89e9145e4ab40918a071fae145452a8517148e06c434b82c303b20e3c7d452ad85ba239a0c2c4e5030910b628a851314ce29b42168a5ea55710745234ba197da43545d0507f8a0217a47c74a0b8b2e145c1ab8a0a89ab135483f52a98bb213b432952a79f3216c2952cf6f20794a8e20e8a5aa543095412d8948a1f714e48f1839d22c243ea78fc5b70a5e19342b185e10f7a3b84069827288670a2c78f84328c0f181c09384a6a53f1884881529d922613ac4f851598c66456294dc6d3143541363018624828305048264d559d72355294cc3c507dd1e3e275878ea4fb0b7493e51338c6e11248995125808a4492916c0a9002d3c56315922c8f1f050478a878f0f71181e252903f0c0e0a02132c2652271012629f853d0092005a7b8c6330cc91aa60e0804f1ee21aa294bc343030d4a5629f861d1df648dc2b6852ca023171486b827f001e07940eb47e58fca404281ec7e520791c5e3f287168f931f943e4440f8fca103a040c7e501012c1e3f28b06a4ef1f9493b52658fca49920a9c7e502a548ce3f2923282071f9408141098fca0422300c7e50c013f363f28fcca4971f9492552458fca49127f8c7e51fe144363f2910ca0471f9481150798fca41e2373c7e50dcd051e3f281469edf1f947b740778fca01da7ccc7e51f311f863f287e09e8b1f947a24f338fca3cca775c7e51dd53b563f28ed49daf1f9476b40178fca005a296c7e50a591cde2818f7685671d443a687370e7e0aca949c5a3216142fe85f89f489a3172c2688452a5231f9477d856d081d4a3e3258578a51b1f6c32586d90dba1ebc3d685e1251714843e949d78b6a42bc4eb90f2a50f4a1c1f6525f8352497a7bfc2611efd3e963538fa4945711b451547f38b061fca4a1c69d12850a7e319829ea48f0714923518f8bfe463a8bfc6b722fd2dee2998b7aa5131ae478c47bb838a1eea90bc14f242d466e27b919a963b010458e4b8980822e225f2c04117c92aae0208aaa982701046094b4b80822d2a5d2c04117492ed60208bb496cb01045b24ae380822b8a60ac0411829301e0208c06982301046084c178082305a5fec04117f93e9e3f28fa6a383149c8e0517989d6) (q (ReplayFast.packedGroup 6 0xba617489f485db049c8ab42e985da0ba445b444988920462911c7e50cc948061d48c94a39700bc1bd848d07dd362e01d80391b1546fe82f8ebb0aad46b66f183b318c5228644a889905be2282268c4d10931468e0c788c8a2f7236c2608a3e9df33be4636504f83822072695d04f05160a5c695504f9ace0a2471c50358c120b0215cc1ad057209325cdd04f1da5266e81a89f2915f072489d42cf97360b3c172899a859f0b3c45751718ae214b28abc43d094d3cb634b8f2ca28b22ac90089b8910b45ec44280ff11451b0e32b86c29d6b0c7431c8eb4a28318346b751378d56171c24c51258b862bf288ec09b028d446e34a86870c49444e31c863d0f913aee29e923e8a170d4c234850b1d75441e34c81af095543de2b89264a1d343a465383af196d43a61d983b51d39439e09a8c8ca1c318e418e50d5a0e2431664190bb875e3222838c3b3076a3932728c68d20e122967288c8f074e3962167c2cf114941c62b88608a0a745c4477503591de03dc49b500b8c7e455a0b5c0f702d540062e38f7a9f930f243864f8b834206cc0654e939d263bfa7c0c6ab0bd93dde068839e9ed7071c0c04f45826a323a32fc6590cbd3d0601f81fc9e431abc34f4efb8b1a0d5c35a860108d1181e78d86069ddf11e44284eeb90a211f47c849ff93ba27fc46d4ebb8c7214b2588cb110c1614b216cc8bd05b227224e7c9cf05b2230a3ffc8470ffe0b4c4224eb58c7a14b2755c13b026e311271fc4cf21b535ae86d84fb07e5197e32f84689aa714041f8460d88e611d42378ea68c131834304852c96732ce4405456b8ad611a230fc389002d186630c861f08d133e61668a0e886716dc219492f81e23e9a447c92f111e239a63cd1cb0499308614b8cf8980b040c3344bdf82762f7a251c04509452ffe64083b31c7d2fe61b5836d033e3f8a5f6d14322812f9e67a80bb016e32625efc13718751ce639c8c8097b71abc3324bc98c0214525e3c6b31f452afe76f8abe97831aac2964bbf801e2b4a5decab506da1adc2a84bb981c6005a5dbc64b0ca237c25d8c485205d201e4038bb10ffe03fc3fc4bb181f203f440a4807900e212c07b881a975b3dac5a74ba9a1ae09fc0928b4497473ccc3314ba1a4ee2b3a5cdc9f5235a228a5bfd14513e92de60a984de96eb06a40d0818096e308a42b844dba4ee136a5b5c6850d2a16c25aec1650ca2245a5acc5510f3a23025a9c157036d2d1693a82c30a76154259fc6510c9e3ad259dc25104b6261a59bc83d049e218a597cddd02c6334a58cd0db0ade3e1c83e840f1de22d242a881a71da5037606e87a0962b153c8964b0f9dae129a584c5a3251d2c0e34c868b0c492bf6301918c95ef103c18d4af38b0e16c256ccb4f0b9a1b4a569c5c9050110664f2841913e5299e25b8a66959f15ac1e944d989b2497a2bdc5630af52b0e7328e430ca2399a55ed07f0a292ac68d58364955b01740b1802100e62efc0014aa5a4ee1382550c3531d5611a254dcedb0ce60d324b7c151029b053400b441b905a106c4b7406f803601ba251c4a320012a56052809b08512a3e21c91a295170c3c76d4043808600fc0db4453a0e204942294271852209c2541c48f1d7529fe2548127022921464288a7f1ad611dc6a94a7f88be11846ac485190a235ba4f8c0970b023d22068c0d12249226e068929491270344948485981a231e2030c0d100c120160689112831703440c547cd81a2446a361c0d12445171e06885c68d57034491b469f81a2492234dc0d122391a5e06891368b9303442e440e981a203a2344c0d10f99145e0688f408a2b03447a2451381a23bea285c0d11e4113fe0688eea89670344777446981a21a7a0dbc0d1036d0d760df832d06ba414a1cec89d096625c218dc6010c4906d606891250739068e58685ec8247149c2aa40d1836a034434485150d2e189482f40d1824603440d189f081a3034445e41a3805a0dec0d141238246142c24581a2836b085c7ac81a39eee13fa068c859150a034442c81a30d3606d411882170496075c0058fc715060ecc5a240d181a22a2c0688a95063503460ec81b50d36093442c8513150a21647eb820503460c7c402813508d221647eb85170346034411882171136224c24c823b21aa2d62289ca9508d22a5453f885903460c7c7eb88050a2e0344091850b0a2a144c55e8a8f0d862a84299834d0b6a126428486ab0c862dac2ed4a9590b22a1610b8f5894ff07640da869b049a068c53f8231150929fe11d81230a16140c4d7446990b23f5c28b80d10a2a144c2348ba9069a3e2a234c85903460c7c7eb880501a211a423e8ba08d8714542898a8f069a2ac2348c48d21ed13fe27f8aa507662f7a28bc8590a2a2f9a0d8c2151841068e0d888590d12068c10b8f5903ae002c1b78bed1632216431082fc8363216410b81d700162fb47ac81b105322f245e341b190b2085c0eb800b17da3f5c7ac8b148357016c0e880390d85034606881230a1606d428a851703560a3c146869103622c242478f3d218a044c2a79147176d1a463488b2e8363188418f8a7e835703440d5829103622eb45ed862114ff085c34481a321c106c60d8885894073ebc590485981a22a5427f83ad176106c60d881aa83a71ff407e908e83630a44133869b036a085c1188f5903ae092c0058bed1632048c28581b10d2e) (ReplayFast.packedGroup 6 0x22403c8fcc8897497416d42d19d7614b493292b88597171c22541f9859615240fc8d8105961ad46eb85ad0a163d64168450ba36a189434f860312ee3ae44e342d18596360416889530a162272168c2cb1bae16b430b8aa11b02152435a859b151e224c289902d0a2a3cf40eb8ef324ee115457b800b001e00642ad87ed05a2238489d819d1aea0ecc725848109520e7c7918cae9c973c8c68e823f197935d66ba8203041231326bacc65040e35d26ebc2cb17c31ad45b585b11dea189472591e31eb232aa0fccdd70b5a2f840fc4dd78a921ad49188b6b0b621c7c8d292370c4907e635a91b50c4a1a7c3008dd703f12f862d681d900ae1ad430b889b0d562a845f09245224e3d740d690110ddd36067ac8d809c97152435a85b11dea44947cc4d81a1aa075c0058d810e371c6c7258c829b03108c77242cb9b020ba41658ab49b033e742ab853d0a76075c00c800d161a3e647ac923d0b36203c4be905f237e115496d92d920b606b48588d8107a6108c20952df8052075a96ec10b2045375e1128be09b03375c6c08205190d4b6e6478d87040a377a96ccdd5190608146bf42db85a20b6a901d203080d4b164fa84bf1179055e0098156a56b31841d98dd4a51b322409a8d36929b123c4ad851285b70b6c4a649e1a51a2782958c56d0c81128e2a384a2a37312448dc4f778a7a3dda449c893205934368da9228823f343408f8dd89e873d0c69984751ca544c634b852c894745541cc91310a8a0b0a15ec2bf09460af25f0c53f17c1472e8e583ec92ef227425b897689a7004400984d301a1055e00881570085182630482bea51b04ec09b8c36a0cb007c0128c389e8711c42398d3e9d5715a42b685129a3b3aac83248979e86320a16dcd1d112d0b4616d928d116e0b44459528d85ce0b5c4e1518ba5824b1446d51279f8e004c3f6457d9d9e15f4912502d8c3a185c28a86ab0be13556275887492b7170432a85f0919b014c630471b87660e94642450b8c2e187425e84b7059a25c44bb895b0bca407c38d8f0722aa07cc7b790d70a161552165d05f12fa2dfc6aa917305960b8c46691e71e0e3bfc8aa854715163d327fccc8d0c96323a4e3c8bd096e0b5c4e34eb985c20b2c464485190a20a0a751c2811e3640b26aad05f12fa2dfc38d917305c64a32519d10d081928564ea832513ed21be4378a3313b11fde75c8a1508de1fda50aceb923163552306cff90c192476751891d146a0cac50a50a9942e0ca45204ea3923a0cc41918a1e9ca329c443d841d14a535ae6b583ec929f49dc26f48dd8d2a3942456cfcd114f1a141b64899a24e2264456824f11b9214607392b4900b2014428847b1d45226612e88a6912f225c1648898914322844a74d1d85c242a226ccd1708be3472074c4d901d14a3616588cc96a7344c6f082911b8523161a88367066e2d4a16dc2e105b60b2c4624bf984622fe28ddc80704be223a450c8a104ba094c4c35191881e1f94284462d8c5a1aaa2b5c5670ad53ece567912b0d3d133e23d928c889b133c226498fa56200940118cc292d7158c5d64955838e3eca450c9df049e263a174c2e911422554175919092ab46ec4b5493fa5ae25544128259127d4b5e96b825104be263a96bc84f04a620ca8ffc6b70c0a47fa883c6f30ced242617088e6920b441c58848f79212241412e88f6a5ab3dec3ee52d3836e090c93a52278ca2059c91349a38a4a1552492c25f1249251e4d189469213242449452d18d2a1a3c2e8910ca59f15bc1f84e3f87da38fc1f952cd89a2145a492c25d10c5247648e8931064a2492965c1a102fd4ace7b7824ca563335c0108d16921323dc1278908920b23dc1298904a55318247e6511d88aa4472362c72b0d8a2cca8ffc2f323fd2a8635a8aa09e3f0a3c78f4f1586523c5290bc3332551438e01190e2a38314a48e04a8fa5664ac231dc63b151d407e093901ea34f18dc90b5025837640928a0c333234d3f3e12a8fce8acb0ddc2b2412d8c1e04b24b4c25f12d13fe623591408c1b18347fc52c9a1720d328a0c47122814b1e1f683d309ee0fca0b5c1bb02d54aee95d92bda57a0cbc1988912a58b0b844ee52c3a582236c4ee82e112cd4b0696082dd05b62272960c8bd05ce254a95fcfaf1f8d3bbe76a82c09d47118c7778ea2a57b27741998926a57724ec520832d13ed28ce51a8333124923a61728a3285bf0b7c16e88e89c970eb472552b98b8e12a28e8c23123a1468e45e88f111a2468c479431d844e0c724ffc9ff256f4adc45e82c911914ade16982dd13914ad607581b6952f2a5c14252b380ae081c1018a86a563015c5b9820515214abe5b38feb1e1d2efe5df81d6a2234abc88889dd064e285a888d111065a2752957c9272222247a132c23b04c92a5e1d98a96a55b297c50e8325145d4a8e4dd8997137226340c7899e946f236c25b8a369267223425b89329f43223425e892c9f233b5c2544f8d84663d8c2f84eeb9f3245c24aec1090c423e32402cf911dd63e8442844d189a212722fbc5f712b903a6074880496232c4423452958212145a948c6b10cd14a3e1ef84dea4bf0c443e652498d5617ba91fc68f0cd143de34690f6a4030ed490052378b8a3e628c4d03b0a7a46241cf427784ee0be226ec15309b9455e0d2806b1da9447622787dc91bf1a6c88e42e9a2e60ba416d82e311bd))) (q (q (ReplayFast.packedGroup 6 0x296a567d159159e198a983c6870d1e1992982cbd908fa2c2a981c63517b53ebe7d7839aa603158c10d498993b226244f551f3a3e628ba97fcd151bd6119c6f14047808e005a97ec01b00a9407631f901d20f912b693284aca5f717140754c5198a231ba97cccc10532311297bd2f71aad356e1d38d5aa00f1a2c80352f785323aa210dc52f04354bd684d8caaa5e7426c633475d803e0e1c3ae8054a5e310941cc52ef84ba243a976d07f20f54bae342868d1fde123c33252cd8c424b32974c64b137d4b9e03b914a899f14bc2674b3b82c613d23f6d153019506ee0dd87ec90672cec41946ff8dfe0d1273dc4d3074138a673d8e2905223502628cc5118c631c478f8c5ea5cb36f402d8cfca5c7005421e8f908c0f40fc303521d83ca40e2569d21d15a54b8668f8dcd0522387a22fc47708be386a96ec171021d3a3e7ae8f4104910dd61b983751d1d241611f82e50a15172e93285cb12094b6e287851114953d9e7b38344a57318847dd525f946a4892681ccb91a0602dc70a52379b86374c1468d128cfb0a8c33e4b2b8c0a48da0a6c315165605324a0c2551281488e7658ddc9fcb09549514b3b96763f92419c825108e093c4194cc9816e332208ac115212e4ae243fce1708ca387a13ac27510fd46164de927488931a0c911414f829e11228abc56f22ad43de247918492ab020c4aa4ba98b8a2ea2843c69521ed2efe8438bbe9f1b08d47c646c38cba1b0a0d5c01b03551aa620f86a8a4471a3c92f49398d5e488a273c4e7125912c6258886c8a17142c49c4a3186da28c41b5508186da0dac3439080946b06940d68a34a5b333a40b38165198934c6086810b002d33a66988e4502c633a295cc0df09594ad616788f5142709645095237937a0b027d3c13702763102075c28104fe03ac7bc424b9f4e3dbc12541f18d8e07c434a8fcc90b7096442d5107a46e441a8eecc91190611946454d279a4e4772958cdd31bc20a3c6e1523d83da0b0a91bd2371a460a4c6f85237852a0a5c68a522d90820b943fe51079ba6378414c8d128def1ab41b286f70ea2065488351b784c246da01fcecf0cda00fa760c0a5221a1c323c7c42b0f1d260609a8c2690ff3b0400b4831906221fc4c04fc9887e2bf41ca8fc8a047079c8114b5f801e2d465a8852716bd172e2e584a4a4430294209521f93e6107c426521d86a609f2905c43b0931054e0a991269fe7088c8df4fc9802e02947e44df3a28a2ce412c905c943f42f424d49e7924246f24c4c257131122ee45d84b7097a287c4f348bb91ce07dc45d4c679be60ecc6334df398ca0eb46f94e83850a0ecc54348439cf63a0c1d38ca087f70fec42140a7a442029c055839a84f71f8413d91be9e7f3cfc632416f82ea05ba66ac2471fe609222dcc5b91ea12f9e5f38cd4a41347c446952078a063b1a8f8c7e1088646fe7d38246923f247c193921c8a17142c5394ccb9996347a8ccc583131945ae532903aa2d321e442ec87b10aa063c42e516384be09444db50a99e6e0932665cc43016e332a76ac49d09260ff60728f6881db2d1c1fe80ec9bf337e46ff84611bf53ade8fa8463240d114e293834d08a53a9e4ee826113e538b608692dc9243009c8cc90eb01c20c5240bd1f114e117de49085f71062097c40b4a659e9a151c3f0920b048d24be0168ffc91a7091c0d381ad125d05fe0d3819f02fd233e22b8df88a5709243f082470d2a1a3c7d380e30a550c861d983ad1c5907de4678321065e234a01fd03b03ee299401f841496233b2478d8494883b202c471841d11dd0296052922c917712bc25e88ba82f345a4254417382f205cc0db4a3580d63b5a515ced5058927b6319916a927727b449d4a1fa43e28d41908a1e918728ac854832f064228a245bc685162122d645a88c3064a22da515ca1513b90c5e85c85cf062d24ee5158ea708b23ada18bc317062a172c8b144e79276139c49a4b118d1a1a54588491f92760ca448f4937926e207420e892aa34727dc489832b13a945a634686950d322c428abc069062608ba893d27709c536de2b185611b6d449605b922ea0b7374c64080b719d1349e82d82970516349a82dd05b1a994356009909aa0b70a247154e81874e3a027bdc025003e30ea784cf330cc92f9e5f380bb017a30aa66accd51bd202e46314207840e08241018c4a9d733c242bc4e4b81c61f320c1c1830ffd38960818f169baf0e8c61f47f588aa3dec3fa4d81a2d239c43278e6c9aeb0c4c9584d7388fa3c8a692cdf11bde192c6f642079ae6081c63140a9825602a2658c3a31961347636d807091670a8c4594cf9989a08ec62b4c4f989e08ec62e4cc3998602e468d4821847620ca054c0a9241103b641080ed10312ffe1488e24951f008c79149c78ac63c8a4dec1ad22ad225e14782991a4905be085816f01a2005a3f6c1bd1015142e2758a6a85db109c0fc854f20be4554176917b1182142c1188ef3256a26f4260887904aa26e2285c1f90a9e203c28586b102061404334450b83f2153c176905f22aa23045bf917b17fe0cbc8c088f285db07e42a7905f22aa2ad41768341066e2dfc8d182e519f10bb635c81f90a9e203c82f913b033a45842a5852d0ab622bc55a915506820cdc0fc854f20be203c2cd8ef70a163da44008ee505d9142e40784552346225c68e90651e4502262f3852c80f3) (ReplayFast.packedGroup 6 0x17b2000c1130922123c22a8735046a08cc49090bd004e46f42f492eb1dde23041b18d93018a37546ee8ce70a621e943d58ee10ec6087c000838686c727046e743038a6215ea0b4c08f004e08d411989e7155237e40a68df11ba637141458d9500c201b40798433022e03946f5816908ca11847a583e71bd905a64e9884b13b227ac48883030d5a0d8c0e28168886708d46f88def0a5e3da440080e51bd611546f88dd30516184c4fa8433203e127c84d8de4829b053492b8800955337e411982351552495c4904aa9846a2aa48ae8e34955338d411a90a50cd527066ef8da1050e0c044fa909d1381138e93b928f09c5279e030887d011e08cc11a811313ce45742f38fe90fc1279e4f392df022608cc80c802711823fa42a6852b0e2e103a4f3c1131ed2037c119823513ce3fa43f082471552149c8b08f369c6b023c8de4e33a56238ae143829504c5389e35a862480c3023c11a8fd7156a37e411984011ed2200406f80e11c4e3fa47799049118238ac0e680609c57044c7b48235156a08cc013858b0846498c5b589e71e7a0bb42a583dd25c6480c5544e279ed2038406f8801046a3f5c55a823308021ad477b81cd00c23fa47794df981c62fee0478f68970f2fa42f649299fde48fc28a4819925246dc40c4aa999020eb47204a978ba21f22333cb9308ca2e2a200c2350cce37e454b81af0d320d5c1a88aa91e6212a42008fd716052aa65548285152e2e1c2388b92970f01b455480d504662e1c5b78b7716aa3c7c5c84b87952e2e4a333c06d155203546fc8a9706ae0d441198235010e21f434586930cce0d4c5c98b6f171a2d545bb864f060228a258ac30113092aa655481b30342454a554cdf906ae0d4455487c5152e0f745c986930d3a06cc3458fbd07c60f9c5c88b870e1a2e343258e509553389c0d7869d036606849308f9307c615341ee87ed24061c3458a8aa9075a2fea713c80f035e1a6424391e49bf337e401381d69bf31a743458df8952f1a743458f3d152e37e62d883e324212a5e79e8217213e2a5c142835506ae0d4474183b30b7e2a4254bd09f046608d41a983510e52020c2478a97200e46f26e8d2b7146d36066c08e491c8a192c72342458446091434a81d51f99369e4f98427109935f6011900e9a5f059423c85dd804a1772673c2350466374c6c98fab1bbd31fe303844e969f023c9434b3181c24b724dec21705f926ae29985e092a3470c7f3492392de3de246ec8dd22fa23e246ec0f712a10afe76d82be86573d6419542b78d0a0adc56948b7924a21da3e3cff50f8d225e02981c30d5a46ac9894829916e12923b2c9bd11ba0b0a394c113010608da367c2131d79085610a8ebc800711bc0b28002865737e42ac42cfa05214d2131c263046a08c471e8ce71ba2369c63f801b016e2d3c3698ee1175e44e46be82391d89098e71588971c4e098c6738029046638f46e88da706b64b7c1098d7d04760b3c19586cf1c660f9c71d866b0ca226aa367ce2b04c6339c014823325be084c44b8e271ba2369c6be823b059e0cac1ad8e3d0706484436789a70b4638e2167d1df1462128416746cf84c6339c96f83832422374411982131c5600a4195808f010e0f9433580ec865731fc44b8e271ba20d6c2958d2f05262cc2131cc7f1c56225c7138dd1016e08241958e3304c635f410988291245098e71e801b1ba20cac7198e2b112e389c1ad8209016e076417683b1074e248c71c8e350a7a1544940925d0d9e1b5436e86cd0e521d9485a82631eca34bc11c84550b7e3db42128ee48d9f01c45b381671c6e0f5c71d432b9ba202dc00d8e2b112e389c7ac82131afa3c2436786d700e22d9c0b3832a9e1300e410480b700363b1e09d80549d8b084c95f4a11a19e0152491c3a70aaa14f471a48e9891a177a44bcc7f042e3d641d98e328f77085c0eb432b9c6e0f6c71d407380b61c6436b87a7124601cc19589e28087010c91c477584c21dd43dd4615805a425a283cd2705d7225c8f08d3e80f3181403c8ec724e90b7e47382eb05be23a2175c9f505d62762282c08f1422427c8ec43659016236c455905511dd0d0e357854d1e11012602491d8821b18541b24049a2620d0c02486af0a9a3ccc82b40498a0e15441a1808f0a0a4a5c7628ec72436042c0868491009208dc0348d528a0b141490d531d8bc61f228d8c68523614c6e318822e94230d0c50852cb83524b2a898c343011e3cf45084c058cb6195435591308a0f1ac41a1808f0a0e28446028f3ca633329c1028d90a6173cf4908c217261537e67ce82ec978348445e04bd18cc618c431787c890ff2f441c3445f9bf2117c43f531794363fac4f1504b9e3641f48255315a07248ea989c25d05ce0d92354c0950b060964354531199fa0ecc619530f8906425a82cc2bf0b8a14b210fc563043d112e22582e89fb341647ec473184ae1cc43f9403d8a6e00f291fc687247d2f1e1a08bc6a49316b428992489053109c18f82c706b62ad4414496d8a7a25b2986c6230b5e15622dfc5bf168d4c2e10982eca10b40e42144a118a0e061a1c9c3930955237e8a59143038e237c8424673a2be327a2a0c6730a822842216c09f08594c2611f84c10a1535d624b83e10931205e40b8a40976f193c5db8e208b9338743268e1e83c317246ba8468807b08ec01e81e0959f2b3c6a951f3a3e6)) (q (ReplayFast.packedGroup 6 0xce4718828d11f2205498c84271f2d08767528e791d5219ac97b864f122d06c610b81a3a5be08da083c0bb042e3d6473c92df050a19cc22487bb001e3f5c08382b71c620a343108cfd194e37f44128f9d1b21041e05d82171eb239e496f8cfd194e19cc22487bb00163f5c75492f71bfa02dc4128d91164206c41508e3104e2347439740bb842e4b7c1d98c330ce611243dd8019001631bc05d823118ba016c08386211382286c6be86d30a323b8410e82391f8e313a0bfc6610345041e10b92df076630cc05d823118ba016c3398449198214cc23e8d7c81770ecc637821725be30cc33984491fae327c0838cc125f211f419a817f11f20f442a988150176094412d825f196e240c48789150b5a16bc7d14553884e027c48a825312050f461e88815084e0624977891487a3094412f89031da624520bfcbed02fe0f444b9893f1fc641ba1e8c3d11da620ca19ac67308921eec00c800b164206c415088c518f9041e10b92df046e0ecc64f8c6f18662adc33984490f7600640078fd70c42270419c8c7d01ae0a3408386eb0e92154c19a83d105f90cd619a88f88aa7188410b92df046e1eec0068f591fae3e5c2a9894c866b2adc21388150176096c65b83350c86196a19cc2b721ae4a7c0c3822106260ce494888f69383115423385ef0b8632ea412c0b7040a23e45f68824929b2f0c91f82fd1ea62f1c683931a92870d0417e46739fae311410b8f590ce5154e10b86210aa519ce1d98d568893085c7eb84491eb2355c1d98c4488931eec00c800b042e4b7c7ac84490ce60a444e7894304621f7c6378caf22d6313c657894d262a26323efc1350fbe0a8491c89c09287457c4f3467393a619ca2a9cfbb1286154c6024673842e4b7c7ac867293cf3ec464f4673a622058433949d3842e4b7c7ac9311042e3d640b189d319820ecc75449d3842e3d640d186611d4a0ecc65e41a38c42085c0d1465b8b5e16b47c042b7856e171494f865b0caa11a47cc8f2c8893085c96f8f590892273e0b093108893085c7ac8673042e3d642248c7d076638c2224c217211a1eec007800b1eb2112415b8caf21d24c34887846893834c444e789c100b61b2a4e7c0b7139d1b2e4e086cb139f0ecc6fe49c1876636f2365c1350766364498c8039047601543658ee10716087428e90c2929b155429e8cae924314c469744c58ac201743c38feb0989241668180b9017a338210fc30100be087a467c8cf02ca058468248cf99ee058c74648c58b6e3d1a45ac3f307e2108c86d45e18c9a14bc60e421b8bc2148410d48b191620ec46ad48b19bae31022f0c52f0bc23eb47b24763842e155a139c64d0a5e158c4f187a51dc2034c2db82728e1314bc2b08b670dba4abc3d685a30fa635141f08d488483160c12047038a7e1f820efc607153506a638481de81d306a4074460b83864c4a2c9c00f25c50e4e5638592856f1a5415b433986722a8a18ec60b072505460a8831c88931a4c224437586ee0dd237bc25d0ded19f619f88c482df009c0b740e9833603a231bc35725a5168629e92028b3b08048c54593929a43da2bdc7e52451148e2f492288a37128c81f41db83860cb416e81db1ea9132e6168c33216230ba264c21705f10fde761852d03da0a021f4d2d919d233bc0b08d3a8783027c9594365813e1b9a0f1ca3706ca12dc4d9887320aa298a09cc45525a904862c98fc481bb0f147e183e907de18dc015894b08823b0201dc7630062172433e8d7107aa358c2b0837707c6333c02e8c4700360f846b78b2d165204846b0803b150a3d6406e8d3f0426146c6848d23016e48bc5b383f70da61b541c58ee30d7a1b340f183c1215a015415182a9099604e43814121988e19f41f18ccf00360f546b1857b0a7a155410b82131a7e34246918039016e2d9c36a86cd1d8d037633e8d7107aa358c2b0837707c6333c02e8c4700360f846b78b2d165200ec5428d3f1eb2084c6848d23039e14dc05b92af16ce16842ce86d307163b8c35e852303c60f0485681210bf20a8c26484cb01b9229e7788b068af715ec3b1cc47076635622bdc57b0cfb359c1da8c468af719f40188c471a4615ec66780b71ae2166c1f084231ade151c9138d091a9a172413282311a1d19f662383ad1ac1172610081d68af7311c2bd83e3076a359a2bdcd710af6358c6918c470b3635642988f0f04661e946878ee11dc60e9c59e8d6121f20fd42a38d088af70f746ac857b07b2359a2bdc3b1188d142e8f587a489c722c412a881083ef07dc45a449f8bbe4842219c1ad05823d0213ccfc705d901ee013801500f6043a0ffc36b1ebe0db2062cd25176e1722030cdc51be20a2c6e94001811e43d403092df046a00049408233004e3da41ee80df20bd0186062806101ca2fea062c02721ea08cc0bd83df1ed20f9406280dfa10e4b8a062c80125e901860478235000208cc01392df08c210cc94090f500c23da406f80e11fae20047648ea1146249347dc85ed09c607fc8b08df3018a37b46e98905217d03160628ddd1b9a35e413c867c818b142c062891f2539031611f8a29018a0b944e7446185e23dcc39a90bd05e2229c7774433892643d21b1d21914b509e66f68dcd0602367a0b4c46b119d00067eb92df046a009c4f38169011e044c85e8f690e6a200424880011ba609e480f92f284f3230413c8eef25d6) (ReplayFast.packedGroup 6 0x1ad477a91212462269428c854f12ce09440288c6a8a33109c431427983ae3d64005827889cf291417c44498a121fdc43782848803139c831896514ad0fee144826287ef03fc1e8c5d70075053e00a8ffb0bde053c1e94393864e08f21b9c1c11fa103ae0758f8286af3dbc7c2435591f632aa1a9c28d051e00ea1a3c00d068d0d4610881d503b9091680c81e5048a393a1a3c0151fe50ce6811903c862b180c059430585e22a7215dc5cd25350a8602b8696850f26444c3424b878a105210dc47108e600ea0fdc52f0b6e453a0f5c2990c9a086a0d4c2990bc105366fb8fd71e7a00b4726814d046608c467d8e7706b632940668fe9016e363c0d48e2f050e0a8c4238461108906a679e802d0b8a439419a8ec8829b3cf41008dbb029a07ac73b823519f63a7465280b704ca3fa46c7414d9b76393479e8201029a39dc11a8cfb1d3a3fa46c78ca5007208ec0d482a105463b24717414d8b3636ec7268f3d005a0c7c1ad81fb1c5e0c04143824b029a28c40d789d0829b05344e8898525021024509424b805a118480c89d1168e400c18a41fb9e7a00b42e28ec901c607ec12582bb224618147f785ec857707ec0718ec90b8a439479e802d12de248c7ef910307ee01e485e41eb9e7a00b418f8fd71c9a0c141ad85c521ca3b2407181fb08c23a6c19a8dbb049642e48488e992422015c4d38a3b0476363c26382bb03da07ac74b852d04ea15aa19acff103d606ca182ce2f063e39341ad8287242200b44ef8461250223d2157c0e315050a1614283ad074a324a142ce7307663252137c12325661f1211ecc3b047a0ed46a2423d847a350461d8d151a960f8c1f08cc707aa177c6a480b70036350c2b0870916ce00ec36984851dc642b46a3426b890a00ea11ec3b31875087e1098f96840700bc87541dd844209ea0d9c229044e4aa20d7c221062a069c3e341ab87ca08da0d0c1e7237d0576310919280c338cc0304131910603fc44a40d595da223205cc37700ba1afa05ac3d50829015e05c80b500ae06cc0d0835706a21fb443e40b98d1602e406a823d00ae02d40d7869306a61a741aa869906a2109c2d8854f07c62dfc460905f15222b4425480b703623c5c8b440d59eb2015a05cc057173a02e411e8057035e1a64345862508fe479205ac0b502b902e62ef8056816b02d405c82c7160502e602b90b7150e2dbc09d909f15f20a2445e40b586aa428a02bc0b501723a0c06a82331f16015c0d5823d21662eac0988b988357015c56a8f8b16160d5c1a98b4917960a141a8823d17562f540988561173242dc9828bd9151e0a5c135405786ae0d4c5a4805703b207740d5823d05da3e2c1a9835506ae0d448de8b471aa6074c2df8b0483bb0d5c1a98b491f160d4c1ab8351261607740248b4707f60ca4197899910b626720eec35306a246f46a9811281ab08dc03680d5010e080a0d5c08f259502e605c8b91043e06ac05c8057047608f459281dd1775087e05c80b517a906ae05a84011fb502e610c80b50172100411b40b9847a086405a805706aa0d5c0d5823b017201b406a821f16162eac5cc82a30512260a10fc05704760d4c1ab821f160a2e5c1468b14843f015c1aa835706a20d6c0ee899505462bfa0d5c0b506a60d541a88af916ee2dcc14981ab150e2dbc09982db1182246c1a181f6835708645bb82850a62015c18082a301ae09bc69782370e5a2e3438c83df043e2e0205cc237016b0a1402b81d9016a02e411e82351f1608c417681aa840708f45ab813116b506ae11e835506ae0d445a387fd0b7e2b445828b5b177603f407b90e28263015c1aa835706a2080c15188352422255c4a08826817302d457c831f00ae07641aa81ab00da3e2c09882af16de08f45b9828905462a1c176833501722112157c28506a60d4454090b71716199c5c980d90a663c0c3b087af055e17748498b34855f0a5c0aec23d16e504c60d5806d1f162be41428351172205740988a81216e2e2c33386f1038607048b688610a062dd2098cb6f15f2015c1aa823d16e60a2409888b2847b085c84641ab846a2b2a05ac401035642cc5b78f8b063e0a1402b835506a23f5c79e8b7324222a1c15183b1016a270c19c8844816b015c20081ab15962e4479e820121662dbc7eb8b73054608c45aa8a87007206a4142853106e6158c157805b076248440118a77063e1a741458347172602d41c98305047a2e320d4c1a922710d1e5d6826d15b106ae2008f8b21660a141b9805706aa0d5c1a88fd71e7a08c49088835168e0f441a381ab05460b245ab8a8d047602dc41c41ab80ae2e5c5ad81ab15210f4602b8af5159909ae2cd8b46835709ac0d5434780ae2ba45d34339838a0cd2182c35506a2232a11ec057047a073c1a9834706aa0d4439889fb060a09b477386bd0c923b7219ac35506ae0d444c189c30e62272a15bc5631ae509c66af81631a0108769328f90836312148c3417f919e352c66681671ad9041e04380008177085c3dd8f5925be002c00780190ce602ec6538cfd020e08c46fe92e5016e05fc7188b510d9505fe10b8f59017605fc75492df194e041c3dd8019046219cc00587de82ff085c7ac92df0176041c142862102fe06c495c865b07e506c63108942820f085c7ac92df017633f41428ca70ce611243dd800f1fae39e40838187043a18840d88dfd016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c57583bb0ee614f4772878b08464284261438795c60e1c1f08adc870f11cc1c38add004a2b8c1eb8ae108b62baa1c3c3e115c5037606e8387077a14cc23d83e115cd11ee06e853309de2b0457583bd070e209c23d924f07aa2b82277c53301ba1dbc5728aeb077a0e1c41383e109de2b9a3b7c3bd090e177c1de4533877a0f8c1c343bd81ba209c1de876f0fb214cc56e8bef08f60004589487f87762f8a3ecc7d90a670ecc29947d9877a0e1c06e882715ba2fcc43f8bee8a670ef41c380dd104e14cc56e8bf317de1f6443fd24f10a30f645f147d98a660ef44498bee8a67209c23888510ede0ef429987d900022c8a3ecc3bd183e0e1c012845b0fb114ce413887f004a14cc55c487f90a21dbc0008a7c8edf1dbc043885181ba29ea3b7c76f070e03741d98add162603240638027228e12ca3ecc3d9181514ce299887f24b51dbe07983bd070e1444306849d084a291a232c427024e08e48f9445ba1be0eea1dec38701ba209c1f283d715d62b74570856107761dcc77186c10eb61e947818ac108b6445457284830779116e06e8aeb104e11542328ae5077b039484a878715ad0e1e1c380dd15c60ef41f38be4877b03745718387104e30541de8b1d1e061d6c77183bb07be301a1dec0dd020e2b8a1c3c827182a14bc6098893077a2f9492d87970ec20e1c00f8aaa877b03745718c131126305441383dd249e301a06ec827077a1dbc609846d077a209c60a845b18221dbc609864b10a22f943ec8b1d090e1444286925b0f2e1ea48578b6504622f3c33581671492296406e89308fb3192c23d8b3b0f2e1ea48578b650fb20a641188bce8fb311ec3258b3b0f2e1ea43cc87c325161f623b7c3bd104e30543b78be511070ecc555476f88b6304423f85de8aef039484a445b88b62f942bb8c0709de0f6c609457788b62f9428883bf0ee61b0487e911488b7008c79d43bd904e0ef422d8577004614bc1c387610f2e496c3b783d707662aca3b7c52f0ede0ecc553457788b60ef4413850f0aee220c1ea83e11816496c3c98789113600c455381350986184c3dd8bb2913715dc44183d51136498458d489b910615dc22d83bd104e226c60491150f0a1e5492d83e11815226e1ea88838aee209c1de8be3110615dc5f1845b077a209c44d8bef24b61e5c3d490af16c622a41e288b38a224b6c21c8a469153143486d842510ea23b40278a9e913715dc459488397d613bc441457788b6209c1de8511077e1dcc3cb925b0aee2fbc1dc806d0a1a226c6a984f714da29343268423084a2f14534887504622df47a691fa913714442868a4714ae108c21284fb10da297c3268bc504622df47a683628aef0f8428883bf0ee61e5c92d86c1222a14bc60c85df090e2c8c01084c517a614441df8ee30f4a1ddc38e8561046248bc2bb8b8f16d20964395445b904e1154449845b08e2177c5f7445b877a209c22d847111360f8407288a911670f5c5f148a988aa14442b083bf1dc61e9484a87871789226e238847507c22c4a22dc3e108e2116c5f548978a22143c853489388da209a1dec89317e643f41de485980ba1444286925110b10ef64498bf307aa303402e889317e6209c288850d077a1dcc3608797222a306c9308b2710b20f8460f489387662ae2441c3d717dd21861eb801b17c614448928b7c90b3143492a48518a1a2dec23b8f88908f2aac422c05d24b23bf4037476fa4b21dbc89e483997c6017492c87770dba20ae0378a9e90534a844b382511349209e6118c170a222aec4138bf707c60f545778c0f003644945ca482787662aea2cec947105608e42ce48159dd216c2305c2c711c110b62ea80f70075083e0688ee4824f109c2168359102a182c2ce88a91362251c1074077824e01da2cec8150c1610b4213859d2352393a2cec1d906b2296c473859d04ba225a1bfc8e706fe24b2305c81512e1083e356860b05ce1d443888053041d209641288c7059222e2412c2dd05a6271240ac9af102a079c0f28b20902b203c4d7842d06b22054413809f048e393c2ca868f0d0e1a5438b87c9105208c411989391e4e450c28483d7104a449a413c09f048e393c34787170d0e1a5481c88270f9120a617a84c8904f085c2ef823322860fc486d84df104b170c312481594ea26ba3fbc231048d10b621689ae8fdb062c01380ca885b10b451747df884e085c2ac427184e23aba3e6d0611ad200ea3e3c73514551d2605b87da8cb703dc11e405780ae196a398c05722311cbe02b89288e5b015c5e0471980ae3012384c0571051010e02b80428de3015c46f46cb80ae49220f0c05703c11b0e02b8e7a8d7f015c966416f80ae05ba0b9c05702e51aae02b8e4a85a3015c16842cb80ae0b2a34ec05720591a6e02b90008d33015c428469780ae3dda0abc05702ad134e02b84d28d27015c449468b80ae3aaa2b5c0570ad518b602b862c8d13015c94a465f80ae197a339c0570d85199e02b91368c33015c30c464f80ae2af2324c057179106d602b81b481a3015c06845e180ae226a2eec05710b1062e02b818a8baf015c3e645c780ae171a2e6c0570d55154e02b869a8a2f015c28b451580ae1452289c0570a2513fe02b84fe8967015c259446980ae11a20dbc057036d12be25784bd096e2952257c8eb095e239a059c0b3087245d2044c0571e2e1a240444519884e) (q (ReplayFast.packedGroup 6 0x31c03d804102ea009c06e407b818e010403d80dd0222009e84f8be50082009c06e909921d62fac5cf80b301b504460888041004e0374288817b02de42640c583bb17d62f945f7840508ae291a088c005008203265ee83e317f9031e06383b314f9031e020800501ba144428680c717fa14f411a8fd7000208cc5e78aab1712032420490030e520d6c09d88d911aa123c45340c9976a031e02080270002032406380830965001600283a50b79036e02083d910fe2fca002c00500ff0374020894b07c61214608400784263e72002c3a50082001422b845d0222001c06d807f07c60f945f74005800a001e3c28771074a010428885bd07c60f9c60a8c1307ba43746034005874a010406e85110a1a143c9298431085e001c00285210a3e0e443b387710786044484f885117c90446020808196260f8c58e407f808203745d282af182501060408111070e0374288850d077e01fc49a8041070a115408c818d21b21424321819302c22c6c5a08b26832714445eb8b411799063608c811107060fc208cc07f0a1a01041df8935023203e44764119808201fc286811106fa0f5c0408383077e24d425383810a2229341e3842510ea06340cb867f0cea108c5348f4912f2115406e8b2308024c7433940418a1a01fc1df89350a222934040837d02220e1c02083ff0232058c58b83a714f90106020844682330df4286851100fe29341ff811107ae0e9460040418a1a0efc03f8935070e05840b18a5702220e0c06e85d30cf619d46a9804114da3f043d940418a1a01fc2888a4d06fa0e1c0888023008219fc33a8425084621d453485a52106116c4da9033179901fe1be838701ba174c33d8511032619d408c84e507ae13dc27d83bd00fe10dc2228a4714be111c50e8425084605844368a5b0ca61f3c3ea873f0f6e0c3410c8f4d210626ba222c3bd010204442228459163d111621b80f9238d10de1de811909ee0df41eb83bf070e0444011892d088a10dc2338c08888f02041c3811100462c6c22d8b26877b046406e85c309f613dc2f880dc823304642cd83bf01020df408883870a2214342878423125611ec1de84471eca2a3c3ad85210f0610bc58f81631831111e1de8511077e04641be8423125611ec253859b0102044406e85d30cf6064c0c68675088e294c8bb84ed08ce3062223d07d0a220374321857913ca460c3d280ff16021e0c06d8b1e877b04441c181190a220df421183f125b6037426b88b308720ef452986b10d950ef628883bf125619ec0c9818d0cea111a08cc4c306fa144421288e309e6294c1de9143023113ce28883bf1256129c0408111070603742e9867b032619d481288b3092a291a261c11107060df421483c507e1129e040838702c2059c591447b81020e1c5938163183d0efe1be8159022214341df83d709fa140c52b8473088b02041c38111004610dc58d43bf86fa0efc04081110706143489783f107fe0f1423d922515110efe1df850d0a22293496d808106fa04441c183d7088a10e424a44458a2202041df837d07ae0444523844508d62c8a222c511148e238c07e89e4877f14342888a4d02220e0c2534081877e02040888383088a044c253c4fd07e1111e8a089e4888b02048dc80dc877f020406e91b9088d02ce76f80da810302cc2888081148e144422240b381ba02cc1e2909081670df41ff83bf08f6020428684a5087e129c34681a509be4a0c52b4081877e0df406e850d091211ec04083ff087e1294253868d034a137c5444081877e0374244847b0a221434526863b0e124994059837d01ba1224040847b0a22293c2868a4d1dfe28145f888e50852130c51681cb06de00b459883cc8987144447182d30986095c72789ac8987010433f818d113d0206040847ba4da49ba040c0dd09120efc1be85110a1a108c526863b010214f438443bf87ae0df21dec4bd11650df6441811181ba04441de909f070e0f541ed8b1d1712304c60a8163077e11ec1be85510ab214f429f820117fa2d2c44b876b0d921b7476c825900e111ee06e850d0a1e18443108bb508de04dc27884c30f121e4a1dfc3d5182a0f6c60980dd0b360df42a7862117c10df606e850d06fa13c4279845508c6190c5628c1086fb03743c887970f061ea427785791822190c1be43bd82220e1c1de8b8301ba427c58d8c0707c2302c0b1850d154e02dc03886d90f2e43f427843bd81ba427c1de8afb108a29f21dec0dd0a220ef41f085df08aa121442c8c1924a61e143b883bf183d0ef64238b88822311ec1c3853302221e5c5be8bef17ca14445f983bd178a2a7c05b8683084e108c435468381ba2f9434183ad17b91a0e29e83ff07321544301861d046215ac53284fe8a670e1c41c8b7c82232f9436c87690ee649645f1853316c604445f88bdd0b7b0eb454f41118ade01a45be80dd17de2f945a1889717ba25b429e83ff0016004c54f8f8707a602dc2e18a090fb62c640888b128a67016c36c882b16f902ce34180b289df118c929447b97e60e1c54f886117c910de92c8efd15e10ef628681670ca213ca1ddd09f01b90e1e06e838715820ef484f8adc81b716f406d8436870f11ec1c3845501ba121457292530f0a1dc42778ae107762baa277c3d515c50e1e1c3847b95ba0ef61d98a7a870f0e1c573846f15c6143c53d83ad026a2b7c1ea837b15c2) (ReplayFast.packedGroup 6 0x67c1008a9d06da0cdc2aa853d0542092c7ab41fb815a1adc77b81fb0d9e40e20fdc6b7040207ec83792d706ea145c31082f30246268c7ac8fd7177e155429e8321070e0d4c8dd829110863c747f3833709ee19021bac0ad0b1608048d443558c2e15ac02041fb819e02b2097cf2f06da067c3fb40ad86aa08040568279015a0d5435b8f2f033e10bc7ae40ad84020bcc50183550d6e02b42c683c2815b1adc310861b05e60d5421385490b3608047ac87bb25be02ec005800d001e00640568ee5195616b428b8aa1177e49dc5d08fe106ea08dc33e812f077e45bc92284550ab63c8c19083b1099631346518ca918ae14dc0fd43b180a6014425d4355876208047ac86b720de048c30d86210f763f5c96f91a908d2002c0078ee506aa452c91284d10272049c129888f070d0f0e12482311f450d56100842906a90ec610086b704e20eae7ac835484e3452421441ab87560ec4658418d9d6219347594179a4ea0b6a0aec829166e20b20a8c44f22aa3c6a095c1bd1119045e01685f10092045a050c4272326018e21380632236085c8d44085810a1bc2031c42702ba04ac34380630142163c2b39149010e452c1f8848111ca1b3c5a289ff0e3502862b380a1010e0fc2050c8690ad219840d54063884e1a1c8c985390d2a103c29685c30142054403183d707ca451c8a191272321054608981c70fd9028621380a1013e13fa031c427232614e4095815d010e14b42e185c50fca103c34391490d1e450c8a58f6b09be05e40c68449068a0544031412b8a72109c8c983c30256103c2ef412b8b2215a42ad8427078605748d49193084a14e41f1914307aa0f84552909f1ed641b434a84050256177c83d8485068a23948c682ff084e02bc51b893304e208fc52184b704ae26ca138c271188630c462d8021175909c61d682711aba33fc6e0801d12d5101621383c302ba464c212853907c6450c1ea83e1154a427c7b5869513c200c41bd907b090a08fc4728e05075a31b21e1c6950d0e109c8c991a9042e1892095c3e30a72109c11b8569227d01de8a5812b00ed0e6621f85c322dd0e5e7f081e117350e4600092de836b084481d402b8d6a0e44015837b07c60f747cc84850b423e4c2a481b4872317342e1858b11c90e067cc858b1dca011487d41938a921ad434f92770c0a1454000856d03c249142e38eff2312405485441038bc245aa044c545072e015e2c980168003153c2a58057242200c42ef848720be00041ea80888003015c109854f2422085c21385df091a124471280dd262a152c243905f22aa00048e581b50b5e16b421184a9210e08c41b6917b16fe0f0c46080611b02460427140dd8bbe417c2438031094a2c3c384868d0d2a0f3c115857081132dac20240578426085c9088089093e0e242a78057102a1ae43588b6b1dd2152c2cd820120be164c2029155067211fc242843b08722d641408b7f0a0e08d408180dc80af48442a584270a9e022477485af07c2127c02b84970b8e14b45d1838907c6166c100905f0c7610f419c8217042645545bf810301ba0db419b916926123b2c65f82971995037606a905f22aa230498483e904620372081cb7f20be45542139197067e0cec8bd8fe522d10376765839080af16bc2a780891dd217341f0854b00ae040c0c986688113153c407854f20be02249088031042e084c4f09155073216bc1f0842307aa037424284391c4a10c44608de11bbe0e046ee4431915e08fc6ee8e1f0c2623c206ec54f20be084c10b91550a96463424b908724ca0374460842f84620db206ec2170112153c6698ddd1a26058c06a80dd21110e662a7905f0a962dac1cc8405a31a3e441e484048733153c82f854b084e10ec2968af30d720e6440540898a96153c90885df042e0f8c1ee83e713c224045b5808920be10142428235018a23ca202d18d095206b493943c38c0e251456943818c9623ca0dac1a5033a06b41c081b486430c8463b4387870e0ecc1d68d4e826f04dc7a243bf8a52172a1d5ce9f1d2a0eac65440bd998602f466443bd886a1b4c57843bb8462314a1d2c81d1aaa21ea1ccc8c1023d0e466c28cef1cda36bc1328ddc870f30f41d28c3e870b0f2c26d4381884649ca1beca3f04aa21e21adcf350e7e411c12042afa36e204a0ccc0f7065a08f2077c0ef1db631fc2a08450802b198432b82af0a46177c11a85c50cba066434f910d067a00541f842af8332417c77f833d1db50056330865d0b8a0a0c8c1801483330cf448d4197878e28ca0c9d2a707aa08c4775414f82c6346a00ac0151f66053a0c6c4030731000e00187068317000c773417b800640820bac003033105be001868082c3000c3d1415380061e8208cc0030e09044632e865708d10376282921081b72ee477740c98d5e2f42063c1090d3d02ce76d873a81033adc26c91f480f708ec36240418b9a14b2013c53d15fa101a001c0030082001601487ba8007009c0028473004a010411a807b15262a6409b829311ce000c557925316da42aa001c027000a11cc06e850d09022acc001816500ff1bac3ca84f080f70ecc002c0050082032403d8a9f00f6010406e80290a7a009c09a8be50a22143428788eb11c623b41ff8403072a054c93b84390a26203a03dc02700820f8c02083e7182614441ee807f182a301c86e8edf09dd009e02080c70102))) (q (q (ReplayFast.packedGroup 6 0x25c2291c00d0f7514861a0895c8a3f164488d8595081d14760ba87448a23071c0d3809b013a34c40c0450f8bfe1742157c819055e40c212ac8371342095442f445f9e661acc79243138f760034005800125be143c7ac8313046e117c11785150b5a162c8948caa8627000417e850f062600045868f990f390c4e3b1853b07a21eec006800125be3b142d78237077e08bc18982fd06de4a1417d450f8002163405185110b5e48d428745158c362a82288d2890146000417e450f9f460bf2286c657077d141e405841f11dd13fe09f862b000513ee8aa905e89e7109c44c88f701ee2282278cbdf0e7104c646e813089df05dc40044ed884e414a10ed265043a164c21d92a489c70b34406428f8b6e0a3c32689aa89bf43fc0058b5e85b30b644fa42eb85d6349a26cc885135d135e32a850882f305e417444cb80023d62261c30d028a18ac5364273851e09ca0f3c01703ce40f2253c673170d112e173844a83170c9c0c544a58c7a2dc20a0c333028107c600581f08343002c0d042eb885e0baa074c1a701d10a7e2f4829e8913120c2bb41178912045a24fc50112a1037e00780de88c300b4230415582aa4072225c1c30ded1106163844a87d70e9420f8a42811b105c89683c50882466c7608389011a0faa248c19d035a1a6201fc03f207112360679148890309dc87044598b06070c44f416982d2385c22c8dfa88f710a489680d288bf15a42b6851688bb3af43f0445b94b6098451744578a2e162c8944449884a436a223c6050a290c4635b917f06e21a7c18886aa888b46d421bc54d0d3902d605a8428881318147e6439597fe394a1c5c0cf24550ca67dc82d4862f18ac1348329061509fe067840883133b5c00b80a5072a49a420a40cf8396021c0678f2b042e0624986836e8313085c0c4809d22961f7c13f8ee5244909fe19f8f59084e3ebc63380ad0f7646a479e889d001e0e1c35f88dc831704fc821415188520f2420a40b5814a02d2069c0d318d5039e24281b117623b6c3458015062d034e177821304fe38540c58d1b02a237640698a6f075a380c29e85df05aa122c07342ef9eb229ba0a8cc6b04fe385431083ad02a109fe53780310f76062c68d8c6b026a376414b88bc831729bc8458a6f1e7a08041778fe91aee384c13f8e1518d62e1422a8487091a383c70885b5086e43cc3de87bf07161e9c1d68e031fae14f46ec82d50fa615e428e855b0abe1574828831b05561a840c542ef84fe38543098fd71bb10a8e00d86bd0da643b4089427fa13e29ba0a8c1051c05045e07285c3022d053e17688fa820b14f416a40d381a6084c6bb40d39b920a2406b8201054631ac000801d0266034c374873d020a0bbc22a86110bbe26a2073ce1101e617140a882931bd208d41188cdb029e384c6cd802118060bfc141827f01ce49d20a8c5c51c2203cc0a885f108aa111411a823119b6053c7098d9b0042438c50d8df70db22ec437690ab1c1d111670880f323a637a45ae8e1282a3012400a85e91bd205440b28e0f08c6244221bc64b1c2510d67d3928c886711548b28f6108bd10c608988d7049510be14a82930075103641288e713120b344fe41fd83fa064a202d09b0e3506de40388d704c2223a0bbc17102ee06da0a7c14f19b50f4629282d4835706ac75643c3909a26344fb89f3117a025438586e506e50a867ab82a0877f0a8416a429f8d5e0a7a1ded14b24490ec6920924283a7423c4208b4703a60f421cec4690622175a1cbc12525cd0dd6010801d18550b562ab80010aa10b2e3bc905d04c22ce2121ce890c963a1a0fec40d0e1a168480f80a48327464c7e2855081a70e2c06982d520a105ce1eb8e3e828f000419580a38b1a1ad4000854902e6028c57b83b10c0a1a7c5508e270ada3d7477990110865028e2a480010b1a145c05182f31d1e15b47eb81fc8147163428b861b15421a240b9839100021ad40518a010ada49147ac8f3d0ccd028e2c6851702e60e440c986c71c5a07f42b68f5d034e067c051814683fb1634310817324621ad492285c71ae9064e00082f882e7163435a8427077a145c2a4800102e63a3c2b692450b8e186c550868924ee0784310819314f2142420081130f9a239c0fe80ad18da4b8492041fd92be25d44a988fd23f225620abc15703f9064e1de800105f205ce1de82f30a92163428b92770c362a84310868905720e4400086b5073a088c0c9839706ea090c16583bf0226422c0b988b4877f177c3ee92ad04620a121cec001077a0bcc2a484270b1a145c93b86210d6a3bcc8b583751eb23cf416587dd18ce456c1ce43bd8d6a16341d88605018e1a7c71385c10be10ec62a480010b1a3a3c34991b5044a3bea1bad03f0af90c860108163077909ae64883e11cde092c1f18cf304d61d246f0426b87c20f8c2ef83d51cc60c841258e6f19e6058c738856108aa007436986d91dc61bb48568e6b026a040406b826b04c50c861258e6f19e6058c3358d81030e04d4448426b9db62a2c78d82ff1b620eb472d83d50946398c1fa87ca849709ac1258d3706ea0f84699426b9a260c846628d3b049634dc1d88d3d07aa34d402e85610bbe30e403786d30dba3b8c3d690ad0fa609ac69c432186420ec66998375876630e2190c24b07c634da125c3b5187107ee2ec803a815b02b435b8ef70d6e02b41ba81fb1e5e) (ReplayFast.packedGroup 6 0x22520a6ccab058e053481d814e829b034c65282091d3a084c6c780390546053473b813b046a08c467d8f391b7602dc5d7915100a90a8e1098d8f000232948eb80d3168e0a8c11a823119f636ec05b882085470b1c940836d06d60a8c95a414d852a0a4c74f814d1aa100f60a18e9f1fae354496f8cfb1d3a0a4414c8e2f1cee137c1188dbb1b1e158c02d821900da034c06680b7040a00f411d8e9114ca208a0f5c47d03d5116e8de81dd01d91086883842088972d4c14b828b1a21111e49380f713b9108606285eb122d1076384905e8817109c8ed43eb8bb240bc01d425584aa267442d8255143107ee8ef8df281fb03f40fd43c3a1fa11541f58fff1e8610bc1e143eb9ee6044a1e1c3812589086e10d8e9f08ea35421d8c8a1084e20ca1d4c9f323320f0a1c0c0cf23bd0da63ee849905650d4e714835307510d8e00c87ba819f033c179838106d20d8c1d88f1b0fba126418982b28763033c17b838106d20d8c35b836f033a0ec41f587bb062646a400789a305660b4435f43b1819e0bdc1c0836906c60ec42058455083a02b44a9441d986e31bc6388c6318a231940f58233184d102e17b80cf0762254c0568f7518de31c463182b30c9a148488f43eb9ffe0d4c10d83a984c60a6469443819fae477a046c08d07d50da60a191de86c74a047ac4355805e49847c88a7f0952481c39a4321a33a0922169c0d3086a1ff2164c2c9121e221c169890c85930c8444582c911110c8616e82cd123105de0ba8725048101160bb80451a610c261da83ad1ca90aee1e8837b090a1c22151c68523f9082e0a1820a853b153430e81430d162bda14dc91f234503e68e480f901fa244a105c02b026a092a0c2c3d10c62144a0a1c1430626085c0c241438c42129c310800105fa0da42868328823b212449b8e510a8a1072081c42507a5018e8718c528057018c6448c6100560334081811d07de323c2d1811f1852427c1258c8d02c601c436a87810752108464283f50a7a041430e8355070244b2015c10300c632241ee83e7011e021c4a58c8d090a0ea4642853d020a136c01585e907d5040e86280638286082c6148c8f0e36040c000853d05aa320c63086cf18920a6c031840308510a6e011869d0d261154629879f0e2a2eba081c53d05aa15542d6810305d9050e1f083d5191a050c643420b9906082c6478235020e318464090650f3e1d7c3d3829b191a19447768eb9190e168c1ec8c8885370f7c1f28c8725263222105cc8308d632341f290ba8287427c1f1824b185211bc84f824b0bbe12140848c8a823b43146308c89191e168c08f8c2907b6472c643824b00424abc2978b9d1921042606c832081eb03d454e804900ea04243e284f304961c6c016810f1002044c80f909a82132a7403a80f50d5e012497681090bc61c6c3e484370b1e44a4768824b037e10c412b84d88213189482685ff0e36426c0848a5b135e095c21840f5a5da012454e814301ea04740a18049153a03d4205843681eb109c35782db134613cc302893d0c4a044c07a853d070d050e9768a9d00ea1f142a68049055e2d1c84780ff0b7e044c22386052236448c9259129070d047654e86af0c4a18148da86652236000411a8231063603242b885bf07ae0332084c01308aa3b443fa40c191821c6a03ac07501823fdc762407580ea04242c482d48213030493140758212152403a80c10d620004931858b0b0e03d418d857b12720f9c65591e30682139a063c1090a2501d606086b1018e3bd42d885870b1203d403a91590bbe0fb4291912a818f030435885b10b0e162406380f58fca0b52063c0c10d6216c403a85df05d9030606080c7018200044a18312818f000419540c18b5a1ac40008109018e028c34485130cc61c7c1f082ec80b314bc98b404b8096012408e404b91ce03d41598a2f06c64ab452f811d02b22874436845b14b6107c07989e91f4a1d3439f87ef0fe2112c4b8804b0322025404b8317135e291c90e8a0680973e943a6873f0eaa1b8c31581c50182030c00d804b028609b415182bb00b20c320a1d0730612050c15d40f593d20acc517886d08b60d8c50e8a5f1f4a1d3439f87550dc64ab408e8159038a1fc452d808f053603ec07a820b1e0a0a4452b9073061213f40c8829d0182030c02582ba853b105c94c92aa84170b747d2874f0f821d4439987110c561ab432984e5225e0a741338269140e181410586ee85370b747d287510e661c44379824b053609a42ab8a0702360bd433b89708aaf099c1348a070c0a082e17a82c512e20764026820a823b296c43682b3145e0d8c50e892d13d2047450388e702260b7407b824b05ea25c420f844a823b0474473454fa49604421b1ca5b056628bc436845b06c626bc4f48095083e1ab493e88e686c721b4159845b202611ea159c4af14f2044c43688e70376296c49689e901ee0acc1258909059a25c450391550efa07644d78363009e107c4c942b381ee0bdc4b8854f05650d867c786248567013461b41bf8226223c125411d827e0b740df832d023a09a415983610cde19c43a1818a8aa319bc33c85a88a9f02b42ce454b94ce23ca16bc8bd05ae27222a2c3330cb506ee0dd904e8083010430e82d48a833aec82f45378d6e0c6a205c0a123ad0e8678d8edb22aa4b22068c0d108160e82209c41307b21052299c89d097a)) (q (ReplayFast.packedGroup 6 0x4a4460834305b504a605991b1013a0b1c09486af0c4904a605991b1013a012408982c700de006c17482df01960b043ee8edb089e173c0948f70816702740248113058e01bc00d833d026e230416f80cb01663e3c8d9880481670274037813711820b1c174824501960b7c19e80490226006c059860f1f3502ce32f82c1016202ca09bc1370cb2027403780a11e42197c3018dd0826f1abc04e82c706c104a68918f0703aa09d208cc5011da9027600d8049013a02647f380df803600b424f409d80de26f435782170092109c8ac80d5013a223446d88bd11de2274473812911d902760378049137a0274888821701aa0224089823d0d5e456421380df023104a612e835c823325ec4b3895312e223fc4bc89610d5a13a40ed40df8076021c321801b015e014c6128c45187a008c29789bf046230d206ac6af003610940438501159e1cd424e40cb82520e5a04ec33d26050266089824b011303e41bf4085814210da037c38b04fe0b5429e8235091a1a148a591e880c7323c64180631851015654a806a80372a141f18425084e006c0e582712456032c342905f101e026c04e85930c3d006e00d806f084a022428d84a323ce177c51b8417084e12dc5318185010a05fc4d9401b80de1094044851b146e128c8f385df25da152c353838900aa0f841f183d5084e02bc47188ef11d615cc1c7809919d6395c6d58c8516561d940bf801b175a1944322826703b2102c455835f06b61d32044c5df01aa45ec0448a3681ab0e24042806f07c60f5421280d511c6046482f80df146a458483c813706ae22aa09bc42711de160420b8257113e451c3514119884e23bc356842511c616044648349010a01bc02a841725da022447988eb071e17f40bf840b115616143bf877b0eae05bc32390c681ab109c25b80d509da022453140d580de130425b81370386021402a83e107c60f5420b80d50eaa1d343b6818503ce06d42c0811925da02242a541b5871201bc1f183d5082e417c0da8a3522c20d5a0f3c997141e05fe28f8f84826f10945288089149504662ba86ad0692061409b81190bf217ec0bf864b03ce159464383ad07f1079e6d8909f139905fe6778e5f1b5e0ddc3f141378c8a18a472f86c51b5d03568fb831f046d022604283e307aa10942138389231e28d492f8f93090a46d488d88fb0ae21f22042c06f082e109c04c8137010a12f4093818514b50216037809901aa04dc10c81e7096e0f841f18417084e0e248a1914b010a4bb40bf91d5102e1ee43a6873f040a3f4c12b8a2514c6089c114922522c20224296420593663f747c9878f136905fe4f0817f090e3e4a0f3c41709da06d626089b9030b095c22c417f896e26cc22c8a62826f0264037917b097a28bc9768a3707c20f8c8a1914b010a3f747c98927090e467c873824a81ab02641f184250472452c09b80d522f628dc91284bd0a8e049c28f8e4e826f08e421384ed097a12dc1128223024e298c1c492250a8e087206ac3e3013e032c0dc9143228e08e404c806f07c20f5426084bd096e049c1c48221026e035439f874d222247da09bc25d1199035611182210432061409b80d5126605fc47f4137864604fc0a2830d026e189c2704185944e258c510817f8a3e407c0f34137944629ac09f92ed0985026610c806f07c20f8c1ea8425084e236c47188ef013244d41108a75228606e4468888d064604fc8fb874d0e7e0c340a2862709c223b204cc42711de236c20b840b1156026479a87b10fe503261f480d480df0f8c8a581b5245627fc1f184270d9e452c5a2405587c2015416380a100de081406483e3228641b409b84250486128c01392610bbe12141648f1b236a47440bf40c98a9a03240c28648848708141f1914b244a0154121806e861324cc2a5823f09d612dc5304243a0da0b1c21386cf168a3742102c3e3229606d62a082d4826f450c042908b1ed501be03784270ab223ec1f183bc80df43bc4bb40559eb2085c1f18cf107aa398402e8425191e006c1008427015e1b3c6ef8d8700de00e436a86cd00aa0eb409b8e590496041493080268107071c8a38083034e06020c6c6030731029e05391ee829b06d401e814d061223a4102824311d2081484f818c861323a4102909f031a3a2a102c8e904090a560138104840b2a141b6909f040a32647218e8b1d12363474380390276184c297846d24c23a142da85db0f861b440838cf517ce4bf2102d09f040a2a14734866b197204ec8eb81071a062042102d09f0cd62a1484f802f06f64984184897f052a08142a5429593ea475c0838295023e2202184c6110c2604141848c88831b2cfc0c6436d805e0a8e10981d6836b3fa40da4209a4ee2de20dac03d1e7a06d411a8691005e2cc49308231041200bc845909f040a053e082814e840b153488d8204841300bc06680d324c2422c84f84550a560824151813b1cce33b47348e651b5a047c297801b25d10a8e00087fd11c22a74400905f21361534656894f047d08266448cb7197232d46598c590c26275a102d01f1f9106d601787ba829f0f4420e414da1de00f601e8cab029a40e4367923102090536655803d029a14f491d8554829b084c655803d0a7a40e41a3871703aa077453282d5046608c46b58e77250e0e048de403d9956034c652814d1c9a085c7eb81b5007a35446c78135040a) (ReplayFast.packedGroup 6 0x3df2019c0a3161a0c4c3b182310e05006e09f8174801b003401986030a764bc400680330c36006c38d800d00661814301806f1ba100ce059800d814200cc00684fd0a060194213806b08d201dc4aa82a10aaa0b5410b844480ef00cc0068087038e140c4ad914322961cc4107807720be3f5c8da406b8066071c043914322961cc41078077001a140c8a3809b0aa60194037801b00d600b45dc817d1d7e22ec142406b810e452c032842700de1aec311806b058200cc0e391430e62083c03b855300363744202406b810e450c01981c700ca109c03786bb0c4618748a58731041e01dc53a801b223a01ac76282c280d70194213806f0d76188c01981c7010e450c8a58731041e01dc00685030aa629d400d80c880ab149c29f90d0806700341eb806b00de01940418055010a00cc213809f239a01ac0328033084e01bc0418055010a027c205870105ba085c125409f81421f5a035c00d0036020c02a809f09ee01ac03786a300ca109c51c92bb147a27744938a4102821a9437a91790f1a174c266842b0931027e006808300aa01bc03280850a12055451789dd07d62902042c345237a08f2035c06f11b50156019806f00aa0214035825d22022272035c42713350156213806b00aa266a035c06f01090156037806500d600cc12b80a701aa021c0418425015e0d14032806f084e02842528055013e1f245c340558142129410b91432296006c2138499046201540ea8ec525523c6c75a854d0a8102be04180872296006c11b82851d8a085c29e8ee505aa0a7420382c309e2004c8c7828105d6228a053c90b050d027e31685e50d7501ae06a8083010e450c8a5801b013e075437391612382029c05780f1002e088c03540af813e1b9c0ea8443015d0356019800d00ca01bc213850911ae223c12e825709b2049c04f813103aa1b9c8d380af81420ce2019c01b010600cc06a8d168067037c0438083003610944c780af01b637d46328c671dca002c01985c919ae28445b340db815e11cc1d980da81bf021c00d8083015e3cfc06a808908aa04d406dcc2718de432c63440d5876630da041c083084a0034089848f005a4c3c0878593100242f4043914300ca01bc00d842720be152c51b8933073602841988285068a2fd43eb870122262a5a041c02d021e044c2c9880100364bca006c08700360fc404180872286452c00681c7228e1cc40c08553013614441e9802d002e44cc40780cb8f923cf204ec60d0b390036043809d0a4e003422480cb0286035482580db16920f040fa8b2081b7450c032806f01b50356043914b0a7e0b0a065c00d089201a404e85270106021c8a1914b00ca01bc06a8365019608bc82580da81ab027429f806f013a0034034844901aa26f426485270106021c8a5842707820b14117915701be41f206ac5270106021c8a1806500de0354825853f078208bc06dc63f23a2276a06ac083010e452c032806f084e40d416190bd03e608bc1878421076223dc27983e9085e08f2006c09d0a4e021c8a5806500de08dc1ab8345001a18fc83e900b2096035406581d70016036c0378427137a037e78e80ef0a2d035604e8527010e08dc0378065068a0034805904b06ae452c2f680d503ae002c0a180872296036e7e382c281ab0bd491e40cb842e48f2006c09d0106040c00681d70196006c76a854d101d032e0418103001a075c032809d0a4e15342f6409d8106021c8a1806500de14b404e85c3129e11247b38236813b020c043852d22860194037801b013a3bc42248237068a3ad480d8a1e813b020c04381130a5a450c032806f0036032c06a8237068a3ad480d8155100a10044f4809d01b6377206ac52d0196044c8a1806500de08c421080df237a035206fc1130c720c6480d81550139032e8a1806500de085c065823101aa46f431c82770631035608980890479032e11b84810689020e043806500de109c04180cb0ad6188c35d40cb80360fc2041c08700360fc4043852901060bfc114863d22862fd4802833b23da0194213806f0ad61aec2b3852900ca006c21283cb019603542198f11093a10044f480db9c3e0a5c68f40d590d21254588851b0699032e289801b093a0276037801b0b9e201423240838a52020c1b280872286452c032806f0036109c04e8237068a07540e391470e6206042a9809b0a2217c406d86151dca045449d80c998ce1034202409d810e006c96740839e7a021c032806f0036020c0eb809d068a0fc42b78236813b003c00585290a4a021c8a1914b04522fd41ab90270501021622388da80cb01940a1809c80cb0214032809d084e03243398fee81930194280880e810b0274065811100ca203c0428f3d010a01bc03282e90092021c28080c881970194213808523290196042806f00921a8c04e8417084e17a42f1811300ca15fc7b780cb049606fc21884f3113d032e04e85e300ca3dbc042806f084e0b6c06a80152496032c0d1911702f1035616d8695234a150c2204065813a185c024809d0bd21abc042801b022211a40d186310c6618d426b80650bc2393a032c0652215021604e80d50bd2021203bc0770955035606a8427241a47a403b905e81ab027430b80b38d0a1a341df409d813a0b1c06a80cb0166012400d850122ba037c7c7849b067a46ca06ac0b3013a012403780d5118102ce04e806f0166)))) (q (q (q (ReplayFast.packedGroup 6 0x166c05182511b4d028e04e80a3040e00644fa88a30972029c4c540a387620276051815d013a010c1288019228a029e19b812d05f60282051c09d0146029c03a817c814f006404e80a3098201d408140a38032055405180a70972052a053c4b50211028e051833702b9028e321812d04e90276021916302fe094c098404392fa006600c80430e0202b41214043814e006402180a31eb204bc0e58fd7013a012414081cd01fa140c2ce40a7828604ba051c12f0286006405382310145029e96f80a700863d640978019046e089431187bb001e033c9838bdb0c5e0ae416881390d7e1672067d2df1eb200640538043039608dc110822f1ffe00342ce84991db60ecc1a9409d893a0272053cfd7025d010e7ac812f003229e40a1861b019e0d9c02185390b2e029c173802d0e6a2cc42598f9101a2076a053c0430b2e14e409780cf06ce050c00c8fd514f23d641fe80e9014e055c159860d09a63b920abc4390d861272074ca79025e0bcc7ea80430b2e164429c80cf06ce3d640ab834707a603a496f83ec81d3010c2cb81a6814f010c2cb81da808704bc06783670c36050c17986b71faa29e47ac80190a2e0ae40bc820f207202ac336853f014e010c0ab82e709aa03a2107c12f05e605e40edcf591956069e00c80da82f33b3c29e903918f104be0ed81790d6e04ba0bcc1db0e2e006410781790d2a14e40d39059081e0b6c08981b7049505e600c81db049209340d6817904fd083e12781a783b640e488d8249049a069c0cf81ad0c6e0b6c1078f590e35093e02481db0032048c13785f1035a48cc0bc820b0399076e00c86ce814f0c4427792388147048c22e4019814600642d680a703b6096c28b8f591fae1eec007824f09a214ca127c1db04b6093c3dd800b1fae0d8c05d8ec51eb2029c35a859b0a66227422a920b248a156c77b8f231dca0e1c09a8cf91291093e00c83910b5a076c12d8515049d096e05386b5209a25da0edc0a3014200642d680ad0d6a028c0a185170a2a3d647eb87bb001e0be409684d10d361f740ed424f8a2e08c410ec2370a463f8200cc6b51e3200640568519049e096c0bf40198d6a3bd410e801884ff1c04110827f03ae003c091828284ff072c0e68f3d0462082c17540ff81fe08f2035c06b037d081613f8205117d01ee8ed91d5102e06fc21691ce80d701ac03d407780d601da04dc06b0135060e0358182811b01ac04642e780d60da2169c06b07510956035825483f701ac0fd42cb80d60b2a164c06b08b50b1603582d2823b01ac08e41bb80d606ea025c06b00950ace03582b2856f01ac28342af80d611ea043c06b010d02d603580b482a301ac0a841d380d6074a0dbc06b036d0aa603583a482bb01ac0ae42a180d60df2143c06b210909be035826e850301ac41841e380d6078a13fc06b116d0436035810c84f301ac2df427780d64ad213ac06b10b909c6035921e84bb01ac916425780d645a2122c06b1be5090e0359044845f01ac2fb40ed80d603b210ec06b0835081e035893e840b01ac49241fd80d612c20fac06b0ffd07ce035880683cf01ac41741db80d620ea0e6c06b0ff5072e0358972838f01ac25d41c380d620d20dfc06b168d06d6035887c836301ac89641ab80d607320d1c06b10950616035884c830301ac401417f80d620f20bec06b102105560358878829701ac439414780d6206a09bc06b10e104c60358876825301ac42a412780d621b208ac06b101504260358808820701ac44040ef80d6214a073c06b0ff1037e0358862819b01ac43d401b8696006a03dc2af211e095407f8392801b037c066800101ce0034650920d213e0a12006c07b001a039c06f80cd042e3204631861313ea0a2c63a80e3005a00048c98be906723b34230884081cf037c0668217190208f40738ca10c263ea2073c0cd03aa000406f807b241a464c1e88b87050a141438c83e305763e5449940df819a0e046318213000201ec0068429207221f206dc00d0851033603d81d71eb2002c06684231dca0a12066cf590aaa14f4142407b819a01ec64c80db1902037c109800101ce0e0492e88ca81cf041490040df83f225ec367820681b7085c18983aa80f701ec066cc9918c6168c64f407b80f6036c7eb8c811bf200040668be7109e138c42b846110ca0b7440640db9e7a01ee64c807b075e324a03dc07b193e08f464c8c630b460f9c615837517ce0f6c64b92af0a5e2e74650407b993e326464e80db192600c463180df0b46326c07383dd192e131c96f8213189608cc03d8c5481bf036c6498031193e326411e8c630b46037c073cf95030e03345f3881f0002075a06fc0310f76320464e8c9f01be3284335864b052e3d6400089f881bf4b7c0d88bb101ce4c7206dcc9f1932327411e83831ef611e41f98c630b46271c1198c5481ab0b9c7da40c9904a239c4fe82cd13b102ce231810880bb017406c900d215902be5088f128067388c1f6401980660284053859b0176132c7eb87bb001600644808313046202bc22b8104815f00f40d588b1056e36fa019c001246200cc19540a78286051c050c00104f1027e7fd872c8117052c18a83cd033a022a04dd03908f5000e04a816100061c9c1548534810f215420f8a0c8107004c80f839e80ef105c1c481fd225901be1408ea321a901ae00691d680cb00cc55a913b0462) (ReplayFast.packedGroup 6 0x1a402480c9012606fc8ea83f7239d024e00082331e9a06c2034c00100ca018c1198235020e023c0348f4d083201a4039823d010a10bc1a8824a80e700040db4069800206fc07680ff23a9019611a823300ca000411980431e9a081486940658002010c00c821f19a9018e000823300ca018c0214065800208cc0148235020e019403191f280cb000452d928111ce03bc0fe8f4d135e1eec12c88e103e6092a031cf4d03f9016e7b185ee808f31bc020c041076637f493088e91c3238741da83ad01a6381c05d83d50a7a377c70584db0276131c47640418176002e6908c6f076637f41da80d307c2387423783e307aa337c7058ddf0266177c0598e19090a388414b8aac80030004020800b1f39010600081f90002010402380650085011e00580011eb2041463340418002002c17d82fd09f5002e0008019001616b4177400b8996002c000801918cd002e2a480410d6a3b9420385470016004c301846924ee011c2e3845100b612143dd862480b71eec1764047880e152457e40418d6a3bda019c53d07a20102011c0930185008664780331912008c641805b00c6011c6438069049600840198c890046320c29784c5001a0f846468ff902c64c5c1dd40698046320c0198c8901d2008c641803319120f846468107185215840348c9100e631cc49784871916142c3e940738046320c0198c8907c232340348c9108da15840838c2924c2322c55f90ac80d3008c84f8c8280b70f8c61440478066322401183d5190500ce0198231008d00ce0118c83191e314c20b80330496041c6148f5918c2047c10085a304ca3fa46244033806632340118c8300d2321c02d87ab0db601c41ee8c2880e3058c0108a1a80b7016c0314069808e00cc20b83b9046a0fba02dcc8f006632345848c60808f00cc6468c8f001a19440158c910a5e016c023824b18a605944f187ab0f3201a2023c02b00b6092c119804680b7105c019805b020e0fba02dc00d0046320c1ee805a80d311b427a405b806632346148167191e194420b802b192211b427a879b0dba047c0384047801a324414c8c8f0066323420b8c29023e133a019c02b0046320c47480330496008c6418c8f192214bc20b8c2900420f6c6438c61023e168c957403380460f9c6414023991e018c0198c8d08ee03946148023006632343cf87610f2e0e0c02d8ff9046200340b384f4806701cc0838047190e158401983831852016c0158f6519221d7c3d3878701f1011e1d783d7191100ce03480a9192211c40198c8901ca02a46488c2900e63d943af83d70f4e321c2b0878701e900ce1c180e50152324461480730906105c0238f6500661d8463987af051e03d6244800c81cb041c039404780e63cc422a8383008e0fb2054c11700e501a61c180f4808f0f5c1c1805b00d201cc644802d015204440728047023102a6016805b0056477407280a882330e8c64240a980d2005c22680a902e501ce1c1806302320034039823100b504661258c8303d630a4039c24b190600ac648847d1e061d843af87af0f4e06a411a800c80b7016c031c02b1921016e6148c53190643c46468155049604640aa8c53190630a4878805b0ac6008c2988f65151e3d6c0318fed0eb61d7c09f8ee100e644e412c8095083e1bea0aacc2918a6016c2b18c8308fa3c0c5478fed0eb63b8493d91388233174c22a91dd125e12246398273001904466148c830046318408c80f50222271c62941198b36084c00c821e822330a464180f51eca1d7c3d3802b19223c3407cc231001903d601591dc81d30f5464340998b1e15c203ac04901d2044c07a8099018e1abc8ac80f911ce1f7403a82b70c3601240d580c9018e1abc306821b0cbe036c505840323b6319a07cc5df01d303d402480c70d5e0a7c280907f00ea198c884862f0c621f2417c80f90712085447d864f207e114c07487c7092d03e60638049023103d606386af209a4bb4257409980ea012406380f5013203e4280910901920cf483f80c70a2e18bc31887c905f23f5c2808fe7092e3af447d83891db6042451540f5809203d404cc0c70d5e46d488d92ed0d3e27fc04c40f5818e03d4884850101f312f402540f58a2e18bc31887c90755032606480c70685032635780c717b646c498386350c5e46d4318924507021eec00286cf001e08742eb82b92299031e35785e9019203e4063923f0cd21cbc21b86330a7a00640c689ed0bbe05a2063c0c70bc6185c0888f6f0a9e050c2f482af0bbe03d207cc1550cc217a40248113047a032402480f882ab032425e88bd02ae0cb40aa88db097a03220abc0490bd23e820aac6610701054602491108193054435781570bd2055434f80c902a2055c30c80490bd202620abc5e90bc63e6402540c78bc63e6406341518bd227a432b85e902aa01240a8415580ea0aca0a8ca2f125a044c0cc88e6829b3a9c0c24015802a4bea015c1430055004600881f08297004c0d040b18162010a09cc143175104c63478444825f14a40cb412d8a4a0e12084ca9502a1040e1a782ab055a05da07ec41f01bd03be52e82e513d103a62498203092d03461e284dc819f205c8ed81bf015b15148ea40a7882e49ac0d840a383ea060c16e82cd01dd02860d880db029a0e0c6554043808600642ac404380860c4c050409d9376241c00683331319010e021809d040e)) (q (ReplayFast.packedGroup 6 0x364000842b008e1b3c6bc81cf00720eb405c8e0507ea0a5202ec05b016604141d68e0080b731b461380b318d10106018829d03ad00f6638864b18d900a600f8029004a112a014c001004a441c1188f7514de2784633853d020a15548da911b0052470447340298f9201bc2b883ff09450096000821700d2155200fcc71003e0ecc6ff401f807631c400e80311eb21eec1008213002a441c6f08d7b19c208c409982890072368c131801f07aa034c48280ae803f31c40208da30ac635ec01c81cf19c200743b28e0d1e360ddc70d80d900ba2b6465f83e11209005e0008558802b00a40eb80138002005411a80050192004c1ee83e303260262009c005046a016c2808fef22ba179c03e8015008e03241198029020e004c00b803d0f76448c075827d00c5004e11a823300b611540028643002a011c083801f004a140491f80c90052004c4918065153a3d3c35982f1033606742ee80f1087a42fc1468dc70766317a032c005046a00a411980131246016c22a8643002a011c083801f02a200966ca8de30ac60092031c8c1246e018a00ac001046a0014064805b046600a403e915d0a0248fc7f7801500ca09240429267090a3e441224085800a08d400a83dd010a14f4655408581920b52032c029054500560008005046a016c280923f005245740eb85e70192012411983d900ca02140f781ed042207a44918015249a09540df91d51182070c1938b4c810b140491f8249007a020600081b480d7000406d40659e6645c201ec7bb153900160008085000a0234047807d0152020496f805b08aa08cc0148235020e084c164806525020dac45680b1033e09dc1258021003a029c01e8e671b0636b43cf85630eb601ac7708ac321f20f7c72e40a78002041c053841301b50216002808f015202041198235020e00340428e79014e3a02042c235020e08f496f823300b60204054808f011a0014006801d0426080422a80ad007a36e47218d8d0a62271c0998039074e1d741308e7f0a7a29940828bbd010a2772056c107047a003400e8213040211541ec80a71b1613c40568db31b1239d48b38e72815b36dc298879f1e461d743ad83a704b23b8473e872b1b69029e000853d14ca2ef4067408d80521eec047808125be08d408380ad011a000495d836b033e029a056c001047a00348048133056d02a60408029046a023c05483e507be46b400080d30f7606c484092ba8153020411a91ad011e020496f805b046a041c8e2808da5024aea040c00101020f8c069805b01521394047808c815302041f180d3013e041c1f38ef8813f000415b409980020aba040c00125be016c1198029046a041c04080991e9a06c406d809f0bca084c3f0409f80ca440c0d792090422079421a88c103ee390a04cc08100b61214014823501321eec00081ff03f502660008107013102160009281102e02b48ed40818002020496f8235020e02149408099837e205c8ed8545011e4752042c00107ce016c08384970102091421e843b08720212049c001241e0612042c00107ce00a411a8107011e0f741f18ec103622dfc9848eb31aca0a64743408180024b7c02d8233005208d40838f4d00ca052c3dd821324121f841d087170492091c2938687035a44a42568af70595007e68585631a2e01ac00f8c3680d714c403540258a620094035cf0b0f3d018e6ee8dd30496370c6ea80d71241016e04780010102018c1198029046a041c042823d0126032402d85ef0b86171404c90ff11a601aa04cc001249a06da049c02903ae00040318235020e021411e80810be64a040db408580c600a411a808503ae17cc7c692812379021601481d7000208d4119806300b603240408107010a01ae058806b0d66027a042c23500c603242f785c50b8608cc01481070426234a040c2350466018c054805b0192190c0428047020e17bc2e185c501020f9c04c809307be4bfc18089d5051a345c1818d188103041c0318085015208d406485ef0b86177c04040a980c608cc0148235015202ec0478509217246f40eb92810be502ee05483e7010a08d4083823d08e6378a054c063010a041c2ef902f0101024e0498d968133371c6e584671a21024e6ce84671a15021601481070109016e064805a810b1eec4f088e680d314f46334063811e08d40318069010a024c0628a5e812708d4119806300d20214014806d07ca0f7c0008a5b008e034c2cf84e50a1207f485c80930f764202049c00103fa0fd44968a2f123a05b46f387cb1b290216064880e80d3177c0838f7500c700040148235020e023c96f806300d24a040db823d04260b22034c00100c6041c11a8233011e4b7c03480290132052c0328093036e1a3c042896f0df10266000810703a600141e14063820e08d4119808f25be01a4031866b07ce0f9410d40938002019412481b704220794460824a80d301a4064800100d24c1c0498065049206dc16f82110495024e0008a5b135e096409340698002239c52d806900ca26bc12c8147026e15140d14069800206dc437823c80cb33541088a3080c7023c000823500d201949408233020e018c05892151e9a0472031c001046a105c1198029020e024c08e80990bbe018c083860c813314241ef84110242029493b91a7013214b2049c001046a01a420b866b08be0f7c09081b080d300040318235020e) (ReplayFast.packedGroup 6 0x2ec3dd848b0eca1c5c0138dd10416092c02f80091bb5007651a8f928023002c01881050576417a005c5df002a009c0058231232e457401887bb002202ec0019107003a0e0406d800d047a13c408a80b71842416a00ec0310f7602ec08282d5015e181c02081dd0119002e01380310f76177c05d804508fe002c00a91f101ea000c78e801d020a0b5429d803b13c2007c01b8115052e077c61b83d5017900ee00180a7015a0cdc15f401d800647c42a692ed236a446c00e8037007a497401d80b10516238435b85371a5a41342b883cb0611007678d901b230a0f3c204400b804e00c43dd8021049604d408a801d0bbe011423f80bb002a047c1ea826b0eca002c05b80031e36011e1488ce28017092c0058ddd19a6364c9028b2f00b101160a780270bbe125c1ed8d7500621eec05d91b5223615c403b82490a6e0362020c53b0922015201bc44b003d00be04f82cd010d009e05d8fd7004e0374013909f2236000c4748d0d236a4984845843f005e000481c804101c6042c07090490a1e00dc1ea8415033e3cf4065906b0ae2474410c804700c100de09780ca804f498408280272072427c01b92d10a7a422c04180c7005e000c0878a791fae46d415e850f0f920f1c2b88219046208ac0308189008d00de7eb853d21160414041802f24c2009c05288e9020e42f4022823700f200dc1149040808b041c11881711f7e011201bd09f020a180453c810711d2343493080272072184411b835500f2086402380c5006e23ca023c0b10171010605a9220807f01440298114806b45ec06f8075148200d40ac92bd12ce079c02086a513e228b44b489a50b2e02ac02886ff001900d6020917b124e012452086a501be236c0e08967009a006401f8a3713e225a425e8a2d134a00d403682c705f240fc80b838d1472011c18f833b2072285c0ec820d0e261c3c388874b0dc61cfc3da83b7017e051487185a6808f00344618149008d01b646d80df12ce01349618020808f0ad43e8403f81fa010201ec29707f500461758002801f18d49094003807a0b1c036808b007e279401e8047030a22f4007800313ea0b643be86a91319000e023803d058e2a744fb86a5012e244c045818520d64a0435b819f066e2754315813f00222724001898d1e9a08647e987450dfa04044f4927f209a12dc4f74011808e06143be837123fe2634049826703b2160c1679074801f22f401e82c712a645cc93888bd007a254c8b980fb13ee0b5c30286b7030a0134023825f012e244c045803f13ca0b1c05489d5053618ac09f808f012a26342cb8f4d00220dc418885d71db6078461b800f01a213dc044408f811e441204bc60b0079022e0c281c1117900fe0c28097008e16041fa803d058e022c4ea809911c2244c54e89f705361a9406989c90efa00fa069c62b027e0d2c06982ad054e05d48d040d38c560d2c0b080ff0e8e0a9483a4099830a011c1fa895304be0262047c17b0dbd022e1fa8fd5007f024c04c403d8212040c047804712a6061412f80a918de034c04c80170286022c4ee80fb05e603a44fb803f07ae00f2045c047011e254c0c2825f02061ab40e292471562022c4c6408f82120444086808e8223040c08480470152061408889dd0d5a433483b89e5012a2634108903882230424086c2f716fd01b603688bc82130084081c185009e22f2036c185009e01b44ff802080db2774081808f021201b44c64109830a011c05489dd011e13044fa8075009e040c0e085830eb23f3c36f86e103b23cd43a992751ea23e7c0ce8219063e4aec50a8737026240da081c18512a64b04026802082030bfc3218913053604fc2d540ff837a13fa07dc341019103e610b801681eb005411b40038b06025412c834f0206000a078cbf9064103be4cb805b84b204a2025c04700b60b3402540ed81d6039e12c82a9030a039c166812881cf071c073817d20560602075c997131a0b3445540cd847202b2045c1d9013501b690e8098806f012401b8a7314f2290403682dd13ed00de066841f006d01b602480cd009200dc024806d0d5a29e4520406d809e070404c804914f2290408690770eea1d443a68195012a01b488f854b0de61cfc09e89bb0a06022c0798f4d14da061c8978219063e0c748b08145145208b429640a181f64322000c001014101ee000807a80ef000403b409b8002026a074c00105a50396000825481b7000416440d980020b1206bc0010565021e0008086816b000405a40cf80020422063c00111f5030e00082868177000436740b98002078a059c0010b3102c60008278815f00045f440ad800209da054c00104e1029e000825c811f00040a6408d80020912042c001024501fe00089a280fb00043394071800204e2037c0011689019600088ca80c700040e1405f8002476a02ec0012325016e0008a0c809700044774047800227ca020c001147900e600089b6806f000453840358002012a004c03919ba336402d80f3130201042f5815b02be05942638ac9003a03641bc823119a2074402f8b330eee1dcc38e80090d823ca401a80370b6614742dd4041898e118c00e80d900fe040201cc05b003a03640798047007202cc0b1846300c60174063813502021bac36b80711b32010411881871bce1944498406382c63834297864b1e024c5c6f382311b3100e6704805b003a))) (q (q (ReplayFast.packedGroup 5 0x13e11c80e4809b030c0064049868e0032022c2390165010e11c80b0807f09ec00640398472029a01bc239011900d6295800c80631c5c006402ba0720032013c23900c5009611c808080473d34006401f8fc2003200ec2250019006e111800c802b160c3f9870b1481004603e8328801f003c08a82590b0602541a788f3111a2344352862b027e004412081d9002a1d143a0801b02a6046c2fa82b111920bc41614015862e41cc464826705e21282008c13f0c561c94390872300361d040b7811b062e41cc2fa88c904ce0bc4160400f82560452006c015001e26bc00689a50022252494088ab097e26e200ac00d134a0cdc00a400f801a269400a800f0e6e00344d28015066e00444a4800f06de1a145b089bb00064a0407a82271156241c2a28801005a015c8a2400f801a269400a800f001a26940e489070022252400a8337250226e44558003137605ac4da8adb22890036006801f1155003601c817f083e00940bf801d0fd21f9c455804f0046267c19d8003065e0032011c04f02b200e413081c50c560c947d287510eaa1d3437986e30e7e0dcc05f802303220654048830b00060b7413680a10279009601c817f04c207141ac80750006242c7cf87530f6e1d3c3e0801d0d5a241c20f8025135e154490b4025804a267c1ac80750006242c0bf80391efe26b44838261038a3e7c3aa86fd003a3edc4da814111550096483803902fe09840e2835900ea000c4858f9f0e9a1cfc00e8011129218ac0c58fd9132e099c17a8f07136612dc455401d86b201d44dd4015915600544dd8015003a267c008894913720c141a089970092000c07a8269120e08647e5832720d20c1a00ec011129249e44dd40158c8600444a4801503922384835801c802b06ec4838015003f13044dc401d8022252417892a2802b267c01c86a5002225248358003033a3c5407b89af0d6e00444a482f7096e26cc7c9904d062a3a4c84880eb049500461008011007e2522008c01500220d0419b833f0006252402189bb120e00744dc82e30baa00ac638401d933e000c0088949008622ac17080f7004230dc1799041132e09a462f40158022005c53c80fb013900460bf89490086002401a88ab004a0352005d11b0d6e14dc82685290ae20f2c86083d7092624ec06b40098176009c2ef80310f76002c2458485002a0044976861d0c2e17940018f590f920a7438b856b025a08dc3b2801d0012419c4708337037201c400f804b006e03bc07682cd0512045411f8c7b016e339201bc9e1022a08fc66582891b99007e105830924460452004c0310bbe002c242801500223d6414e861d0c2e17943e4856b003a) (ReplayFast.packedGroup 4 0x2bc118801f00160cdc19e833b00a5002e1098005015e08c400f82d5020a000c004802907a2004c0208609001a0d0406682570016092a006c009000a0a844608027009e092c4528867031e09a41ca93011b49001600280190012021403f80690a59001610b80050042002410983b320e201340048dd51afe08ec6d4823123be0092005c021008e13e2002c005001602ec006400b800a4a0419b906b037203ec8d7800304620754004854d042647fc0058617001e03cc7b48801022620fc84c859304124bcc073804a801f001410991ff25020cdc18f80fb235e000c025800f04b2016c1668114801f2784007400b805e002419b86b7209a0c6c88d91b50bba15c400a880100164bd200ac03d00120e1c3f58d2a800b002401180c9002a001410981d5005603d400d801d00a201ac5a792c70226015200ac023000603d410c80c90062010c0518065005e16e400a403183aa084c07a86051f9a01bc8aa925d0366448c033819d0d2e01c402b8624804700240228231046a084c0ea803f004601d41a28049006201ac9434045846208d410981d513fe18140379155081249748c29123034a0674092869700ae15ac1ce83c90089015e0048687019e4bd2023c0b7008d015603980db047900ee11c803a801b03c40064053847201ea028c09b0019)) (q (ReplayFast.packedGroup 3 0x2c0a18a9d0012000c0008c670e3600e4015400780163f5c004800d001600b4002800700060414142871b22ba3ff47154007801a2a74002800707a202bc004800b067a4394082860901810036002800d0006002408280f90652003c38d8e2b0509003e00282d501f202bc00680f5001600b402083351d99003605d800f001600b40028231001a00d4008800907a203e416a871b0a76004c002803b0e11004e00280368023003c0048c66801f0014082400b8012002c0a1800f00060014082871b070e0a4c142400f8016003600280108017085c001800b00120014082871b085e0a12005c217000a000c00480290426) (ReplayFast.packedGroup 0 0xa005c002800705aa14fc02e8033001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25455 : (runProg 6 (evenMask 217) (s25455,get4 s25455 0) p25455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h68 h76 h82 h86 h88 h90 h100 h102 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4738 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5605,Z970,Z970⟩,⟨Z2006,Z6587,Z2006,Z2006⟩,⟨(R u127 Z3049 127),(R Z7531 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4903,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5966 u68 68),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2168,(R Z6818 u68 68),Z2168,Z2168⟩,⟨(R u63 Z3247 63),(R Z7703 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z481,Z5070,Z481,Z481⟩,⟨Z1452,Z6119,Z1452,Z1452⟩,⟨(R u102 Z2391 102),(R Z7007 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3460⟩,⟨⟨Z719,Z5311,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6370 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z7335,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),(R (R Z5694 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6710 u118 118),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u116 Z3112 116),(R (R Z7566 u88 88) u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4935 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5992 u68 68),Z1341,Z1341⟩,⟨Z2229,(R Z6838 u68 68),Z2229,Z2229⟩,⟨Z3264,Z7755,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z524 15),Z5135,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z6148,Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3538⟩,⟨⟨(R u79 Z745 79),Z5451,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z6412,Z1817,Z1817⟩,⟨Z2874,(R (R Z7409 u88 88) u118 118),Z2874,Z2874⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z5749 u48 48) u112 112),Z1154,Z1154⟩,⟨Z2116,(R Z6741 u68 68),Z2116,Z2116⟩,⟨Z3175,Z7634,Z3175,Z3175⟩⟩,⟨⟨Z377,(R (R Z4977 u76 76) u90 90),Z377,Z377⟩,⟨Z1390,Z6031,Z1390,Z1390⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z6883 u68 68) u118 118),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3324⟩,⟨⟨(R u15 Z622 15),Z5209,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),Z6254,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2632 113),Z7118,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u15 Z763 15),(R Z5509 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6492,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),Z7457,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4852,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,(R (R Z5853 u48 48) u112 112),Z1202,Z1202⟩,⟨Z2142,(R (R Z6794 u68 68) u88 88),Z2142,Z2142⟩,⟨Z3222,(R Z7665 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),(R Z5011 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,Z6071,Z1408,Z1408⟩,⟨Z2345,(R Z6958 u88 88),Z2345,Z2345⟩,Z3395⟩,⟨⟨Z688,Z5253,Z688,Z688⟩,⟨Z1629,Z6310,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z7144,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3637⟩,⟨⟨Z940,(R Z5540 u90 90),Z940,Z940⟩,⟨(R u102 Z1961 102),Z6538,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2990,(R Z7511 u88 88),Z2990,Z2990⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4745 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R (R Z5639 u48 48) u112 112),Z987,Z987⟩,⟨Z2016,Z6607,Z2016,Z2016⟩,⟨(R u127 Z3057 127),(R Z7542 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4908 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1291,(R (R Z5975 u68 68) u88 88),Z1291,Z1291⟩,⟨Z2172,(R Z6822 u68 68),Z2172,Z2172⟩,⟨(R u127 Z3251 127),(R Z7716 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z485,Z5099,Z485,Z485⟩,⟨Z1469,Z6124,Z1469,Z1469⟩,⟨(R Z2397 u112 112),Z7067,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3498⟩,⟨⟨Z723,(R Z5424 u90 90),Z723,Z723⟩,⟨(R u102 Z1756 102),(R Z6375 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2837 127),Z7343,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4773,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 Z1058 86),(R (R Z5704 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6719 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3127 63),Z7578,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4959 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1349,(R Z6002 u68 68),Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R Z6847 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3269 63),(R Z7768 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5145,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z6165,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z7097,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3546⟩,⟨⟨(R u79 Z749 79),Z5462,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6448,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2884 u52 52),Z7424,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3814⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4818 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1177 u88 88),Z5822,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,(R Z6767 u68 68),Z2128,Z2128⟩,⟨Z3191,Z7642,Z3191,Z3191⟩⟩,⟨⟨Z394,(R (R (R Z4987 u48 48) u76 76) u112 112),Z394,Z394⟩,⟨Z1395,(R Z6045 u88 88),Z1395,Z1395⟩,⟨Z2303,Z6894,Z2303,Z2303⟩,Z3328⟩,⟨⟨(R u79 Z647 79),(R (R Z5218 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6266,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2678 116),Z7124,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3601⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z6500,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),(R Z7494 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R (R Z5863 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2146,(R (R Z6798 u68 68) u88 88),Z2146,Z2146⟩,⟨(R Z3227 u118 118),Z7672,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5040 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z6094 u118 118),Z1412,Z1412⟩,⟨Z2355,Z6971,Z2355,Z2355⟩,Z3412⟩,⟨⟨Z692,Z5265,Z692,Z692⟩,⟨Z1645,Z6335,Z1645,Z1645⟩,⟨(R u113 Z2739 113),Z7159,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩,⟨⟨Z950,(R (R (R Z5568 u48 48) u90 90) u112 112),Z950,Z950⟩,⟨(R (R u102 Z1971 102) u118 118),Z6546,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3003,(R Z7515 u88 88),Z3003,Z3003⟩,(R (R Z4355 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4750 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z998 82),(R (R Z5649 u48 48) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2027,Z6631,Z2027,Z2027⟩,⟨Z3071,(R Z7548 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),(R Z4920 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z5982 u68 68),Z1298,Z1298⟩,⟨Z2182,(R Z6828 u68 68),Z2182,Z2182⟩,⟨(R u127 Z3255 127),Z7734,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5108 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1480,Z6130,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7082 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3510⟩,⟨⟨(R u15 Z732 15),(R Z5430 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z6394 u88 88) u118 118),Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R Z7360 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4783,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5735,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2105,(R Z6727 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3152 127),(R Z7595 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z356,(R Z4965 u76 76),Z356,Z356⟩,⟨Z1361,(R Z6008 u68 68),Z1361,Z1361⟩,⟨(R u44 Z2245 44),(R Z6855 u68 68),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3292 127),(R Z7828 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z577,Z5177,Z577,Z577⟩,⟨Z1516,Z6234,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z7107,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3563⟩,⟨⟨(R u79 Z753 79),Z5491,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1831 36),Z6460,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7433,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4825 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1188,(R (R Z5833 u48 48) u112 112),Z1188,Z1188⟩,⟨Z2134,(R (R Z6779 u68 68) u88 88),Z2134,Z2134⟩,⟨Z3197,(R Z7650 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1399,Z6054,Z1399,Z1399⟩,⟨Z2327,(R Z6932 u88 88),Z2327,Z2327⟩,Z3357⟩,⟨⟨(R u79 Z658 79),(R Z5228 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6290,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),Z7130,(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5521 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z6510,Z1911,Z1911⟩,⟨Z2961,(R Z7500 u88 88),Z2961,Z2961⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4888,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1259,(R (R Z5870 u48 48) u112 112),Z1259,Z1259⟩,⟨(R u44 Z2150 44),(R (R Z6805 u68 68) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3233 63),(R Z7687 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R (R (R Z5052 u48 48) u76 76) u112 112),Z455,Z455⟩,⟨Z1425,Z6106,Z1425,Z1425⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6980 u118 118),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3420⟩,⟨⟨Z703,(R (R Z5294 u48 48) u112 112),Z703,Z703⟩,⟨(R Z1657 u88 88),(R Z6352 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2750 u118 118),(R Z7172 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3665⟩,⟨⟨Z960,(R (R (R Z5577 u48 48) u90 90) u112 112),Z960,Z960⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6562 u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z7521 u88 88),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4757,Z35,Z35⟩,⟨Z1023,Z5660,Z1023,Z1023⟩,⟨(R u36 Z2036 36),Z6659,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3101,(R (R Z7555 u88 88) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4926 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1307,(R Z5987 u68 68),Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R Z6832 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3259 127),Z7748,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5116,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1496,Z6136,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z7087 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3521⟩,⟨⟨(R u15 Z741 15),Z5440,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),Z6406,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R Z7403 u88 88),Z2855,Z2855⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4802,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5743 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2110,(R Z6736 u68 68),Z2110,Z2110⟩,⟨(R u127 Z3163 127),Z7617,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z366,(R (R Z4972 u76 76) u90 90),Z366,Z366⟩,⟨Z1375,(R (R Z6023 u68 68) u118 118),Z1375,Z1375⟩,⟨(R u44 Z2252 44),(R Z6868 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z582,(R (R Z5188 u48 48) u112 112),Z582,Z582⟩,⟨Z1530,Z6246,Z1530,Z1530⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7112,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3578⟩,⟨⟨Z758,(R (R Z5504 u48 48) u112 112),Z758,Z758⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z7437,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4836,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1192,Z5846,Z1192,Z1192⟩,⟨(R u44 Z2138 44),(R Z6786 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3213,(R Z7658 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R Z5007 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z6060,Z1404,Z1404⟩,⟨Z2340,(R Z6951 u88 88),Z2340,Z2340⟩,Z3376⟩,⟨⟨Z671,Z5240,Z671,Z671⟩,⟨Z1606,Z6300,Z1606,Z1606⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z7136,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,Z3620⟩,⟨⟨Z917,(R Z5535 u90 90),Z917,Z917⟩,⟨(R u102 Z1954 102),Z6530,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2984,(R Z7505 u88 88),Z2984,Z2984⟩,Z3880⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z4899 u48 48) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1277,(R Z5954 u68 68),Z1277,Z1277⟩,⟨Z2154,(R Z6809 u68 68),Z2154,Z2154⟩,⟨(R u63 Z3238 63),(R Z7695 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,(R Z5059 u90 90),Z472,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6114 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2380,Z6991,Z2380,Z2380⟩,Z3454⟩,⟨⟨Z710,(R (R Z5303 u48 48) u112 112),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6360 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7316 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3680⟩,⟨⟨(R Z965 u81 81),(R Z5585 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1998,Z6568,Z1998,Z1998⟩,⟨(R u63 Z3031 63),(R Z7525 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4739 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z975,Z5606,Z975,Z975⟩,⟨Z2009,Z6588,Z2009,Z2009⟩,⟨(R u127 Z3050 127),(R Z7532 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4904 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5968 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2169,(R Z6819 u68 68),Z2169,Z2169⟩,⟨(R u127 Z3248 127),Z7704,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z482,(R Z5088 u90 90),Z482,Z482⟩,⟨Z1464,Z6120,Z1464,Z1464⟩,⟨(R u102 Z2392 102),Z7021,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3462⟩,⟨⟨Z720,(R Z5418 u90 90),Z720,Z720⟩,⟨Z1712,(R Z6371 u88 88),Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z7336,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),(R (R Z5698 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2059 102),(R Z6711 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z3115 116),Z7567,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4952 u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5995 u68 68),Z1343,Z1343⟩,⟨Z2235,(R Z6839 u68 68),Z2235,Z2235⟩,⟨(R u63 Z3265 63),Z7758,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5137,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z6155,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z7094 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩,⟨⟨(R u79 Z746 79),Z5457,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1819 36),Z6416,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2875,(R Z7410 u88 88),Z2875,Z2875⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4812,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5750,Z1167,Z1167⟩,⟨Z2119,(R Z6744 u68 68),Z2119,Z2119⟩,⟨Z3177,Z7636,Z3177,Z3177⟩⟩,⟨⟨Z378,(R (R Z4978 u76 76) u90 90),Z378,Z378⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z6887 u88 88),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,Z3325⟩,⟨⟨(R u15 Z630 15),Z5210,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),Z6255,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2633 113),Z7120,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R u15 Z764 15),(R Z5510 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z6494,Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R Z7489 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4855 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1203 u22 22),(R (R Z5857 u48 48) u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,(R (R Z6795 u68 68) u88 88),Z2143,Z2143⟩,⟨(R Z3224 u118 118),Z7666,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z6075,Z1409,Z1409⟩,⟨Z2347,Z6959,Z2347,Z2347⟩,Z3397⟩,⟨⟨Z689,(R (R Z5254 u48 48) u112 112),Z689,Z689⟩,⟨Z1630,Z6311,Z1630,Z1630⟩,⟨(R u49 Z2707 49),Z7151,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩,⟨⟨Z941,(R Z5541 u90 90),Z941,Z941⟩,⟨(R u102 Z1963 102),Z6539,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2992,(R Z7512 u88 88),Z2992,Z2992⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z991 u18 18),(R (R Z5643 u48 48) u112 112),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2022,Z6615,Z2022,Z2022⟩,⟨(R u127 Z3061 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4910 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1292,(R (R Z5976 u68 68) u88 88),Z1292,Z1292⟩,⟨Z2179,(R Z6823 u68 68),Z2179,Z2179⟩,⟨(R u127 Z3252 127),Z7717,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z492,Z5101,Z492,Z492⟩,⟨Z1470,Z6126,Z1470,Z1470⟩,⟨Z2401,(R Z7068 u88 88),Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u15 Z728 15),(R Z5425 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6378 u88 88),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u127 Z2840 127),Z7344,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4777,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1059 86),Z5706,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,(R Z6720 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7587,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1350,(R Z6003 u68 68),Z1350,Z1350⟩,⟨(R Z2240 u108 108),(R Z6849 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3271 63),Z7778,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5168 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6166,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z7100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553⟩,⟨⟨(R u79 Z750 79),Z5463,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1825 36),Z6450,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2885 u52 52),Z7425,(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3816⟩⟩,⟨⟨⟨Z146,(R Z4819 u90 90),Z146,Z146⟩,⟨(R Z1179 u88 88),(R (R Z5824 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R Z6768 u68 68),Z2130,Z2130⟩,⟨Z3194,Z7643,Z3194,Z3194⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4988 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1396,(R Z6046 u88 88),Z1396,Z1396⟩,⟨Z2304,Z6897,Z2304,Z2304⟩,Z3351⟩,⟨⟨(R u79 Z648 79),Z5219,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6267,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2680 116),(R Z7126 u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3613⟩,⟨⟨(R u79 Z792 79),(R Z5518 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z6502,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R Z7495 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨Z244,(R (R Z4879 u48 48) u112 112),Z244,Z244⟩,⟨Z1238,(R (R Z5864 u48 48) u112 112),Z1238,Z1238⟩,⟨(R u44 Z2147 44),(R (R Z6799 u68 68) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3228 u118 118),Z7677,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R Z6095 u118 118),Z1413,Z1413⟩,⟨Z2358,Z6973,Z2358,Z2358⟩,Z3415⟩,⟨⟨Z694,Z5266,Z694,Z694⟩,⟨(R Z1653 u88 88),(R Z6342 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),Z7162,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨Z951,(R Z5569 u90 90),Z951,Z951⟩,⟨(R u102 Z1972 102),Z6547,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z3012 u114 114),(R Z7516 u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩,(R Z4419 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u82 Z1000 82) 116),Z5650,(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z2028,Z6639,Z2028,Z2028⟩,⟨(R u44 Z3087 44),(R (R Z7550 u88 88) u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4922 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R Z5983 u68 68),Z1300,Z1300⟩,⟨(R Z2183 u108 108),(R Z6829 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7739 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5111 u48 48) u90 90) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1491,Z6131,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7083 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3514⟩,⟨⟨(R u15 Z734 15),Z5431,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R Z6398 u88 88),Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R Z7399 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3743⟩⟩,⟨⟨⟨Z88,(R Z4799 u90 90),Z88,Z88⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5736,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2107,(R (R Z6729 u68 68) u118 118),Z2107,Z2107⟩,⟨(R u127 Z3153 127),Z7596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z359,(R (R Z4966 u76 76) u90 90),Z359,Z359⟩,⟨Z1364,(R Z6015 u68 68),Z1364,Z1364⟩,⟨(R u44 Z2246 44),(R Z6863 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3294 127),Z7829,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z579,(R (R Z5179 u48 48) u112 112),Z579,Z579⟩,⟨Z1519,(R Z6238 u88 88),Z1519,Z1519⟩,⟨(R u49 Z2549 49),Z7108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u79 Z754 79),(R (R Z5495 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6463,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2912,Z7434,Z2912,Z2912⟩,Z3827⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4827,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1189,(R (R Z5834 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2135,(R Z6781 u68 68),Z2135,Z2135⟩,⟨Z3200,Z7651,Z3200,Z3200⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z5001 u76 76),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1400,Z6056,Z1400,Z1400⟩,⟨Z2328,(R Z6947 u88 88),Z2328,Z2328⟩,Z3372⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6292,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R Z2695 u114 114) 116),Z7131,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5525 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z6519,Z1923,Z1923⟩,⟨Z2965,(R Z7501 u88 88),Z2965,Z2965⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4890 u48 48) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1260,(R (R Z5871 u48 48) u112 112),Z1260,Z1260⟩,⟨(R u44 Z2151 44),(R Z6806 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3234 63),Z7688,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R (R (R Z5053 u48 48) u76 76) u112 112),Z459,Z459⟩,⟨Z1427,Z6108,Z1427,Z1427⟩,⟨(R (R Z2372 u38 38) u48 48),Z6981,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3434⟩,⟨⟨Z704,Z5295,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,(R Z7309 u88 88),Z2755,Z2755⟩,Z3666⟩,⟨⟨Z961,(R (R (R Z5581 u48 48) u90 90) u112 112),Z961,Z961⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6563 u118 118),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z7522 u88 88),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,(R (R Z4680 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),Z5662,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u36 Z2037 36),(R Z6667 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u116 Z3106 116),(R Z7556 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4930 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1309 u18 18),(R Z5988 u68 68),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2187,(R Z6833 u68 68),Z2187,Z2187⟩,⟨(R u127 Z3260 127),Z7750,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,Z5126,Z512,Z512⟩,⟨Z1497,Z6139,Z1497,Z1497⟩,⟨(R u49 Z2513 49),(R Z7088 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3524⟩,⟨⟨(R u79 Z742 79),Z5441,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),Z6408,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,(R Z7404 u88 88),Z2859,Z2859⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4806,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1130,Z5744,Z1130,Z1130⟩,⟨Z2112,(R Z6737 u68 68),Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z7629,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z369,(R (R Z4973 u76 76) u90 90),Z369,Z369⟩,⟨Z1382,(R Z6027 u68 68),Z1382,Z1382⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z6872 u68 68) u118 118),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u44 Z585 44),(R (R Z5189 u48 48) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u86 Z1534 86),Z6248,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7114,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3579⟩,⟨⟨(R u15 Z759 15),(R (R Z5505 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z6486 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2929 49),Z7446,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4838,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1199,(R (R Z5847 u48 48) u112 112),Z1199,Z1199⟩,⟨(R u44 Z2139 44),(R Z6789 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3215,Z7659,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,Z6062,Z1405,Z1405⟩,⟨Z2342,(R Z6952 u88 88),Z2342,Z2342⟩,Z3378⟩,⟨⟨Z678,(R (R Z5243 u48 48) u112 112),Z678,Z678⟩,⟨Z1617,Z6302,Z1617,Z1617⟩,⟨Z2700,Z7138,Z2700,Z2700⟩,Z3632⟩,⟨⟨Z922,(R Z5536 u90 90),Z922,Z922⟩,⟨(R u102 Z1955 102),Z6532,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2986,(R Z7506 u88 88),Z2986,Z2986⟩,Z3881⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z4900 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1280,(R Z5955 u68 68),Z1280,Z1280⟩,⟨Z2155,(R Z6814 u68 68),Z2155,Z2155⟩,⟨(R u63 Z3239 63),Z7696,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z473,Z5062,Z473,Z473⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6115 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u102 Z2382 102),Z6994,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3455⟩,⟨⟨Z715,(R (R Z5307 u48 48) u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6362 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7319 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R Z966 u81 81),Z5587,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2001,Z6574,Z2001,Z2001⟩,⟨(R u63 Z3036 63),(R Z7527 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4740 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R (R Z5628 u48 48) u112 112),Z976,Z976⟩,⟨Z2010,Z6600,Z2010,Z2010⟩,⟨(R u127 Z3051 127),(R Z7535 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4906 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1287 u81 81),(R Z5972 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2170,(R Z6820 u68 68),Z2170,Z2170⟩,⟨(R u127 Z3249 127),Z7712,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z483,Z5091,Z483,Z483⟩,⟨Z1465,Z6122,Z1465,Z1465⟩,⟨Z2393,(R Z7032 u118 118),Z2393,Z2393⟩,Z3463⟩,⟨⟨Z721,(R Z5419 u90 90),Z721,Z721⟩,⟨(R u36 Z1726 36),(R Z6373 u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2826 63),Z7339,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4770 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),(R (R Z5702 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2060 102),(R Z6713 u68 68),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3120 u108 108),Z7568,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4953 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,(R Z5996 u68 68),Z1344,Z1344⟩,⟨(R Z2236 u108 108),(R Z6841 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7764 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5141,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z6162 u118 118),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z7095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩,⟨⟨(R u79 Z747 79),(R (R Z5460 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6423,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2880 u52 52),Z7411,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4813 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5751,Z1168,Z1168⟩,⟨Z2121,(R (R Z6746 u68 68) u118 118),Z2121,Z2121⟩,⟨Z3185,Z7639,Z3185,Z3185⟩⟩,⟨⟨Z379,(R Z4980 u76 76),Z379,Z379⟩,⟨Z1393,Z6038,Z1393,Z1393⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R u15 Z634 15),Z5211,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),Z6256,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2634 113),Z7121,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R u15 Z766 15),(R Z5514 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1899 102),Z6495,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R Z7490 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1205 u22 22),(R (R Z5858 u48 48) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2144,(R (R Z6796 u68 68) u88 88),Z2144,Z2144⟩,⟨(R Z3225 u118 118),Z7669,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5036 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z6079,Z1410,Z1410⟩,⟨Z2348,Z6967,Z2348,Z2348⟩,Z3399⟩,⟨⟨Z690,Z5261,Z690,Z690⟩,⟨Z1631,Z6323,Z1631,Z1631⟩,⟨(R u49 Z2719 49),Z7154,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z948,(R (R (R Z5562 u48 48) u90 90) u112 112),Z948,Z948⟩,⟨(R u102 Z1965 102),Z6543,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2994,(R Z7513 u88 88),Z2994,Z2994⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4748 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z995 u52 52),(R (R Z5647 u48 48) u112 112),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2024,(R Z6623 u118 118),Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R Z7545 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1294,(R Z5978 u68 68),Z1294,Z1294⟩,⟨Z2180,(R Z6825 u68 68),Z2180,Z2180⟩,⟨(R u127 Z3253 127),(R Z7728 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z503,(R Z5102 u90 90),Z503,Z503⟩,⟨Z1471,Z6127,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7070,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3506⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R Z6386 u88 88),Z1765,Z1765⟩,⟨(R u127 Z2841 127),Z7346,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4780 u48 48) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1064,(R (R Z5728 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2084,(R Z6721 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3140 63),Z7588,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4963 u76 76),Z349,Z349⟩,⟨Z1351,(R Z6004 u68 68),Z1351,Z1351⟩,⟨Z2241,(R Z6852 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3273 63),Z7781,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5174 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,Z6167,Z1512,Z1512⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7103,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3557⟩,⟨⟨(R u79 Z751 79),(R (R Z5484 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6452,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u116 Z2891 116),Z7427,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3817⟩⟩,⟨⟨⟨Z158,(R (R (R Z4822 u48 48) u90 90) u112 112),Z158,Z158⟩,⟨(R Z1180 u88 88),(R (R Z5828 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R Z6769 u68 68),Z2131,Z2131⟩,⟨Z3195,Z7645,Z3195,Z3195⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4989 u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨Z2318,(R Z6899 u118 118),Z2318,Z2318⟩,Z3352⟩,⟨⟨(R u79 Z656 79),(R Z5222 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6278,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2682 116),Z7127,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3614⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5519 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1906 102),Z6503,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R Z7497 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z4885 u48 48) u112 112),Z247,Z247⟩,⟨Z1241,(R (R Z5865 u48 48) u112 112),Z1241,Z1241⟩,⟨(R u44 Z2148 44),(R (R Z6802 u68 68) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3229 u118 118),(R Z7683 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,Z6098,Z1414,Z1414⟩,⟨Z2367,Z6975,Z2367,Z2367⟩,Z3417⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨(R Z1654 u88 88),Z6346,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2744 113),(R Z7168 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3658⟩,⟨⟨Z952,(R Z5571 u90 90),Z952,Z952⟩,⟨(R (R u102 Z1973 102) u118 118),Z6548,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7518 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R (R Z4636 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4754 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1005 116),Z5656,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2029,(R Z6647 u118 118),Z2029,Z2029⟩,⟨(R Z3093 u52 52),(R Z7551 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4923 u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R Z5984 u68 68),Z1301,Z1301⟩,⟨(R Z2184 u108 108),(R Z6830 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3257 127),Z7740,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5112 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1494,Z6132,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7084 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z735 15),Z5432,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R Z6399 u88 88),Z1809,Z1809⟩,⟨(R u127 Z2850 127),(R Z7400 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5737,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2108,(R Z6733 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3154 127),Z7604,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,(R (R Z4967 u76 76) u90 90),Z364,Z364⟩,⟨Z1369,(R Z6016 u68 68),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6865 u68 68),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3295 127),(R Z7832 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5183 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1526 u22 22),Z6242,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2609 49),Z7110,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3572⟩,⟨⟨(R u79 Z755 79),(R (R Z5499 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6467,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2920 49),Z7435,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩⟩,⟨⟨⟨Z162,(R (R Z4834 u48 48) u112 112),Z162,Z162⟩,⟨Z1190,(R (R Z5839 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2136,(R Z6782 u68 68),Z2136,Z2136⟩,⟨Z3209,Z7653,Z3209,Z3209⟩⟩,⟨⟨Z406,(R Z5004 u76 76),Z406,Z406⟩,⟨Z1401,Z6058,Z1401,Z1401⟩,⟨Z2329,(R Z6948 u88 88),Z2329,Z2329⟩,Z3373⟩,⟨⟨(R u79 Z660 79),(R Z5232 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z7133,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,Z3618⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1951 102),(R Z6526 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2978,(R Z7502 u88 88),Z2978,Z2978⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4894 u48 48) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,Z5883,Z1273,Z1273⟩,⟨(R u44 Z2152 44),(R Z6807 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3235 63),Z7689,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z462,(R Z5054 u76 76),Z462,Z462⟩,⟨Z1429,Z6110,Z1429,Z1429⟩,⟨(R (R Z2374 u38 38) u48 48),Z6985,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3451⟩,⟨⟨Z708,Z5297,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,(R Z7310 u88 88),Z2764,Z2764⟩,Z3668⟩,⟨⟨Z962,(R (R (R Z5582 u48 48) u90 90) u112 112),Z962,Z962⟩,⟨Z1977,Z6566,Z1977,Z1977⟩,⟨Z3018,(R Z7523 u88 88),Z3018,Z3018⟩,(R (R Z4696 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5689 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,Z6672,Z2040,Z2040⟩,⟨(R u116 Z3108 116),(R (R Z7562 u88 88) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1310 u18 18),(R Z5990 u68 68),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2188 u108 108),(R Z6835 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7752 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5131,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z6143,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z7089 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3525⟩,⟨⟨(R u79 Z743 79),Z5443,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),Z6410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2863,(R Z7405 u88 88),Z2863,Z2863⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4809 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5747 u48 48) u112 112),Z1142,Z1142⟩,⟨Z2113,(R Z6738 u68 68),Z2113,Z2113⟩,⟨(R u127 Z3165 127),(R Z7632 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z372,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z372,Z372⟩,⟨Z1388,(R Z6028 u68 68),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6879 u68 68) u118 118),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3317⟩,⟨⟨Z586,Z5191,Z586,Z586⟩,⟨(R u86 Z1535 86),Z6250,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7116 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3581⟩,⟨⟨(R u15 Z760 15),Z5506,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z6488 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7451 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4845 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1200,(R (R Z5848 u48 48) u112 112),Z1200,Z1200⟩,⟨(R u44 Z2140 44),(R (R Z6791 u68 68) u118 118),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3216,Z7660,Z3216,Z3216⟩⟩,⟨⟨Z429,(R Z5009 u76 76),Z429,Z429⟩,⟨Z1406,Z6063,Z1406,Z1406⟩,⟨Z2343,(R Z6955 u88 88),Z2343,Z2343⟩,Z3380⟩,⟨⟨Z682,Z5247,Z682,Z682⟩,⟨Z1627,Z6304,Z1627,Z1627⟩,⟨(R u49 Z2701 49),Z7141,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3633⟩,⟨⟨Z935,(R (R (R Z5538 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨(R u102 Z1957 102),Z6535,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2987,(R Z7508 u88 88),Z2987,Z2987⟩,Z3882⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z4901,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5959 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2156,(R (R Z6816 u68 68) u118 118),Z2156,Z2156⟩,⟨(R u63 Z3242 63),Z7697,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z475,Z5066,Z475,Z475⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6116 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u102 Z2383 102),(R Z6999 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3456⟩,⟨⟨Z716,(R (R Z5308 u48 48) u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6363 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7331,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R Z967 u81 81),Z5601,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2002,Z6575,Z2002,Z2002⟩,⟨(R u63 Z3037 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4744 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R (R Z5634 u48 48) u112 112),Z978,Z978⟩,⟨Z2015,Z6603,Z2015,Z2015⟩,⟨(R u127 Z3056 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4907 u76 76) u90 90),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1289,(R (R Z5974 u68 68) u88 88),Z1289,Z1289⟩,⟨Z2171,(R Z6821 u68 68),Z2171,Z2171⟩,⟨(R u127 Z3250 127),Z7714,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z484,(R (R Z5098 u48 48) u112 112),Z484,Z484⟩,⟨Z1468,Z6123,Z1468,Z1468⟩,⟨(R u102 Z2394 102),Z7033,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3465⟩,⟨⟨Z722,(R Z5420 u90 90),Z722,Z722⟩,⟨(R Z1737 u38 38),(R Z6374 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7341 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1057 86),(R (R Z5703 u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2072 102),(R (R Z6717 u68 68) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3124,Z7577,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R Z4955 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1345,(R Z5999 u68 68),Z1345,Z1345⟩,⟨(R Z2237 u108 108),(R (R Z6846 u68 68) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3268 63),Z7765,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5144 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R Z6163 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z7096,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3543⟩,⟨⟨(R u79 Z748 79),Z5461,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),(R Z6442 u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2882 u52 52),Z7422,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4815 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R (R Z5819 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,(R Z6747 u68 68),Z2125,Z2125⟩,⟨Z3186,(R Z7641 u118 118),Z3186,Z3186⟩⟩,⟨⟨Z383,(R Z4984 u76 76),Z383,Z383⟩,⟨Z1394,Z6042,Z1394,Z1394⟩,⟨Z2300,Z6890,Z2300,Z2300⟩,Z3327⟩,⟨⟨(R u79 Z645 79),Z5215,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z6262,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z7122,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩,⟨⟨(R u79 Z786 79),(R Z5515 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z6496,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R Z7491 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4857,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5859 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2145,(R (R Z6797 u68 68) u88 88),Z2145,Z2145⟩,⟨Z3226,(R Z7671 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6087,Z1411,Z1411⟩,⟨Z2354,Z6970,Z2354,Z2354⟩,Z3403⟩,⟨⟨Z691,(R (R Z5264 u48 48) u112 112),Z691,Z691⟩,⟨Z1644,Z6326,Z1644,Z1644⟩,⟨(R u113 Z2738 113),Z7157,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩,⟨⟨Z949,(R Z5566 u90 90),Z949,Z949⟩,⟨(R u102 Z1968 102),Z6544,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2997,(R Z7514 u88 88),Z2997,Z2997⟩,(R (R Z4353 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4749 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u18 18) u52 52),(R (R Z5648 u48 48) u112 112),(R (R Z996 u18 18) u52 52),(R (R Z996 u18 18) u52 52)⟩,⟨Z2025,Z6627,Z2025,Z2025⟩,⟨(R u127 Z3063 127),(R Z7546 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4918 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1295,(R Z5980 u68 68),Z1295,Z1295⟩,⟨Z2181,(R (R Z6827 u68 68) u118 118),Z2181,Z2181⟩,⟨(R u127 Z3254 127),Z7733,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5104 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,Z6128,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7081,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3508⟩,⟨⟨(R u15 Z731 15),(R Z5428 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),(R Z6387 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2846 127),Z7355,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4781,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),(R (R Z5734 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2104,(R Z6723 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3151 127),Z7590,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R Z4964 u76 76),Z353,Z353⟩,⟨Z1356,(R Z6007 u68 68),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6854 u68 68) u118 118),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3291 127),(R Z7792 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5175,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1513,Z6168,Z1513,Z1513⟩,⟨(R u49 Z2546 49),Z7106,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3560⟩,⟨⟨(R u79 Z752 79),(R (R Z5490 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6454,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u116 Z2902 116),Z7430,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4823 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1187,(R (R Z5832 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2133,(R (R Z6777 u68 68) u118 118),Z2133,Z2133⟩,⟨Z3196,Z7646,Z3196,Z3196⟩⟩,⟨⟨(R Z403 u88 88),(R Z4991 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,Z6052,Z1398,Z1398⟩,⟨Z2326,Z6900,Z2326,Z2326⟩,Z3353⟩,⟨⟨(R u79 Z657 79),(R Z5224 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2691 116),Z7128,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1907 102),Z6507,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2958 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4886,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1256,(R (R Z5869 u48 48) u112 112),Z1256,Z1256⟩,⟨(R u44 Z2149 44),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3232 63),Z7684,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1418,Z6099,Z1418,Z1418⟩,⟨(R (R Z2369 u38 38) u48 48),Z6978,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3418⟩,⟨⟨Z702,(R (R Z5288 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1656 u88 88),(R Z6350 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2745 113),Z7169,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩,⟨⟨Z953,(R (R (R Z5573 u48 48) u90 90) u112 112),Z953,Z953⟩,⟨(R (R u102 Z1974 102) u118 118),Z6555,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7520 u88 88) u118 118),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R (R Z4657 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4756,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u116 (R u82 Z1011 82) 116),(R (R Z5659 u48 48) u112 112),(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2030,Z6651,Z2030,Z2030⟩,⟨(R u116 Z3099 116),(R Z7553 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4924 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R Z5986 u68 68),Z1304,Z1304⟩,⟨(R Z2185 u108 108),(R Z6831 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3258 127),Z7741,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z5114 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1495,Z6135,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3519⟩,⟨⟨(R u15 Z739 15),(R (R Z5439 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1811,Z6402,Z1811,Z1811⟩,⟨(R u127 Z2852 127),(R Z7401 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4801,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5739 u48 48) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2109,(R (R Z6734 u68 68) u88 88),Z2109,Z2109⟩,⟨(R u127 Z3162 127),Z7611,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z365,(R (R Z4968 u76 76) u90 90),Z365,Z365⟩,⟨Z1371,(R (R Z6022 u68 68) u118 118),Z1371,Z1371⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6867 u68 68) u118 118),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3297 127),Z7839,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5187 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u86 Z1528 86),Z6244,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),Z7111,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨(R u79 Z757 79),(R (R Z5503 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u36 Z1841 36) u52 52),Z6468,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u49 Z2921 49),Z7436,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩⟩,⟨⟨⟨Z194,Z4835,Z194,Z194⟩,⟨Z1191,(R (R Z5843 u48 48) u112 112),Z1191,Z1191⟩,⟨(R u44 Z2137 44),(R Z6783 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3210,Z7656,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R Z5005 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,Z6059,Z1402,Z1402⟩,⟨Z2338,(R Z6949 u88 88),Z2338,Z2338⟩,Z3375⟩,⟨⟨Z669,Z5236,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6298,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),(R Z7135 u118 118),(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,Z3619⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5531 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R u102 Z1952 102),(R Z6527 u118 118),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2981,(R Z7504 u88 88),Z2981,Z2981⟩,Z3879⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z4898 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1274,(R Z5899 u88 88),Z1274,Z1274⟩,⟨Z2153,(R Z6808 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3237 63),Z7690,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z471,Z5058,Z471,Z471⟩,⟨Z1438,Z6112,Z1438,Z1438⟩,⟨(R u102 Z2379 102),(R Z6990 u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3452⟩,⟨⟨Z709,(R (R Z5299 u48 48) u112 112),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6358 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7313 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3670⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5583 u48 48) u90 90) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1990,Z6567,Z1990,Z1990⟩,⟨(R u63 Z3025 63),(R Z7524 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4716 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5692,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2049 36),(R Z6695 u118 118),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3110,(R Z7563 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z334 79),(R Z4934 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1314 u18 18),(R Z5991 u68 68),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2191 44),(R (R Z6837 u68 68) u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3263 127),Z7753,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5134 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,Z6147,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z7091 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536⟩,⟨⟨(R u79 Z744 79),(R (R Z5450 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),Z6411,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2873,(R Z7407 u88 88),Z2873,Z2873⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R (R Z5748 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2115,(R Z6739 u68 68),Z2115,Z2115⟩,⟨(R u127 Z3166 127),Z7633,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z376,(R (R Z4976 u76 76) u90 90),Z376,Z376⟩,⟨Z1389,Z6030,Z1389,Z1389⟩,⟨(R u44 Z2258 44),(R Z6880 u68 68),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3321⟩,⟨⟨(R u15 Z621 15),(R Z5208 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1540 86),Z6252,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7117,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3589⟩,⟨⟨(R u15 Z761 15),Z5507,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),Z6490,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z7454,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4846,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,(R (R Z5849 u48 48) u112 112),Z1201,Z1201⟩,⟨Z2141,(R (R Z6793 u68 68) u88 88),Z2141,Z2141⟩,⟨Z3219,Z7663,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z434 65),(R Z5010 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z6067,Z1407,Z1407⟩,⟨Z2344,(R (R Z6957 u88 88) u118 118),Z2344,Z2344⟩,Z3392⟩,⟨⟨Z684,Z5251,Z684,Z684⟩,⟨Z1628,Z6306,Z1628,Z1628⟩,⟨(R u49 Z2705 49),(R Z7143 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3635⟩,⟨⟨Z938,(R Z5539 u90 90),Z938,Z938⟩,⟨(R u102 Z1959 102),Z6536,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2989,(R (R Z7510 u88 88) u118 118),Z2989,Z2989⟩,Z3884⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4902,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5960 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2167,(R Z6817 u68 68),Z2167,Z2167⟩,⟨(R u63 Z3244 63),Z7698,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z478,(R (R Z5069 u48 48) u112 112),Z478,Z478⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨Z2384,Z7005,Z2384,Z2384⟩,Z3458⟩,⟨⟨Z718,(R (R Z5309 u48 48) u112 112),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6364 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z7333,Z2806,Z2806⟩,Z3688⟩,⟨⟨(R Z969 u81 81),(R (R Z5604 u48 48) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨(R u127 Z3045 127),(R Z7530 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4737 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25455 ok25455)
