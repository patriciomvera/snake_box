import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178845) (lf 1044932977064558628) (lf 90117)) (node (lf 96218610196615) (lf 92365419511824) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 837769592691966006) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1004417078461595704) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 105564055535632) (lf 107763548586026) (lf 9597722763)) (node (lf 129753983303820) (lf 7600833263271384809500) (lf 129753983303820) (lf 129753983303820)) (node (lf 102157552558725185994768402) (lf 131948912312406) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105589) (lf 1098992671106433104) (lf 2105589) (lf 2105589))) (node (node (lf 14161436819) (lf 927836092177694764) (lf 120960372670546) (lf 14161436819)) (node (lf 101717107859607) (lf 92365419610152) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8707800026287440527368) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 1080966176089964602) (lf 1044956066809086012) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 1080958476085788716) (lf 1564859) (lf 1564859)) (node (lf 7584161833) (lf 990896932791222314) (lf 7584161833) (lf 7584161833)) (node (lf 3162411) (lf 120956211920916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3342691) (lf 1044942872669356068) (lf 1335435)) (node (lf 31338833174537) (lf 5637570576) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771213) (lf 9298023806540972556346) (lf 14832771213) (lf 14832771213)) (node (lf 132507057856721) (lf 134155384815676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887652997286160605194) (lf 783715955829489692) (lf 120958225186866) (lf 9887652997286160605194)) (node (lf 1466419) (lf 1080949679992504348) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 6789068426640514777096) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 878307492130979886) (lf 936846584397135922) (lf 3691175955)) (node (lf 12953526455) (lf 8855301938875533361192) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 936853735786283028) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 97865930522636) (lf 2105585) (lf 2105585))) (node (node (lf 221199) (lf 1080969474624847936) (lf 9003056050843736145988) (lf 221199)) (node (lf 614467) (lf 819750795330633774) (lf 614467) (lf 614467)) (node (lf 109412288176133265261412394) (lf 14966931530) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211577) (lf 9002839851673342902292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 101166210285606) (lf 10000343173)) (node (lf 1044936279962468488) (lf 1080969471201902608) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 1135012667535818816) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 1099000917779185732) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 89620667432988) (lf 13959299132) (lf 5301723147)) (node (lf 31339638579221) (lf 981870486714220572) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 990866691188293640) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 101164197019656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220745) (lf 107214866432052) (lf 8560172056890246201400) (lf 1220745)) (node (lf 94905178124558541550600218) (lf 7084333445201925619756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 122607492284452) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 6443139107) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 95663954772014) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 16376127604) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227973) (lf 9003056024455457079316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 113262784528419) (lf 936839987327369254) (lf 13355901063)) (node (lf 1417261) (lf 1135039055815114768) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 9298140911126400680014) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1004417079669555274) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728584) (lf 107213658685480) (lf 115462009143366) (lf 10035389081661512728584)) (node (lf 64325524299797) (lf 774711500521963560) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 801717705861644300) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 8117396129536604045320) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 927841589735833654) (lf 9003002001051137835064) (lf 14698111123)) (node (lf 68723570860061) (lf 8043618180232095678508) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 134155384815652) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 936830091722522644) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 131954482479200) (lf 1368227) (lf 1368227)) (node (lf 7046995977) (lf 105559559241780) (lf 7046995977) (lf 7046995977)) (node (lf 16980484269) (lf 945860937054306354) (lf 16980484269) (lf 16980484269)) (node (lf 3457359) (lf 12348489764) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3342685) (lf 891813885987192868) (lf 286739)) (node (lf 127004935774343) (lf 864785690750451728) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513099) (lf 864791190456238134) (lf 15906513099) (lf 15906513099)) (node (lf 1974385) (lf 1062954527768805432) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 113262784528400) (lf 127554758180906) (lf 11476787339)) (node (lf 61026049810471) (lf 774704904257503260) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055538421954) (lf 1135039055815114848) (lf 133055538421954) (lf 133055538421954)) (node (lf 2105577) (lf 1062964968028889170) (lf 2105577) (lf 2105577))) (node (node (lf 46731190509587) (lf 981891932693938220) (lf 127558113624156) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 819747496795750440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 860285395295158292) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 81373255860236) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 927848738507571264) (lf 8117459212916736180292) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 981879283209945132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257833) (lf 12819300408) (lf 15638257833) (lf 15638257833)) (node (lf 3408175) (lf 7231925398996240449556) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3244397) (lf 990906273405468708) (lf 1089541)) (node (lf 57728185999397) (lf 837769590141796368) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906414733) (lf 102261024538682) (lf 15906414733) (lf 15906414733)) (node (lf 1085498367919587536) (lf 909834883244310596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537246859) (lf 819744752848519196) (lf 12348522552) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 837755299040804892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 74773166522376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315739) (lf 801715503818375176) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 95668451065902) (lf 9002947954557074407474) (lf 1237127)) (node (lf 12953526441) (lf 8855364989270316662824) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 108861046964236) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 113262784577614) (lf 8117513257211776352326) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 864786791604420654) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 14966980688) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 7748515297854340235284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 120957419880486) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 113256140750864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858267791) (lf 981890278326222912) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 936857586962661446) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 774711505823563816) (lf 15838576700) (lf 13892706443)) (node (lf 64325524299827) (lf 85768350122012) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 1062972116733624328) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 111059801817096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1515681) (lf 13086933044) (lf 8117459206319666413624) (lf 1515681)) (node (lf 1126004372998078618) (lf 837764092583641132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 122608700391460) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 7748515293456293724172) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 131954482479188) (lf 4362346525) (lf 4362346525)) (node (lf 113263053914246) (lf 100062001020980) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177963) (lf 1004403883919212594) (lf 16175177963) (lf 16175177963)) (node (lf 3162439) (lf 91263491948580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541129293831) (lf 107213658325008) (lf 1098969576328626214) (lf 22541129293831)) (node (lf 33538124898317) (lf 7084306414808068325404) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 119852807929940) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 1004423676739420234) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 107213658783784) (lf 134153707094086) (lf 1812111379)) (node (lf 1499191) (lf 9297933724652820332584) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 882782499154460684) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 891787497708158984) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 107214598307894) (lf 936856480001851452) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 7600923344060025405484) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 1004417077253636134) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1098959680723779604) (lf 3473695) (lf 3473695))) (node (node (lf 88253503491431971867082756) (lf 774704900767711248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477237857751449608) (lf 1080977167783411764) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7584211047) (lf 1044932977064927282) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 13556596772) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1044936275599491108) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1080958476085461008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13624713357) (lf 1135007169977679926) (lf 13624713357) (lf 13624713357)) (node (lf 13577312605488510992464) (lf 122608834625596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 10939531280) (lf 936842186350624810) (lf 13624500363)) (node (lf 131403384971431) (lf 7084333436405832597532) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 666607518017028104) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 1062970465587028060) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645553156114) (lf 1080971124496269356) (lf 134155988795496) (lf 10182981059645553156114)) (node (lf 1515577) (lf 837761895305265192) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 81370236289044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 9002677717688710758412) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 107215269314624) (lf 8707800059272789360708) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 1135001672419639340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145129) (lf 778300) (lf 16175145129) (lf 16175145129)) (node (lf 3195187) (lf 7231952420594004721684) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 1098993765584617508) (lf 4630585349)) (node (lf 101716168335497) (lf 1135007169977434128) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062963874826322060) (lf 927847081992372288) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 927831143905607708) (lf 114361557975096) (lf 11610988677)) (node (lf 133603213598867) (lf 864776895999770652) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 891817738707189768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 1044909887320260616) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659209) (lf 95668451147822) (lf 891813885987225656) (lf 10134659209)) (node (lf 1531963) (lf 1080956277062533160) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1062954525352886292) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 120955675049996) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 113262784675918) (lf 9003002014245277368400) (lf 1564833)) (node (lf 5704818693) (lf 9298023799943902789678) (lf 5704818693) (lf 5704818693)) (node (lf 16846250155) (lf 14764728412) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 8117459186528457113620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 828753594928267302) (lf 4765048839)) (node (lf 129204361732267) (lf 6443139088) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 1135012667535917120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781798452) (lf 990900776048754758) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 927837190347636870) (lf 92363473453096) (lf 114362363281476) (lf 927837190347636870)) (node (lf 33538930286629) (lf 1134992876326617116) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 76972189581324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 127552476479496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 131952334995508) (lf 8117504242315940200504) (lf 3959660571)) (node (lf 35738222026797) (lf 94564442865708) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 122609103093796) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8707854071681992327180) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 131954482479190) (lf 6510092321) (lf 6510092321)) (node (lf 5436399685) (lf 102260353220660) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091621) (lf 882803389875388466) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 990883183660941348) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 107214061027344) (lf 9002893904764476096550) (lf 9740061023700435124228)) (node (lf 59927477723173) (lf 756690505747988508) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107839694) (lf 119853210615892) (lf 16107839694) (lf 16107839694)) (node (lf 16577880247) (lf 1098989372571549770) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 127556905664586) (lf 10134659219)) (node (lf 65424767508503) (lf 783718700582027304) (lf 65424767508503) (lf 65424767508503)) (node (lf 12839492374438441861148) (lf 936825694683004940) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 7305793433487435923464) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 878307492936286266) (lf 1098986069003108412) (lf 33537050976269)) (node (lf 68723570810925) (lf 864785692898099244) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781959) (lf 14966669354) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 9002758786880050085908) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044026257412) (lf 85768349646864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328519692063694914) (lf 131948912214068) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 882806688410271800) (lf 7449927727) (lf 7449927727)) (node (lf 3359063) (lf 15570108452) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 120952453562404) (lf 1204359)) (node (lf 1384489) (lf 95663149137936) (lf 1384489) (lf 1384489)) (node (lf 14832771269) (lf 864793388674187322) (lf 14832771269) (lf 14832771269)) (node (lf 132507192107241) (lf 122609640030268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559941) (lf 138551552344080) (lf 11945869362) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 864776894657495068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1004393985495842824) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332443) (lf 6789032397843495747592) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 7674674294856513683506) (lf 10537312403)) (node (lf 35737953542185) (lf 864783493069537320) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 891794096455729172) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 990868890009763852) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489035404) (lf 981891934036115520) (lf 8560280149878373056580) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 95663149187118) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 14966882372) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 7748461254658811691028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 1062977062656868388) (lf 2483200005)) (node (lf 101166412513416) (lf 105558753935376) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 105558888316992) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1044942872669577284) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 107212853395484) (lf 129754720993336) (lf 1140973579)) (node (lf 1089973376418857106) (lf 9298023790048298139676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961290) (lf 936823495659749384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 747672308961034248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1515671) (lf 1135002774548742190) (lf 7305793459875714990136) (lf 1515671)) (node (lf 32439015923739) (lf 1080956277062631464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 1099000914557960212) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 1135020368882270286) (lf 9003056064037875679324) (lf 1564827)) (node (lf 1630279) (lf 927837187193028654) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 15571083368) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 8560235087493820203028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 8117396146029278461990) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 119853210615824) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 1080977167783460942) (lf 1712209) (lf 1712209)) (node (lf 13724936101521842143284) (lf 1062972120894373958) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 129755526299716) (lf 44531361882121)) (node (lf 64325255864357) (lf 6715389554328785485864) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817045) (lf 12818939916) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 7231952413996934955016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361547) (lf 138546787147828) (lf 8560235107285029503032) (lf 10537361547)) (node (lf 33539064504349) (lf 819749695819005996) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 120952655151140) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 801722100888141844) (lf 3326229) (lf 3326229))) (node (node (lf 303139) (lf 1080983770423492698) (lf 303139) (lf 303139)) (node (lf 5436399625) (lf 927847081589604404) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091565) (lf 909824987639660594) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293515) (lf 11408850980) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 107214597963792) (lf 8560280133385698639910) (lf 1138699)) (node (lf 11611226252) (lf 774704901304713244) (lf 11611226252) (lf 11611226252)) (node (lf 63228026200147) (lf 138546787385428) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896633) (lf 990906280049344592) (lf 16577896633) (lf 16577896633))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 120960238452816) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 927833887449972776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 1062954524816015372) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 7674737322161552801800) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 990906273405468732) (lf 85835946946058649289785356)) (node (lf 516155) (lf 927836087681400876) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 92362466721808) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1135026961187029044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 909832140437930040) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 97860561813540) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 1098976173398310948) (lf 155653)) (node (lf 127005338443943) (lf 1080956277062172688) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 7600923349557583544374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 945857083193573432) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 105557613084688) (lf 108863060230186) (lf 10403029131)) (node (lf 15839109260) (lf 774704903452196892) (lf 15839109260) (lf 15839109260)) (node (lf 102158438020455122562727954) (lf 138546787385430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007273) (lf 1099000918584492112) (lf 2007273) (lf 2007273))) (node (node (lf 7748434236364146507923) (lf 927848737165393964) (lf 127557442535506) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080956277062271016) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 12819005460) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8117513223126915891208) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 1080971125435793466) (lf 1062970465587003452) (lf 86322065875085)) (node (lf 1564855) (lf 1135001672419541036) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 1062972119015325738) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 127553281785876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1062957271447273508) (lf 1597579)) (node (lf 57728185999399) (lf 6442876944) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513037) (lf 102261024522298) (lf 15906513037) (lf 15906513037)) (node (lf 141303419347153) (lf 891820491177246788) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887652997285959254020) (lf 878297595318222876) (lf 127555295051826) (lf 9887652997285959254020)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 828737104602660872) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 9002677715489687502856) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 927848737299611694) (lf 990889780730888242) (lf 5838659603)) (node (lf 12416639145) (lf 9298023796645367906344) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 936830092729516052) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 101164465455116) (lf 2105537) (lf 2105537))) (node (node (lf 778267) (lf 1080971125838446656) (lf 8117504250012521594950) (lf 778267)) (node (lf 680003) (lf 7600896323561772761134) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 13959299135) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 936830091722719252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 11140562982) (lf 13221568645)) (node (lf 127555698237576) (lf 1135012667535654928) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967755) (lf 105559559422016) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 909835989198389318) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 107212853477404) (lf 14093533244) (lf 5301723143)) (node (lf 64325255864371) (lf 85768350105628) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 1004423672310235144) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 9127297032) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515669) (lf 105564055535668) (lf 9002893914660080746552) (lf 1515669)) (node (lf 138001260109995) (lf 783720898799976492) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 122607894986788) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 9002839847275296391180) (lf 3260685) (lf 3260685))) (node (node (lf 1564815) (lf 10939531348) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 837769590141796404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 16375513183) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260741) (lf 11140382756) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 990883183661121574) (lf 13356032135)) (node (lf 33538124898341) (lf 6346436651858344083484) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 1080977167783559246) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896951) (lf 945866978798223434) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512712200) (lf 107213658701864) (lf 120959567364166) (lf 10035389081661512712200)) (node (lf 64324987297813) (lf 774711500656181288) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 1004403881369075724) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 8560117987306438590472) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 107214598209590) (lf 9003056044246666379320) (lf 12550627467)) (node (lf 35738221977645) (lf 837764095133827116) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 12819152934) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 945837291111481364) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 7047094281) (lf 1080969471201902644) (lf 7047094281) (lf 7047094281)) (node (lf 9298240007368016167084) (lf 1004418177570586674) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490127) (lf 491556) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 909828284765110308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 927836086473162768) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027415693) (lf 927841584434233398) (lf 14027415693) (lf 14027415693)) (node (lf 62129722695761) (lf 1062950674377728056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 13086916624) (lf 129753781469226) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 8855211860285916020764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119860928987282) (lf 12818571324) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105529) (lf 1062972121699680338) (lf 2105529) (lf 2105529))) (node (node (lf 46731190509573) (lf 94568939520044) (lf 129757136912476) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 819747496929968168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695248) (lf 801722103908155412) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 7231790286609372577804) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 105558753935395) (lf 8560181070686570725444) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 8855419034664868462636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145189) (lf 12348809272) (lf 16175145189) (lf 16175145189)) (node (lf 3506479) (lf 7674647256766074994708) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3342701) (lf 1044949469739221028) (lf 872488965)) (node (lf 57727112224777) (lf 864791188308672528) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611341) (lf 9298140900131284402234) (lf 15906611341) (lf 15906611341)) (node (lf 1153054011731837136) (lf 1004413780731969604) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11610988683) (lf 837759151358033948) (lf 107764488110136) (lf 11610988683)) (node (lf 102816619585683) (lf 8855274910680699322396) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509764628) (lf 882810539452432392) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315707) (lf 828737101985251336) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 107214061355054) (lf 9003001997752602951730) (lf 1499287)) (node (lf 12953526441) (lf 92364748783656) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 990873288258060308) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 111060070252556) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 113262784593998) (lf 9003002008747719229510) (lf 1319067)) (node (lf 1728707) (lf 864786791738638382) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 14094426194) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 8117450179329202356244) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882786900221427845) (lf 3375485) (lf 127554489745446) (lf 882786900221427845)) (node (lf 90068884532266470469812234) (lf 1080977167783411728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 8855419045659984740416) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 936857580520210502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 878296496611885096) (lf 16375513148) (lf 11745222791)) (node (lf 29140480991253) (lf 981870487116922908) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 1099000913752653832) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 114358336749576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1515657) (lf 119859854393396) (lf 8560181064089500958776) (lf 1515657)) (node (lf 1126004372998013082) (lf 864785690750517292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 108858027065380) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 9002893890470824935436) (lf 3408145) (lf 3408145))) (node (node (lf 6509830173) (lf 138551552344148) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 864793387331960884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057873069) (lf 97862910705714) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 882796790993436708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1140924423) (lf 94568939094032) (lf 7748515307749944885286) (lf 1140924423)) (node (lf 59927477723179) (lf 756690504942682140) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 6443155540) (lf 7583965201) (lf 7583965201)) (node (lf 2023667) (lf 1044946171204460618) (lf 2023667) (lf 2023667))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 114362765934666) (lf 3422724115)) (node (lf 31339772796967) (lf 783718697629237288) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1004410478438940684) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 936823494652952584) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 945863679390810172) (lf 1286173)) (node (lf 68723839311917) (lf 864785692092792876) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 1044926379995160614) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 747678906030800916) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044227608610) (lf 85765396856848) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1477237857751433224) (lf 1135020364117164084) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7584211023) (lf 1062954527366152242) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 13959299108) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1062950674377408548) (lf 1335429)) (node (lf 8486285992611741450374) (lf 95661001654288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611403) (lf 100062001283126) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242064) (lf 111057050353724) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7453250302387237781643) (lf 13087014928) (lf 990885382684377130) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 783712102706954268) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 1004384089891045384) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 1062977062656868447) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182981059645083369476) (lf 1135001675037114412) (lf 134156257230956) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 837761896110571560) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450596896) (lf 122605479100436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067521) (lf 9395535884) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084564) (lf 981890277923356707) (lf 8117513256112264724548) (lf 990879889489084564)) (node (lf 106115624272032) (lf 9298239971626505338924) (lf 106115624272032) (lf 106115624272032)) (node (lf 1080992019110461608) (lf 1826876) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227955) (lf 7305739396888977145876) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1044956066809085988) (lf 1409392645)) (node (lf 128105521160359) (lf 864793387331960848) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472298791052) (lf 927847082797678656) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611119757) (lf 927848736091652124) (lf 115461069619256) (lf 11611119757)) (node (lf 837769598262853778) (lf 8043645193033766928412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 909801897895477256) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 1098953083654012936) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237141) (lf 107214061436974) (lf 936849882932019256) (lf 1237141)) (node (lf 33539064487979) (lf 1134999473396285480) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 127552744914956) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 8560280157574954451026) (lf 1826977)) (node (lf 11953940565910645915652) (lf 927837186387722286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 14967079004) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 8117504222524730900500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 129205167038635) (lf 131948912214032) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 9298239982621621616704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781667380) (lf 1044943972181205062) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9346855575561) (lf 107213658423336) (lf 115461874925636) (lf 9346855575561)) (node (lf 33538930286613) (lf 9298239962830412316700) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 122604942032908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 129751499767816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 131954482479156) (lf 8560226100085774745656) (lf 6107144219)) (node (lf 35738222026781) (lf 1080958476085526572) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 114355585286180) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 9003001976861882023948) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 138551552344150) (lf 1319069) (lf 1319069)) (node (lf 7047012421) (lf 102261024309300) (lf 7047012421) (lf 7047012421)) (node (lf 16175177957) (lf 1004410480989077554) (lf 16175177957) (lf 16175177957)) (node (lf 3195211) (lf 1044926379994693668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520455) (lf 10939170832) (lf 8707773021182350671910) (lf 11342520455)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1080983764853276756) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 945870283775557712) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 878297596391964716) (lf 129755928952906) (lf 10403094675)) (node (lf 30239992635415) (lf 819747494782468136) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 1004417075508805644) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 7674728314962298044424) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 936857579513495612) (lf 51129237020685)) (node (lf 68723570810909) (lf 8855301941074556616748) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 860285396771553322) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 97866467393556) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1080949679992307728) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 138546787287092) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 1004410481391730744) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 15838576676) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 127550328635428) (lf 1335431)) (node (lf 31338833174565) (lf 102258474123280) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513093) (lf 8043645209526441345082) (lf 15906513093) (lf 15906513093)) (node (lf 132507192107217) (lf 127556167467068) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 24740957921293) (lf 756694358065217564) (lf 107764085456946) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 85767544537116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 860280996443275272) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332411) (lf 666607514057605128) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 8117396152626348228658) (lf 10537312389)) (node (lf 1405154423445291048) (lf 864783493203755048) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 942187) (lf 1004411578487455764) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 1044912086343516172) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 105564055797824) (lf 8707854102468317904964) (lf 270351)) (node (lf 1597507) (lf 95663954493486) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 13289119814) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 8117396136133673811988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 1099005860212703268) (lf 4630683653)) (node (lf 127555698237606) (lf 105558888153104) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139655) (lf 981890277923520576) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 1062957271447494724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 981874339434151964) (lf 134152767569976) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1004417075240370184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 8560036922513145774088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805747849) (lf 1135014320159031342) (lf 7674728341350577111096) (lf 10805747849)) (node (lf 67623924949035) (lf 1134999473396383784) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 1564708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7305739392490930634764) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 13086933076) (lf 1826971) (lf 1826971)) (node (lf 5839118407) (lf 95663283666990) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930661) (lf 15839256684) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 9002956945263654748180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1135026961187029008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 1135020364117213262) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907356971112272592904) (lf 878307491728326696) (lf 134153572876356) (lf 82209907356971112272592904)) (node (lf 64325255864341) (lf 6862963506918730334248) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 9396019212) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 7305739390291907379208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550643867) (lf 138551552344116) (lf 9002956965054864048184) (lf 12550643867)) (node (lf 68723570860085) (lf 819749696624312364) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 127550328922148) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 828743699055018004) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1135026963804553306) (lf 319523) (lf 319523)) (node (lf 7047012361) (lf 105558753935412) (lf 7047012361) (lf 7047012361)) (node (lf 16175177901) (lf 1004413779524010034) (lf 16175177901) (lf 16175177901)) (node (lf 3342667) (lf 936842186350477348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 102265520603152) (lf 8707854085975643488294) (lf 2885787659)) (node (lf 15839109290) (lf 6715389547731715719196) (lf 15839109290) (lf 15839109290)) (node (lf 63228026216531) (lf 1135039055815114836) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023657) (lf 990906273606893648) (lf 2023657) (lf 2023657))) (node (node (lf 14161207443) (lf 837764099630121004) (lf 127557308317776) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 92364614303784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 1062926485121916940) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 1044949469739221052) (lf 85837127537679366701088780)) (node (lf 516151) (lf 94563772039212) (lf 516151) (lf 516151)) (node (lf 7584161895) (lf 891817740988891178) (lf 7584161895) (lf 7584161895)) (node (lf 3211559) (lf 108861583835156) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 864783491727163408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 131948912312372) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 909828286174543928) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 882803388063301668) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 101159096746020) (lf 90119)) (node (lf 100616656707719) (lf 1134999473395925008) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027415749) (lf 864791189650931766) (lf 14027415749) (lf 14027415749)) (node (lf 16040714415) (lf 990893079467360312) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 107215269134352) (lf 114360618450986) (lf 11476770955)) (node (lf 1433647) (lf 774704903586414620) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1080983764853325914) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443580601) (lf 990907373118521426) (lf 16443580601) (lf 16443580601))) (node (node (lf 1220629) (lf 107213927120940) (lf 129756465823826) (lf 1220629)) (node (lf 135801968418983) (lf 1134999473396023336) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 9932890132) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8560280116893024223240) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 1135009371618508858) (lf 1098999263142838332) (lf 121506572230805)) (node (lf 1564847) (lf 94564443144236) (lf 1564847) (lf 1564847)) (node (lf 16175145191) (lf 1098983323848310826) (lf 16175145191) (lf 16175145191)) (node (lf 3309867) (lf 129752305074196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3506539) (lf 1098986069003108388) (lf 1597587)) (node (lf 57727112241161) (lf 131948911951888) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 1080966172667183162) (lf 15906611397) (lf 15906611397)) (node (lf 9445818464107210014928) (lf 891820484734795844) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9887652997286160605188) (lf 89620667072540) (lf 129754318340146) (lf 9887652997286160605188)) (node (lf 63225878470707) (lf 819740899725983772) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 1004403881100640264) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 747672307484622856) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 95668451049518) (lf 1098976173398392882) (lf 5838921751)) (node (lf 12416639145) (lf 927833887852838952) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 1004417076045676564) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 9395732492) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 1135012670153392192) (lf 8560226107782356140102) (lf 188431)) (node (lf 1614019) (lf 837765193840148526) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 13960208464) (lf 16846266603) (lf 16846266603)) (node (lf 3326265) (lf 990873288056471572) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 107763280150566) (lf 10000375941)) (node (lf 1400875) (lf 113255335444496) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1080969471202082880) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 909835982755938374) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 14764703804) (lf 5301985295)) (node (lf 33538661834789) (lf 1080949679992766492) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 1044909887320743944) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 107761266884616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416458889) (lf 107215269134388) (lf 7674737348549831868472) (lf 12416458889)) (node (lf 855786745484361882) (lf 783720899605282860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 14965768228) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 936825693676208140) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 6443139139) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 864791188308672564) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314358828) (lf 16376389748) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293509) (lf 801731996492808228) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 107212852920336) (lf 1044926379994873894) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 756690502795198492) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 1135020364117311566) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798679) (lf 1004418179181199434) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 981877088682983464) (lf 127556637229126) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 8043555127638289121320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725987057749) (lf 76972189777932) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 9002839845076273135624) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 9003074058645175894072) (lf 14698111115)) (node (lf 35738221977629) (lf 8855274919476792344620) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 14966636582) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 990873288056274964) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 1477237857751449668) (lf 1135012667535654964) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1957999) (lf 990896933328093234) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 13153894436) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 936849882931986468) (lf 1106053)) (node (lf 127005875364007) (lf 94563637493776) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 100062001266742) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991999184976) (lf 107758515421244) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 13086933008) (lf 801734196187250730) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 9297933718055750565916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133055068520594) (lf 860264503768612872) (lf 133055068520594) (lf 133055068520594)) (node (lf 1908921) (lf 1099000918718709842) (lf 1908921) (lf 1908921))) (node (node (lf 46732801187861) (lf 107213927219244) (lf 134155183489116) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 819747497601056808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600452128) (lf 828743701672427540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445859000902036996286) (lf 7674512144379207122956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 107215269298240) (lf 8117504248913009967172) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 9298140892434703007788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789388457) (lf 14966784056) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522863) (lf 8560090972305744085012) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1098992666072973348) (lf 1409359877)) (node (lf 57728185999369) (lf 100061195714576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298791108) (lf 1135009369001033786) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1153054011731804368) (lf 936856481008582724) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 108863999754296) (lf 95118293049477)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 882780300131205128) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 74770817515528) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 981880387217866798) (lf 9003056040948131495986) (lf 12282159251)) (node (lf 1581241) (lf 981877083783987240) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 1004423673115541524) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 114358605185036) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981897979403911246) (lf 8117513262709334491216) (lf 1319063)) (node (lf 1613893) (lf 864786792409727022) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 14966997074) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 129753513033766) (lf 2617319431)) (node (lf 102816082665643) (lf 1135020364117164048) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 9298140903429819285568) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1004417079401119814) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 92362466721827) (lf 108864805060676) (lf 13892706439)) (node (lf 64324987412517) (lf 9298140883638609985564) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 860268902083624972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 115457848393736) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302433935496) (lf 10939531316) (lf 9002902921859335503928) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 94563637559340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 122608834625572) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8117504218126684389388) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 13087014998) (lf 4362346513) (lf 4362346513)) (node (lf 126457193447558) (lf 927843783054671924) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484331) (lf 122607492366386) (lf 16980484331) (lf 16980484331)) (node (lf 3424585) (lf 891803990382395428) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1140924421) (lf 107213926793232) (lf 8560172046994641551398) (lf 1140924421)) (node (lf 59926403964941) (lf 756690505076899868) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 131948912230484) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023655) (lf 1062960569982378058) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 115462277578826) (lf 5570207763)) (node (lf 31339772698647) (lf 7084333443002902364200) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861204) (lf 1004411577950584844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 909407) (lf 990866690986704904) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 1135007172595253302) (lf 990899676335603772) (lf 15944730714125)) (node (lf 68723839311901) (lf 864785692227010604) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1062940778773078054) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 864776894657298448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 119852807913524) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1098983324385181746) (lf 7584210991) (lf 7584210991)) (node (lf 3375445) (lf 14093533220) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1098979471933243428) (lf 1597573)) (node (lf 8486322021408760414342) (lf 819750793317302288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722061) (lf 981884780768084022) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323209296) (lf 122609103093820) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1155085) (lf 131952334995472) (lf 8707854088174666743850) (lf 1155085)) (node (lf 131403384938639) (lf 819740897712701468) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 74773166325768) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 1099008064269221996) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 1135014320024813612) (lf 828760191998033970) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 8855274917277769089064) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 882786897200971796) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 828739301008506892) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084556) (lf 981890282822516800) (lf 8560235113882099269700) (lf 990879889489084556)) (node (lf 140750441922744) (lf 837765192095268910) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925227) (lf 13154902084) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 7453313349478921994260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 1062970465587003428) (lf 2483134469)) (node (lf 128104447402121) (lf 102261024309264) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970471896088716) (lf 8855365002464456196160) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 990899676537126980) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907278172292) (lf 89620667334684) (lf 120958627840056) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 864776896805077020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 1004413776705437704) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 12416376969) (lf 1080959579020197934) (lf 990893079265771576) (lf 12416376969)) (node (lf 33539064422427) (lf 92365419888680) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 1062972117538930708) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 129751768203276) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 9003002015344788996178) (lf 1269911)) (node (lf 15369543813) (lf 927837186521940014) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234301610) (lf 15570821224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 9002947938064399990804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 7305739406784581795878) (lf 10134560903)) (node (lf 102816082649227) (lf 138546787287056) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 981897974504915022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724904574675183108148) (lf 1062958376529264710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 819747502097350696) (lf 120959433146436) (lf 44531361898505)) (node (lf 64325524332597) (lf 6420241649148895789096) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 860280996711710732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 134149546344456) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107389979) (lf 138546787024931) (lf 9002947957855609290808) (lf 6107389979)) (node (lf 68723839311931) (lf 1135001672419278892) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 115455096930340) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 747678904554389524) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 119857706958938) (lf 12953329821) (lf 12953329821)) (node (lf 4765294601) (lf 1080966172666970164) (lf 4765294601) (lf 4765294601)) (node (lf 132507057823917) (lf 891817741525762098) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244363) (lf 1062940778772611108) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342520453) (lf 13086654480) (lf 8560226090190170095654) (lf 11342520453)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 1135026961187029076) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896681) (lf 945870277333106768) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013707411) (lf 94568939159596) (lf 134153975529546) (lf 12013707411)) (node (lf 65424633258023) (lf 837761893560385576) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 990868890211549196) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 8117450172732132589576) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 102265520816186) (lf 990900775847247932) (lf 51131384569877)) (node (lf 68723570745373) (lf 9298023798844391161900) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 860288695306485802) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 101165002326036) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 1134992876326060048) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 6443155508) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 891813887665029176) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 16375513124) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 134148203708452) (lf 1597575)) (node (lf 22542605918217) (lf 105557411659792) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366541) (lf 864793389479493690) (lf 14027366541) (lf 14027366541)) (node (lf 132507192074449) (lf 129749620613180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887580933094851559428) (lf 774708756574732316) (lf 108863597101106) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 981870486713958428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 12818907144) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255266875) (lf 81372987424776) (lf 8255266875) (lf 8255266875))) (node (node (lf 85771907383428) (lf 878304193596047406) (lf 8707691962986127622194) (lf 85771907383428)) (node (lf 1405158271937314856) (lf 8043645199630836695080) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 106994141370981130044981282) (lf 909808494965243924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 93467883945996) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 107215269396544) (lf 9003002007648207601732) (lf 778273)) (node (lf 565315) (lf 1135002771930906670) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 14966898758) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 8560117993903508357140) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 765703200144965670) (lf 4630814725)) (node (lf 127554691580040) (lf 981890277923356688) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 105559559405632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1062972120760156228) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 13153894460) (lf 3154255887)) (node (lf 33538930286643) (lf 927827291588378652) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 945830694914506760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 93467615510536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319061) (lf 107214597963828) (lf 7748515317645549535288) (lf 1319061)) (node (lf 94902964506261946789871642) (lf 9298239969427482083368) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 778276) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8117396131735627300876) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 119857706909780) (lf 1237135) (lf 1237135)) (node (lf 5302181895) (lf 95663954755630) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930605) (lf 15838576735) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 8560280123490093989908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 882796790993616934) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 131948912312336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 113256140816462) (lf 7583965263) (lf 7583965263)) (node (lf 16980549861) (lf 936859785985917002) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035389073414974177288) (lf 927833893154439208) (lf 111063962566726) (lf 10035389073414974177288)) (node (lf 33538661720085) (lf 7084324435803647606824) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 14966423564) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 7674674271766769500168) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 8560280143281303289912) (lf 14698127515)) (node (lf 33539064438813) (lf 7084387488397454164012) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 129749620613156) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 882786895388770324) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1135026965952036954) (lf 352291) (lf 352291)) (node (lf 7047094341) (lf 105558888153140) (lf 7047094341) (lf 7047094341)) (node (lf 16980484325) (lf 936853737799548978) (lf 16980484325) (lf 16980484325)) (node (lf 3359055) (lf 990885382684229668) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033271307) (lf 107214866432016) (lf 101166478721066) (lf 5033271307)) (node (lf 129753983303820) (lf 6862963500321660567580) (lf 129753983303820) (lf 129753983303820)) (node (lf 50033618214931) (lf 119853210615894) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577798329) (lf 1044949469739343952) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013756563) (lf 864785697394393132) (lf 129756331606096) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 92364748521512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 81370236092436) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 8117504215927661133832) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 102265520914490) (lf 990907372917112892) (lf 85837127663781805736280084)) (node (lf 516143) (lf 981879282807242796) (lf 516143) (lf 516143)) (node (lf 62129454227497) (lf 909832139498405930) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227943) (lf 114359142055956) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 927833887449874448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 138546787385396) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 936846584397053988) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3293533) (lf 882806686598234148) (lf 155659)) (node (lf 127005875314855) (lf 94561490010128) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771275) (lf 864791189785149494) (lf 14832771275) (lf 14832771275)) (node (lf 8855513644349823500462) (lf 1044936275599810616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 113260637044752) (lf 120957688315946) (lf 13624254603)) (node (lf 25841409253391) (lf 8043555121041219354652) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 1135026961187078234) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007225) (lf 1044950569250971730) (lf 2007225) (lf 2007225))) (node (node (lf 29139004465171) (lf 981879287706239020) (lf 134154512400466) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 7084369471799921393704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 14966489108) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 9003001974662858768392) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 927847087293972544) (lf 7674737355146901635140) (lf 121506572230797)) (node (lf 1581121) (lf 1080958476085805100) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 12819251250) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 134150351650836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 1098987168514752548) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 138546787024912) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832672909) (lf 1135009369000935482) (lf 14832672909) (lf 14832672909)) (node (lf 1153054011731837160) (lf 1004411581708681284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95118293049483) (lf 107212853116956) (lf 134152364916786) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 105012487749640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980598971) (lf 9127100424) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 107214061338670) (lf 9002893911361545863218) (lf 1237139)) (node (lf 1515703) (lf 927833888658145320) (lf 1515703) (lf 1515703)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 1135014321366990912) (lf 8707800060372300988486) (lf 778255)) (node (lf 1630403) (lf 7600923345159537033262) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 13959422032) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 1098959680723976212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 114360350015526) (lf 13221601413)) (node (lf 32438747504683) (lf 981897974504865808) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 1135012667535835200) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 1004413780866187334) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 15570108476) (lf 11745222795)) (node (lf 33538661834773) (lf 1134992876326518812) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 1062924286098661384) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 108860778528776) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319049) (lf 13086916660) (lf 7748524324844804292664) (lf 1319049)) (node (lf 1126004372998078634) (lf 819749693805723692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 107758515421220) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 990868890009960460) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 13087014996) (lf 2214830097) (lf 2214830097)) (node (lf 126457663250626) (lf 100061195714612) (lf 126457663250626) (lf 126457663250626)) (node (lf 139104396091627) (lf 860288695843356722) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 828753594659684388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 92369915805712) (lf 1062940778772791334) (lf 1122313)) (node (lf 59926403964965) (lf 6862945485923151052828) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 9298239990318203011150) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 990902975072010314) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 92369916264488) (lf 129755660517446) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 774711501327269928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555767837) (lf 882810539720867852) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 882780298319200264) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 100066497658934) (lf 891820483057057852) (lf 14698373275)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 1044916484390027284) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 756690501989793808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477224662940811272) (lf 113256140750900) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7584211051) (lf 1044940128856637490) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 13288128548) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 990893079265738788) (lf 1138821)) (node (lf 6715398561535624495238) (lf 94564442800144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463941) (lf 1080963973643927606) (lf 15906463941) (lf 15906463941)) (node (lf 13577380161132323242088) (lf 122608700391484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 119859854393360) (lf 828755793951522858) (lf 13624369291)) (node (lf 96218744414351) (lf 783712100559470620) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 630578720997998600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153056760913526968) (lf 1044956066809110620) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10182836931262867980292) (lf 1080958479508570156) (lf 129757942218856) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 7084387486198430908456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004403881905946644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 7748299120674179547148) (lf 8658067569) (lf 8658067569))) (node (node (lf 720662262378037388) (lf 105564055715904) (lf 8560226106682844512324) (lf 720662262378037388)) (node (lf 11806492703664705601568) (lf 1080958476085887020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241449) (lf 1564732) (lf 15638241449) (lf 15638241449)) (node (lf 3162419) (lf 9002812830075578630164) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 990907372917112868) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 100062001020944) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 990906280788394124) (lf 9298239979323086733370) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1153054011597586640) (lf 1004417079266902084) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537246853) (lf 878307490923020316) (lf 111063023042616) (lf 10537246853)) (node (lf 133602945163411) (lf 7600923335263932383260) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 1004410478170505224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 990866690986508296) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 882806686598266936) (lf 12282159239)) (node (lf 1515689) (lf 92365419872296) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 1044916484390510612) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 115458116829196) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 113260637192270) (lf 8560280156475442823248) (lf 1319055)) (node (lf 6778691653) (lf 8855301942174068244526) (lf 6778691653) (lf 6778691653)) (node (lf 16846250187) (lf 14765514844) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 801731997163995174) (lf 4764803079)) (node (lf 96218878664843) (lf 119852807913488) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 1080969471202164800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 1004418178912763974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 92369915904040) (lf 111063828348996) (lf 13892968591)) (node (lf 64324987412501) (lf 1080949679992864796) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 666609717040283660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 120955406614536) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 13087014964) (lf 8707773031077955321912) (lf 1269787)) (node (lf 35738222026805) (lf 981879282806980652) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 111057050353700) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9002956940865608237068) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 131952334995542) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 102260219002932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 882810542271004722) (lf 15906726061) (lf 15906726061)) (node (lf 3457353) (lf 936839987327189028) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2751602697) (lf 95668450738192) (lf 8707745999584586399782) (lf 2751602697)) (node (lf 33538124849165) (lf 8043537106642709839900) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 138546787303508) (lf 16174948559) (lf 16174948559)) (node (lf 2023607) (lf 1062972121162809418) (lf 2023607) (lf 2023607))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 120959835799626) (lf 5570453523)) (node (lf 65424767508519) (lf 783718699776720936) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839366271999406669852) (lf 909804096918732812) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 1044909887320457224) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 864793393975787578) (lf 1044942872669356092) (lf 51129505521677)) (node (lf 33538661785629) (lf 8043645201829859950636) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 12819185706) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 7748380189865518874644) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 85767544340496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081278475) (lf 6443139124) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 122607895019576) (lf 7449960527) (lf 7449960527)) (node (lf 3424597) (lf 14764703780) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 114354578489380) (lf 1138823)) (node (lf 8486322024707295297670) (lf 864786790262095888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 1135007169977778230) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132188991568) (lf 122609505796156) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559947) (lf 131954482479120) (lf 101167015591986) (lf 15944059559947)) (node (lf 855780147877691534) (lf 837755296490618908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995624981) (lf 122604673597448) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 76974940848136) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645553156100) (lf 95668450787374) (lf 7453313365971596410930) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 7600923341861002149928) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 1004410478975811604) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 891789696731217932) (lf 8657969217) (lf 8657969217))) (node (node (lf 990878240020267148) (lf 981890277923381312) (lf 9002956971651933814852) (lf 990878240020267148)) (node (lf 140750441922720) (lf 864786790262145070) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315742795) (lf 13154115652) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 7674674278363839266836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 1098999263142838308) (lf 4630618117)) (node (lf 128105521160329) (lf 927847081589604368) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472298741900) (lf 9298086860234290741312) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7718199347) (lf 1004423676336767044) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 107212853379100) (lf 127555697705016) (lf 1171471)) (node (lf 1089971177395601554) (lf 8855301932278463594524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 936853734980976648) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 6789149491433807593480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237129) (lf 1080971124630487086) (lf 1098979471933276216) (lf 1237129)) (node (lf 67624059232299) (lf 981877084186689576) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 134149814779916) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 1135020366734786638) (lf 9003056058540317540434) (lf 1269903)) (node (lf 125357547602052) (lf 8043708253324154880046) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 15570108511) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 8117513229723985657876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 7674674288259443916838) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 6443155472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 113256140800078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 1062958370959122502) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 837761900606865448) (lf 127556503011396) (lf 18143082815497)) (node (lf 31339638464533) (lf 774711498374479912) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 765688908842614796) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 9002812823478508863496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 138549404860468) (lf 8117513249515194957880) (lf 10537361555)) (node (lf 33539064504365) (lf 7084369473998944649260) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 122609640030244) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 9932406804) (lf 3293461) (lf 3293461))) (node (node (lf 1581217) (lf 119859854442586) (lf 1581217) (lf 1581217)) (node (lf 7047094343) (lf 1135009369000722484) (lf 7047094343) (lf 7047094343)) (node (lf 16980517101) (lf 1004411580500721714) (lf 16980517101) (lf 16980517101)) (node (lf 3260747) (lf 1098969576328445988) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92368171745412) (lf 100066497314832) (lf 9002956955159259398182) (lf 92368171745412)) (node (lf 130303739125901) (lf 6420241642551826022428) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834460741651) (lf 131948912312404) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023669) (lf 1004418179583852624) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 107213926858796) (lf 115462680232016) (lf 14161191059)) (node (lf 65424633258007) (lf 864783491727261736) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 1044912086343999500) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 8560172030501967134728) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 107214866645050) (lf 1044943972181000252) (lf 51131384569869)) (node (lf 532543) (lf 927836086876094508) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 882798991828877354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 9932603412) (lf 3326245) (lf 3326245))) (node (node (lf 30239724199943) (lf 774711497837576208) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 119853210615860) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1004411580903374904) (lf 16175194343) (lf 16175194343)) (node (lf 3473751) (lf 828760191729549348) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 945863679390810148) (lf 1204363)) (node (lf 57727112241189) (lf 113254932578320) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611409) (lf 8855301948771138011194) (lf 15906611409) (lf 15906611409)) (node (lf 141303419347177) (lf 129757338239036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652990688889487364) (lf 878296495806578716) (lf 114361155321906) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 85768349843484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 14966390792) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 6567707497755597504520) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 864786796906020910) (lf 9002839868166017318962) (lf 1237015)) (node (lf 12953526455) (lf 864783493874843688) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 8117333081340843999244) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 1080969471201902627) (lf 8707908145663846449220) (lf 221207)) (node (lf 581699) (lf 7600878309163263246382) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891)) (node (lf 3178809) (lf 8707691946493453205524) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 8707628905994274553894) (lf 9463472261)) (node (lf 1044936279962468488) (lf 105559559241744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 1080969471202066496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 1098986074036666436) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 85768349704220) (lf 13288128572) (lf 5301739535)) (node (lf 31339638579237) (lf 85767679016988) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 1004418174752014344) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 97865662087176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416360585) (lf 102265520603188) (lf 8117450199120411656248) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 783720896652492844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1826852) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 8560117989505461846028) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 119859854393428) (lf 1564823) (lf 1564823)) (node (lf 6912925767) (lf 1080959575597416494) (lf 6912925767) (lf 6912925767)) (node (lf 13429734148749317144620) (lf 15839518828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 9003001981259928535060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 107215269134371) (lf 909818389160493094) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 138546787385360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 981897974907617358) (lf 5436465169) (lf 5436465169)) (node (lf 138554908754148) (lf 936859779543466058) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035389081661512728588) (lf 927848736896958504) (lf 114362497499206) (lf 10035389081661512728588)) (node (lf 64325524299813) (lf 7600833269868454576168) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605909) (lf 860285394758287372) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 8707854095871248138296) (lf 12550627475)) (node (lf 68723570860077) (lf 837764094328520748) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 129757338239012) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 891794094777729044) (lf 3473693) (lf 3473693))) (node (node (lf 417827) (lf 131952334995552) (lf 417827) (lf 417827)) (node (lf 5436383241) (lf 981890277923356724) (lf 5436383241) (lf 5436383241)) (node (lf 15906676909) (lf 1004417078058942514) (lf 15906676909) (lf 15906676909)) (node (lf 3440975) (lf 11945787428) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033517067) (lf 105557411520528) (lf 11408998442) (lf 5033517067)) (node (lf 129753983303820) (lf 7084324429206577840156) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222141603906) (lf 1135026961187029078) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248985321) (lf 1062963868517261392) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 134154378182736) (lf 14161240211)) (node (lf 101717107957927) (lf 981877083783725096) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 122605478903828) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 107214866743354) (lf 1098993765584617532) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 94564443127852) (lf 1581247) (lf 1581247)) (node (lf 7047258153) (lf 945860936517435434) (lf 7047258153) (lf 7047258153)) (node (lf 3424553) (lf 115458653700116) (lf 3424553) (lf 3424553))) (node (node (lf 100617059377319) (lf 92364614205456) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197963) (lf 1135039055815114804) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 936849883938816056) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 990889780730806308) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p29587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4e1bf8392a3a317e48e844d58a0e1352268c50709a1133e28384ce89a7141c26943cf874e0f3a950c32725414a0e1d59282a4d3078c934525783aa495a913c1e5244d4ade7fa86b71fdd1d9e3b381a88eaf202c3ab81128eff21143bf479b908a1e6a95ac5fb0c4d3dc60ad818e9edb3db47b852b383aa0e5a958c1d7072d4abe783883ea55b016c9528212a55715cc2b5868ea553171c2e8853a852b1c3414a81c4879f018c2ba83cea54f079435386a105754a9606580c7004d4a8e296801d04254a861c1866f02560c2a835c4ff0e32143a7b7cf81218a05c4798448d875612327b6cf6d1ede12948354f6d893a12647b6529f83920d4c94ec15102f94a6e24e9192a32b129424e91948ec71ef43b1529183a24a4294cc1550d3e11d425d52978d4e0d1a289c4ff0a250ede02183b6a52b17dc2fa853aa36b0e0c0958306988b30fc6228475189541de7df919d093646d2838c6f30df61b4a246c64909193dc67b89077093641c28b8cfa722fe126c8b85293a1b63e1c24d9106891b0404246529189fe1c64287923723990d261c08348835706ac0da814ca51f06cc0e0814ca51b49f4945c1d3036a064a944c0f7091d4a1e940928580ae0852941c50709114a062b9856f0e1949fe1268346854f077c153527d83a6053293dc2751e2549e61d580f7091949de3538348a05f128424d902ea4571c7491552758756123239ec80b0e7949ce095830ca4e30e9c2b483ca904707842b582108f0f208c3c3526f817a0a321a5c381069549b61c086a7069549ae0ad8194a4d316cc048825c853b0e1414e52679e3a3c941358f34a4cb0a64931c6030bfe14ea930c1dd00f6092a221c403088610da92fcec101b23c8a8f5c3a10b3e47ac92d525d806e489292dc1dd00fe092a912c54707651f1640587c4a3a747f40894f0790161d5a40ec39d02e6481491287c70eb31ebc3ac47839e063c1c24c8ef48efb14a429586b28e9b15d48e946638e3e1b62090c46d039e1c5427f85ed06fa02f4198880d1026216441a87650f0e215c3a6883324b20a3406f80e10c2618541228561009a01ec01585990a7a092c3c287831016210c399881d0efa002c28e81fd0242198c0d486ef029e1a441a552598bda0df405e828a906321344278830a4af1c7c1cb438f8e220ddc0e8836b071d4956389838ca4a713fc38a846d0a21487e2a2802f243d1e962a287a4a4a31e043b6524fa48e1c6c386478f908e1e3a248c10109210be61bd82f8a4670ddc91942af804e476c157830aa49b21643c3524b901e4926427875ca48f1a8c350853aa48b3fac823821d1d95490e2d586068427078410951d383c2474a1ccc37f073149060d080dea47f1a9427b86d8a47b054c25e523b8bda1852229c509019e114a91cc4ff03a248cc28892378f72205640b8814a46b0dec18b923383a20e42918c04501e2009a917c69f02aa0cfa916c3810d5e48ae2fa870ca453141c1c086b10e19489e3248101056d066631c866d0a75065e0cb81ab0331484628e92110b85489616784a501d60452911c54303dd1cee3b788490e7548862fd862aa43f076416f827103e14876353870ca43720a43b85219845607b290bc6b70b85485601580d9013d484e28e9211904e211c40d520f83b200d413981f0a41b165c2df520b8b3209b42df4189816a060c0c481c4a4131f04414c84310511cc6398883d0cad1f463e888470f7d481e3e888470ed904c609d8131038948162a5803b094a0eca30fc61f0c321c32901c6470d620ae2900c49d01da04528ffc54d05c607c23a5c0e1109a213c3a551fd8ee61d564168754a3f71f44423873ea3f319d433f870ca3ef11bc8fac5f90c5547ce2fd829ca3e31a94268462f810a02d22e2c67b0d121c322e0c5c50a2a1702314c6290dea18ba8f7c5970b8503c607980f1038947b63c788471075114e302845285370e1414d46dd8a12181422b46db8db61bc436e513783ca44da8f3c50908a5208e42c882e8f93211c3e847298e521f2206ad1ed1046035401791e68f03211c3c04823805600bc78947a58d72170a39cc7390f491fa639887e88e5b1cb441147cb8e5a1f2a8f6c031005e3f928f5c3f50e6a1e128f4c5c30fb31f4442388268ef721243bd4297870a0a5a39ac7350fb1479e20e8fea8ef3211c3bc479f8ef2211c3cf51e5874a0eda3c9c79310861e0a8f1c0f70239478607191df9026477641a874ca3b704bc0968026a3b304a40938026872f0dfc1cb51d78d4a057426851d5817a03828e9c06304294746283846f07f6114a8e7c1d5072d47361bb838ea39703d415b4c1b9e3a09cc8454b6f9e263fcc1368fd896c32dbc1b1834f16c22d8c26c8b5e96df472c60d835716de13645b84c1b983a136460d51cb96d6471e1ab8c18a26f03d431f82b6a23f078400e852d042d405e0d781b7032940168b082df201d07b60ec81ec9ff3078429582ad042d3fde7fb8ff92009400e8e39003057a0b447fe5003a2420afc80b4ff99ff2407415f91249fef3fdc16a82bd05a2400a80ad13705aa0b447fa4ff985860b647fc5005a00a3fde80a82c905be3fda80ad015058a447a89bcfe105be42ea802d005222a0b3489b51c9a192182c86351c7a23240341629132a38b1be437b91c380b6017c0e251c1808a04728dfc27504d63c728dec26b04e23f628ddc1d10719) (ReplayFast.packedGroup 6 0x1cd43b45367806e028a9b2c7270eda07c29b1c0bd0bda49ea9b0c36d0e2647322f8c3610be14d7e05e80dea6bb181498d535b89d21c441fa53598e3e4ac29abc813105a4774406924d017a17b491d8847044a0382996c36d26594d560a893538d2e0d029a8c5a904b14d3e2ad91e4a69b1c4c9a5d1cd0d864d2641287b28f9f1f3c40953478236046401352e58e3a4b929a2c24706814d0e3fa84b0a683057497d52d9a5b2184a99fc5b708694af638a92bd24a54cf61f6843ca6331c5c98c45ff852e0a742ff825ca6771ddc3e35339a3be144a99bd24d0e914cd60de814ca667476c186533186220532997c0c5087d4b9e27492e6a65b07242749324a6571c9498a53298d62135298ac1d726294b9e0e5846d0136494c97388130342477406f53278baa14ea90bc3bb0ccf19a409284b08be31a5c0a8837909d21c440e584ff101a203c3d39249104a0d0419f817d02fe1b0c360921700f6166431a80eb0b7e209c3c0878f0a3a092415386670be2206a992c46d25c54c8e095830aa64302fc21f83db0c294c7e05e931da39a4bac06f531b849a0a6a98cd2ef262f4b6c309531586520e62989c6c30ec71d8c42a531182aa1a7c1a0530f82aa12f2986c05704254c2e95e83f4a48349040bf53098bf61892983c56b04254c1697591cca6070574269530180de038297fc15309c64bf634a84bca5f70fec26952f98a9209cc90792f7a436170a973c1cb25cd4bd61ff8092a5e70fec22952f187f6185e0b386b109a5184630b86e30c214bbe0e492ed8e2e4732975c74f0f714ba638c91cca5cf494c925817ea5cb175c8fb52e38e32473491b83f4a53302fc94c52e1905a185296fc5eb25bb0eec21f52db8f7620e296cd2cd0a254b5e02a8076a5ab02dc07052d382a61a54968c47509754b3e1fa92cd902a20da965c5fb05354b26302829aa58f17cc14652c581c21d4430a52c38fd21f0a960c8310d854afe28792bd8d864aee412880ea55b494c94cd1df01c14a1e1128ff0a4ff206c406405580a601540e251e188da4784929481f8352207a93dc0df0c261d463a88838a4e717e4312526f817e0382932cfe50a963fd292ac71109d2143a91ec4991ef148e64168612a46b17ec14c47ad8f5a2062915c1010c920ae2912ced30a8e3b12911c00d0032047290bc6c10a8a1b0a090c38102410a561c28294831301140c444438752110a157c383055d47fe1c19272a3d70e1493251bb83c24a1a42ec1e12559216e2a2921690b30ddc91c48578a024a62427c6a32455213603f91ea909309c493d484786fa49ba422c38524fd210e1bb9254907b0e74912481d8076207241ac501247920ce01c91fe902f0764911480b8e3248d23ffc03f00ed07a60ec81e887230ddc1c8428b86fa0a2a125c1dd049509260ee824887f30e841fc4511839a47521fac4ff0a210bee1bd82fa83fb076c0fe41fb83b607ea146c37d05190bf61d083f485530dec17e41ef83b207ba0f5c1d903d507c60ec81f083bf077c15447bd86ee46ea1c6c37707190e2e1bb838a87130ddc1c443b3873a0eca1e1c39f078511fe1d1847e890b0e8c24244818746120225ec501097910f6282843c8973140425c47bb8f7a1eea3d6c7bd0f591e363de878c8ea31ef43a841a9902e06a23b0c8170ec11f8e40b87e28f5f205c3ff474f902e1d3a005c7af00151dde3d787768e8f1ebc3a3473390161cca403c80b100d1d1640587448fd7202c3f5482d906a20ca3f0c8350fc11f3e41a87ce8fdf21143f74797908a1e5a3fac8450fe91f3642287cc904b213c42647fd909e1ff23d4c84f0f51206e42c881a8e6f216439b47fb90b21fea3f8c8590fe11f7642c87dc8f4f21643d3479990b21e62410c82d1079201641688048f4720b43d148039086200a3eac8430fa91d0642187408f4321243d0451d908e1472393c8470e4d1f9642387e48ddf2174377481f90b61bba40dc8570ddd168641285a08a3b206c28e476b904214723b4c81f0a3906a63b581a88ecb1da40d447378eca06a2005c73700151cce399800a8e5f1cbc005472b8e56002a393c72700151d760e584ff0a22203c427875d02a205f442686970d82203442c87a7059e0cfa19ec37906790cfe1bc833e86830de41a044bb8a0212ea256c503095912be28184ae8963140c258443f8a0a10fa1f9c3a107e50fde1d083f687e30e841f844838746120a287c4ff0a1d142e27f850a8a1b13fc286506b83a241aa94bc381252d0ede1d283b6a3e3141c8f8528583c24a1293bc38124ed4a261d59288a4a7073c92952338e3248ca92dc59f24b512463248490a40b0e74902520f8a92483a901c1e5240548be1bc922ea3e70e148f952b98aaa47928ebc4f723ad0a661c28298853f0e1414f44578a12115a12bc1e304ad096e0f1825a84b3078c12c44cd8a0e1332201c3a90805472e0f291ca88a31424228444f8a12113a22ac50908a90c261c18308861b0e0c186430f87060c3a244c3ab09110d361c0834c868f0e041a3434587020d1210ac1e1042908460f08210842f078410b425d83c60972159c1e505650ade0f282b689170eac245420f83c2083a1e6c3a707990c1e1c1830686170e0c18551cf8702473a15dc1e505750ad60f282b48573079415c425f83c6097a1e5c3a707950f1e1d383c687930e9c1e4448f8756123a1cac37f0729)) (q (ReplayFast.packedGroup 6 0x3974690859f01ee0fdc73982fc887701ec6b194811b3610ec6cf4caba94610942da8c8d07020e1412f8079014636bc0bb8d8e9937528c20d85b5191a34ec65b854307020e1464e822b290a07b43ba8745291a027c64d8079292d326e65b8d63290235ec1ed8c9a8b6b528c1d68d3b1ac651f42da8caaa8fb358c130947d1a7609946b754aba85e3272a51cd95196e358ca4083d31b3510ee2cf843b05f932ae6b1826128fa34ec66a8267294516d621484110b6a528a646cd631a7600f40148383070a323402b82170a3e47946ca4c8d9a7600bc01a803d196e358ca408c8d195632c2a4ac07d05f9092e199824a996f52546da4cab9ac6520465583db07ae107465b54a99b2a529e2148dba9c471cfc3e482fc995732ac1ed8e22a94b1e143a29450a947358c130947d1b2a36ec6b7842904ca3362a50c63d24e9527e0768112a92b0e0c6b18385104608d464e949f1ac65204a4a8d94a93f358c1c183850ad6085c00692b8a93b0e041c29498a9370b640f75499850609e4a4bc5a904bd52561ea8d9aa8fb0e041c1838504b251f412b54938e5a160aa48c7c30c6a208432a536f8c7a49e271fd36f0b05373e1c083831c7e515c6e7548f810a097aa46c07b013d16d638083810e160e0c1c28261291a14a42da8217002e095aa46c381070a098413382591add522e1c08385291316cc048825ea90f00bc16688169ce710ec73c84b51ce5348673c81731a41521606c8da4a9071fac3ba548187060e14a3fc57500c6085aa3ec529002e085aa3dc54903e2486c8f753f180fa4fc405154798eda1dd43b887c90e8a20a417e809f08ca16faa3bc07d28d951d630585bea8e701641e6547180fa028aa37c7c5076551b63ba8745014551ae3b988210ca151a61c0838328cf040432482baa8cb012495c4793a89a027a125c0010006092c3c981dea8c718b42118626a8c30e041c29442a8bf0e041c29350a8bb18d4075945b82264abc32a5331837e06c49985459837e06c40a654578c7e0ad2a2ac35317ad514e9bd80a2a8a301ec051544f8d6a197aa26c7410ee1512e024934ea89306348e054478c7a1b4432f544595322a5c1aa8aa2a887021412b543f81da50faa1ec039287951062b483cca87f00e42a6943da3a607baa1dc1f10caa1e5641087728eaf0a9c3ab8794a87301248f254378ab60edaa1ac6350ca950ce57d831717b550c62aa83b6a51318f4944542f87060e1402b820ea85b17b4309542b86ce210aa14c3790d2e206a9e1c1af036e4f0a3ccc355024a19a4151831305f2210c3cc87b0a84f1c5c98ec1cd263950960f181e10531508e39085910c4d190e32386428d871a5c36154219f2e4554171900ca757009c95293aaa83f17b42358614a7971bcc38186268fef022c04084308fe3073c05f93cb0a251f8605f87f70fe21f84406843f0dc6503aa0ec1d707251cee39d81eea837059c35884d0a8334bac1c8541782a2505634b833ea8271c4426d83f4a8231c64a0751c58dea471414e5391839e118c9c8540f839e11a428942fb8cd2049417d540d86560e4a9aac375048e4d52a05c7770ed5502687283d521ad501e2748b32a80b089c7f852bd86c24af2a01cec1216e08ac7f0475f905a1d7a918c08503c648c2a00c4e309c231e29ffcf3304e63fc29fecf2304e63f829fdc69526154fe60ab818ea7ef03fc07d81c4a7eb16041f453f3832a49ac0ac825ca7e3138c1fb53ef8702056c0e253ed82b60d2a9f5c605019e11529f4c2651a754bd60ac80c925e94f9e7f18f2504ca41fa9d9c12527654f969de8ff6a5d3091c1a8869f02aa4ba41a087a90f654f8e04293e18b52096a9efc1d125d14c3e34f930ea4ef056c93b53dd828208fa9edc1cd24b21c5c92687b107214e0e40d9382a483071c3a7876124814f6605f81c708c64f5e9ad93d5a3be037a9c7c715039e4e3a3b2c76501bd4f4e01f80b4860f0c1c0b082b2a7a301340fe53b58c0a4ed29e7c297037a0c3a183d227060e0ad29e6c6950d850c1e32384d0825b04b418353cb887a4f263f08812a78f02cc93553c5860e19c415c53c38166063a9e0c2a3245d4efe151833ea77b03d415952bba5761b02985c71126154eee952829ca7730eac1d484cea76f0a8c84c53b5819e0a723c4c24724b21e241a053b38cd20be29d8c2c3245d1006200816509a54d0e9a187dea75f019c07053138ec605fa3c4c7a90f114af60a88697262605fa91cc5bd08da1c4492992bd10261b9c91c53ad808a02d23aec4e90eb94eae127829aa75306dc2695369887e10f42af936907ed4e9e2ba806307994e9612692c9819e4b229d1c7470f8d1cce3998784a743019c0f98579048101560208055004d4e7e95d850ea73b15c41e652fb8d4a4bea971c1d125c54e6e3fa8810a733074c0ca53978ffa203a9cad1cd02fe4e4e3b087b8a72302fc06f538f8bd602fc93d538da1823cb41378feaa7171bf498d535382a24d4a9c4c15702b2009a9a9c36126a54e1e0ae8194a70b160403786110ea2038a3b2d1dd0ec94e0e4178612a703160403792c4a6ff056c93653718bda02f44068813249a4774416925926e2037a9bec6f30df61b629bdc74710554de635386d8a6ef091c83f46438c861c329bad1e508694dce0e9926aa6db02cc9b6537184da184a9b7c72d0edd4db62f08282a6d71ee440a8512a6d3) (ReplayFast.packedGroup 6 0xf84649455d87a6345a004cd391b7214fc6618d290c6612546ed855d1a36157c004455d8a120f1c2ae80098012106c2cb8d349bb734941eb8d1b289e0f8c6494cc38a0e51e265ace711b591fa60608cb48e6b118c05f81cf26720382004c4b5074216d43eb87350fd21da40048482996b1bdc38294468bdf01240b7c55923c903066dc8d072896030471b814107c2330a060c0c102de16862498d9882df39246d640c1818239240b784b51b59166e2d485e282df39246d68095036606ec283816f032a383c0bb8ac082df141c04a80c1036606ec2a0803707661efc3e485b502de0654560416f8182166c2838c71012a10bc22c84350b6e05ac0b784e9272a175c63984b78e2a4b621e0d2cd0c25030672480951cca39a47158541006e124c1d987bf0fca4cfc7378557085e03042c18ddb0c7e197ca4581771c29030622c8e691c9239942498e6f006e15041d987bf0746142425b8dfd18d6315c4e0847b08fa030465a8e470abe0f0428e87270bde01ec21e87e30b4132d628483c900b20f8465a4dfd9cd2155c26d84dd291635445f9865f0c7e376c15f86871bf9522e04a81b3037617840ca8e151aa209bc541533f812a4cfaa42c4b50b05520631f8cd581ea0ae23eac54f19a91cbe39787d505f951f63e8883c8fcf165c3f387e90faa1f0c1fb8001107951e6245928328eb004429191e4a8df0edca258687251d513e2848deca88f050c34753f183821c1428483cf078e0c349e8c52b056d397672e87c6a72b141c5638c7509ba31e29a5c5070a124b8604885b308054b0e31f82b88187005c05a40c18182030c39352618a0e124290ec5070a120f1c1e48529002e100a721c03d1c85484e9578656a3d3072c8e9ce9f07e931a628384db09ca31a263fc50718de136463f4e959d2a0e42754c71508da494c74fd2cd0c291d063a0872e9d2b4b843db4e79a6921b02738c5071c11392631e92829c1303dc2454491875612426fcc2e303dd37b602c83c89bd72b1c6f3c4db158137963588167069537863898695269537762cb85471c91371e0f0823a9b0b1c7490e4d8186460c326bfd3f724e935d66ba82cd059e3a6a6bace9f05c63aa26b9c51b090534de03e859728f11d0e3aa87429a631c0c3124d09a42651d2680c6a50999027e03e809e99f3052409c81c485fb01f42cb82fc99cf1664136926099bf15849e84cd5807a07c23c7c07d0b2e47a417e41df81de0b140ef878f03e1333696183b299571dd43e28c9b807a153c1d94b958a9a18d40f782a70f1f1e3c3b6476b83924e522c1c0ef0c6e120a0fbc1f71b1d0a9636881f98aae197a0fbcd3b1af606c40dc858319ce337c666818f007a153c1628c9b03e21db43ba87771e0e03ac1ce8a95195633e40fb833303f233520fbc39d0126076c1c08385172a07dc3938079293907e604981db07020e141bf82a506a62e5c0fc81f70ed61c9c2ca807904bd33e6075810e99570e041bf8b4916960d4c53c4c9b84c2098c1388cd528be33e22c1cd3b1af6160c6ca4bc585d60c6a396ccab03e1160e1c085830e5a34241628bcf06663402396c38106fe0b745e78bdb06a20d4c5a680b31535160e5e28d09094a37b42c186871b8d160e68484a51bda126c6f0863d0942379416e854f007a024c10d81ef0ee21dbc414872d1936098c2c186b50da237ac65bc5990b85160e049865f0d06155c6f38deb0ac2160c30584211bb9326e6f68de10c7a35cc64d9461196e37ac13085950a4239e432f4bc581260e041c1837f058a474c680849b094a128469882eb17862f1454a835101662d1a698cc9b0a9e00f469b8d7504e207c43b888291a6135f61aa8b4a9937326c6c28d7f1b02155ca234d759d2a1a1c7044d318b2e34c269bcd37291639c43438df89a6f360420a8d7c9a6334c46c286871ae934c62e186b5196e1484298865f1b8134062a7803d1a02518464d8cb704c234c42ca85210a6207c43b888290f4a170ca278d36a3a70b14199838107062f0c04982eb1b120e041c18bc301260e145ca81f5065e2bd288fc36d16cd3a062db827a9cf31ad42e14e738a9600ec73987c7076539ce0758e5d8eb2044a41fd46f107d395607b91c0952b0e041c1837f17862f141a98a948eaf03ac01d87569b9f15a4a394d7b9a760a846bd854f0a9a373a6bdcd951a42340ca348d7b094a0b8c90287c3104219543198daa9c930ecc90485be9af735ec6e04e43995607b26bdc3810706515a6b1c49d01da474a690c38107064ef265bc381070a523a658c49b076532aea37877499370e041c285a9291d323613981ec8b6b01f425a83f68877486c2df40939a7632dc2a18c8d294616d40498047083a10442138c9b087607b43b8882919560f5c72e8e7923de1adc9a78e809957528ca5380929937528c0498411083a10a42da8c8d1a7632dc2a18d63290239547248e430c16165c2df882b0eee07b410c822b285e32c2049cd63290210ec0498d9a887732dc69d8d63043208aca554093996e16d46468d3b0a8607b43b687750ee21f243a2882907ae024c2da94a3191a34ec65b854319b2369420284191b3e36bc8f7859727e1024e6dd8cd90386528c20d840f084a16d46468d3b196e150c6b1948107060e1488f81e10372326ca1780570086086410b81ed0a521db43ba87c90e8a32ac04980271ade01eca28843b1c92))) (q (q (ReplayFast.packedGroup 6 0x4cbaa80c469141553fe062845b0f5153f60e48365071953ee0f08238a9f3073c2318512a9eb53d453c83531691227e1b2889ea9ef175c21654f586ca0d3c53e412f86160c2409782128ec713ac3b154f383c2079418454f18b5a34d2a45c601291553be1b98a7e921b242c486853aa9db1a7c0aa84baa9d70c64a1554e982ba0642a73c0d1038953960e589eca9c713cc26944a98c9e04342544a0b88b6282a9cfc08904b54d0e06287a9824a4d0a3b1c6c10ec605f23b3c7a90ecd1b0e9cf86c2a6870eec3349342a9ab454c8a283d322754c0e27b93028e831d0405154b1803e00640685001824a12ba7c6cf8d29aa400481d5129a25240b47b082cf1ff935d66ba94b0a0030b3c1719000a6874d0c21f54e189d20db483554df836a0c3aa6ec4d3099a058493a54db86c63602a6cc7150a25535e38a850aa9ab3e347b3473b8e7601c28c8c03d07653c068c88f00a9a703f40e253a38a4e14949d154d18ac60f0aa67c467141d469e01e81ee97d3289422f8be8a32346441ea91a6a99b477c06d544da2763b741ea9144a62700d4a468ed7a89a07b2751c15326264f326bacd751d460b2c76b5207a40e0fda925c2e329990606274935b24960602a66c4a50e591d76388875ca9970f2c0658296a993280c4fe94c788c22802a62c05f0429530e03182128603017c18054c18dea4c52a58cd751d6549c603083cc818700340614fc5a00e49c47554f559eaa0b3c7e24301860208526c0c1d11b01409e75983d5204d49c61ea90088f9f1f3c289506ba0d648dc3de4d818e324dac3de40a5803e02d2050c1ff1b01000605280010141482602c9270907b20f490494b0a97f0d9c5a94b67a97e0d9c1a78b66a97f2d741ad8b74a97b03e415b54bb96460dd453452d981d64b62a5ccae914c60db456e54b7802e096aa5ac29104b1055e0ab8102a64311ac99041df8c6e077a6bfce491afd517616d945ca75750949d544438b56110a157c537055d52ce29f8654a67f136499f4c9380f6324a658c03b19612e561668b94a7f7136c9fd47e188be1f823f8c4630fe14ffe9ff910ea71f11949c7531f839a4c7a3aec35b0eb946eea1791ba9dff159477f5487839e521a396c54f0e5937f62a18dfc991b00d46464e8b80723a2a6c2c3811b0931fe01b83b298d331a463f54b18a8e47baa00c4dd2801471606591c4a6bf07349af52e786ea4b9a96fc45d25bd4c960e79324a5a7138496954ab84da52aa102c12f040952be1b492ee9a3f00bc68f4cdf844a337a6c0c12b1b01505e1b09416a6c307249b0535b83964d6a97dc4f325f54d0627a9340a4bb0e7492e483383b220ca3dec7190f794f8e13b93e2a3af141c8eb54ada95a52bc4c28353118952be1aa836d115552b64b789a506c222b2a55c07b0b3209222ffc5ff04ad5016078811c8acf15942b3870c978b086c15f8bc4a34b0fd49e4843e948f291c234845f18bd291e52c845b148d463e16b82db1d65462e38186fd0c964a528c3c0610791318e0da81ad0321292e525918708be11ac63151879496292422e8a5ca25b16ac2014eff8b46154429d4a4b88d2119c22d8a4a9df715b41e54ef980ba0712102c20506193bde11694049de7117c6194ef19de23bcc77f83db1df53bce7788ef91de60f5c77b4ef19de23bfc8968efa9de33be4778512d9dfe0f8c8c34efb9df6463a77fc3df1dfd44a689682cb05c644a2896cfb5059a3e2a7c6d18b225a0b8c7c6518b859a0b2c7e04eff87c20f548d24efb87c60f648c54ef99df63bfc1e98ef89df70f741e88efaa94f024c10e8c9ca947190c15c549d869e0d4c54f53218bd602fc3dc87b70e9e1f8c416932101c1525e7d9902905c646c2a45c5fd0a75521e05e846d27aa494a42cc71910b151e62de870f0c2516fe05f84650bd610fa060c2fd0b2e10e406085be8e5b00f4396546f810a0972a23c723256150ce0ea8398a74747640a6533f90ae4e5c286533990321eec91952d98c6a0a9a6b2cd65243b366490cc55b28dd4786a1c8d069bd737ac5614e8b85ae07ba6b9cc5918ee118c5294bc7a8662f1a2dac4b51ae616d26b2c3d31ac939be20f8e3c9acb14246ce83cf1ac939a607a811c9ccb0f2400691e49c9b1dd4783810e9c8f127432a4dfd845607ba6e4c1431a0d1e563ca81ee9b4312647274d838a120f1a6b8c22b290d326610f822b193134d6042825a9a13342415f82d11b9934266f782c51b91318662a84e518c133260e791e0996b39bc25a8e8a8013002469f4c9384d205dc0514b8b89c6157e2748c7088f718cc9084009801236e4649847b0abe34d25c3c47518ad157e90e8e5907b60504664447b9a0e35c4004934b1926360c6dc80950e121bdc313827d196a07642a1847b243a367223dc5990abe11ec6d4840507a6366223dc3a30a0e182c6848b8708f62e2a6b8c009269635c26c1c27304ca360a649c009081236e46498009081e3662004c0091a0e34fc72680351b72150c6d08dbf04e6391c2cb807d1bf9391e6468d1f0452391c64f4e4d884a36646dc841f1925391e09f8d8c9c6f0ecc9d180a29bfb141c3ba87710e8a20a405185c31bb705ac696c6b509f5347e2a192189a3716a412e4c9387c20f4c1ee8e4d289e32ea3f4c63f054915760e88719072248dc83540c18c1211c2004cdb901821fa46968d1f0012345c2ae8d1b289e) (ReplayFast.packedGroup 6 0x574e219816f085d54b6a96914caba30f5486d55cfa16a42e435b90baab9b4e9c14e86052a41572e08d8119070a4a940e28159268d57260f0829e97d32fa4235845d143d571e0e692daab8b0ea41d28434ab870d6c1b38c18ab8307348e65321839a1c5c99091ccab7f506406f55bd82560532726c0391c9a07baaddc51f238f56cc22751a18fba4b725afd1a1238e2d341a78b5ea38f0d8c1a88bcea3432dac8e38bda9ed33da48d05305a60a038aa8bc52b2a2d5636ac690d5221a12947c055b98942434aadbc51f0a52178aadac07700a6016422a5057a16e415c7f055b3879a01748f34d7d96ce2d246be8b54ab63016403b55afa1aa0f8476755ada1aa440424d8f80ab57178436d55a9838e0dd404d8ea2833f1ed43d8879b0f4e067c17c55a78dfa1bc431355a58166065aad1d1c92181568637e86f10c5516362c58585248d161e2c3858d248d35966b28db8a62f1c5c98b838aab3f164408bc7210c5904462a7849b01da50f2001c11700060442acec5690b2547a638a91e8ab3705cc0bb8f76ab333fc47f583d71fcd565e5348b2306c22c3a569c35515a556561488fc0ab271c543888c52ab232cdc59d84e314e13f1e2738fc6ab1f442487183d321a956162c08610aab33ccc1329088a9ab5354aac914107a2452a974c1d125d140e62a79038a65f17cc99754b58b5a52d26fec02f1bf932362a48c8ca6071a9498154c38aea530a9c0c46b2701557679f8f3b07a63ce28a9d0b721560f4c8565059aaba5362825d04b04363fc22b2c6190ac9415e10f90409fa3454c82b821f2019306e11182291fa12dbe82c915d043e403a3bfcb6f2b0a306c1328f34845f08bc3bf87b493b327444ec847513914a4e02c8efaa47b04d40e251b7987a2ac426e8c3aa06349a42174fc180ae55ea401c4ed0f83200c3e04f49893a3d227b4d1b709363f027b1cf6320623da27b1c499094a3d8a04ec173022a001c04e5065a0ca48f4949558dab1a3e1c24f8f78ab1b128c25090daab173fac87d821f208d562641585c087831c541e094d6ab0f15bc10852cf8e2a4b3c309558596de099c60d555b8ada111c3034b6396c6556a96dd2db25d956060e89580ab072c7c0e48a70ab03072c534557fa16e42ac1f08ec0a5b74b6caa9557d96ca2dca7e9cf131eae05cc7f74fc789b229ba7ccc1e304f53aee7c88fa109323e6275ac2271d693ac621386d29d4b3f1c75b8eb11d4a088c7554eb79d6e08a410d8eba9d6f3adc7714fc79f8e08b411082271fa53f1e82d8fc7044a404282dc22b043a416a81cc5470a8240e28cfc5430a92153c8cf557b8ade084aabcd113094a3e1275bc21f1d6d4996932854d0a9e436a8add579094a126c8ad5579a286127489e5031893640c2943c60b1da5406e9438ed120363a9a943d579250e3f0aabcc22b043a412aabbced104523a9a832d293093a1294869501b8456087c75a4eb98c66195a756d01b1dde3ab410f8eb8a037419480d82251f91419610e822b20c9407e80f8f5d093a4092ab3cea704ce3af2763cec721a255dc7624ec7aace55dc1e88ec6aacf559c765557787b20f7c8665575a1fa099c84245658aca55ce2a88592aadf55bcab8cecb21f60f84868556faade0f741f18ec4aadf3b441ef90d6aadb50247688ec707a63b12a04d40907b60f84866556b963e29c41a98b12a3a71c548e9517ba2f63bbc77383dd1dd545ee8bd83e307c245a28bdd16f07be45eaa69c1e529a555a613992f6a87f1274a1f555baab62ad2ab3c3d521bd559685590ad07aa3b02ab1d0d921ce0f54769555f9fd609cc796508ba116557aab0d08104ce3f92aa8cfe704ce420a872d1bd2aa2435c1e890e4a37b434486f83d321f5422e8de908b04c63fca8dfc269237e422aaafd07f2192099c7f1555d8e2a3a7aaadcc1d06ba2dc2aacd4d507ba0f5c89c5557a7ee122a5b2cb6515160d445554fb79f6e12647d555558e2e0e42aa9c7170c2548f691e8f7eaaa30f5c1ee90ccaa9f535caa6d2cd0c214dae9b59232aa970744aa4c7190a2648dc9ef4b6396c62aa41a88a88aa8f0fec2285545a5b64bb25b2c36906a62d925b1c36906a62d8a989c26526254d4e34a815309c612ea3d6d35b0f5a4d4aaa1c075048554a638587090b5a097ca9480890389067e0cf833e94530d54514554188b6287aa9fc1e304f154f652183731439014602881fcaa670d9ca99553b86b20d6c55c4bb9817e02f45dc553986e630b2a9bc4db156554d60e88512aa670d6c60f5531904a1afaa69d4d3004d54be121823b00e6085a331c5e10cc55336a6683f4aa5b3b941ea9142a9a30144a6849f593ea0d9c1b689ea93eb27d41b28a26aa57116c5264ef39de628fa361c4e90d85534e385870901f2534aa94c08d2a451f3e3e783e8aa4f2f745e58bdf10ae2f6aa92c63f056d548e2d6825eaa4315b41e3551f9572137462642af840a0abaa8ec34f06ca0d9c55654fd83c609f20c0c1cb03014e4e0e4836529fa4e4c0bc550f8e161bf438486f52a1d46e68ce91b907a646aaa8dc08301020712a8cc047016927f6500845b13f9545e02e83caaa2b0a8c9d95513890e1342a88c08d0389543e9408216a9b7116ca6d550d88b62622a85c1b70699542608f830eaa0f1bf437a86d508561b5a9e7c1e303c207949e7550388b60eeca818512aa0b15942c95503a792)) (q (ReplayFast.packedGroup 6 0x4ee44df8537004a0c844b182b724ee25dc34f82a3288e26344dd8313069e271c334819f0f790c8638d8537004a19bc190898d25420ae435393ed0db24dcc13b93e3120a0d8c0e9812b2bd2364c14a48d391a60d8c46d567d8a3e14ac2c2959a861319bc18492ab025d59ee3228488acf31d349da567789ea0642ac8c1d327dd54761b69444a8ab5114a8e94548e4b075c392831f073153a60e994e89f8f3f1cac856758d9e1b24386567385ae0442985c4e903964c2ab38c08f0805539e2b8947284fb107c13e51278bf24a4a7c4cf89224d53862d185a50e19279ea7089e6a33f546ca7350398aae18f432f4c2f8bbe173c29d4ad3a4c614ec2d4829a95572b4c555836d185d2b4e1a98ad296532ca42318b38a047467c81c90230a7a4082b37c65b0cba14eab36c46d0eb953161b98c20853b16a414e53c98e3a18b27b3c6f30e0618b214ecd1b04b2022414e4f1b9e3605cc7b34efb8bf23bea96fc0bf25be4f24af053f58b5209dca37483188ce536440887cd08ce4fd2307c8310c1d499e09594c4a37f46fc933484990923fcc1378f34a24f449c81254a5a94a339ab35c441079d59a62c595eaa24b0854411805b05353e9e2ad865e9f1f3e3c16582dd22493e3e7d382c51f1d599e3419064abd319bcaf45305839a0da404d9304a5d74bac06e566586525072b31c35325dd3a8e2718ea2a70b11ac9c256618a4214c432f5445a88a5474a9d8aa6acbf127c63f4a9585d60af454a565d8076397299ec7b90fc611942f580bf267a02fc23287b90f6e1d3c41680df0c2602542db8432acb70a8c88a56599aca18e2b2bc1510679516e31980ed28b5066e83e9097066642a206ec0dd0336038a3b5c71302a6138c3b544bd87ea4e5c25e56558bf2594e237862caca31c941ca564f859e3fd2aa6c51f0a56197aa88c46d2a9a494a190c7230641095e12b80892a21410610d821d1d813ad675a9040ac9b17b474fc7152bc211b474f564b8e2a57842369370898313042444d378a9234da75dd15b1d7559262948531057204ba153c0ef054d591e3818fc1061959162c88628ac8711742f587a8ac8316242c7853aabbb10bcaee8436a24f3e2489382cb1f5d34de01a82731a6d57260f195c8ac4b19bc185559ba52a189a5e1c2bd178550ce2a4843b19194d0e2f99342a6930c5c0fa9040a5f7566c78481751e4947062848a4a83bb077403d87269d73142468847958a9a1e5475c448381da127431984829b9705840814db7abc248dcaaa47fd89be215a3f9c7fd0fe5180e1c286030e1934462b483c699170594b20444d889a58ca609cacf08d627c2226c44d0d024bea27ed34923990c861909432889b140c27f844d18d513de1fd9328889b140c27f84f715922fd4086850118fa4bec27e8db7191634449b78c132542113407a813b2382295c65480d919c9304e28084ff0a0631f460991371b960a8c61492b182ce5892226c66f254204ac31f8cd502ce4ca4914844d038936de1b292b1188513de28184ff25f6140463e81d309ee320c0ae8bf52c86197c6db83672566310ab21c50309fe18fc31d92a10692304c614835b0546372ab12c6b1069113de0ae91d709ee4dbc0c94db7a5f6140c27f84590aae154cb128c811c3a182c6db564182c2009ab1ec3fb23cd4bee28084ff25f6140c63e52fbac5e58ccb2092fb0bf2140c27f963ca5f7140c27f845923ce06dc97d8c82ac8358e4b1fcdc30a0613fc3278bf4ac7b295c2358c80a753113c22886fd275134de69b920ea653059c994563b89e61332b1cc50309fe31aa356c6a90d5a14eab1bc5f923cd58d62a684950d760b7c75c56338a0613fc2828c5cac63140428184ff18f958be280850309fe31f4282850309fe0fec62e562dac2258ae0b987d70b3f201427743f9808e479203fc5050a0201fc2cf83f8ac53140c27f8c29170a0d7c641562785b652cab0ed61d192920061f888012c315896282850309fe31742fc96238e421892a4dc2292935588613887a4ac2314142809610ac3f0504697561d828233f2b0cc50109fe586223fc5010a0618cc23f561b82823452b0cc6b709d9585e0a08d18ac2b147ca3943f18a0a14042cb83f0ac2708a4745561180fa0fcab07c17309dd5836280850301da1202b05c3f310031f2440042a78c6e0a9aad5c4f92b5558262cb83f6ac0f1c541fa56058cb61974a455603870619bc38653278b964c9aacfc5fb2b3d580638b95dea387162c2c2853a9ff7470c10b4f899ff60b8c1668f88abff49440f84ffb9eba0b3c7fd40c78bf647cc0638298abfb190c15a543b8a9a50eaafdc6450c821c32063c0c704b957e62b582148c7318ec31c870c82ff071c1ba809b02fd57de0e695f586d64732af9c1cd08be4c02af8c721244157be0e68351239957b61a481030d621aac24452bb8e22139432786972576142a963c0c5258d4dae38b81d108ce4daaaf5c66d0cd614ea3a8c46b0e2e14443a8941ea5531c84954866b0cb61a3a309c5eb08ca184aa0cc1cd28314b160e680bf0e2e17ac23292c4abd30c9c8ff55e7813e47ec17e5419a8320382af2c32f0475028633780a0abc31c54af055e38e361b4aaf0c1cf08da144a243c48709a9577e2f680bd2701415e02392b8a097415c825822904463f0aaeec5a70805576e1e395212bb315c438655d7a3ca10daaeac0d91e6d) (ReplayFast.packedGroup 6 0x248444280bd004614cc0e78945290e037c26e8749115e4934059925904b623fc12383bc82f7042c04a800b1346221423b892109ae521c4ce410b933a002c4d1888508ee24840bd84d7290e1ef44d3810b09e62662085c88508ee002c4d18945039e24842f684d7259e042c38a925326e21ef4754853d0f1e203492688470ac249642cc87fb134e217c1cd84f9242222bc34c8834877b4dfc4b8417b910a25140e784771242002c4d185ed2b8a16dc25b410b910a25140e7800b13461c5423b89210bda02f426b80dba4a63aa48d2881323ba0f6c070400b88ee248444280bd0f7a269c1d283a91f7a175c7d884f9115e26740e38945001610c4237898913223eaa005c8850f7a269c00a80231f6213e44c685d70c12025421080b5231209844c487bd134e26744a284f31332140427c88af02a6071c26b8fbd08ee248405e837d10be0e6c1d283a71f56203440788130fba1cdc92491dd087e10f40bd80db077a0fbc073810b00ce002cac48f009f6326343de89a70bae3ef423b8921110a02f41d283a9117a10b44cc899d08b211bc0e784d9131214344c8c80d0fba10fc1dd89908f7b46647d887bca31b11bc8c44fb1933a3ec445784d709b646328ccc99d110a251622c846d08c6268c8c489888f7b267438884771242221405e81cf07ea204c8ee87bd012a037a3dec7bd1289464e12f827e8f7b267444281cf08ee24843de85b70e220e941d48fbd086211bc4c49503132125164ce8711110a073c1fa880d249a11dc49087bd0b6e268c2de925911fe09141404909839e4f541fa47bd9f6224243de819f134524264ce87111212135c4c6894509ae464c4ce871110a6205428551938f7a268c4ce84592a1a46261d383a912ed1ef64ce87bd09ae46224a2c6bf0c9e25123dec99d1f6222bc3de899909b6462623b89210bda22140e7846d259d24261d483ab0d2e24227dec47712420e9c1d485e50bda17cc4d1937313113ec64ce81cb0e220ea41d5898d1f624ca44b8815106c21a5c3b189449f6326344ce89991322277627481cb0e224b4c9cb850e918f16dc9e644af895e277446347238e464aca181c30304293c0e27384d9111f21943de888e93bb27744f14477a88e11da4eec4dd13b9236e81b8fff0586403a45ec3a9075634023aed35b0eba17c2257c4af09c613a44eb44af9186136c45e4477895e17ec23b48b7848a1eb2257c477110a1a7c4c480bf074a0ea44ce81cf08c63ec445b8435012a3ef447f80b3115e12bc4d3871109d2236ca6644af87520eac78184dd095d3ef623b899d07520e947d888850d3e262423188b7086a0254011801504c202d43de8999131a1364781c463039e3c0c28648b7839e16dc2ed85d711fe269c38888b7101e20947de88af0f7a266426d91889f7b13a47de48b7a6b6504c45b518d8f7a26627d8c69f1312221423b899d08c6073c26b8fb10b6e176c2eb88ff134e1c441fa880f104a3ef445784f5133246269e6837112893ef60e7871107ea203c92483a907560dd40bf95a92616053c4cc869109a93ec623b88851f62236e037942311b53ec64ce8885039e1a7c4c4846325323eae26b850c9e07204c8ee93908ec704343278762895f34044cc447793461a7c4c48885133a4b7c4c84123824611dc2574ef5839e03844e5d1dd102657824dfc3a907561a94b1d497b89ea1ef234fc6050d3d24264b886952652266245bc9990f7a22ba3c1c3bb0fc2485a34fc3a70752033c22b419f833e22dc484897b074a0e9c1d58f031dea1e0c4df89cb0d3e12641ea91a893970e941d58783137e0c84346928d074a0e9c4e58fab2312466c1ec8621231926fe1d283a7137d3eae1d289cb0d7244fc16a895a9deb007400a8ef50b2201da77ac3a5074e46e40a083a507563bd48c9849d1f553c0e29b85250cbd3bd61d383ab1dea0f4c8d4849b1f613bd68d9849b1f79364e1d383a90bf2115a4e5c3a7075612648d483d502823c0a4dfd1ab07aa46724bdc5d70e3a1b6437e86db0d06189a469c8d3119524263de85370a4a14cc1d2852d075224244eb84df13c61c742eb8435085a1b6404a80b308b211bc3538893121a26c44bf80bf24ae26740e6835101be4c743a486e30fba10fc1dd89cc92131ef41d283a909ca13644ee871d0bae10d436c80b30d4e223c484897b1172495c4cc48b98e32504491b95ee916f067c1d483ab118622dc27284d9118e340445e48b79186219423483a7075222e48d188b7116625de2fc844e9173067c4bb8025002a0e9c1d588b92352126c08e8fb092ef0e941d39189117322dc23788b2916f0eec45c47bd82ba4ee234fc3a5074e466477a83db23110c861d283a722da45d41ea8eec833f22dc4e38321033e05744df815b12ee222c0e7869f131a495c4e58d9306b6251a34fc19f11160c84ae2815d137e056c4bb814f0f7a1a7c2f089ca8d3f1c644bb869f120a57bc1a887b10f4e0cfc150894727824a844b147bd83a20d546c94321833e05744df815b12ee06dc4e39447131a222c38c809506421ef44d48463016624141a8931c8f7b0e9c1d484570c0a249c97487bca6e711bc2274321874e0ea405e80bf06411b7606786dc833f067c4a34d93874a0ea421a842f0b6e11649fd432193521b74493419fa732067c4e5832106e21ef605989048643271c0cf89cb277226fc26d90c4833f)))) (q (q (q (ReplayFast.packedGroup 6 0x185430886eb0dce17942f691a50b6e46a422b8475016e24bc06f9329012a464a1d8c39b0d3e042c1d283ab02820ec42bc868320ca2724445964d124d0ec63de8719074a0e9c87284592a6a204c8ee806707361a7c08583b1112e144449b43b18f7a1c641d283a721ca1164a9a881323ba019c1cd81d107520ec42f291a525aa115a1d8c7bd0e320e941d390e508b254d4409882d23ba0744071814100ce12dc30a85b70762184e06e847b812a0a0a1d8c3a5074e43943de81d108b255241cd843911160ec42108f032b1d0ec644583a507620f4c7bc82d310e911de1cd869f0f7a1c6408583a5074e27448cd892b2a6a17b440991dd105a18542bc956d00ce1444446439b8f7a1c6408583a5074e26d4a9a8813105a0e6c4e889ab0bd618542bc83bf88e243921cdc3a5074e0eac1cd89a9077e3b1c87281412ccd0efe08584708763038c13083a5074e0ea41d590dd219a4384794849309360ec48718f7b2bce107c0a095628737042c4da83a7077611c486f410b87560e941d3810b23123b1c87281410d0641944e389a913760eec22d90de8217116439080e307561ef41d283a70bb6463408589cd138e26c444983bb017e073486690e1077e126430990e90d064ad2085c7210f7a007400a81d10e3254d440888130fea47741cd8477077e02f405f88611356248c95a85790b221a0c03b88df00de042a23bc7bd0e32074439083ab074a0e9c44688891c860eec43890cd21c24ad424c868321d10efe1d283a701c2019c037956d10da1644341847721d21264866439b8f7a1c640e889a91376222c05f92171c8657cc4b18927014223820bdc6212ad9042e1d283a72ac621b43de81d12a921c64071826107360ea43e78ec9244a3b541df85970d7211ea071c10b01c6217c3de410b82f6038c3de810b113221f443248998f7a07441d283a92a924a4422c84d729ed21f607187bd070e0da41b1835110fa0c5c469487d9282042c1d583a926520e04071893d1292229c4a595e902564dfc0e9815b25460a3c0e2894708ea36b2085c7bd01c621f408588ef0632256a085c7bd03a20dacaa4929108d2042a43ec0e30f7a2196465831911ed217e4748319129d05ee29280e30a5a164c00e83a5002a0e9c03b956c81c7217c0bd87bd01c6268c43289e31132274c4f292df1f6224ea432c7bd06d6219444b889310f3074495948658f7a57dc3dc87b7102a20b4a0889e1131211aca3c485f81c61ef429b85250a6614b442f417b81c61ef429b85250a6614b40bd885f920a243448a84e51f564a420bdc0e30f7a05ec4f181d11e0255241b1895a877b10840c7417b8f7a0dac0bd889302164a420bdc5910f7a038c4d183a5074e0734afb87b9102a1d3ca088971231a26c422f940901c1038e0bd80e30e361ef444b88930b2246342eb81d10e3222344448e43256a21c20bdc7bd039a038c0bd891113c211a4aa4836312a505ee1d283a70b2246342eb817b08b20ef4ab646138f7a1d248ee87dd102650444e6899912650ef603385910e361ef495a83bd0e92477492688132bca50440f98933258e26c2071c86508d61ef40e687170c120e941d3887928225524409881923ba20b43dd885f0b6e50b4aa986130c2217942bc887d09f222cc04a842301c6019c77848b3874a0e9c1d49017085e228e22b847090fb228c34f890306d222ca42fc7bd039a55240118533074a0ea40bd84710d3e096c43e8435237e13e442f487d804614cc12d87bd2822204c8ee8015012a02d49af937f11e622e448e417b80460e9400a83a902f521e64c489710a5a14cc2928537121a11ac3de81cd0e2e1c6c4df89d710f2019c49080e109f247743a787b7106e57bcaa9897f0b6e4de243cc9cd138e11d4436c3a5074e0eac76690e107aa434a432c86508ce224a432c86d112618243de81d12a9241041b480230a6621e443e91ab10c921e634f8a4b1112224c44b80a129b2223443c939b242d228e47994af11454ba639085910d1d4ace2339548a0830d44aa44eb5a0823ad294ec511266e211a3d0c7a10edd4a6637e86d6a4ff477c28852378cde0c328dcc7110a1d46ce3df9204a3531a7c8d4837d124d46ae12d937e8ffb469c3f987fca3531a7c8c6892711162724af085ed24fd469e23a9000a34b17ac2f688890d3e21c28cec1d3031d466e234888ca3334ce4a9a49b588b6119c4da4fbd87a63de27d8c1cf2c953c06780846713c93eae1b3836b11ed26e638895f7246e53e249dc9b90d3e24ea780c45908b646244dc4e438be6540a6c9c58108ce48ea4b8c0bf017a25c2666c3612539269ea98880e93471c6438989e2933b1c4ca0c4999936226461dd932e931b1c5c30a49898bd617b44b8c9b10d3e24ca4a2c6950e261b02490c8c3260a224a47fc1bb0e19238e01e854f199a52123c8c54f234d0a9e17582a70f221dec02848bd8fa20bf2457c15b0689121628185010909227e0ec803500fa4d92447c1d90a92165ca0581f0910b153c721485f913e23da41ad51d28a91ef6a23800a8d330c9c15b4121824211b49ab443b805e152421d81ec88ef238c1dd88de887f153c0f640518ac6014221ec68f0df61b521dec1cd077a038405b8d9287df13e49be43bd8a2249bc491417b885a10c427c80b48217135c27484db111d002e4ce87bd134e05ec45e89990216025423b800b1346) (ReplayFast.packedGroup 6 0x17ac28281e503c2078ca1282971122221c38186f50dfa02dc0db93cf069a259c4be891b262a266a48dc37b03ca07840f18717039a427c842904712330ce417ac33b05e60bd440f491783c2078c91a490d85ca07840f1923512192456330830e92231c4cafb490d85ca1ecc4868911110e225423189b29223149c297821903c2164cac5490d85ca1ecc0f089af13be224444392451fd6411c033821f288e4b144cd488785ca1ecc48688871121243617287b308da11944d749059ffa40341608f6090c7220443d835310c523de99292e3110f118444348f189d24b8a460c8f113aa230427089c291e323c445d84d9116923c626e84e7137923861aa88fa91bf160401148a1914222741a988fa91430d441b488aa90df23f44d2835f12dd210e0f281e3068a0d1c0db86fd2b911ff64a1895706aa24fa3f9c3552b811ece06786052b911e5e3f988568b3b19a43fe42e58b3a0b94a23891f122e24341c487b9102a24c4a23891f282221ba3c2cf2d04ca3faa2ced447123e0744498438d83c64f9a172c2e511e2511c48f8363122d0b960f183b105c90cf60f1827b04f216dc04a8ea285cf02cc2ed94fc85cb237c3d982e52b562282172c91705ca043449242e5a88e247c48b8365039224d438b890d071a1edc41687b10f4e1ed43cb87b311c2246c0a886b504c2210c9c9833f05ca0b9c19e86e70b3a153401a807b049224c43c287810e8a209ca468cb708da554a470c1e503c64a5a421d447123e245c1b281c9126a1c5c486838d0f721d8494f82a3123207940f084d70f66237c2f0812b20e20c3a3d9c8df288e247c49c8905114207241b6891710861ee43d887610f4e1ecc496810b1236505c4888105059e23823d9d447123e072442187b3104a1ee43b087b50f3624341b681e102a6138c47b817d059e57a448c93b312512446a23891f06da07240a88179012a54fa486d447123e078418995e91231241649c9447123e23cc48d8355126a21bc498932509ca2492481c0b32a7d237e47788de91ef138c4a24843a88e247c1b381e503c2210c1888313236a2462479c1e503c622ba477c1e30bc209ea475c1e1208523a609f8eac91c307947c7901c8217059c08548df8a4e14e432f48d3a4fe5042465c56b046a4a12461c349068a22ce2d88d34914f19dc340870c9133186c3118638912f4e9ca7391fe9127128424d9156911b17ecb23488b8a9e15047f848898cda15da43ec469144121c60d781b7032521b6021807690d31c4c73c838a90bf002c35586af238520e62fc87bd8e421a343164537859a50ea299c4e109d6139c6434525a5f63dba257c5f9022d0eae1b08be487533d148bc81731f450e9e3909652874b1c84313419f839607240e38a3e821707940f186b10699008e38b8e94802b005477383db22dd00561ea83d31ddd002e0058015129d002e3de800b00464daa00ac0150016119c1d44015802a042c0cf8023074a0e9c0a0814b29aa1a0ca1043a988d6224a085c023074a0e9c0338ef10d1a12bc1ea913a803b11b49b14015802a271c01185370a4a0e941d383a90756042c08688c3139a00740a5915b0d06197c98189d708ea451c299913c8217273401183a5074e0eac00e814b02823aec7c98f910d060f4c7ce401d874a0e9c00e80230a6e14941d283a7021611d44eb89bf13c6197c327952c88ef0f6c89c40158f7a1164436400b802a11dcb32800a8a5b164411d447788ee005401183a5074e0cbcab2447787520eac0a5852d12a620e44f0932908ee0d3c4c1452d8296005401183a5074e16448a940258e424ad200ec68d2ad9005600a801d00ee21a4012852d042a217c00a801d00ee008c1d283a72ac9067e01183a5074e3bc43468ed9033e3b6a434c8eb10d221c422c845f2312237a438c87111d121d62f994fe90e31ef4436c0230d3d217e346901a8d3f1c648cc44af80460e941d3913907be45121cdcedb07a63b8a190c3d507c2452a0cfc3d11db900961cd885f003a005403b819f2bd2217c95185fb0e4219bc19392a1025607cc1c180230a6e00941d283a7075649f4947870d0572480c4368d8509f612bc75d952d1f360c841708946833f009400a811d064e050408595e910be4a8c2fd869f0cde4a843de81f3074e008c29b8025074a0ae40cf886d2a5a21c424c90aa90e3008c4e389a9120a536c4a3486d8a6e14943418d651b0a197a0cfc16b004a09340cf8865a89209e2430c1410485217e01183a7074a164419391528763176c13d439b87620c9c1cd883980460e941d383ab028227244ec8ebb228e44f4341853387a645621cdd2a10a6e00941d483ab073511de01183a7075236048358459136a135c9d443b1a5420c9c1d58537004a0ea408589d907374ca415c410b80460e941d383ab228e44f41ea8ede81c719a48d3402382161ef41d283a70046278438b8989112611ac07186150af24394ab6847100ce1a7c499929d03e657a44b48313129d038e011889312e2042c4f0846b0f7a07344e389cd106e038c3a789d701c211d4033886c81c720e43dd810b13c21ef41d483ab265225fcb31897b1185008e3de81d1074a0e9c1d88ec708b25524436810b07560ea401189d9265226fc4bd8aaa8047038c1d283a707623b1c3de871908b254d4409882d23ba0744ab6857910da11dc1cd869f09fe008c29983a90756)) (q (ReplayFast.packedGroup 6 0x9ac123837b03c6422c0f2810b252e0e342eb84231302119c860421d82164d6410e81e503c6042c94b8389067a23f21c4c8ef0215087613081e503c6042c94b837b04390cf6450907e843b078c83f410b84d60874085824703c60cf483f410b8ed6042c1c4897d09ca25d21c4c21d03c61ebca23876b071225bc3a8833d0216431427a897d12f207446f04389867a087413581e307111d463b5833d043a09ac0f1875126ee22aa3a8c76b02160874a23826b0ea225bc0a893550f561d840bf88808ea31dac19e810b043a09ac9b087b10f4e4d54948897c8713091c849838908561d423d7c5b721151dae10e81e503c60d140ad833d04c2008400987b28ea3218c10e4389867a0e3410e433d82160874130944703ca078c1b5837510de22bc456410b843a511c0f281e3134a042c1a88369130a22bc462410b843a09ac0f1810b11da23ac0fa896d10ee4ddc4c2410b865e08741359447134a07940f18751048e2614085834510ee056c4ed814f12da231428081c912ae0c4c19e87b907111d460f281e103c640f4846908f05d646d44b646618f5e25721a3c7b7105a1ee43a7826b03c6554c421935e84970d3c125433d84d60df40f281e103c60c4c88a9051211e0bcc14381a884970c4cb2d421d843a0cbc10e8dc70af2078411c8067067a092c135886b0ea21644487433d843a511c0f281e32a7e09ec1978dc70cc21dac19e8591120652b420b8423068e0d1437e81b723ce292c858476ba88e21dc3b5433d8cc2092c19e8367062625b219ed447049619844ab87fd11e60cf2330c21d065e078c13d953f03c208e421482190a5e0bdc8548fe3057e410c85e82eb0faa1db43bc805128e642fa19ec36706da2292125c21d288e23f4125832f288e2694a9f866112de042c4ca886703c609ec2db8dc70af2164419e486789c602cc45647af83ca07843d74661a88e07940f0866112be1ebe19291b48cc3511c17b82a312850bde0f290988497511c47e876b288e269447988ad06e6250a10ed44704960bdc4d2896f043a0d6c4a1421da88e087446c42f785ee092ca238661122623ec43588950e260734ae08d9111211986a23953f043a02cca56421d8036078400990431fc6087403b8ec285ef092c135837d03ca07840f188ed11ae1ebc38988672086364483f9099017a07343f9828906721ee43d881a92852047c17b8661061e235219ec26b134226542f6833c912b238447e48918f721ec4135837d03ca07840f1904320fe42640fa8289050e0ce447c94290352221e3309508909b477c9af47af91da0d5446b476b920652b2307c0b311550e2e0598278867b1c3c307424b849623b443b896d03ca078c1a2815b118a09ac0fa9447134a0784821836512ad092e0f281e3068a056ca23833d049622b41b388a4866300dca28424b84d6511c0f281e3068a056c19e838b10ee1dac0fa810b06da0dcc47e899509c6092c13c81e1066210ac8244331866207840f18fd5207e41ec20a907324b61e043b684270faa41ba125d44706da23f40f18e8083bf18dc12581de8ed7257c1b688a8871723641b6889a867b511c135876b071607d419e88c88ed707940f1834502b60d1c34888770216257c47c896511520724271876a871707847e481e5209e078c81e834502b60d1c348810b0662511c443833d07160c5416682cb20a241a47b5868511d10cf60f281e3068a056c08588d911ca226c38981c906791dae3b5884326990e2ea238331021607940f1834502b6078481e814f04d6224445688bb0e260c5c1c587b90f621ebc92692c7112a213497e489589be22d2448c1e11f92078c81e83311122419c44a90630826109482f905d24b649443ea4895821613a427189d491230784a238331021607940f183470d220d140ad903d209e3f24740888791fa2324483889d062e138c0e4876b10d2378401a82cd0a9a57fc673487783ca07840f18347068a1beca6f486383c6422a00ec5b70039183e30793cc8ec705443b141d583aa4e1a421c5b7012a0a021d8c1e307611ece05a838c86f70dec3d988fb06de22aa3d9c35706b222721bdc8f5127e0d7445242e586320d3c46b426b85ca1ecc135891708e109ae172889104d6221c4588463122e2252135c891121a0b9413581e503c2078ca129235052e219c38185e50dea1bf444a80b7036e4f3c1a6931510f61c540f1888103a20dec4358351210a3fac13392da86f722040e8887b10ee13fc421837b03ca07840f191212122246483048439206218a135c90d05ca07940f081e3284a0a5c38186fd036e4f3c1a6826b11ae235446782a3213d09ae172826b284a1c0c9e786f510864c544af484385ca09ac44888dd121a210c3c1898e91bb5304a124843a84a1bd43d98987262a2372135c891039e13fc17287b303c2078c38c826b11ce247c47b93df1086509414b87030bca02dc9e7891b12c1247e13581e503c6247684f83332109239e4588917284a1c0c9e7896b0f06273a135c2e5112209ac0f281e103c6509491a82970dfa542c4c048b18f6607840f19235136509ae38c81cf0f66079413592e327be210c4b9810b135a137426d88b124ee26da421c4d7267909ae3d981e3108625cc13588fb2a7e09ec04a85b7271d09ae0f188e7271e09ac1388fda91cf078c134826f1fb5224617287b3135e2434473891713be) (ReplayFast.packedGroup 6 0x1bdc0d9850717f20d8c1cb8c4c8b0706ec26b81b3032a064c4988937126631a425a86f70b06136c5f98363072e31022c1c50718ea0dc45f644b59ce2141c2848e191c2e107420584231c1e385470f8493096a1f9c62a8c750b061adc6e68e2101ea44dc19393f107763842499c9370376135c0d981950166141c49d893d1272385c20e840b1c1e24cc70a493d8a0e2e145c4847516fd24e6498893b12720dc449e84df17dd24f62838bf6927724dc49884d7036606ec0c98e71032a02cc70c8e771286102c2118cb50d7a2e441388d56926f24c426b81b30376064c7388195016624dc49d8e19128625045bf893d18f1250e2838b89190e0dc45fb49418a12137c49fcc6508be297a49dc931126e141c284893b18be2e1c62e493b926224dc49d845f14a124f61b88bee927724dc49c85070a12137c52349398a0e320c643847518f124de284893709b2136c62d846314a924de2838509126a118c6304935949e139452d493189ae06cc0dd81931ce2065404a86ff0dee142436c85b70846105c2eb84291262292c28385091cc238bc73b84b509263154639938f149d24c60dd84d70366065437f86f70db210a420b8423032639c428389311cc238bc73b8933896a124c638493189ae1bfc37b86d90bae47023b3c767268924be00b8076925b18cc31a8e3324c2374a495c64f09d61b02494c6692001249e0a59152924b17242e9853a924717342ee88ba828b02340a2923c9243118c2328c76923f0b6ca2d491ba44e4ca248cc09b27ad245e7898f21059a3cda06fc1cf01bd245605e88f292271ee440a95e0921f3e1c7b982cd1ead2436924817e9217154c32f49078aa2178a481c0611df1240604d931c8b6701540c84091812216cc12d48ff83a6064a47ec1d30356063a47dc2b91fed23e606680268ec71a5c3b148f7a986114c1e748f580b221b2479c46d039e4ab2477c465298d0196297856b0ad2019401348ed8b16217c356816891d71a9436a48e98c4e239e38186f50d1d15b62b695d88f2f1e5c071400b80162b4a472c00b2cdd238e0058c2e91c3002cb3e48dd80164eea46cc00b2cd1235e00596408d5b002c35648d58016566a467c00b1915232600593888b0f002c2c3458d80161632462c00b255122ee00595ea916b002cae548b180164cca456c00b2c0922ae00591c29153002c99348a58016534a450c00b2915226e005918a912b002c77f489180164eaa443c00b268d2206005923090f7002c93140558016015242ec00b10b921de005929490e7002c8f5486f8016493a0ccc00b033121ae005924690cf002c8ed486380164762013c00b004d14ee005853a8b831adc2e04843ac9e3f7a41ad01b0296412a29bc0390c6a14da3c3c787247505560aa843090371bf431647fd837223fa157c1cb055d1fce0e683908fab1c4c3f947b38926238a3d7c5ed13191eae1c388348f0b024cb2c476b83a236da3b2c543293514e60e6960085030a0475b42898a720a2221fc03d087d1d4638c9534898319142604737a94e34ea361c6a529c519862a5965e8c1f150cb094487839a55520b0c161090d17ce38c95928a6b11346914527889a369a1d8c44d1c590e362268cb88713113473e437b889a39ea1a3c44d1bfd0cf62268d52867711346784339889a39fa17bc44d1cbd0bd62268e7485e7113472542e780160a1413592a4813b00cc04e42af8e221b0a144c671055d0a1e31e8d7e8503089c82d421d869e54ea0aac43709ea100a08fceb51f863f841108ea6821755d47f540218f0a421200ec26b03c600741409377050e0a0400e821d021609ac1be81e503c213e417385d70c1e0dec9be850102aa21ac05e81cf0042025414489010be6118c9c887650e92047c92687a7061e211c91782f311f10a2614392e502150086085821d09f20a1c38e85d7247e149c010853500260a24201846f2bad0a26143810b0bae0cf2143c21d0216495c0f18289003a0bdc143828104d60df40f281e103c621ac48788fd017a17b40e6871725da41fc8218d910f620ce419d873705ea206c08f891511f10a1e140801d04d6078c9bb4281803a07940f1810b252e09ac43d838911f60a044c0828712de0e3438b809508d64c7a140c1e503c6042c94b8280867b087408584f90a4e004c9ba401d803a0d1c19e8351069e0ec447a460f82161c7410e82e70bae48fc483433d850e0cf21bdc21d05ce242a1a3c1e503c6042c94b801d05030a0447d85d721150b9678e82631e250a0610e816b03ca078c08592970bb2183c140401d843a042c92b801c850f042c92b821c803b0cf400e8287067a07940f1810b252e09ac43d8981127e25f40e685ed06c611b447d83472aaa0c4c3304287867a07940f1810b252e09ac143887b130224fc4be81cd0bda0d8c172846d11f60d1caaa4287867a007613581e306a20d3c4a6887311ea2544143801c867b08740f281e302164a5c4b7894306ae240c47e401d83a254fc13d809500390a2613d85e102150a1e38a8950843b087408585e11f32087610e81e503c6042c94b826b03c20cf447d889d121605440e5837b05ee410c19d8289050e1dac47c875126b223f23b5c2a311e90dee0f281e302164a5c1bd475189fe09ac1be81e503c21c649ef87b90f6206a4443881a867b08740f281e302164a5c135824712fa07940f1810b252e))) (q (q (ReplayFast.packedGroup 6 0x16c0e24971806605cc900496f9102060c0e2496d92da25bc7dd849f1f5125be24984951f5d25b67db8fbe92d702340e24969817e17ac9c04967a22208ac76a49038522548a004c009120515b6004856c828b00240a245b3801216ca44cc0091131229e00488a692cb0024afe49638012467a4b0c00929c1257e004959092bb0024b3a4957801233e212bc00904ad180e0048602929f0024aab494d8012528a45ac00911692526004951a92830024afd4639801218e249cc0092bb524de0048ffa9267002496b49318012580a440c009280904c600481308acf00242b3486f80123612321c0090c85213e00493ee8eaf0024440470d80124fda02ac00900a90a560048294831300240c447098012213a382c00925011bde00491ba8c3f002443745c5801247e22c9c0090c3d1426004922c8a0f00242e240f1801203c215ec0090e19071600481c483833bdcabb41bb8012078436286cb0b9a4a0429d416d806a00cc7ad40e981d205b408a40098b26341c384803b0376002415e85070a120f441ee8ded1b721a0c72d84a5240a39cc3e38dd70eb21244a4f8e4e837736a40e0894d12ca06ec69f8cdd04e636fa0e0c5930a1200246f68709057a1bdc3828d071b7200ec1e9814b0d1e3924727849b01da397449c41bb83761c242c98d250012052c3418e83094a152c01d8e01057a0704382945b1cee49846ef830b126e1d5c46582eb1ad106ee384893112660af439681bb1b66101c6a8493392ca1c2415e872d19a61c2415e872d006e06ec6d9850908e2107c3048ddd1abd24c62c986831b8a1c242528d06925b015c11a93068e13366490e80090dee1c14a18865182961a3a2c9c141001106ce2368b26821f14ac29185928013327c004810f0366089c0178311057a06ec6d986f70e0a1a3c9478eb91ce25194499854d03de1dcc410892d0ca219544988e271c1e1c2435c8e6e92630f546d0492d925a18cc1ea8e4e801324c4a2581bb1b66002421086831b7225244b18e2e801324c4a2581050d0625240048cea9263043c188928e8367043c18881c10366250464b8cff129e36e475c9465126235324a7cc970af206ec6d981050012334c21383e11a91043e69f895d193e043c3468948821f25746e48c9f12be257408789571b31043e0dd8db3021e33ac346894f083236e467683d719e5043e0878e3d0d1a253c6dc83db1cb1043e01782bd241e09cc3ba8f070e8a25840b580a3000e043a4b0c2bd037636cc28389610d1a103420c8db909f61ad41f192f90b2e39824b0c1bb1b66141c69682bd241e1dc4414854912764be46bc8597269638aa4afc1bb1b6625844af84211975257e4b081bb1b66109c4af8db912ca0f84717495f837636cc213895f1d720f546ce4965837610846d9496387c632ba4b0c1bb1b66109c6cc83df193d257e2108e2e92bb07040d98941194a343c4ae8eb928ca37dc1ea8df292bb06ec6d98db90012338c21383e11be5256e31a82eb25b247b4b134957837610946d949538b9218aa4a8cbdd07762f624a6c1bb083e36ca15ec2bd028634fc4a682e31a0d25364a68dc4929f14246c1851f1cc9253634382bc9273150465842bd857a3632499cccb1c820f5472d42bd857a253449982bd857a1a0c6b242bd857a0c4449c42bd86221c140e081f3061a0af449982bd129b358416a8d449297010408e42bd862244dc6848d41057a35124a3cbdf17c2136c5f24941820a05322dac7c90fca16d249dc267196d24e649c893b1a1e0b44689493b85ae0b746f749399a8633fc1698d448dff153c16b86fe866715ac2c941df8666077a498c3d51a911c263848e2f07aa32ea460c54d059a1bfa384c3d107b232ba37fd19126761e4222ec54100760eca1ccd65d240906ee22e81bb02960e646b281f31b72251c11e8930837711741cc8d6503e636e46c6822312624f7422e83991aca07cc38289390a0e06ec46084d70e121bfc37b928f289e15dc47285cd0db11686655879087330e6449885910a1224ec5258da88733117434285a103761bdc0d9850712820e648db83191b1924c62d081bb0a0e24c2490c92118ad251e0f98c99044a325a498ca6b165e137459645a188ba16842ad8931092e47822d0c5a11263117472489471c6612846948141197e24c44a4c3e11b71251e90c845d8dee1bfc26b893908ba1b4a49cc1bb1272251c9ca49398a0e14cc49c84d909be2b4249cc5070a662b342728aca88bb06ec2838949127211744a5894d129e14cc27385d71909253e283845b1595253626c84df09c22b442eb8ace9297252c27085070a122aec2738c5e88bb252449c85070a12253427084e708ba317a4a6c949127206ec22e894b8a0e142455e84d9157524e64a7894b1ce225342518938929b34e474184a11299253e24a84931d06253620d8e4092973a3473b849f083638ca4a4c1bb09ae1bfc37b89470dae4e524a3c1bb0a0e251c6f38ac2928f141c5c54943813629424a0c1bb0a0e2fbc5f684dd153524f605f85eb0b7a49ea49dc5090b2211c249ccd39092a127c6948cc31a2d24de31886330c6a4a0c6f1493385b23712498ce710d065194746849f1c650e5e15092a08377135c0d981bb0a0e0654059893112660e5c25a85839706136c5be44b589ca13645c643978376135c0d98195032624c449b893318d212d42c184e509b2) (ReplayFast.packedGroup 6 0x21d45774e5f8e421a3a6e3cdc71cbe2f841ac8c1c9cbf52741b28bd29b8f2ad4a4e8aa899a731e4611835518790ac612982b106910eae1d58bca843b0874a62408d811a097a62ed07719a64a6c4b649e38f56565a4d3c711134e0fd2470c36715d115ce2c888e11b8e15cc4f1823a8ae7371c38e8c5d0ae5238638e862d1cbe18a22b9d3cb11c215cc38488e493c707cc049871d0ba2171c4f18c2e9cbf17dc00e88c49cbb1c844704e4196aa39045a54843820a210a717ce2f29de2dd2157c361055d396e2fd958696872d645b593491685396602f82129c9f42ac1e890ac9c970d845ae4e4986a6447a720c36d14f138f63fa89289c671bf436c4e2f86ce0d945464e2d894a12748b54e2b83e60844382c0930e092de65ad8b8526862de2713c56d1a2d223e1d0888e9c431894939912c9c3f137c5c44e1b8de21bf43124e19a0323bb411591808ea7125c3a94e17a80e29aa70ad5812b0538466bf8a9906d62a8a1aec35d15312a5e1a88369152d383e770915d0456403a700c711257d37e66fc9108994f128c6534dff89ce139453a41c18382500a6fccecf07b6438a6fbd053200e087c8a04df3844608a47e54defa4ea13526f3c5fb1f81378e7938fe504ca4202698c01d11ca1b5239dc02f0e752b3626c8acc8de71bcc6984de1a86e1a3a263c403098e10da48fc02d123d36ce2d88258955b36cc5568aa706be2ae26efc3830a7619cc321812e9bbb16c415e4dd7a1523f8413890b89ba719ec39081e31b9b51844d185070b6251ba57ccafd15e62bac580887515f1372666c8dbb04e634ea6e2c4d725c536fe1f08ed29b73431c76183e1217936de7f190c704563b0a4dfc9bf2ac655841ea9566955b0d441b58aac9b670da41ba835d184136b66ca8c9d07c236d26d4c71d0da9369e7998f2707a63ca26d0cf7705c6432a6cec3db217d366675383df1fc936467538fe707aa3f926c6cff11fce0f4c7f24d859ade098c69d4d839fd6098c8424d7f86c60dbc1b88ab885cb4f9c172826f04d23f626b4c26128be35a2424c8491fc63c9413990c89af33e0c7de8f7a9ad335bc9f48cd8965b00ec7ab49cd965a273416c8fb49acb190c4554d618ce64c8a6afc1411abd35360d595bd1a990e6625283989abf050c11c4d579a9a08e26a9c08d04b935462a88d429a9b15ac49b4d359a6a042a6a4c2910471330e35586af11ad14261c082bd0a12330a6a2c4e92a6d350e4b085e29a834aac347866f042d34fe38e86269a73155c44c865e9a5315b41e64d25928249d2691c3ff23cd23a639088e890371bc440d4d1780120f32689c01f01a1343e02f820e87974f441e54d09a9ba1222683c5431c9933fe33982bc99f3016c10a4cf38a5649d2678c03f126532668098c991f3d33b638d893099d717ec142826b070a1c8445d82bc99c71c1410a4cdd894225b2669c96d094a41da665c5a519871aac29d4cbf89be312252ac4d909ca313249ac93509b2136c52a4cbb91ca239a522ca4508c2294265cc71b11d532d624d84a51e9d32c67858f1109323c3a657ccaf0942128c8a14cafa27e12948b04cab893e3e6a653cf9b22c212748ab46738ce619c429d4ca5919e134a64fc5af05793266165911c85330a7414c4c97811a346a645c6470d652aae5558c8b1dd20f447734c8b87b20f7c8b34c879d323ce41ea8f3a80c301849ce4c6981120342630cab706ba307a62ec6f90e16189a62acd95194e0f8470d4115a4260452617c8bb0d1d2aee099813d0389005600a8abb22cd2e3620c86288ae7239ca1143038ae60c0a182c1f30126190c18289610a752e2e38d86d488b73bcc22d8a36970f1bec378868e96fb062c0c381c4958f2df41b58369158d2df6620837515612cb64e68f60964f52ec1b4836b14e92b4e16b943c957745dc1f08ee893c7174438e88990d8a278a158c2b10a752aae8b98eeb07aa45a252dc8bb0c3d293e3658638828b4f840448144941f11bc1e34a0b88d22f824fec705042d279639086a70ba222ec15e85930bee23124f1c7050a7527860a381370389277e46481c4938703d401346bd8d6e1af486548439386210a4edc86b0da5276616b82db1fe9272635684c8938f27244e349d79fd23fbc7f687531e25274eaaf90fc93a31ab426646178c2e519a4e7c2d71fd5273616b82db205907a6a3681e89393540422f8b78938f282c50749c385c63e3a4dfd55121cd26f62a680391bf126ee5738ad915be2b8c43a8ad4936f4ff485c49b5991a486c2e049b3806a3b5c04fc035013d26c61398597286526be2cb9206935b3f9c84182651e51254e2fa895293570eec86f48edaa82288a3fec643056d006e00c801b002e161447644cb899613262d78402872313243fe422f845e0e4249fc93f08d254aa4d4cafd15f22bcc580878313f11d0e03e81730066028c3a18002934b1ab426949a38702217c15e475381da05cc01985b50ea6045230bc6170921058e0b1802693430b7416f8f869337266c16b82bf1f15266e7cb82cb22310b4e4cd8fe31fc20b4c7ab499b932a266685482dd1ee9265616882bf2131263e7ee8f1904da40d24c6c16302be009a4c4c5f92a09261e4fe845f08d22c9a4c2d0e5252655ba4c1c4690d3d26061a8954a92ff06bc99a497d870604ac0e2497b8e4225e62c892b492eb280c2338a0092e71544ace405f80be)) (q (ReplayFast.packedGroup 6 0x47d4a908ec6909b16442c280951e92116430e8a0f2ca2047c6e99235137e2b744fb8ae715aa2134a084f498b221c84af4811f0c5647d49108adf130e53c40854321aafe0c843108cae86433d2439086270bf254841904f498e4255948fb8d10996b3f0c0c84cb1996232d47a48f4a9c4f06dc0e18e26a01b005c68d5007a79647fa800c4eb14e13ffe52184e913d924660e789189ffb3a944c34ffb81122aea7f3c3d5217d3f7643586d49fb711bc6884fd98012071404480269fab36546d283df193919ce79290c101b23b0a056c67323fd029e05680a71f97218c93e496b811225aa052c01101493f262cb92f89f8702bc05488629f8304cc4a493ac88ef03d44a6439b8a7e247a190c47706420e6a2cecad915d22b6c5708ae50b3a2b8a7dfc66d0d1d282e5058a1c966700742fa85f7197523865998ad711c22b727decb871b510ef61de81929f772c8c34f8b3a9f570d0c7d548d195ce1a7c56e48cd8e4200744d1894c8be32c1457a8b01119a23442f88a649f6f432c86486b721893e8682182211d853af67538ebd04ca3a5a7c8c1cf237139ee79983e11d2d32be8558e7b1d8109a6791907d04d242a2502c9fb1b0228024f3c9fb1402279c50249f593ea54f44f64cab995e3e446558fa09db3497c34f4ddda8c23774a374e7b87be42c223bd14108ee3b62527ca4f0d8a15b473d4b339f6e2c8c1b18b0493732b845998b19165e27fc4dc8b249f6f0dc41b58af69dcb00c401e8eaa9d433b941718ea09283250424447ad96022c1453287ad15e93ed62fd88dc8877165c21d4fafab6634420b4c01902d10c7618e87a103dd3eae2d886b29f531c1472c430d879e0c327d1c0491101092e56e8ad915ae092c56d4b0d961a2c7c1898b0096132c2458c831315f5018603084569f3f0f34ae694b69f3b078c7ad4adf95ce2b6457189f70f062b7a0c4c1e3008a0214a30886303113c862b48d169cc340547308f21219517c62f88e7c9f33115406693069f2f3fac765822721610c361e391870ae20c327c9c605019e0a7a7c7c56b22493e2e04384c89eff50e42184169802e05a402f4f7b8aaa0cca7b7c12f10453dae7698ea704e63a5a32cc5ad0b621712329c0f90575145e32c85170ca53ce68b2901305c60b347cf91cb223919b63368f389ec34c1c00c96489eb719fc33a861f0c72242a7a7c46723d13d362de86109e8b17b425b4f398cd62492790c2d91fc53a6607c82b89cc340548544e21958630f41a98c22959b14cc2728acc99ff2f4c1aa8bfc841b19bc43d820c898b10dc21884c5099123be29888ee99bb314c26d8c4a991330741ad8c5098cf0d7c7004c618e221cd2526cf63203d118e10f81ea88c3118c2308a5f08ca3192230c46108da2932604cc091892310c3cb8c1c841b083430f4b83958e2e0c5b5836d1505317638a870f18f1298674c81f0921f1b2c3628cfe919f388421841ad836a06b229bc537121e210c3968b2c89ab233c26a446394c232242318c6685c30b847ab40f981f239825b2cb6518c255f24b6cc5d12da128c66e4f1d8e0e1be43474f118aae258436285e2841b08344444f0f95ee1a7c5804f0b8d8e1a9426484349e073de42498f7e9e0314ac0fc4eff9c5e39bc1e98f7b058242724ecc9d91fc23dd417190ba9df33dd485d82cf212d0b7616e82cb21313bde38d868e9ddf0b643964eed8c7e197a775c2d71dd30b047ef4ee791ca13ea64fcfe11eea0b2c84b45ab8b56327a771cb2f166211b44ff44bf897e122a4ecc9d91eae3a5616c8f8685c30b847fa49cf939e3df2301ce951fe10c0630183010529338e02b95951262338a6d0cda11fc50da61ba836917c93b8632e861e9dbf114422793eb035e06f4a944edb9efa0b8c87f4e959f060b8c888490fa4ca3a54421c843121d3a6601e8e989daf1b9c9a64eb98e3630ba75bc71b0dad33fe1c18cfe9d6b45e47a681711f653ab6b3c93ea9d474b2493486dc9cff00f473f4e99806a00e47854e958a6e1cb41d98ff529223f7a746cf7d094643fa741c4550c971c0c37e864b11413a068658f77094a42f2594c559076d2c465888b1906aa2cca535cb1916660db4535455d9472157452848ef8a46178a157ca6315ce2ba41578ada8367532459494c911de06ca73fc0371e251d4e8598f23215e42d43a98f749c5f3e0c7f882cb214506b60d6818e93471c844d141bb8bba06ea4adc2db12b524061b48900923f127448f44a989d612a23b1c35b0ec524ae1b9892a8017007400548b583a622d254bca9729e935fe6bf8e2e952f0d8c54b40e9806603a249dc54912752376a1288dc90e700744394b2b9656362273ec1cb24a9249600e892482c31aa40b04e7b8ba2171c00e853a8e0b07cc382489f8742227a0afc15f2bd939e613694a49cef09cca194e7586b64aea739cfe521b209cc79342b182be0ac2737cf791fca0b2c84d4e65a1b63f941718f7891a711a44694537a1b6426c7f285371ef127364e6942090fb21f45f74e4f9c9e42c2263c4c708612c1e4fd8b0716361e0c58b492f801e24ba16fce651cde0d9c1b68a9e85930b7c1648ffe9ce30c2ca79886699bb125c66e91969acb1c840f286191ac939be5f08373156939965688c5106ca2ff2458d4f311610ac600e82b10695398607e81c487a344bc89983d122612cae049821b1a7521d65958b251612) (q (ReplayFast.packedGroup 6 0x1c1410b4bc385d62f0a158c01f0562097a821c6b3114d41068208be0a06b40d487c502b860a3582802d10109324432782c28f18d122ee45d8e5e9d5f088c815432186423c141148eae9ba7406489182bf22690b56802904305aa0b4481b4a45948a374c5fe84df17ed414e8d18efd07b646ba6a6c8c9020524f64968d4c84c71c3c49e41df84c6077a816d3e513b1364e355834888c7150c2314c218e2a364a5b3cc2116cd397605492f49bd7016c8164dc98e2657d26b4cd691b91270e2978e5c8ce316b433844cb811e132a0f2c1e51385048638a81209bcb159452d4d4da8b235320a2d45f02890c160f2830492df01144b74d3186d64a4249ec4651279249e493956c83bf0b140ef4b078e3634c2328c71b0ca12b366f58acd160d35ce2f385e90a3929166f28bee924335cc4908a4496832d047f24b4593b2472c7fb492188da24820f4c03503d12d0685e826f1e4d2a9e5a0869f16890dbe464819486af0dbc54b8357154d3ad65aa8a7909d22d42610c36306ae0dc461043a987523ad2828ca7f15122a2c3b589e896b72d5c34f8b5a9b07360c860504f856e0ad407e926c86bb2a5c5e5835d169519c6149939e86470c8cade412f8a5619c4097491d923a4302821d01905b24612820c1cf143940fe0e794e4a00b401489a503d81f20aca81dc1c30e16479a713c1af1c4d3e967d2901905c64612604cc0918793f6e8f384510c020f327dec2e31d4d3c3602b886c9d1b1d3436e8fbc84673a3487c4231846608c419184531fb63c326c0c45329863602786c44f08a2016ca8743a99e1a0ea281acecf01b23cc2816c28f041d405676a8ecf092a3b32448c201112124d649a902c9f8f43fc87c849521ed05de0a581769f7345d48c083d322d939ee47c8454944b39ec512846917f539ee23584671445348e7f7888521a92ede1c082b2976b009c47c8d2283d751ac0f54ba3a1d2574476a4b9f9cf63c9a575cfc7197d245e017807086873d5c3968f7882ef1a340bb4297a5920a5a18fd5cd0196033c1e44177aade107c0bb81432b4905deab78177084609e2164d5af22110a5e14b83cf0a3e532a0bbc01d04ee16a42f085df063e22eca238245062255b434586871fb6530c6dc956f2036087416f8b9f08b2107c7dc8aeb0d3e0d0c1648a6902ee245a18fd56f176a2edc18f8ba2976f0ca45dac24d0bc208746dc4ba388e240549da4b9f87021cdc4f14797973e2e8c5db87971769246e48d82b49dbf522476f4f0d82ea05dc78650158e9a11c480a84091f7937fe1158fea896f12dc3738e009bab37fc65f4c5598aa3752448c291112140b68168a508bb317641ac9538a05b297c26f8a589a270a5ca614881a4462204689811c811b0654935808ca03f434c86d849521a94076ad684972b71405623884090db92bae5818af713f24f6c57542c7858e0b747ef4fdb847a0c8ca3f4ba597320d3c5d24a67869e299a7ebcbdb18320d645584d8188a2113c066957a90e72f6c6c08bee852f4b241e788732a2e0a5a192c217064a084a7eac1b7035e063a7dfcfeb21f608ac76543ab9fde44241158ece843b0eaca2287ab04393ef6a61820f2b0e016c22b43ab8f560eaca224a0388d2119c50148f9819223e27dcc9612ab60af27d6c6f525313da62f6931682c305841594f4b8a9a51ac0f84f4990d61b5a759d3bd2396191c9f64e178d4a59ea6f2cbf309b62fb2613d5c318820d3c6134dd597de2a6c27485e117e5374e26c84e517f130ae1a78c2a99433284644cc8906ce0d3c6164cbf9c2e2cba650ccff17c1315662a84e709ca17845514c55953e13ac2f08bfc946b28d45178a590f2e295a586ccbf18a12c1e56884df1595228e20488a295eb1a9c4b24adf965e1a7c58c4a4f949e124256ac4712bb9293e6f2922a909b3acc81d82251fad1766568835b15510b261649037058a44aa1d2c20b025622d493e418b8316061c4b14321844e08b4819429d803a57a4390829d109a0c8459983a50bb223142e885c70a56222461782b5149e511ca2f8ea5047e31546c2824a874b0a741908b33074927de57a8a6506a62bda190c29d064217e44f2d5212ad90c8619085db13c9250e4fb8af691fb2bd457b8b0516020d54aa54321853a0c8447e85f90c36261247ec29d0e420c847df81f90c723a9411f837f11c23152053c0a711f9213642685db128527deaa58b0093cb0a741d249bf9ed246547dc84991f59250e14e8721070218a423795a7127255b2426c381003a21344a185c713c9250e426829d07021c8400e85d30b9230bc69c886f8c5a17e44c2484d853a0c845998fbd0cee21ba190c29d0642250c22c846f0482511caf48ea511c221345864943853a18a2426d54b160d16764a18ac2853b16742ed829c8b3b1674141829c8be3032c443459d8d061c8400e8ad5023e0a741308321137e16740498d951af634ec21f87730f462f1465083d51fb637522cec67b003a26fc30e89a3023e1a0c14e82610e4257a44b280b3003a268c2c886091fee17c214ec84d0c3219ec00e89a3053a18842c295e9023e175c4fb8fd5003a18644d1858b0b0a164439082bd0d5a0b942ce49f7882e3ebc763484d937e187442686830e4257a400e811f13ee2b562c686d493ef19ec00e89a30b1616142c889f70a0e070c6e4859d23a22b7a4fbc6ad109216724dfc7210c56) (ReplayFast.packedGroup 6 0x28e25bdc5bd08d648e461e95c7039a3b5a563c36b06e30dc425bd44717b5098e62e84d709f6098ca238ac684c716f413189ef14a2072c23384b684c716f491c8ac3038e026c13192bd18ae13dc6114793806a09cc3c98c8c96ef4b0c4ec4845a71621125acc6331c8d0fde90787750e8a1db43e480350b2e01f41fb92f9014612cc6ed4a0d941a2d645bf8b7b0f062dda700c00f2ba523662748e008b27007446c85929dc357e48068f8e9cef156c1fc4da9844e59ca1ccc2db0731368601a82d90452227428d92f89a23153401782d9044e07ba354c21b1d15111e07b927909161aa468884470a0d34fe11a8c1b80ae1ffa5eec05700ed2f1e09e8fc096df47f4001476f82e627a228ccc8d1cee1dbc28c9492962758541db49a1811e27821b9c9a106e60db457b49a194ca0d9c53442e19b4226841704b09a5d6121a553cbcb261e2f7a54bcb0f0d3e2c4a546cf95222e0b2c8054a8b90f6548a21dc60b08752a267aa8d3e950f007438d85890b1e3f720abc11902ad2a1632d88d695072f1c5844a8197c22f2c8208bdf267e2f7253fd5a11b510f0e39483c294fb196c46a46d3803a1634ad3429f853e1b72350c6d314c61a8c35088d694f71b749d38f928f831f041d94a79a03e41ac8024a7791f22aea531cb870da527a601a9477213123ce01a802f1d2d22762a682d928d607ba42bd45126f632da030c1bd00c1202e172852500d91c9679e8f5305b23c6235fcb6f183641e2336c1cf23a90c1e913941b060d15ce0a992d0862b07cc04981e11dc10a2e85a8f751e4642ac84b881d217501b6544889d13d2073c4798a8b062a2a3483b881323ba01b4145932b0e490a2e4f48a77017a4c04531406da20e0e142b98a7b13d2073c18a8a8d20ee20643dd880f104a1c444798a8b00da202c53194230b6e19b41978721151a01b415e92e90d22193414586be8ae70c542b9872586d22a5a2b9c8f30e4a2a2a18ac8f315160c542b9872514fd15ce18a8751101a1fec42b431594f615cc5318a79062a1a7c883457391e62a2c9958a7f0d3e0c442b948f393d2073ca6c88190f7620343fd860911e629eca238a7f20a20c4c53c48f38e2a215ca2389e914fe0da4ae0485780da33b435386a5150629f454384d910ae2a1208ac63501d6045246fc68f0cda1892036c06d113b4384544406d9512227403684d711be2a2c14585f70bf617d42fc86fd0dea2394af185d10c3230bca238311064e2a9a46fc9e9039e1bd42f28703113a237c47990590af21a3c4568a8525be2a0246fc9e9039e1794188832d065e29fc46f8a6291e701b4145ce41150501b64f481cf0dea1794381889d21d22a2c7549607259e15e42c0880d14c64934197868f15062a1496f8a810c0a22b453b8a8d017a521c1458a7911e639d40368e78a1d343a438c9107a88e29fa874c9e90bf22a042fd8a77039e390c54250e188d227a2262c4c50862490c15e495d92ba10ba3d7d5450f5d07ae2a681ea972b0bac5ca50ada15622147f04d359a6a274a719d0ab1fc242d485d849f1109375686d88851fe932fe37a8e328b3351042cc47679baa32fa1bcc379017a1d9a851c55114b542762498c9aa13300d40f6509383c6218c8494ffb823604640f1802711923fea078c133023604640e981e32126005c04488b501e1424e12e825b05ce257a848c4f9032d423e008801900ed034602980d0820706dc081430380be0c0a846d57921b1421686d8ed507c24442841c4f90db52d8e2338b629b7f36fc86c50818b62096a7d5c349291d2bd638d8f5515ea2e2a758c4291d612d762ac8176952f2a24aa58a7e8d871b0cadb89a486af2a5c1ab8b5d06b91af635d86bd22251ae688586b922193e363218fab0579266e4cd8f7896eb392c5ba41fd8ac207f27aac6f50dfa1b526bac5492ad232325a1c1f304792b865a18ae0909b35d47c6822b044a3d544264c979092325c172506d83a23d125e3cbc706320c5460247978f2e2eca7cdc07d2c113db6af4904b13752b9e7b6821b14992b963d0881695c72b745708ae715c62b6c57281d1267d355e6ab82429e23107c20d958c9c83390427384e515193ad620b950723cd018e0f08063004d39065c884eb1511383e57b92911601058e89f88931f3503c609981e301e22aec0b182569aff07cc04995bd035624da190c3211c1d2d5e18c831516ad21d643a8b2e96f300744358eb696d72dfcaa58b6a96db0da45a88eb525222d2a4cdcf8307c23a721b4cd7f06d23902482c99b12092da610d906c96bb2d741ac8a7e853f4e9c14f8f932a412d6e37d86f11e210d5e1ab835c954f2d6c5538b790d3e2da49a18b6ca0fb273457c5079a0f22dba2ccd3a7047d077e2cc81de96f32de45535079a066086c83c4103837a040c47c507b95ee4b8c58050778e22144a839ca3d147e136c5214ae995ca2b9c26d8ae89a8b3514a8f507191de07e2445c88b1fca150c86b4f73aab23fc277dc7211df536166c28d8e858b0b147b9506f83fe4ed27dece9d1f7a3b52708cbdb10b22fba1b4c3691c2135365e4866717e90b767bb82dd1fc52ede00e80271a9a02d23fecbb70ff941ae24f8493220d41a691390649df73bec316506781020342633c69718cd38061ba8e00a0c3125c89e502ba05602b2800d0fb1fd608a48584dd59baa400459d505f883641762ed8176a0b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d481d852b0a52147c45788b902ee178442e88c1170e10bc27d815f1bdd230645788790a3e14a4300903b089e15c48f380c90a5e22e42f08f0091734f4c4ae85e2915f180422783c50ad23bea405cb69204114be300844f078a479c06485690aea202c29788871fa9202e01f88af101521e6300844f078a15a42ba88b910ba21e245cc601089e0f14457844f065e23d421848af807e0cbc03b48798a3e0edc218485d807e202e11d80768fd321c42158fd48e1740441eb90088e0309cc44246bd80fa32344d7859704e627a42718d748d73101c36e46b1857e429a0b0c4fb081a489c48d932902c11a3e6f18f7307a626b2345c23b0e0a54ba336cf1b206519ae0cb880a8cd30b8c2d0464ba1aa16847f7445f91da117c2348be68c5b29148624625836e06bc0c845af832e01b2185c1bd061633e225ac64b08ad11862c886890b123d24065436b9f6e1af435c41c388c2070c6ca836b096a370424c8dab031a395225acd3b06d637040e18d7b1b0e070c6ca82cd07821682230c1c31af636541b583c11a7637046c38daf093e23021e0c737027e2caa0e1c3c106d610446e083ad0e021c2c0e186f91d62107421394a91b4a479c6d786b708c10f0638586f928c60de604981f3028251940a1829c86eb050c6c4436b82821a0ca258dac86a339ecaee434d896a387c5c840ad8a76081c05642f9806e38da129c70b0dea1c0c30c8d5083af25440eb83bb17ea26045e841d7943e2f9c45c8bcc83172d9c0c58be516aa0d445eb418b8d6a35f41af836b179505fe00e8fc282ab4834092c07d28a503c618f93ea819b113c33884508153056c0e9801d01e202a41e040afa1f6437c1ed8eca815303c40bf815b0702074c05480cf015e03344bf832f065a0c9c3458d0f031604949e18155089d062e9e1815b0702074c68b8e270a3e1a9c80d88e1233a0fe46dc40cd8152032406780f1278605fc0ad838103a6055406686f10316113c68b852904b64fb20c5c0f10152074c0bf80af02b6112c092c125032210448724125881a4392066c0f1278602a4067817f015e052c0aa80cd02b604943478b871a8219ac33794e7089e02441a682b702bf5794847412581e24f0c054817f015e05541c081d3114e50dc353812508964392092c15b0702113caa68d16815f049405480c9019e03c49e1817f02b60e040e9801d0d1a1a24790893d12fe473caf480af02ab1bf433893ec815f50c433d86890d061a341c085072452113c2d786a72102330cb3d89072b6a4194057877f15c10496054817f003a17e417c84ae815303c40ad81d30152064a065c6890cf63542054c17f0152074c078815b031e032c1e48427024a052c763412582fe02a40e980f102b6063c057897f05ce06f40af82ab091a032c1e48427278604940aa8a0c824b05fc0e980f102b6063c21380a901960f2405783811266567c27c81bd05ce057c24682ab016e04940aad66721c904960928c7b18de316cb218c108153074c078815b031e02a421381bd02fe0e040c580d100ba25fc3468ef081e305fc0ad838103a600740a081330286046408d8abb05ce23e40eb84f5031a0dd49708ffb12d63f64078805b04a657a40aa84251d8d05560aa8f7f28ca512c2918b451d4a08fc57c437583ae063427c817f0236056c1c08abb02320b9c00e814303a64fb445786f11d6657a402f8375110e39640458cc3170e512c3f4843081e304cc0e992e101e225ac9f085211efd075e08d815b07022aec08c82e7003a23e409981d324d64f1c4b188c300b657a475991cb0a6203c20bfc15b070200741bc817f03ad0f064278fc323390de60ad838103a611c439081d70282050c08c811b15760de41e0829d00be2174782937f06e90f0620d944b28ca23a21bcc47106e3164412141d783ae10841b84375aa9a4aaa1b8c15b23390be633d89a2853f088c1148fcc848f37cc6fb41d782b623fa0bfc119023629da092c4d703ae04945288a530e42473c6988a38824b075c00e817f18d631dc60694470cd2049461e871306d657043da87f50f36485c62b8bef06260be415085f90e42056c1a4846f10be18b20bfc4d703ae05fc7c888190f76244412382638e4630fa123c4d71f2220643dd891106e21c8426b8f9110321eec488881323ba203c4128711039e05fc23481d3048e098c1c0815b239e30e414f8ba906ea2c64037873501c230c405b846f13c225f454189571db90dd62fd8c3901421644602831f28461e0c2128c312ada033c4f0429f8e421c440e7846909ae19b4721806f18622c6423785f909ea164461d88c70c49098ea238c18848f135c7c888190f76244440991dd101a1fec3d38711039e05fc2348c67288e13d461d9311261e0914136824707da4e444848ba9186202dc14f417f83ae135c35a84fb04c605fc6358c771586140c39081c706ea0f0422c845f18ae47441fd92f3038603344bb8bbd274e34a4af486910d623034611812502a20de21e0c09b06ea49043dc8911288e30f20bfc4691f22203c40c92490f7624440bf9447156105fe48c81a102fd098e4f78a5106ea4a44a238a3883af135c35a85bd158e098c239848d2542075c4f78a510396119c1e086e711b1075e56385bd08d62a9456181c706ea026c43c938503ae50345974aa5a9ae4b9c4088abf1c7a2a92563cac70e4621e65bd8a5110f2) (ReplayFast.packedGroup 6 0x1a2400a944703160c9c337801d0b16094c66a88ab10ee25fc46c85070b620a6a129c07b0a62190c6b294b50bf218741c290c0802b01ec11a908f057225346f3810e8017511c05483690016005412995e90bc650c405492a1064e050469f848d13b23ddc424806d13022d322f1d5e925420c9c1748141091a4e9c4ec81770e5d094ea2380a906d257a412985a5a18e3b0c9d38d9c84a7511c054836925420ab4af4801d04a6235c4558f7b217a3b0c9d38fe684a701ec00a800b288e02a419386af0a0e16b4730908b16d9005695082ad0cbe511c05483690ab6154c00a92a1064e05042468222802b154c2ad944701520da4af493a70029088e7bb90a91fc60b5c39b400ba5420ab4af48327003a002c2b782230b46155c29d400b864e4a8415682530696511c0548369001624c439085e30ab2155c7f18e61217a36e40bb85a102823a021a5c1f9170d002e03d92a1055a57a419382e90a5214842d285a9069606dc00590c721521d0c76188a7149e08b473093a70e5d1d0e00e81dd2619094e03d95e9003a15ac2a882531996141a39cc31b00722b92383caad0e0d1cde8618f77217a05dc0888fe28e5f42a486590c7217e430c18d853f0e7221041ed8b591d8605047bb472787f61b72383c06d1c922dd237cc07b0232046c0c28a768ceb01ec28345af80f6074c4ef4525909214942d74657969a2d4427384d900da475c5a7428780f60a1a0fbc21d03ee0da22cac07b028e24ca23dd489081609fa21fc3fb08ad0f06072839884eb09d43d240cd80f6154433f86750b1225844728d4281234fac04880cc870b09ec84589c6870717e49f58f988563007429d825f0d560ac21c0d4cf14210dfe039814c86f317e445c897686eb00d42a48856868b3cb47be90f905c615341ba87c718fe43441a290fd081e43ac9c68742868b1adc1a2437582e60b8c3ac43459efa0b8c2a6864d241e4be43b9851b0b2e208432b90eb081a08ca198c3e31bfd09660a5956e8447225447341f7849a0d140db884483bb01cc03a898c838715242a1910e837f08646f3904a8373183c3b9882105ae128c35b8516836350e42919278831f025c39340a382e6000a049c3a100fa1cba03dc0a31b1206e469d818f1a0600e403d80930a9a0b8c0d88db50ac2087c40b8773104206fc6d594691b0e18d432a84a31b5e10942138dbb1ad2223c2068d9e837f024c69d81b11b6a087c0c78d0305c650fa0d8cd3b031e340c171854d036206fc6c394691b5603b40e141bf831e340c07581be83871274a1e41bf8126028c6c4814b193a013469d818f1a0606c44de876d00f61554171854d00720e041c2905723ca33646b4800d113e51046cf8d9b29120e7c0ee8d6e836301eca188736831f0dd4051c0a31b6a063c188807b037e06c4a18814c831f519403d40a380f6028ca25857906223c72051c579062201ec37c87071bc24cc203dcd9500f6024c0c78d89044615e40f983831a7608ec05181411a060b5c0888dab28d2361c1758af2831f028c09f818f1ad234ec6ca8d03249606e63438dc0831f025455f40a380f615e46d6407b80f636541c081b103720e146c78d6f2912367c051935128c209646dd8cd90b2a151c13a8ac704ea0e041bf83c11a7627a46ba836d1c95028e1c283812912367c6ca8261031e070c66c803700fa07dc0b580a30e8a1dd46ca83c10ebd07de0c781c303ee417414141f79b1e063c0498d891a422a546c3418f831e417423d81f6831f09840c7878103ed063e1c283812912367c6ca81f71a762cac2a789e880f701ec12281b1037207dc6c28095031e09e44ae407b866209146ca838106fe070c1e08d8504f236d46c78d3b1cfe33646dd83790a9e10fc989807b0eea1d1464993671b5e05ac5b2841f08d63692198cb0d038604141e085b7048a1dfc6ca8d3b06623362586c5b7048a06c40dc827b03ee422c04a8ac7831e2576036878192ba340a3afc43f1a750cc62a7803703da1dd43e2925d0ee220a43a2876d0f024c4c3af8330957f070c0fb475f838e482ca558ce7066232dc275870f199a1d7ca0f46cd8d8e1b343824ab18ad63dba552c1e110ee17ec0978e5a9517155c43b88a694eb0b0ca1a4a1f8e424c22506c8f908a127be79a80d921f91d663ac8002935f575487f49ad886e10d423792e0930332c40b88e2d22e125be2a382f892c755bc4b98ec692bb05c46c74957a8f216f438792c092a342a47308fe3132a0b5ca408f76851b17b4146486b8a7621ac4b086d8927b1bf420a95132259077e2a481de92370b5c113943c9223070c4b746bd8a921af2487c1c3178d1d5e0f18a8a8ae7151c90644e189c215ca181c7070605055e0e18756824f049c0ab40618e060182484c05b1e09241e2ea8b5c91ff074481f4121839e0482476c5531eb523667b08822841b0e0c10648c78aa23792461c6c51e15230652a8b0c917315a47d748af8aa63e7243cd42f19c521b62ab890e89731a5426d84b883ab13d405981d490bb2394af1436f803a074c1b7425b8b524f8c12d80911c01181e9fa90308ae343fc7f590d121620b642d0437386e62c8c582836514e90ade7fc853b040e0ada297c5a30c0d0f1676880d921f505de85490c704523f8a0afc19717050326300844f078a15a42ba80c92bca21b2064c8790a5e18048f380c9036e113c2b883c50ad2)) (q (ReplayFast.packedGroup 6 0x2ecc05f92dc8d5f28643578a9301522e9409d46af94322e641b2813a8cff0c645cc439187222692158ccbb056107b62a492f703d915de64f875280f74df42bb807a8cb300347ed465382a20cfa328c21b1fa1112e22582ba848f37dc123880a8437194410d822920e919467578fce80f701ec435464380f62a2a31cc07b0ca5032e03d80ca88c301ec230444780f6111a30fc07b1341178e03d896a8b8b01ec678459380f6164a2d9c07b214516ae03d8af48b4b01ec694456d80f63e8a2b3c07b1f19157e03d8d568aa701ec81e452f80f62202283c07b119911de03d847689ab01ec4a044c580f62df2256c07b1f51116e03d8d2488a701ec74c416980f605a21f2c07b115d03e603d80f8877701ec5ad438580f616aa1bfc07b1ac90d7603d8d38869f01ec463430580f6345a15ec07b15750aee03d89e0856301ec52d405f80f6017a004c07b00110ab603d856c854b01ec2d9429380f62262147c07b114d096e03d896484af01ec4b0425380f6095a125c07b129d088e03d894c841b01ec4a4420980f618e20fac07b1271079603d893683c701ec499413180f604c20ebc07b0acd015603d8054838b01ec30f41b380f617120c0c07b0579055e03d81c4827711b4aa540c582761c848fa86292be2164406281810c521c84af885912b4206cc57681d702ad06ce06286290e4247d42c881b3163e073c2c88b170af22c6c1dd89911c861f7c3ee87e10dc21f3440684ad07ca14342498b1883af0c9c7cb41b380de3b2a0c0d209125a57a40c08c071356300a0c0c18117562eb43c18ba6830306cc0c08b170f062c7a0d9cb1b030307d482340c58c521c8431585e523ea57c450b8a37018a060449695e914761ea451541818c521644af8872113f656847cb89fb064e055e715924482771c848fa80f388b611a477940c383ae082402280c3010a04ec430807b03c6196433f855311ae162431c811d01e60ac46a48293026104ee03d81d704120114734813b0aa6196495080850186507412281e32a9a0474911890b11da085407b80f3056218ec6c98605052633ac0fb893d0262135408f84fb0ece06cc6e987ac8277021410480450276055c0eb941d03c607940c0954d2cc20dcc37d86f10dfa523c10692291dcd079610481d724450606022808503c6009c07996611f55055e41a81c100ae083c0f292a08277075c10480c304ee093401294812542060441a81c11bd6015c09d815683030414a0e809513c6083420a842108a6568c0d98a731672060459e420d8ece4312104d41d03ae08243418e77048607041b98db884131a0c06182092cc25534950803f03ae50740f19437041a0934958952f1dce05dcad892850d7e0dcc7dc420d84125984a1b8085007e075ca0e821d291e051c106908f2942088a106c07b0d02078c431837f0476009c0f9828f12061c346e587852085082631f80c30412093410682ab211e5534485952e841b00fc04281e3004e015caf49524841318fc01f808503c6082401382bb00ae57a2104d08f2cc2515c050948e83af02cc06141bb921208ea0bbcacd280214cc2af8c7481870214aa6966128de02a4a8c80c327a61a0c1e6956c821701ec4b5825e803f002c00f8ef70ca20c44197832d0286042c05682e11e1d042e41a874d05c228944938fbf08e2101474640ad940628042358b38803f1a1c00f40a5a1162b7456d8ad715b20d3c9db401f80f6197438d800b003a007c05282bd0c3e1b143538889288e515c18f8db3106a08ec05640a5803e196c32e800b003a22b443d847114960294152825b209e4a5c84f9047216224745e190c0814b0074456865d0cb621ec00f80a50a5208ec52584711a6a3db2052c01d115a292c238865d0cb621ec00f88e50b5a02940858f6c814b08ec00fc0a500f60074005871b0cba196c00f8015274e0c5415e86cd1c2e1a94353944702ee080c75184711496437c800900303ae2b8a0bbcdb302ee083caa1807b0486051c0a081370cd625245db41778412015c0e080ada116092a052c07b0cb6005432e871b0016007437e856f115a21ec435847113fa13e4006801701864794262401f80f60ad4a9286a700320af443d89fc802b01ec0dd400b82ee57a400e800b064e19bc00a93a71dee1974950863f0e36007c10380ad062a17f42388a4b048637848de401f82ee57a400583270cde005477b865d254218fc00e93a7041a1c6c00f88e5062a084c2fe800d08e247944c2401f803a1c1436686a71b665204961866b0022007c8478fcb014905de03d800b064e19bc00a8ef7003a1c6c3848b3310da189a00ac07b003a002caf4866f0ad600542c8858d0e12231c5834015abd215ac00e800b064e1c6ca23812b2542094c00a817716be1a0c730835d055a49f41d28551060a14bc37c8b78855b01ec915871b150e3d547bd847720c9094e38d92a1003a0ab43538931112a1a0c7aa4177abd2002c193871b254200544a893a71d86289485f90c107aa42f420e841928ca106c292400b84a61a0c12992a10016511c0c594811eee0c9c17490a9218e3f8c0bb89510e71094ea23800b031657a412985e30b49094e95095e900161a2400a944703160c9c1748253043242a48658fe31cc23b0c18d87a11a21094e95095e900161a2400a93a7288e062c1298f7b217e3b0c1ea90bc84a701ec95095e90016) (ReplayFast.packedGroup 6 0xd8413e8527090b107c0cb43618a02140c27f836109ea31f21b0c2f7075a58bc21a435f87a63a4a13ec08726de58bcb1882f7075a021c13e8d01099a10d431d81f884fb58c4b1793290a4e336c17b8037089a1bb4374850509fe135c20f84f309ea09f456188bf157a2b44554846f159e0d84242835f12ad0d8617b83af010e58c4b17932929020e747318e6d1bb205d431b85b90fd61da4341857b1cd509f6b1884f309ae04142938cdb010e193437481a3033a1b9427f836102fa1d6c3b087a710a61b04616834114be091404d827d17210d86b1884f509e613fc2ec8bd32c6213d427f84f30bb20d845fe437ba90202a4734433987a60bde66d80871b2e512c2ad84f10b3e14d41c4943723ca0e3419e80110456528417a82f706f6109420684ed06710bde24b81730a0213fc33084ef05ee20242078777191a0ce22cfc087080a106c3209437010e512c2cf809f9a3a34cc04f8cfc8b3f106435d876b0e1a167c6ac86611a9d1c3674886611cd9167e28084ff013e167c733877502e6201c27746bb810e156c8f280110d76399c6ac809f1d211aee04384970d765284731809f1d111aee04394a11aa919067358e93013e356a278c683010d13b617b833d013f141417e87c9104e1f6c3bb87470dda06740d386e50a9209cc646809f27024832242d61123f651c21e0c683071105d631b80ef0909021e3208527010e0f040ba841919e905d632083c109da333c0ba8cfb010e149c6e184a31002101467744ed8c820f0466884ed0282323a276c6410782021c293946519ee01240ba8cfb1b86140427f8405083233bc67a83f10d6e1f6c3eb8777100a35c42788ce102d639a21e0c087083a149a043c5270c8205d46e187590782021c2768ce91c7638d42518d151a8e1aec3b68d11028637c235dc7c90816187e1f88e2889db021c1e087590a4e05d46e1849f0e1a3a446ac84ed0eda1f241ea83f10c3d13b668881431c09021e3ac8729078200c43b2852702ea102c0438e910ebe399a043cdc30a960ecc3e1880502ea140427f808709da1aec70e47298eb2149c32081751b8633a471d87431c690f063ac85270c8205d46e183c119d238ec71a87290e8720042058e288e530f0465687591c6a370c251961a87831d646e183c1093e1d0c38643c18f021d64293817507823a446ac803d0ebe1df21e0c78102ea370c3c2803b010e331c0ba8dc30076021c1e08e931a7e35b46e78e570e5e1ca48d943c1807e370c01d8087003a05d41e98e5700b204dc0a58147041a382c1e080268f0b58740ba8dc3007a021c6998141198d1e066e187590c8233d424f8765007a33423bec40b1ccd021e2a580868c3f399c30f8e508ecb370c2a5864102ea33ec67a80878f82586203fc087010a01fa3afd47d07e11d6629386410842336a320c5270c8258e239cc50509fe315a320d63f0c82140428184ff190613cc63e472f8a0a140ca6846419b62370c32085450a0a1adc24f849509461cbc71884051aaa1ce4731472f8c82370c35b84d70a8a0254282872f0ebe06c467e84050eb11d7e0ba8e250c3e10d2397c6b70a8a365c20285050e5e33f43accd1d0e7309cc3c7472fa8ca34f428282730f1e39ac0a083db1965198603e85050a02582c3c2464182ea36f230fc4412c65167e1398d1e80ff35dc03f8e2882eb1d940ba8d9688ff38e41ed8cac82eb05d439c8dc30a9611fc3a98499093e167c1bd870d1d0a187c728833ba4f20cec32085d7088e007a30fc3d50e85167e20f852688ff187c66d417582ea1d943af87390c3e370c67782f71c52347423f841f1ccd11fe23f8e4507aa0504659447f8eb2127c33087bf0fca11fc73186b505ee0cee93c852b141e23ba0bac7650ebe187c6e1850109fe0cec0ba872f1c5212942cf472f9b86187c39c875f0eca05d4397853f06761df43d0872f0a7e05d43be878106751e1628084ff2c1d05d619d850109fe33a4252841f240a33d43e1880509de05d4672472f86761e943c28ce919de33dc2a88621083e481467a87bf0f861f24402807f0e5e335c35a859a8f0b1e9428084ff0f0a38a42cfc41f240a399c2cf87c28f4b12943d0c4a3083e38d23c2c7810a961d4a3c0c50109fe107cb08962b1c69167e0b9859e86770cec17b83b10a961df625287528ecb1d7c30f8dc308361d923b5c50109fe32ccb168cc08ecb156419d82f70eca10941bd47658a0213fcb0887d7100a50e429a84a32c1d1d7e20485268eb3140427f8661093e200a3a9d6110fa231fa3a1c14119811ce66e182610a4e34f420f841b20be36c46cb8d8b093e3bba39bc737192a08b46ad47378452089c662472f8a0213fc276470d893e1294695461f8846149a2b9c2fd0fb215ca045c08b0c3d114e42784528e13409c812467f984e2f6c5e7835517e50f1e71f876483eb19fc1e381f502b61df237cc1cd2b7d1abe00e82e7049e1aba378c03f030e078a366c01d00ea01cc2d746af90c6055a33fc0090791081e103832d17520c4450c89831779081e50c820715de2ef42349447175219fc34f4207840e2e8450c86af177e1c842c88bbd17761e0cb2a8bb28d5f2ef4a238a191752081c5d0876b06262e62103cbbd288e2ea410386af177d081e5de800b288e2ea438c8a1908d257a410392a10cde09ac2c88e5f0c7e503c5dd88a9101a508c3ee85e50bf2))) (q (q (ReplayFast.packedGroup 6 0xaf40d6425d852a12b2122c143035907e600e8922824b04948f741ada6da495c0d682e103f208ae5a58ad7062e002c5a341f9835a4db484185b724ae0b845a58a0715ae2d4491987b7105a175c5a9846d2b0906b69b6908303a607e40d682e51ee216a42f1825c83f34db484182e1003a13e42eb84291f86108c3f48eb512be2fa43038d828347175c5254175a03a3c0cad6412fa2c2403c166911a825b45448af860b22b903fe2fd812f2b0e0a7204dc0830e42197400e8a7c810701fc3418082810f1b1432140838e4210a4211886e80ff108c214807f0e4221ba03fc6190cea1c8433d8257003a16142a886ad038a268c3598645082e10ac1bf868d0b2210a4a2392a11172393c53c8a82800f13c40d1809b000e0bcc03f841d1c4901fe0d1800702ea394a003c00700fe0e2412283e1076101fe07f807f0106001c033850503f204b41158e8f1c0e3a1c39b8493010e39ac220966b047e2c92043c09b000e381c6d48d2f008a021c3d9837b1bd108ae03f817587c2001a096c07f025a001a07fc07f000e03fc096c3e11ab503fe0038067010603fc9d3828081ff01fc041800701fe0f8470340ff810e528403f800701ee040407f87910ee60f843d18de9274e2f146b540ff85ae0afc685407f8106001c03380870a0609140fc8e391a8e37c471a822b00fe38c4a5093a7091a08fc6b3812d1ba20bac585407f848a38e40038d470456150c0418df1013e345403f80f51ba20afc0ba94831bf901fe12280831be2351c03f82d11c1901fe1228d150136011471c80071a8e08ac041806709fe37f43b687c900fe018c064c23f1601027e16b80ed092e50f2041c687010d001e043868705ee068c04d80870a02001c65183471bea07e42058e05028237ec0a38d0d084606742508e0b1c061f9cb06400785ee021c003838d192a1cdc0fc8cc101061dd43e28c9b213a128465e936f1921020e3c882d11951001e1a082f70346021c00382f3067a050429a860f0eda1f9404f82f528e652846f680ff08960322003c34105ee068c00396170682068c17b80071a96026c30787750f8a020c250827c81070bdc22e8340800f026c041801d007e021c0fc8059081656c40a080270432051c21180e5033a001c01d835f205e353c3af8d5c800f026c00e803f1a5633f46938493000d0d7e2a0860f05ae1db4a1e87c90942399c1f88e9086830bdc0d1809b1ca60e246628d5b03f2016401f854f2b623a3c0a0801d01060864697814b004e128470380e515a50bde0438341286e351c17b814102961f6c68a8df10eee183c71c43418136021c73b8cac867305ac00142f785ee0ec213ec4211ca1001e0d1809b0a0a1404281840b19361efc3e487e50902001c07283f3004e016472241a78d8a06ca0d1c0870d0609f404d81a3084609141a041a384fa0d7c12281a31c72052c6f88d4702823454307876d0f920bda0d1c09b06be0ce41e985471cd60fc43ed87d30eee1f2c0d3872f1ad6015c0a587ff1c0e068c6ad435f86be0f4c1ea8cc486bf091423f434186be38ea19cc09b081609f217bc09b0846102c30f8e3a8107020404182ba84fb09141d8808707a60f02122c0870ab60fe404d41f98842026a0d3c3d3010e069c341961e834f0f5427883d31989068e10c8e8a833b37b42248286813f126cb06409b84fa149c17b8cdb0a0a140427f8361013e2b2c0d183af14b2026c0ce81a7083e13ec35a81f902e234743c78d3283f3141470e878f1c25069e0ce84ff0a02027c1b08acb19b60bdc0d18a5901362e241d684350bc214cc6d8419d813e140427f82f703460d84565850518be149c66d8087088a1104203819d02e60eec728863d091e0f5407f82bb1981067604f850109fe0bdc293840704fa0d842828c5f07fa110452c819d034e1bb4372846f190a4e0459b89d5010e346469583d302ee2a1469741a38a0213fc638809f8a4e0bdc66d80870c9a11343748505034606740d386e509fe07e426b8407083e13cc04f9329080213b462b8c790672308c237817114a231dc3608853109621443a787a7105a0d0412292c9040e507c1f080e089db09f468284010a0613fc0868bf488030d8428184ff1591027e1b0850309fe2b2404381f909e6149c20f840709ae0d8466d82f7006e193422686ed0dd206740d386e509fe027c39c8c7908de29442ce8c772702221419c81710d8221444168d4f0ebe1d4c2a0860c867309f466d82f7006e34743af8d32813f07e4293841f080e09f466d809f010e07e427984d719b6193437485050dca13fc0b8833918ca1b0442a87bb288e4d84619433985ee043466d8171075e07e42798527083e101c26b844d0dda1ba427f846f0672026c52f895714b90ce626b8401098609f429382f7075a336c0438a610eda1a0c3e496111cd60ce41f08e451966112415d440199b60bdc01b80870c9a11343748505033a069c3728d4f1aba579c341878f1ab61b041f0874a87770bdc66d817309363a120fcc1f90a4e11bcb1941f985ee0eb404381f904c213b497883fb086a00742ab83bb0d86100426681b71a3618f44508457055a098437481a30a0613fc614962914ae320453d878917810ab62ab86cb0b9a0ab429d44ed83f20d8466d850509fe2af404d8a4883f3140c27f8b850a4e11c417b83ad07f610d42f0808703f240e431d84cc86c3) (ReplayFast.packedGroup 6 0x2c770425188ce5362109c213048a3a82109ceab231e3a6a043c8c50b8e174429580871d7108462c6867483ef17742e682b083b7165c1d0853f0ac2076c28e92110eda193c23141dd89a247c4aa686ac835f1ae42384169a1623b2c7be90d11b5243da07ec2451eca0b6c81b40ab971e552c5b9401b803602ac20e82c52ad9006e055801b08de020c39092b50c4e53c407e8c1b0016422c41a89ba81fb020c39095a7256a0cbc005868a8157006c20e8721003a164430e80ab01fa48d48f981b7035e171414e86750cfa217c6ee40fd810616142c886750df60a6c0058cf881571a3400d861d0d06108420e801d0b0a162c33a86ad116616440418721288e002c41184d514f2422c570401b8106270c07e861d00360f94041827a8037020c3908421003a03f42c589c313b618742c880ab016202cc20e868d0cea19ec42f86ad00360a740ee821104b608547c7816904a250740fb88ab0c8a04f4854896d15050846390801d10ce58942b3827a83bb084446c8dde8037187433a85910ffe006c2ca40fd883a0b1407e808311d2052cab640fd84260cbc1098243058a02c4055801d0106270c21095a70e42189c2fa885d0426511c10c80250166102c23780d100e605040a382bb050e03f465288a503ba05dc10e8f77224644d48ba906322fa0b041534213803a020c4e187210c4e17d421095a710ba0094059846f083a084cac388350ece1a1c41a829d0282423ca5095ad10e9084e00e808313861c8431385f50842569c42e80ab016202cc1628867064e22340e087671bf103f6041802501fa270c19240fd816202ac00e802708de020c01282c713864f2c10982171ce203f415d8242858f016c833429b8e4200742fd92b51b9a0a6a162c0830e4211bc162868d2a42189a162c46f079e10746f6829c8533014c22b42958ee6146c398427d882210144d7426b807226f43ba8f070eda1f9417187950906138c900424585ae3a52106cd991fd501f603e89e928e214547114085810a4f4a0f6c65d0cb621ec676419ba3ee13220cac9f7032a29a41ac8b0e832b0d94533404b857a0aec02541359d8a221475340a5805e07b2044c705042501e600e887680c70a14135887a80bf3fbc16890b480ab4db4031805500be4dfc005945680bf017c04280630c7e4db438d865d001602a43ab825a80ab017c9b6801d24ee029402a946f0a5214842d681c480ab49dc02f8055033201e49b6806324ae04d4845822b169202240cd40a583320fba044c6790d0a026c00f405fa122015627c936d0236074c0cc806324ae05ac02a837b24ee017c65f9017032a05740ac928901124fcc2ff85290629022642486b50112195c5b090c91fc63c941ba907e80bf06649be4055826606649be8183023604640e9819900f24db4031801d24ae0834488888700aa0b9c02f80a928864b0c18780a5023e077e34288348333018c9b68557003a17342eb81990d06007a044cfef2202442c84390c503be428203cc06300f21b140448703051d0226031865b00c601e436286cb0302095c3688557003a14ec44a856f011106f6946928b10e21b32044c0890475001e003881e8353001c9c14189800e06a2098c0070ddd02060408b2d1fc9020601e80391ef101e69b684f9037a074c00e8cbf26fa09140c1832f00f206244be81310536157a03cc183023604640e9808105ce221c02a807884ab050c430424589f221c494586cd065e4a320dec4f9037a0cbc10041bd865e06f2102c1d30bc6424a0dec11b09f2018c1b78073027f1a0c121413585ba0b1c1628f56811308f409a813f10e202220d6c0b321210226366823c80c756ac27c82050bae018c13e81bd13b208140d69351011208640b58255081e10a4512841b0489095603181bd2b1a09f44ec8205035a4d440448a25043205ac100842304a9081600e808904fa0bca0d6d37f27c6065a031c0630db501e6102855e80c73eb403c827d011200740318295035a07a414ac455089e105c80b41e9a74e08ea031cfad037a07a49a8807904fa022400e8423202e39742048457035a046408d8063047507a60de937f27c616a40e9808c80f306f414a827d011208640b5829926fe4f8c9f08e6100f211c45258feb271a07a47964299837a4d4492b829504fa0a642db8e6117d2360c5a98b3f16a241b45a54299852a11c212ac571081e10a412241bda6da095427c827d011200740de82f284ab074c27c801d02b64dfc12a82f50326471444341bd85ee06f427c8fac8403074c0c88c63036e1b340d541bd83a613e4044801d05320a6c10081b7037a22d40c942f783a613e42d493f527e50bd635386d685e71c6c35042cd870211a42358b8e857f43fc7be90d10cd23faa14ac5d70e3a022400e8a890b0e1b5213ec32f0111091601090ff1fd63cb4875854d13d106b62e685690b6502260d69083011204fc12284290bae108c4b1422b8456002c5ab8add06262b62044c24504fa02dc044908326da495c04a85d71cc22d2c5038b5104562d4c38c846d0df109f60d6824503060af2122c1ad028602249b69257048a39841154245a4ae4db404481ad028239845a58a071db22d42044c24521064db40d68e61050209f404480810bae108c14a8d1b144a360a14ac04524ee4dfc07a82e727c5022600e82e50b5202242f8939e8503060c0ad8c9684fb)) (q (ReplayFast.packedGroup 6 0xd4753802b1e2505b638d8923030100d60a0803480733dd40b680391e2908ce14182cc84431c8446f4035806a3d5c0198f1282c7156c31f8078806b00e401a8f08825f058c097408f8fee023c0ab41dbab1a130483241d98bf617e4a5841a98e2613f44a2405f80be43120d3c69705460d6c19f417182a24efa0b4d4c32b0e1152089d183203209cc7a340ff93b22892076c5490a3103ae20d8002815f0dac5f9407780b20a6202ec47107fe115a001c00300ba5194016803b1d8d017603b8002805b03b4001802d007606c4ab780519c12130ca20805d0579000e01d80ed1efa006402890b1091a000a028c03b00321a3411e93a7015d00b600c803b005a43fc09f802d0d0e43fa016c0511fd603fc05790f9005a3df425180ea81ff014487c802d1efa128c7f5801900764e9c11e80eba0ae0d12028c02d1efa43e4251864d0032086415f402d80ee0144a3290d121f2127c0a18168803303b424680ff01ca006407d80f700763b2c7be802d213e03ac341868d2c4a43fc85895f91fd63e5c5ca904681ff03b424680eb00763b2ca5092750a62148c322810f0cea1a243468ceb01fe17e455283092162519482389cf04422be2075c0eb01da43ec03b8f7d015e123484f8feb022643fc11984a50c6a43449d38425084e103482390fd13a6076c8754113807603b4a508011269e55c203bc0ed028601dc0d890d0815f00ec05740eb81d63df40b881a7009243ec7f58113216206a49a790fe8353150c076803b1d9634443b9882114ea123484f41a782860cf20b8c0eb1efa5194089868321fe05a601d81a71d8d044e07581431ef903ae076803b1d9600b40b487551fd604140b88edb022603ac84f8afb244e491417f8f9682e300ec17486871f2e2bea0b4c77300763b2c7f5816921fe0ba46fe868321f505a67f5877302e103b687b803b1d9603b487f8feb005e05a47be8edb1ac605a47be8feb01da43fc0b8c03b1d9634444de90b10d1a3efa0b4c14321ee03b40b48171208e43ec87f8feb0c6600ec76590b100ee090c16c8d1121a21dcc41094b307b63f1c86f840d11ed05c601d8fbf21f643fc7f5854d1d9600bc0ec86330746368c2b0804d028642c468883c70eda22746b9870f0ef214740fe86930b720bbc0d44169a1ee03b487f946521a2126401d81431f2e15c2076c68701da3df4341807728964342076c03b1fd61a1c7cb90b1054e43dc08280ed092e0b5c0b490f90d06109c87d8f2d1a0e05c486042a7854e3df4a2581430d060cf603b90d0854f0a9c174c105139e1a1c85842a7a1ee03b401d8ecb005a044c3aa87730d0643ec6fe8fea8077052c01d9431007650dc87f8feb02823df485882db21f60edc2ac90fd037243e4213840d1e5a274c1fb90ea807705047be90d1007601de1d6807702820eb4ab74077a00242c47be89cf00ed069e32685712002373c7cb41118ad249c201dc14b216200ec87b868321fe4344076839880771a0c86890ff094a152c0a590b10076044410c945d211e427c324927482233fac86890ff094a052c37f90b080ef55c403b9473237901de7f590d10f221dd43e28077240a43fa03bcfeb21a246f402c8575047601dc0088111294243da001d09f05820c44075821904863fac00190d10a9e50f425280518d0643fa001c051208e0c441218feb1d96041434190ff20ae15349d38f2d0006437a028c31103e608e484f81f30622086411d8feb28620bac16090d10f221db43bc80511b9e437a00ac65b0bba173400e88a10a7600540d3888884fb228c22a42698d8a0a9a0ebc12b2979068e19795728123107c212842b0bae17742e685e104d2007436786c90da21ad413e81d70b6614ec1a7863104320ba40d182cd05ca19c47cf8090863b2d8c5b242e99e5a43fc8688037113a3faa154c8ff033e2ad2134c27d083e1b44154861904d205044ec8a25216109a615486190b46109436786c903ae1784209842b09f20ba44bf90b1059a292c2288f9f04d10ba6174922328810ba61e8944d190e0b341378fc485531b2433a427d803a1b444918ef6831f1864108416386220cf446d410982c6224c83040e98ff613d4a9340e78e4e11c206bd46501a7106c20c841d0a4a106c20e82828147318c93e404f85061492001c1d9009e019c1cf89d904323a2c1ec873b0eda1dd41ea8f070006028c0698e4d01d6429c84d909f0946106485040d3806604240c740a38146246c075909b2142106484f40038432276474587730f460c6c17487751e0e00cc18e83770e76034c06b823903e60a8413e891b01d2000c073818902e21e743dc82a90dc2473213ec23913b253ec10c9069069a0d1c88689af04fa05cc20d90f50562444a1a6c49d0946163c2c4821923ca00340088217068e440481a8649091e101433d868900c60e421a3c425083210344f789d321d60ac4084889e86833ecc8a891ad1dfa46bc1cd91b0867b0b643584325964e52e218ac34d0b062dfa187d0651c9e21d418b8c0b181a28b46308c10814b165c05242f7a7d63b7a17ad3a704710bce4c4844e85bb00fc14142c586da23c2158c54904e627a2092c125286e42ea092c64d083a106c4db8405083a106c85d8f75024a3d048a780330832457c0b994710e8a1dd44199012824b106485d8545083a3dd479190b5215e00cc0b986b702490a9e36581808537) (ReplayFast.packedGroup 6 0x20c00d86288233239c110410b8e9a20d2046c84f0aa5018e031808d0bb606d2046c119023605640da811b02de060c9d380630166042c08c81d3011a0614357824f05220574136408d80c602cc08581d3011a09e20dac06301660a0a0c1c183030b0e2c03141838216018c08c811b03a60614357824f030605741418fb5276a05bc56a418580c602cc0e9806302160a0c046c2770b520232085c0a900c6046408d81d3030a06d410285a90d5e04cc085420580c6046443241b580c60464a24828280c702a40314157931e085c13382731e3d044e9e291fe80c7018c09981d30232046c089815705ce094c02a8143036a50740c590a9211608aa089c143283a05740c280550286018c0c5811304560c5489a411382ba060c0c28055028606d4099811902361dfc10285312cc223ec5228112836b06d40998119023616a410241b58286074c1c981b500c608ac02a90a90152062a0dac11b02de018c099811903a600740a181b505ca0a0448881e311f20b1c14e81fe836b046c099811903a60b9c140815680c7018c12a41a397c60d545ea4065888210d2031c063003a046408d88f90b22292c032800280c7018c15e4159803a23e40ff406580c6007408c811b0b2211c447c82bc80c7015415f815d02b6060c0c290c500ca018c18a4065836e06d4366818302ba046c95c8185218a24d4339815b02b20464032843504fe110c23d889111b901962c881b7036a1b340ae811b030a007408c862d02b201940ad81a311c61a0c144902c857f046c0ae815b030a164495c8683028615e4a0e867f194217cc15f8a25148a142c40687fb05822a041aa8bd5143654442db836a85832fe45eb94ed08e629e215fc143283a328433f82bf09b223042728c2a857f050c34182d484db0074451835084d712cc7cd425fa1ae3de486d904512b6426a12bc36506c601b201ec031007a3a9a0b6c30302d905c61ac81708463125413542298b220e0a10dc2311b0103ee07d82be83c3154423041bf84da215a0b6c3010959021e38d8a6280c7098464b402d83c20e9200cc057037e423c00e8141288e052c016801900ce239c5c38b2900c6021c390845b0dee419482589b9276a0ba2031cb2900ae06fc8478141288e052c00c806703fe05b428f8523250a49d482593b500c505b60a5805700322e1c473801d02da00b40ff8b2900ae06fc8478141288e052c00c80672b6e23bc2cd928524ea4b248258063a0ca0ba202bc1bf288e052c00c814113b200742b294310aa219ec344867503b6095c0318a8300ad06fe016800a822f3aec4df82291499031e16182db1eb101fe7c390a705823be2016c14b028e0e4c00e814102960064016807f083e11c420480c708362764ac6806714422f6c5f78a8311a6225c36e8b98818f00b400c814b003a01fc20f841b028232ac4ec805680ff172c2ea8062805b2ca42ed802c80c701fc01d88ba805b00640a5814113b2031c0318b0313f211ac016406392e6018c51293a70435031e031908f0282006412f90e52ae6043c2b592752bd22b9c5414063965205040a58f7504c2006485d8fe1249642aa02bca25018d0066341801900c6015c41a825e80331a0c031814b022e17e40df89870031045e341811700c7015c341806300b20bfc30d82931112249217fc557003a11c4031805900a6228c450863d0dea102436e841f0d06052c0a08057286e019c1ca883502ea0ba65778b19165e234c4ff40638d021ffc8478683026e052c0a080570aae50dc20f840900c619dc91b94a108e208541ca82e90412197a174c01d114218fc0ba8a830aed08562f0801e80c7007434180570aae172430d829308de14ec1e4888880af155c02b814b042a1a0c031828f0cee0b46134834a842b078429582150a6218fc6b042bf99e649c215bc91926b60684486880e854f11ac3db882d0f6249343dc874f0e2e17b4423941f27421442031c0632af50a8e6c0883484cb0b5c1688f76847311a462742179ea2099484a41ff88e2010652580028027050c0094029944a000a009c0450506010402485b7005215e40098683042e0a7408f85e11cc22c145808b0303fe553c2728afa842f00a400985510bb60cca0ffc46d12e9004e151804106e211c41538029008215441518409002608e42b580450022003c00686dd042e07fc13c42a780520034a2042a380520104024800d28823b1a014c049008200a403ecfe51d4e0f847f840298bb600a4024804104c207040228b9f2ade10242388439054605ac03e90cf1d920f8487842a380820124ab782430382107c16485e10ecd07fe0ff85a92932330c15b8349036a589212fc0ad0005063e18c8bee81a33c4c7f48fe5117a4972063cbef0d3e2f6a01dc01d0e421644a18908f02821a0c33d868d288e031c01d861d042219d422d818f12da1614390801d0b1614242c894310a0e19fc9508a8301a221ca0c7c591288e50c426b818f0016076c4ec8a831c21063e310828281a33e2477c82451ec62a0a01dc03b018f16442c294730cf60504497858b0e42007422c80c7070617e48fa93b506f214242d3825f0bb6104c33540c788b21644a23858528e61a343418141125e50c42c58721003a019c0798953115603442c985652056176c0c786ab0c8a232c063830e81a31c844a995f1098e034415d4299803a283201ac03511e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c008950f004e3ff2136c4190005098e20691e7238e25fc28f943884b30edc20c840d2b7509565c38d08849309cc1fb4245a11e49d2108cfbb0b7a2342100cb2f14d64b8c58c41fb95e22c7cab587ae81cb0394a5041eda2220b6c7c141b39f024124886895b214106be0318200834f002412141a5a11e0952013d05b004e010c11f419380063fdc512418983121e2c146410982123dd20c2c333023d05e64e6826c82a319bc41141078ad616449334097803a084404b86190d0629fa06ac01d0b1a06ca050d21b03e1025e30e806b803a0842010c02100aa01aa010d447187a29440108c2318f21f543d887a70f721d3c669806b039a2fbc0e98063012e028460681a72782053cb3b8c70814303c4950812b064e0a84109941500ce068423580e0812f01ac5f780211846511c5288c3d012e3034059800a812f07343cc8c6a80d700846119447187a03c456196630f621e9c5f7809700d631e204bc0f1288e30f40108c231586598c3da879b17de035460683971586294407894470042308c71080a10b3a2dfc2f0871b003a30f4b3187b50f361ee43d887a70f6e20b45f780d5181a025c3f181511382271419f922f0d221b9c34d869d18e224c447588ad03da248462b8bb92632059c29e936881432fbc61e96630f6a1e6c52880a101aa3032050d6630f621e9c5f787b90ec205440e68179020e1d3c4e089c500164a8413082a108d60cfcb2b869d01410356189951518d501ae0a89417034e0a8403540a18e2e509c98f80dd017202ec12480d50e6501ae9508c0c804303c4a238c3d14a20614010820717de02a41978ac306ca0a9c9774021830a08640788a5108d6511c61e8717039a27044e28285031e2dfc5f7836325da1ed43dc87f50f361d8405480a115861674606930512020c4c06a806b0342069405c8179020e1cac3bd8c6b05f600840fd418fa74a07fa0c2c0f1288e30f438b8a51039a2cbc29c858112d201bc1038c57276a07cc0c7822e81e3511c5298c3f18ee1c6407887b9102a503a078c0f1158a294c12c95c081e3294c3918c3f039a015463d871318ee09bc0c984d707ea20643dd80f1042e53ac5f840f198ee31b45298723187e073402a8c7b0e2609bc0c984d707ea20643dd8dc9170220443fa8245181e1e0c3338c59077203c410381850fe503c60d780f0848b294c3918c3f039a015463d871318ee09bc0c984d707ea204c8ee806303a60c8c12293ae8327098c63b806303a60154137827718e605740c9427798f60e1c52981cf2826136c406880f10321e9c41287bb071e2e049e38bf10cfe3094a1593b1128909be63b846914a509661b28bf0848b02f405f820720de3162109c06324f9061661f801d0622029c63b806711a5059e36f86e70c29051610193b480130cbc0a281ff02ce00240018409064e3a320b3c1450d1a059c82f8835042e11c49da84230836002418885b700320cb44688b9f00fa09bc502818513063ec4576420f875229920b3c009000505162ed821280131a3422c824502ce174c2e4868d08b2206c6758167041e09640a2800884b3096410789c704ee10ac17242778d1a09644c38835041e271c0b382771836002213bc459106a10bc7b98f0d06623af212cc4590d1a12bc0b3c68d08b2292c05682a308b2059a122c40f04b1084e0a58008841f241c22c905d0bb6103c52580ad1b0209dc41a4185963e3da4578416d803255b20b4c3110426091438482db1ebe0f547ae4165832a383a063c71b150e10f2010c6650ac612c2004c5d70012511c010862106d205a2010c0c7036e00240b3963702ca008427d4167881e1a3412c4165818e06dcb1b80210d0e05b2010c68d018e05940b38d1b288e0024383832f0b6e0614157898700410616a2380090e0e36da0b6c68d02860cbc004944706d205dc7d28e191c1d031e063868d02da11bc20d8835079e06120b6c0c70d1a0cbc0a4883510361c840b64021804210a48bd40c780120cbca2383250d1a05a4192831104b210a433989e6801300240a18279041e031c8724009828609e4346832f0bb6074c13f80091df509fe00185d30b9206dc0ad8d531a2620d44c39637081e55ba13cc4230909083e2148425032d05a620d8db880b7083c02d816884ef25cc179426d97d2000a12dc0cf12bd095e6e782f484ab018c4a5425388221074227424f9d3a3afc1658ea6836b06d412d4217842e2cf41278a7301522c5459c8b31015a39d45814217842e093e5818b311672139ca238b2106ca4a42110c4e9056d085e02a8a7284174a1c7684017801a005c10588b0840b007409b814700ea01cc129898d18d20aea0f3c5eb0e2a1fc20eccc1b0ca106d615981d90aa5068e22f8002827f50dc09f411d821e1a6207ac0f500c60472055c2cd034601b40da944716e652fc05541a3a88e05ac0d180aa836b01545c941a396e6095c5a940c78c321ef203fcef900fe0b6406341878456121a053c063014d0616188868d124d020e0d18095147e020c627846b030e2c7c037858101ba1d3c41b80b3189e2dc47a68184830f068c03181d3065e06f40c383bd147e020c627846b0005020e0d1801b010603120d1cbe100aa018c8ce815d032e135c0e993f91ee230f4628864f191231246048c4309164a8423a92c322fd061602a8c50830754cc0d14159930e117c0f389c68237) (ReplayFast.packedGroup 6 0x4401f8d3f0ffe02d4431805303a6257c26286830576044c0ae808d0e42006c2c5867b091610b444d819b030104a689380112c4611bc6f641278022375a084ccab29420422088c01112f21644ad3868a8207004431540fd89ea010207dc1c906a6473207cd3b503fd03b6008862881470044b224007817a04c4003878d05da211a008c5db0021016e03180a28083018ca74401180b6010422c801121ca010422c8011081e25dc594805b0012090c0e0898680b717242c886190cea015c076837f00b503b637d85910c320074004829d13460a6a020c04108de000a020c0030082176c07c841b084605043108009003208ec20f8409043200442e480fb040603b46f18d791b4e563c867888b0ede3f9207cc6210012006411d8423083600442e480fb040603b434780f881f7188c310801d0012174c4928293185d03e620f80190846050420d80fb01f101868a98d7900c2363207dc2190c42004400485d7035e01b472080fb110a0f4c78b81731ebd03ee0368e41110a19b207cc6210022563a076c20500310106075804081a70b5c0b984a316de26f203bc6c50e090106008817b00050046008859101a5004600c807700120f3c186829d02de17bc006801107960102069c07700120f3c11d40778bf201dc00c80878b220e9a03bc0770b22069a03bc009063e530c14e85592872103c237897f2c6d018625086fe80bb103c22c8559001217bc8f283b7001a292c4bf8fda80b717bc020c41b00b601040d1840f0ab258dc1db800912fd016e20d805b0012064a02dc05b084a10a402081970bae0024b288429286e1a0c09f81c113f20dcc1ae867280b7106c0018a250083002402e804100b615641db841b120a090c0e080ac80b7016c02ed44b00123fda02dc00900b501062ac8009008250e402dc68300fd010607580090082512c7fb4041801211647b387211bc2093c1f18e2e804f04f4007c00f0286003c346800f065e0cb4013847101a64a842028e8d08b20c4441a8f0f0d0e210a013c00f065e034c9508027000600a40ff80ad1086016c0ef4027801e0cbc06992a11d5a07fa007c0d32542058c0208471083610140078063289650e4a3281410a3e148c5c3808729ba05dc190812f004e06dc06781e5047e03e2013c0630ad9003e020840508e2034c076800f286e01da007c00f274e01040b1847101a6101420e841b029a06ac0948c6300c2044407d92710b323a9426780272a9a0a0c00f402780fe021c07c400f81a6058c0208471080a03b420e841b08b24a841d6801d0dba115c37a86fd0bfa180442e805d0c9a1a0c9a79437050e00340078011029a06ac6bf84d1004e318c7528177042e03e408180fd0fda1fbc3fd881129ae29c459a8b3b25a62cda07ec4ab01fa04345364103a88e080207ec4ab094e043423a8a6e81f32bfc5328b0115fa2bec4ee8b0480bb01040b1840508e2034c07684570dfa007402e8077096a06ac269824a81db058c00e897f00860edca1b94310206148c12a404181a6058c020800d001e004402480470086053463180ed01f201fc01440f9a54225fc0d580f902c6528407e8455274e166475280ad120a083a07ec68104120a3c2ad86770356058c00e81dd09920b4421940f982c61c0c37a86fd11ce1694a5084d101f2292c8968433042a05dc82940f991ce1bf437a801d27d622b4a87802702ee1afc056905281db0104024804312fe0034069801d0aaa510434181ff2a8e092c7414041a572034c0b18041269e04bc014404181a6058c8f2816f269e147c291808711ce03b402091c707f61224093817681db479428f8041003a23e45da8e7b2c7a04a4a39821302ed034e12c816301a6075c0768009064e1a340a58139060e03e436d817710e2023207cc32f02c600a4a4b83ab015903b60eb848d01a6058c00e80f91652010c1db9431010e147c29188e7170e51cc0c8826d03c6134410c817704c6292c73d825302ae0aac512872501fa3ce4807915d025a03b20abc163091a0864a18808702ee098c52582f702ae08ca136d43111ce06dc22a8040832303e41db8523026e075c0698191036e114a0c8d43102c60edc28f947311ce0644129804081f3058c00e814d035632d40b1848d12fe06acade826d01f2075c069826f04ee09e42aa86892a0a1ff213cc341064202b213bc97f2b7a05340948163091a06ac136826f03ae034c10c859904c6292c9f5855e84c72734131426f81f2075c0b18177254e3ada136c4d12836191c31c42639f6646c4814943f2359075e343863f286e075c0a6405d88e201dc0d5851f0aaa0ed418288e700ba4e8a03bc40502960edca1888e70a3e115c03b83cc82c702240b1832702c202a41599475056905860b18089064e05843438327001216aa12cc04901e9058e044816304b2052c0a18179065e0c9c20c840d005244a452580ad1d1a213212cc687011105e60b1808900122e320b1c68d0113058c95c943128ca1a0c3448419001a25fc2068fdb02f21bf40ff85fb0b220224af4811f130e41f20bcc163083250c4a32897f257200342068fdb084a09643418a4b02f10966ad0867482c710640b1825904da25fc13188e7269e103432c4259a86e239c12c426da872512c28f840d11ce471a0b1c419084a09b400e8a4b0e42287cb118e1b0de604640b185f51bc24d3c2ad8d61001a)) (q (ReplayFast.packedGroup 6 0x7045748b410b4201f2030c05f0026005400c800308461024008841f2b6e01740049271170e015cac68061274e20d491b86170516044c12f85a102590186ac684cd288e057c010954b1876310426d82c880bf004c00a801100ba56dca3940198022017c00c8a2480bf116402b956e8033002400c405d80be106c0b6805f0012017420f8423035d017e02b90e480bb0174004805f00ee000c20f841b2b1e55b40b68141043201845a0407788b200fc872405d80ba017e211842921c901760098011059a01b4001841f0836563cab68da702e605046bc4057807e03aa00ac01500121c6c02b823b0bba17340d480770335015e00a8009002600440668091034500d623489f2802b0154008800903fe17740fc80151dee159402b8675283a1a9c008801303fe25cc0448333006a116401f831d021100d62bc8013002200242db80030836559401a82171c2a184402e81fa806b0d5c7d040158cb61b140d38014803305044ec4013a88e004400980190bbe00d405680030836107c0ff85e10012017c47e8e610d063bb403e89952afd017e97880a715d60dcc02f907a806b004400481850381004e01a80130252002434193a7027e439201ac5e1002600243418243006a050409f821904c2107c09390ad010239bc4428ee91ead0206204841f0012004c09f85df043217841308d232a9a40e40bd8a44806b177c7764013802207fc10c8261001200d4009823b0486239c5948141010227640ba8a250aea000c13e841f0c4a563462a8d22806b004400484231cc200a2009c011001200d40b7801313b22894788800280270044004801328ca03d40c9841f14f206bc8f1416f8b9e05bc318821904c200240d6801328ca49946ea81b301ea3fda0d9d43b0caa20fc7f241ad810218c40088261001227645128003083e106c71992651baa04d41a18537123e50ec3248fec810318c4008826100122ca40a0808113b22894001841f0812108cac68dd5068614dca1d864913ad06ae00980f481131814067808883030b745ee41498292003a09ec21903b104ce11c8a40816345748b18f7522b208c4808408f8b220504a328143053a15ac09e813300c619ec344858b274e08a4047890f01624884297408f88620e140478181098e0972097c1cd13e101ee65f807a803b007409741a9803a07da03dc01d00f5029e00e80a6834f007415640cd803a03320d2c01d0b5d068e00e81e08337007475c4191803a32ea0c0c01d139105ee00e89d082ef00744d14175803a238a0b7c01d11ad055e00e86ac82ab00744504151803a0712050c267014224ea09cd0ab1fca089c76241319fea089c76a412f8e422352096cfdf1e263d5c7f2881d1fe904a634186870475049e81c8174822f1d9c100411383664422027c04f00b3373c0f4404f80b21ffc027411182a22ac2084d59d1555026e0768216812f026c210809701d9026e04b80110036026c70d95e2816b04ac0128212811b10b47c584368113004413e4087a21e444435b910880eb151c3ed882b018101769668250807f004402e4039814611bc1e7852c804b0094039801d00ea232402981d300c600fc01c89c7077a000a01cc025007e01cc00e80751192004415d803904f500fe01285f9010d00e62c881ba804b00940298039007e004402a8721211e24bc0e9801d01660a94020803b2caa0224a1b96612ce210d2044c0b30076044201fd651045500960e986f1211e1c8401d80a9004a4b0c05a40258e42074c378803b2caa00e401f92a1125e004404484f5119e1164847848b09ae019c4d4801100aa02a403196511506009408b864d011900fe84781d30de200ec39080a900c6044c96182d28073074c031816b00221824029892f211e042401f84f50de21c8401d80a902520224467840702264b0c01c902319322a340aa955c8227423c03f80b591ce088a01fc109002202d408985f92b6a00fc02184368227000c847892f00a600444e380b3022601042199431225a588a05ac109211e24bc0e98063024e17140ad80b4824f11bc031812503a6007400882a5008210d40ad84030a620ae464f411383a6018c00e801101663dc41528041086a132c22184030a620ae4147807e8213014c031812701660424096812f000604946558112825f004422c845f086e17e402195b4825b0424847806309ea044c097800308be17e4ada8043025904be08984f50212018c8478125025b122c75d410980c6019c0298127035a074c0598f71288e04dc84780110c9a1a0ca1b811325861c84b1280252caa042457c845f09ae13d40464127940e2d444c196511695044e43e8bef0d3e12da05acb7705a5023605a81130d3e02345158a3b146e4d0c50b41138106044c51a855c82272ee40e680e1283226743a486e318ca468464140b5816a020c18b8c17145e300460a81cd06aa06a205ac08d016a044c5158a3b268628da089d291062e28a451840b5942a0c5c50b408d839e143440991dd24de038405e879680a7023405a805302250236046805302230044474408da86e04b4088908f025e549402987212caa04a4046812702623bfc4d44131848e0f4c14f412f834a04b604680530475044e00893fe822302340298011200d02d6029811a811b014c08d80110efe0984005872100a60044ad3811110f1014e01d8591211e24bca188261003a) (ReplayFast.packedGroup 6 0x3b4c85c8ff305ae089c006910f03860f8c001841d08323cd4885809f01a605cc882911301ca341a006c01b1da642e47f9822700723e1434185552226415c8f28f35001a034ca20910b21ce10641ec8002807342e400d8ed31f0a43646df910f0d0642347f982270dfd006e00d80258022003e0a3800e8037006c3e387771f0a43647f9854f004a1a0c0a591132172492c354904d1a7e2122012cff31f0a443c307814b2171006e86c8f85240a444c341910f07c21174769849b07ba0f4c882800321ce051c0ce4011a88e1c8401c81090bea17dc01c801b002203b401d814b03220a0c012403b807202344f2808d2a4200e4076841900e600ec00f8df900b61d9a01dc03900e620d403581c0807301cc04680390c3a000c4c380c508be0c64346803a80d70c9c72d403b80e61874001801b00223f8414181588073006c01d87210d1a00e4035829c80731c8401c806b81ae040a01cc0730b0a19ec346806b02ee162c33a8157011e322c1858111003600ec96580cb09f6041c01c408f8b0a162c33a81570cf61a340358721003601cc00883850b6210d47c780b509f50236390810a811702ec070401b82361a3400d80ed0036000c3908011011e1a0c045810280e701cc00d80a28103433c1f08ec880e703cc1978371010216440758073029608ec390800b20b50206008828280b7020401c817f00b5020e0418ab4807302041094035803e0da200ad0ab1d82023404d8015000600d4a188039202210442068f3f22ba02240a08f7481131adc1718088807300d4a18809711ea3c34208860b07ae1c2c2069055043e00e204bc60b286208641eb8411081a2c4c01cc70b1e76452413989b4806b50dc021943122c645541eb8411081a45347a191612b62050401c81af1eea05cc01a4015a86e42ec04b800316260504a1b8043286203b452582990202005204bc163286e0504056804328622ca421980b1043204f447a908f1e1a0a6435f8a4b0d6e025c49f40b1a86e50c400180b10c16046407840ad994e3dd204dcec102820492046cec1165242e2044c4a30159017612181c10135014e0298a9917b6007c5f284eb01122f8c3878a1d038e01742f58465017e036c5f0405d811201745ec808917c6007c5f2805315322f8406380e326b62e5c40693eb0dba1fec07383ed25fe2f7a044c01f17ca004450e8be100a62a64505800304422d2c141809517c228740598a9901122f8c04b846f17ca4f645ec408981662a6420580950c12022423880c70db902265f08a1d172e521c2738bda80a7014c033808880a703ec5058a1d17c2014c8208513011a2f645f18019017a2e5c302880d0ff602dc04482bb026e056c0ae86cd15ee20c41dc845707da2a9c02a8946811302245f080531416018c0e99041029a05fc289805b101a02a426b80e881f7282c001846f011a2f62063c01f15322f8c5f280c701c72a645f08a1d08da2f949ad8813105a203492684e90e2a410405e89152bbe507c146806715ee15e45a140c7972e2f8c5f08a1d25ce2d2c236818f052e22dc5e5408d97c2014c39a8a1c80a71c4400f8be4804b1164012805302820da40368b6d1eee04345b5408b8bf2276422f407b81e204ec0104079803a32e2027cbef17922fdc0718bf4803f007c197801f003a004c063401f80aa007438d801311d62e2c36d8f550d4e045426b8161288e007c911814108ee050c9508b871fee57e408f8164803f511c030869103b603c401087150a1e203440c87a70f76007c07d8bda803f511c4ec812d0622555200ec683003a1a1ca0e401d802604bc38d86d9003a007c34382430382085c02a86a7032a47244a88942803f04bc33b8683286e01e41478269003e025c9e4846f1186022c21a401f809e01e414786a50cee09a4a1b812f003e0232027c471003f050403c828f0d461a9c32e867702a209a43438683025e196c38d801f027e013c03d413f850609ec0c08145291d01e632e865b02aa01e4a1b86832a420efa097c65b0cba04bc03c815503fd04be363828e81ab0f6c2df401d8cb6197403c80d5003904b67eb8c19187604b49178397180904b60b893c1158103ee54d80fb179d0076008801c8253018c0de40c580220312093c0090505045600886d28227018c487410b802247da084c0110c4d03ce008897a81d70044ad340df83321c7c91f40cd859e045204fc227013d032e00889ac815b1524907829525f10246525821b106a08f4056408981020c440e98327065e003c34680890216249a044c081015a085c188801300aa022447082112191022602a8081015a0c4405980a91f763c3c54b835b0d2e2b7c3278e75010621a426b84df00822cda040c08100c60c440e9872100aa05e4044801b233a0574346965503ea249a044c08102f21c84197801303a6018c04486f1007624bc8ce815d119d022600183270152074c39081b5010205e402a84d700c6511c188883908be03cc49f84f506ce291c761869510d219341ef8f8881031a34031811b032d01fe1be82ef05e2062201acc1308ce00d203bc46d1396037a030c19f11fe04bc154405f88d6119c51f405d943a11ac5f1401988da3bd200ac07f1449004e0098011002a032c0098015002241c400c80091cc1006602f805d0032000c00980150846102420f8009170e015c030833b14f213340e0864b0486))) (q (q (ReplayFast.packedGroup 6 0xcac120400983e60312002c003005255bc01f80c7000a002401d800b0d0e3a5c01f800d05c23b5469b8089081a3b22004c029000655bc01f800504160172002c0292ade031c001803f001a0f8c79980d9007600240e08004801300a4ab780c700060f8c799803f001a00ec00586870012180c0438d37005d00a6346802881133a747678ea701123a5a014c6830072276401440c79cee009a008c011029101ee008807a818b004407c40c1802203c2010c011004102fe00882168053004401440bb8022060a055c011015502d600881328163004407f40ad8022039a051c011144902860088cdc813f0044771409d802217ca04dc0111889025e0088aa0812300445d7408f802230d2046c011148102060088ab680eb00445fd406b8022313a02bc011183d01460088c4a808f00445ff40338022267a018c01118a500be20690f080133fc40138f332222003c004800d00163e0c301802f011201d2017cfc921e1009e008800f083a000c208814b0121003e008800f004e00cc85b802f00ae0032017d1111da234443ba8f07005e0b642a685b700a23ccc0238411084e43c40439109014200c4a3d90891f06098431784a3067101468888051000616dc7688d110eea1d1478382d9012a0f1469b800b00d643c403ac40d221101462db841d08323ccc005910901123e0a019c057001a004401381c10486085c019800300a2106420e85b7001601d47918f3103723c2203ac011004e150c0e08243042e00cc001841d11e616dc00589d903de1dc4414876d0f92014420c827300ea101406090ee80eb09cc35b885b0a3607aa028c0270382107420c8f37221a015c2028051001900ce01f860b0019009e01380031fe200fc006860b00ba2c4cacc40279fe23fd429f841d08323c4c7f780271fda106c00686b7080a3fa40d889d91eae3f4c01984a3019a145c7ef883b09221f24135402780223fc420c8fef083a3c4c7fa853f004e3fd44ec8f5716b24abc4b840739daa1adc767406ba2223e0c0f684a30139016e02d806a80e3004442189d9046e423c08e406b9cca180c4ec83e102963ef202dc68d13b1001664687930eea001439e891680a31af487a404d802211c2024c01103fd00ee7f883e31d4d00e63419465002600ec106804501ea00e201dc01328ca002c106403982863fdc00180390282006a01cd0db07be050476a400b809200e401d864d001609640a18ff68017002c024803900760b640a1957e80170044024803900760b64326804d0286014410c810f168a0a0c0054051a8ca42ac85684992aca111c859404da8ca012401c803b05b2050c657404980720034024804d1daa014486d908500b60f7c001405b9daa016c113868d2175016e02890db191a37543bb8ba3088e29e4203807521e9014676a94652222259c1f18003080a106487a86bd221901360a1944b0d0655bc0068683038232343bb8039009a3b14768813526de3b342498ecf080e01d4040404d801a1a0c0e08c8d0eee00e4026870107c24dbc88184932212101c03a90f0809b0034646877110521db43e48549009a433c2cb82b10d7a3e6c2e1816b21aa12cc696404d8d06435c855877907b64334b358441061a411489b804d03fa0bac84d40499e6e1a0ca258b9e807700ec0248003001a151447981f10ee220a400d840d00a2182c2e083e31d9d014600d8049000600342a288f303e21dd43a2873d28ca3b4479983c5242a00140a181c100e100ee024800300365194006803b00a2182c799824921e101460a1805c80930034479801b28ca0414202841900921adca3d8f2b21e236840a190ae8093151447981f10ee220a43b687c91d9e0eac88490ef1e620ac44d989b10b2e3e6c17e8275038e054c0be875b0fba035201dc4330063006ca32800d083a000c01d80311d9e0eac884843b21dd00c6008800d0d6e000c00d94650c9a00c410580f103624052018c02f28f60f8c878401b801a006c762802f0062435435b8049219e51ec13890bc80930124006801b0062435435b8ec5005e102c7938e7325f2146c7a54049801a006c01890d50d6e3b143268437217a1b6c90f82710ee62084b1a90d316aa011405991e28063006c762800d00623c9c12490cf080e003400d8ec500623c9c90787750e8a1cf4739800301b2485400281430272245a018c02f001a15140c68415121e433c130859703e21dc441496212179006e00d803108420634001890f04c21cb424c8ec72ade0f7c0288ecc8063006c00680310932016c124804907be000c203806b21d9012676680491d9101ae1f083d50492437402890f080b73cbc74b83d5173e0144794404981ee12fa018c00d0b421cb47b5822702864ff200dc01b0062212439640318c9a00c200dc64d003600c624f8a7900223b3c0a183d521c649e41648257021d006e018872c801b006c7698141001900ee130811280732124018c063008a0984317908a8037003400d90d90072107400183e3006100e679a800d00364364a25911300923fcca32910f07c6000c20c84050362442c8799105007203d48524039892a35c407785b50ed900c6a32910e8037019c00683ad07be0f84ab18003221e1a0c2239113220a12647f980310d06444c2a583b30f8e1ddc688868d21710036006801b0d1a443a00dc039003636fa01cc0110292003601c8f850036) (ReplayFast.packedGroup 6 0x27b42899059101e1b9c4128007125628e2014c0a91466001c73a8a38800700ac010809d00661cd40e78003002e008c289881323ba038405b803501022abc4188605005100d60118033004202740e785131026477406e809501f900ae0108033039e000c04e8017006a008c02485132682204c37e91dd01c202dc05e843f0056024201ac081152202f400c4033800600bc50489ed02ba02cc27a93988007008404e801702d6067c001808d14863ffc73e8813105a008c2c087cf18423d3c1dc8a170bd602b49798a368007008c010809d0e6a067c00b85131026477407080bd000600c461b8bb107f61b74015c3b90b021f3a001c19f00420274289881323ba038405e80b7002e20443e68735005600cc001858107ce02441dc80ac8067005c1ce8581004200bc01980ab0eba023c048935d00ad00ae01084e9013a067c289881323ba038405e80b70e6a00ac3e78029877200a2016c92b000d00ae2f28ea9011e18140484029887e0122010c021002e020c0cf8a3f00d6007c628870f12d230ccaef8bad0c0a033c0178b71000e1d8c98d8c1c8047017c05a401793f6007c5918b1f1636005c53480bf0e2a503c40887ef25be2c5c58c89dd163a001c4fd80bf2cda12a4587847309ed005e4fd801f164602fc23680a9000e2c3c73a8b18802b0194026400993b2001e00a8a210052511c0298009039e005c00a80230e2a028c103801f17e64cb44898a9b2b82121c33f800709ae2914ad281ab256100a601580290e46135c00b801500122a6c26e84e917da2fcc35286628057014c01484d7002e00540168a9b26da00aa016c01500460024009932d09ba2fcc03c8bec805700fc52240298012008ca238053264a007c00b8015002609ec126867e802f00540178b4c802b008c0178009002a00a4503925310321eec00b9447030e014a00bc0172cca014a00bc009005e00a401a806d01460e1c00b40298052511c0298015014600249b6802b144e00ec971402b802a002401180a3288e014c0e8960710321eec24383110052204c8ee8013014e019c3094029806a511c0298009002a008c4f5932500522a3c009802c802b00ac00484d909ca00d40098015154601e454e40158012008c0098055144e2914059801507da0fec0f38bea805700242728035005e01b402a8b54805300d401780090052135c26c802b0082011c03680df169d011e33186a500aa2a72020c02b001200a42728035005e2a8c5aa81d5148900ae004802909ca00d401180a300a6010405e81d10bda1d4400c8e9f1e8a01dc406802b0a7a49340df9258808301044f54029804600d405180090052014c0e8885925c6001c4f58053003e289c01dc3550152286a003d607101a49342f692cf23a61c54a43891526ae4964423802b1cf20cd419b800706361e7c66f4029806a00a439189ea8053008c2f680090e2a028c0e79253122a4d5c4068ea900ce49342bc884703e61c8c0148a64806b00242738035288e00240e580230146581c0b5802f00a64b8c162801f13ea25644aa81210f5500d600481cb0046028c273960710321eec023801f288e014c01a9361144d00d602980090046139c0b58013264a00d4016c02d0075011e00f8b9d00460024509932d00fd010e034808a805b093413d4023814601fc004802325c600b400f8046805b13940604023870e007c023836d017602a404b4017803e02a4197818b1b8a04a200ac4f502ba065c26781b10869002602e8a2300ea511c00a80530012073438b91cd26422f9c3da87f500462e6c8378017009d008e0298a23039a01d438b8015239a1edc41687b1249a1ee43a787b50fea028c2f6941f108e14441ed81f32bd2353200bd2f3063e02b2004cb01002e511c0298a23039a01d438b8015239a1edc41680a30012185200bc58100e9005600f82df01523282004c009288e014c5808a2300ea028c18b8bc92bd207cc00a8b9b00461fec37385eb17ce1e9c00b8a9f25420a84016824d052e2fbc5fa93eb015a13845fb402d953e2f4c6e38652802f288c03a80a30012511c0298317179257a40f98015173617ac5f380cf0dce19bc188801725420a8409580b326da06944af802d0086012c5e98ca1029e0cfa011ca2300ea028c0048053062e2f24af481f3002a2e6c09581cd0e2e1ec441792ed0c2a17ac00f8be705be096c67f40158e2e17b494e8847045a1e1a004c01500120cb4029400980ea021458085811446008c38b81cd0a7208bc0048b9a810b0174011801500ea028c511808500a62c2404a8126810b0ca400a4023802a288c037832f1601005603a80a3144600547608085173617b4a238053039a121c01187b10af2493442381f3044a0322042c0852cca005476080871445021600a8ec114460214043c06f16010216511807500a6121c3da879b0092031483781f317920bec5fa401597de2fd4033801502823dd424d808512522f24950848d2165021603a8a230ff21eec243807fa88e014a02ec02f16a1010602a8a26807f02cc02040078bda02f41be807f000d00ee00f9447043900be01d801300ba00fc8458849018600ba02ec14b000900be01d8003005e00140a580b0807f00ec009908b1092098402a8085000900ee00f801310921084009884921161074017803b0d0e030a01dc2e12b1a02ba017c06304c2243c00988488053)) (q (ReplayFast.packedGroup 5 0x660048fe4802f00247ab401580123f82005cfed0013000c00480110015003e00e8fa6801b027c08b400b80060034343800d0d06001c005899b05ae55fa006c05b000d002e0a0814b0013001c1328998800b1a3434194650011000e0a0800d0006050c0e08243001e512c0028003059200740098767001602cc089400f801a000c0a181c1000a00bc0078e33210a0b64009801a801b000c0a1800d001e01f2006c003289601f2002c013028200140a0800308421064005807c800700bca3286830006050401c801300921084203800d0872002c93280d11fd23f947fa8f1309321e3c7f6864f088e0052001c01328ca050400b801f0006002c6c84017807251943418143002e29e42238018803f050401c840b28ca0034341802f003e050c01090bb1daa04c405290f480435194341800d028200e403180450816007c0a1802f00360b648f190ab215e3b9453c883c803f00bc7f78fe51fea3fa424f803d1079006634194651b222e8cab282d90029005e006802f2b9e01cc95b82271baa1adc69140158d0651945d1801b1b21000e0098015086d000600f8023004202740008061000635142878017003200c455c8c4d1882311c409882d101a1fec270858102cd00660008003004202740308d450a1e204c00b8023105a203c412801900a22acc61d858102ce00b200cc02b0046008404e80010006351400b802f0032018428780811026477401a803a80331a54010809d000201840018d450a1e203c412802d00020184010809d002e008c0018d450a1e00ac40687fb26a6026c97f8813105a477461c847d00de262c021926f1992026404995848003008c0b580030042005c0178001014241cc52a95e10b0201bc408881300321f348ee882d01720fac01d896f2b090006011816b0006008404e8017005e142c40888130f9a1fd48ee882d000201446268a3d1326265c2c08033039e01bc4b480430076416400c883107d61bac2f480b9006e0be49b387410e7e048c1e140018042008c00081cf00510006010809d0046142c40991dd02d6005c000803b005300a4521403b80de0372000c021013a142c40991dd101a1fec40887cd002e00bc000808d006201bc34a926f01c2023c05b81a1017a02e425e84bb01220fb4302845707720fa41f3857f0ae60be424c89a68003008404e850b102620b440687fb002e00bc2c0958520b217ac01a888310fe290c00080330e7e1f246b982fd097211e451c40358b0241642f385eb0a16204c416816710221f34037801907d6068405c84bd26ce47eca4a40338afa16ec3084003802e000c037802b8046008404e8017011a290c2c0802900c2) (q (ReplayFast.packedGroup 2 0x54010863f001e007c00c82450936002a000c0c10b0227fc000807b001a02a458840058006001c009805b000a009c1414009865e0024003802504ae008a012c007001208d46af868300e100261218025048601640044023800a000c34181692ac900867758016801300246c6401f801201f200dc0091fe1) (ReplayFast.packedGroup 1 0x511c0018009005e000400a80070d0e004402d40018456000c0028683000a002400394470036005c00e86870002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29587 : (runProg 6 (evenMask 217) (s29587,get4 s29587 0) p29587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h94 h100 h102 h106 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R Z7224 u82 82),(R u1 Z4 1)⟩,⟨Z949,(R (R Z4780 u72 72) u112 112),Z949,Z949⟩,⟨(R u102 Z1906 102),(R Z5594 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6468,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u72 72),(R (R Z7401 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5080,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2105,(R (R Z5857 u107 107) u112 112),Z2105,Z2105⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6650,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4282,(R (R Z7553 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5231 u90 90) u112 112),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6867,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,Z4502,(R Z7727 u94 94),Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5400 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2666 36),Z6334,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3517,(R (R Z7091 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7254 u82 82),(R u65 Z29 65)⟩,⟨Z978,(R (R (R Z4819 u72 72) u90 90) u106 106),Z978,Z978⟩,⟨(R u102 Z1965 102),Z5662,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2897,(R Z6532 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R Z271 u38 38),Z4130,(R (R Z7497 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1235,(R Z5112 u90 90),Z1235,Z1235⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z6736,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4328,(R Z7581 u94 94),(R u15 Z524 15)⟩,⟨(R u124 Z1427 124),Z5265,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2526 113),Z6142,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4542,Z7767,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2724,(R (R Z6372 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3582,Z7117,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R (R Z7308 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1021 u88 88),(R Z4856 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2004,(R Z5737 u106 106),Z2004,Z2004⟩,⟨(R u113 Z2952 113),Z6568,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4174 u112 112),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u15 Z315 15)⟩,⟨Z1291,(R Z5173 u106 106),Z1291,Z1291⟩,⟨Z2327,Z6015,Z2327,Z2327⟩,⟨Z3200,(R (R Z6794 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4376 u90 90),Z7649,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1471,Z5316,Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4657 u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R (R Z5495 u107 107) u112 112),Z1783,Z1783⟩,⟨(R Z2777 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3635,Z7171,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R Z7346 u94 94),(R u65 Z129 65)⟩,⟨Z1076,(R Z4902 u72 72),Z1076,Z1076⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,⟨Z3018,Z6604,Z3018,Z3018⟩⟩,⟨⟨(R Z378 u24 24),(R Z4228 u106 106),(R (R Z7533 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1307,(R Z5201 u106 106),Z1307,Z1307⟩,⟨Z2355,Z6051,Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z6825,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4438,Z7684,(R u79 Z657 79)⟩,⟨Z1510,Z5358,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z6232 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7046 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4712 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1834 36),(R (R Z5538 u90 90) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2799 102),Z6426,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3684,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R Z7229 u82 82),(R u1 Z15 1)⟩,⟨Z953,(R Z4788 u72 72),Z953,Z953⟩,⟨(R u102 Z1953 102),(R Z5604 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2859,Z6486,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),(R Z4020 u72 72),(R (R Z7408 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1142,(R Z5084 u112 112),Z1142,Z1142⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z5870 u112 112),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6667,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨Z466,Z4296,(R (R Z7561 u24 24) u88 88),Z466⟩,⟨Z1389,(R Z5240 u106 106),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6118,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4524,Z7737,Z708⟩,⟨(R Z1627 u24 24),(R Z5408 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u124 Z2682 124),(R (R Z6354 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3538,Z7097,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R Z7274 u82 82),Z35⟩,⟨Z985,(R Z4826 u72 72),Z985,Z985⟩,⟨(R u102 Z1969 102),(R (R Z5694 u107 107) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2908 u88 88),Z6539,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u102 Z282 102),Z4138,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u102 Z282 102)⟩,⟨Z1260,(R Z5134 u112 112),Z1260,Z1260⟩,⟨(R Z2159 u44 44),(R Z5987 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6751 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4346 u107 107),Z7617,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),Z5289,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z6950 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4624 u106 106),Z7783,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R (R Z7316 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z4879 u72 72) u112 112),Z1046,Z1046⟩,⟨Z2010,(R Z5743 u112 112),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6574,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4190,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z5179 u107 107) u112 112),Z1295,Z1295⟩,⟨Z2340,Z6024,Z2340,Z2340⟩,⟨Z3211,(R (R Z6798 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4400 u90 90) u107 107),Z7656,(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1496 u94 94),(R Z5328 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6196 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z6995,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z4664 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5517 u90 90) u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u102 Z2782 102),Z6404,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3642,(R (R Z7177 u82 82) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z147,(R Z3984 u72 72),(R Z7352 u94 94),Z147⟩,⟨Z1084,Z5062,Z1084,Z1084⟩,⟨(R u36 Z2048 36),(R (R Z5838 u106 106) u107 107),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3037 63),Z6616,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4240 u112 112),(R (R Z7538 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨Z2364,Z6063,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z6830 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,(R Z4456 u112 112),(R Z7690 u94 94),Z669⟩,⟨Z1514,Z5365,Z1514,Z1514⟩,⟨(R u113 Z2623 113),Z6268,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R Z7052 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z885,(R Z4752 u72 72),Z885,Z885⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5563 u90 90),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u63 Z2811 63),Z6439,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7235 u82 82),(R u65 Z21 65)⟩,⟨Z965,(R Z4796 u72 72),Z965,Z965⟩,⟨(R u102 Z1957 102),(R Z5637 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2882 u24 24),(R Z6500 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u72 72) u112 112),(R Z7437 u94 94),(R u65 Z239 65)⟩,⟨Z1168,Z5091,Z1168,Z1168⟩,⟨(R Z2135 u107 107),Z5959,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩,⟨⟨(R Z482 u12 12),Z4304,(R (R Z7565 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1394,(R Z5251 u106 106),Z1394,Z1394⟩,⟨Z2478,(R Z6127 u94 94),Z2478,Z2478⟩,⟨(R u63 Z3267 63),Z6900,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,(R Z4532 u107 107),Z7752,Z719⟩,⟨(R Z1631 u24 24),(R Z5414 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 Z2691 124),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3555,Z7108,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨Z1004,(R Z4837 u72 72),Z1004,Z1004⟩,⟨(R u102 Z1973 102),(R Z5725 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z292 102),Z4158,(R (R Z7505 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1280,(R Z5141 u106 106),Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z5994,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6761 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4354 u112 112),(R Z7634 u94 94),(R u76 Z593 76)⟩,⟨Z1447,(R Z5295 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6162,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z6955 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4636 u112 112),Z7829,(R u79 Z745 79)⟩,⟨(R u36 Z1727 36),Z5463,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2744 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z7141,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7332 u94 94),(R u1 Z104 1)⟩,⟨Z1053,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1053,Z1053⟩,⟨Z2025,(R Z5749 u112 112),Z2025,Z2025⟩,⟨(R Z2987 u60 60),Z6587,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4199 u90 90),(R (R Z7524 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1299,(R Z5189 u112 112),Z1299,Z1299⟩,⟨Z2344,(R Z6035 u82 82),Z2344,Z2344⟩,⟨Z3220,(R (R Z6803 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),(R Z4410 u90 90),Z7669,(R u15 Z621 15)⟩,⟨Z1502,(R (R Z5336 u90 90) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2568 113),(R Z6204 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7032,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),(R Z4684 u107 107),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1819 36),(R (R Z5526 u90 90) u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2790,Z6411,Z2790,Z2790⟩,⟨Z3661,(R Z7184 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3992 u72 72),Z7361,(R Z162 u12 12)⟩,⟨Z1094,(R Z5069 u112 112),Z1094,Z1094⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5843 u106 106) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u127 Z3057 127),Z6626,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4254,(R (R Z7543 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1351,(R Z5218 u112 112),Z1351,Z1351⟩,⟨(R Z2372 u38 38),Z6075,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),Z6839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,Z4472,(R Z7696 u94 94),Z688⟩,⟨Z1518,(R Z5369 u112 112),Z1518,Z1518⟩,⟨(R u113 Z2634 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩,⟨⟨Z889,(R (R Z4764 u72 72) u112 112),Z889,Z889⟩,⟨(R Z1892 u38 38),(R (R Z5569 u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),Z6455,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3716,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7244 u82 82) u94 94),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4806 u72 72) u106 106),Z970,Z970⟩,⟨(R u102 Z1961 102),(R Z5656 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2886,(R Z6512 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z258,(R Z4048 u72 72),(R (R (R Z7490 u24 24) u88 88) u94 94),Z258⟩,⟨(R Z1177 u88 88),(R Z5104 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨(R u63 Z3136 63),Z6719,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4318,Z7571,(R u76 Z486 76)⟩,⟨Z1405,(R Z5261 u106 106),Z1405,Z1405⟩,⟨(R u49 Z2514 49),Z6135,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z6913 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4536,Z7763,(R Z723 u94 94)⟩,⟨(R Z1657 u88 88),(R (R Z5424 u90 90) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7112,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7290 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4852 u72 72) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1977,(R (R Z5732 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6559,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4168 u107 107),(R (R Z7510 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1286 u90 90),Z5147,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2316,Z6003,Z2316,Z2316⟩,⟨Z3195,(R Z6768 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4366,Z7643,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1464,(R Z5307 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z6972,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z749 79),Z4648,Z7850,(R u79 Z749 79)⟩,⟨Z1765,(R Z5484 u112 112),Z1765,Z1765⟩,⟨Z2755,(R (R Z6392 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3618,Z7160,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7339,(R u65 Z118 65)⟩,⟨Z1071,(R (R Z4894 u72 72) u112 112),Z1071,Z1071⟩,⟨Z2030,(R Z5820 u106 106),Z2030,Z2030⟩,⟨(R Z2991 u60 60),Z6596,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z366,Z4210,(R (R Z7529 u24 24) u88 88),Z366⟩,⟨Z1303,Z5195,Z1303,Z1303⟩,⟨Z2349,(R (R Z6046 u24 24) u88 88),Z2349,Z2349⟩,⟨(R Z3227 u94 94),Z6819,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4419 u90 90),Z7675,(R u79 Z646 79)⟩,⟨Z1506,(R Z5345 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2573 113),(R Z6219 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R Z7040 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4700,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1825 36),(R Z5534 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2794,Z6419,Z2794,Z2794⟩,⟨Z3668,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,(R Z4000 u72 72),Z7392,Z194⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5074 u90 90),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2089,(R (R Z5849 u106 106) u112 112),Z2089,Z2089⟩,⟨(R u124 Z3101 124),Z6638,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R (R Z7548 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1364,(R Z5227 u90 90),Z1364,Z1364⟩,⟨(R u102 Z2394 102),Z6094,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z6849,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z4494,(R Z7714 u94 94),Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5393 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6312,Z2647,Z2647⟩,⟨Z3498,(R (R Z7085 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z935,(R (R Z4770 u72 72) u90 90),Z935,Z935⟩,⟨Z1897,(R Z5580 u90 90),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6462,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,(R (R Z7216 u82 82) u94 94),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7226 u82 82),(R u1 Z5 1)⟩,⟨Z950,(R Z4781 u72 72),Z950,Z950⟩,⟨Z1923,Z5600,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6471,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4007 u72 72),(R (R Z7402 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5081 u106 106),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2108,(R (R Z5859 u107 107) u112 112),Z2108,Z2108⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6652,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨Z455,Z4284,(R (R Z7554 u24 24) u88 88),Z455⟩,⟨Z1376,(R Z5232 u90 90),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6114 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6870,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4504,(R Z7728 u94 94),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5402 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u60 60),Z6344,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3521,(R (R Z7092 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R Z7255 u82 82),(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z4822 u72 72) u90 90) u112 112),Z979,Z979⟩,⟨(R u102 Z1966 102),(R (R Z5689 u106 106) u112 112),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2899,Z6534,Z2899,Z2899⟩⟩,⟨⟨(R Z272 u38 38),Z4132,(R (R Z7498 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨Z2155,Z5983,Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z6747,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4340,(R Z7584 u94 94),(R u15 Z525 15)⟩,⟨(R u76 Z1428 76),Z5267,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2527 113),Z6143,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4544,Z7778,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5446,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3585,(R Z7121 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z65 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4858 u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2006,(R (R Z5739 u107 107) u112 112),Z2006,Z2006⟩,⟨(R u113 Z2953 113),Z6570,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4176 u112 112),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u15 Z318 15)⟩,⟨Z1292,(R (R Z5174 u106 106) u112 112),Z1292,Z1292⟩,⟨Z2328,Z6016,Z2328,Z2328⟩,⟨Z3201,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4378 u90 90),Z7651,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1491,(R Z5320 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6188 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,Z6981,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4658 u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z5509 u90 90),Z1791,Z1791⟩,⟨(R Z2778 u38 38),(R (R Z6399 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3637,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),(R Z7349 u94 94),(R u65 Z130 65)⟩,⟨Z1081,Z5057,Z1081,Z1081⟩,⟨Z2039,(R Z5832 u112 112),Z2039,Z2039⟩,⟨(R u63 Z3031 63),Z6607,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4232 u107 107),(R (R Z7535 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1308,(R Z5202 u107 107),Z1308,Z1308⟩,⟨Z2358,Z6056,Z2358,Z2358⟩,⟨(R u63 Z3234 63),Z6826,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4444 u106 106),Z7686,(R u79 Z658 79)⟩,⟨Z1511,(R Z5359 u112 112),Z1511,Z1511⟩,⟨(R u49 Z2610 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7047 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1837 36),(R Z5539 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2801,Z6428,Z2801,Z2801⟩,⟨Z3686,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7230 u82 82),(R u1 Z18 1)⟩,⟨Z960,(R Z4791 u72 72),Z960,Z960⟩,⟨(R u102 Z1954 102),(R Z5625 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2871,Z6487,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4024 u72 72) u106 106),(R (R Z7409 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z5085,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5911 u94 94),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6668,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨Z477,(R Z4298 u112 112),(R (R Z7562 u24 24) u88 88),Z477⟩,⟨Z1390,(R Z5241 u107 107),Z1390,Z1390⟩,⟨(R Z2475 u44 44),Z6119,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),Z6891,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R Z4525 u106 106),Z7738,Z712⟩,⟨(R Z1628 u24 24),Z5409,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u124 Z2684 124),(R (R Z6355 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3542,Z7100,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R Z7275 u82 82),(R u1 Z36 1)⟩,⟨Z986,(R Z4827 u72 72),Z986,Z986⟩,⟨(R u102 Z1970 102),Z5701,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2909 u88 88),Z6540,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u102 Z283 102),Z4142,(R (R Z7502 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1273,Z5135,Z1273,Z1273⟩,⟨(R Z2162 u44 44),Z5990,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6752 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4348 u107 107),Z7629,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u124 Z1438 124),(R (R Z5292 u106 106) u107 107),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2531 113),Z6155,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R (R Z6951 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4628 u107 107),Z7793,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5458 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,Z7133,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3873,(R (R Z7317 u24 24) u88 88),(R Z87 u82 82)⟩,⟨Z1048,(R Z4880 u72 72),Z1048,Z1048⟩,⟨Z2016,Z5744,Z2016,Z2016⟩,⟨Z2961,Z6575,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4192,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 Z343 79)⟩,⟨Z1296,(R Z5183 u112 112),Z1296,Z1296⟩,⟨Z2341,Z6028,Z2341,Z2341⟩,⟨Z3214,(R (R Z6799 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4404 u90 90),Z7657,(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1497 u94 94),(R Z5329 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6199 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z7000,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z762 15),(R Z4672 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z5521 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2783,(R Z6407 u94 94),Z2783,Z2783⟩,⟨Z3644,(R Z7178 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z3986 u72 72),Z7356,(R u36 Z148 36)⟩,⟨Z1085,(R Z5066 u106 106),Z1085,Z1085⟩,⟨(R u36 Z2049 36),(R (R (R Z5839 u106 106) u107 107) u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6619,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R (R Z7539 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1343,(R Z5208 u90 90),Z1343,Z1343⟩,⟨Z2367,Z6064,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R Z6832 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4458,(R Z7691 u94 94),Z671⟩,⟨Z1515,(R Z5366 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2624 113),Z6283,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7057 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z886,(R (R Z4754 u72 72) u90 90),Z886,Z886⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5565 u90 90),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u63 Z2814 63),Z6442,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7236 u82 82),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4799 u72 72) u90 90),Z966,Z966⟩,⟨(R u102 Z1958 102),(R (R Z5639 u107 107) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2883 u24 24),(R Z6503 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z244,(R (R Z4036 u72 72) u112 112),(R Z7440 u94 94),Z244⟩,⟨Z1171,(R Z5095 u106 106),Z1171,Z1171⟩,⟨Z2141,Z5960,Z2141,Z2141⟩,⟨(R u63 Z3126 63),Z6703,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4310,(R (R Z7566 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1395,(R Z5254 u112 112),Z1395,Z1395⟩,⟨(R Z2479 u44 44),(R Z6128 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3268 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4533,Z7755,(R Z720 u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5416,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2696 u100 100),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3557,Z7109,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R Z7287 u82 82),(R u1 Z40 1)⟩,⟨Z1005,(R Z4838 u72 72),Z1005,Z1005⟩,⟨(R u102 Z1974 102),(R Z5728 u112 112),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4160,(R (R Z7506 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1282 u90 90),Z5143,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z5999,Z2295,Z2295⟩,⟨Z3175,(R Z6763 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4356 u112 112),(R Z7636 u94 94),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,(R Z5297 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R Z6956 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),Z4638,Z7837,(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R Z5481 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,Z7154,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z7333,(R u65 Z115 65)⟩,⟨Z1058,(R (R Z4886 u72 72) u106 106),Z1058,Z1058⟩,⟨Z2027,Z5751,Z2027,Z2027⟩,⟨(R Z2988 u60 60),Z6591,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z354,(R Z4200 u90 90),(R (R Z7525 u24 24) u88 88),Z354⟩,⟨Z1300,Z5191,Z1300,Z1300⟩,⟨Z2345,(R Z6036 u82 82),Z2345,Z2345⟩,⟨Z3224,(R (R Z6804 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),(R Z4412 u90 90),Z7670,(R u15 Z622 15)⟩,⟨Z1503,(R Z5337 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R Z6207 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,Z7033,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4692 u107 107),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1821 36),(R (R Z5528 u90 90) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2791 102),Z6412,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3663,(R Z7185 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z3994 u72 72) u90 90),Z7375,(R u76 Z175 76)⟩,⟨Z1095,Z5070,Z1095,Z1095⟩,⟨Z2083,(R Z5844 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6630,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4256,(R (R Z7544 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1355,(R Z5222 u90 90),Z1355,Z1355⟩,⟨(R u102 Z2382 102),Z6076,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),Z6841,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4482,(R Z7698 u94 94),Z689⟩,⟨Z1519,Z5370,Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z6298,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z7082 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z4765 u72 72),Z917,Z917⟩,⟨(R Z1893 u38 38),(R (R Z5571 u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6456,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R Z7245 u82 82) u94 94),(R u65 Z26 65)⟩,⟨Z972,(R (R Z4814 u72 72) u90 90),Z972,Z972⟩,⟨(R u102 Z1962 102),Z5658,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2888,(R Z6522 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z261,Z4122,(R (R Z7491 u24 24) u88 88),Z261⟩,⟨(R Z1179 u88 88),(R (R Z5108 u90 90) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨(R u63 Z3137 63),(R Z6731 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4322,Z7574,(R u76 Z496 76)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5262 u107 107),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u49 Z2518 49),Z6136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6914 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4538 u112 112),Z7764,(R u15 Z728 15)⟩,⟨Z1659,(R (R Z5427 u90 90) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2712 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,Z7114,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R Z7291 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4853 u72 72) u107 107),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1978,(R Z5733 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6563,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4170,(R (R Z7511 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨Z2318,Z6004,Z2318,Z2318⟩,⟨Z3196,Z6776,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z602 76),Z4368,Z7645,(R u76 Z602 76)⟩,⟨Z1465,(R Z5309 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4652 u106 106) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),(R (R Z5488 u106 106) u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2764,(R (R Z6394 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3619,Z7162,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7340,(R u65 Z126 65)⟩,⟨Z1072,(R Z4897 u72 72),Z1072,Z1072⟩,⟨(R u36 Z2035 36),(R Z5822 u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u124 Z2992 124),Z6600,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z375,Z4212,(R (R Z7530 u24 24) u88 88),Z375⟩,⟨Z1304,Z5196,Z1304,Z1304⟩,⟨Z2351,(R (R Z6047 u24 24) u88 88),Z2351,Z2351⟩,⟨(R Z3228 u94 94),Z6820,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4420 u90 90),Z7677,(R u79 Z647 79)⟩,⟨Z1507,(R Z5348 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z6223 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z7041 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4706,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),(R (R Z5535 u90 90) u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2795 102),Z6420,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3670,(R Z7195 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4002 u72 72),Z7393,(R u1 Z200 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5075,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2095,(R Z5851 u106 106),Z2095,Z2095⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6639,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R (R Z7549 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5228 u90 90) u106 106),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),Z6095,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z6853,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,Z4496,(R Z7715 u94 94),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5397 u106 106) u107 107),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2653 36),Z6314,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3500,(R (R Z7086 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z940,(R Z4773 u72 72),Z940,Z940⟩,⟨(R u102 Z1899 102),(R (R Z5581 u90 90) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6463,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,(R Z7217 u82 82),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R (R Z7227 u82 82) u94 94),(R u1 Z8 1)⟩,⟨Z951,(R Z4783 u72 72),Z951,Z951⟩,⟨(R u102 Z1951 102),(R Z5601 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2852 127),Z6479,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u72 72),(R (R Z7404 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1129,(R Z5082 u107 107),Z1129,Z1129⟩,⟨Z2109,(R Z5863 u112 112),Z2109,Z2109⟩,⟨(R u124 Z3112 124),Z6659,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z459,(R Z4288 u106 106),(R (R Z7555 u24 24) u88 88),Z459⟩,⟨Z1382,(R Z5234 u90 90),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6115 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6878,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z4510,(R Z7729 u94 94),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5404 u107 107) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u124 Z2678 124),Z6346,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3524,(R (R Z7093 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7256 u82 82),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4823 u72 72) u90 90),Z980,Z980⟩,⟨(R u102 Z1967 102),(R Z5690 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2906,Z6535,Z2906,Z2906⟩⟩,⟨⟨(R Z273 u38 38),(R Z4134 u90 90),(R (R Z7499 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1248,(R Z5120 u106 106),Z1248,Z1248⟩,⟨Z2156,Z5984,Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R Z6748 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4342 u106 106),(R Z7587 u94 94),(R u15 Z531 15)⟩,⟨(R u124 Z1429 124),(R Z5285 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2528 113),Z6144,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4550,Z7779,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3587,(R Z7124 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R (R Z7310 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4876 u72 72) u106 106),Z1023,Z1023⟩,⟨Z2007,(R Z5740 u107 107),Z2007,Z2007⟩,⟨(R u113 Z2955 113),Z6571,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4186,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u15 Z320 15)⟩,⟨Z1293,(R Z5175 u106 106),Z1293,Z1293⟩,⟨Z2329,Z6019,Z2329,Z2329⟩,⟨Z3208,(R (R Z6796 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z608 76),(R Z4380 u90 90),Z7653,(R u76 Z608 76)⟩,⟨(R Z1494 u94 94),(R Z5323 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z6985 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4659 u106 106) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,(R Z5510 u90 90),Z1810,Z1810⟩,⟨(R Z2779 u38 38),(R (R Z6400 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3639,(R Z7175 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z3980 u72 72),(R Z7350 u94 94),Z139⟩,⟨Z1082,(R Z5059 u90 90),Z1082,Z1082⟩,⟨Z2040,(R Z5834 u112 112),Z2040,Z2040⟩,⟨(R u63 Z3035 63),Z6608,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z4234,(R (R Z7536 u24 24) u88 88),Z406⟩,⟨Z1309,Z5203,Z1309,Z1309⟩,⟨Z2360,(R Z6059 u94 94),Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z6828,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,Z7687,(R u79 Z659 79)⟩,⟨Z1512,Z5360,Z1512,Z1512⟩,⟨(R u113 Z2621 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R Z7049 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4728,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5541 u90 90),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2806,Z6434,Z2806,Z2806⟩,⟨Z3697,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7231 u82 82),(R u65 Z19 65)⟩,⟨Z961,(R (R Z4792 u72 72) u106 106),Z961,Z961⟩,⟨(R u102 Z1955 102),(R (R Z5634 u106 106) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2880,(R Z6495 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4028 u72 72) u107 107),(R Z7412 u94 94),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z5087,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2133 u106 106) u107 107),Z5954,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6672,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨Z478,(R Z4300 u112 112),(R (R Z7563 u24 24) u88 88),Z478⟩,⟨Z1392,(R Z5243 u112 112),Z1392,Z1392⟩,⟨(R Z2476 u44 44),Z6123,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3263 127),Z6894,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z4528 u106 106),Z7750,Z715⟩,⟨Z1629,Z5411,Z1629,Z1629⟩,⟨Z2686,(R (R Z6356 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3543,Z7104,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7277 u82 82),(R u1 Z37 1)⟩,⟨Z990,(R (R Z4831 u72 72) u106 106),Z990,Z990⟩,⟨(R u102 Z1971 102),(R Z5704 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2910 u88 88),Z6543,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z290,Z4146,(R (R Z7503 u24 24) u88 88),Z290⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨(R Z2210 u44 44),Z5991,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,Z7631,(R u79 Z550 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5293 u106 106),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u113 Z2532 113),Z6156,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6952 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4630,Z7819,(R u79 Z743 79)⟩,⟨Z1712,(R Z5460 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,Z7134,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R (R Z7318 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1051,(R Z4882 u72 72),Z1051,Z1051⟩,⟨Z2019,Z5746,Z2019,Z2019⟩,⟨Z2965,Z6576,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R Z4197 u90 90),(R (R Z7522 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1297,Z5186,Z1297,Z1297⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3215,(R (R Z6800 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4406 u90 90) u112 112),Z7659,(R u76 Z612 76)⟩,⟨Z1499,(R (R Z5333 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6200 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7018,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4680 u107 107) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5524 u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u102 Z2787 102),(R Z6408 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3654,(R Z7179 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z3988 u72 72),Z7359,(R u36 Z154 36)⟩,⟨Z1086,(R Z5067 u107 107),Z1086,Z1086⟩,⟨Z2050,(R (R Z5840 u106 106) u107 107),Z2050,Z2050⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6623,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4250,(R (R Z7540 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨(R Z2369 u38 38),Z6068,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3244 63),(R Z6835 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,Z4466,(R Z7693 u94 94),Z676⟩,⟨Z1516,(R Z5367 u107 107),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6287,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩,⟨⟨Z887,(R Z4757 u72 72),Z887,Z887⟩,⟨Z1871,(R (R Z5567 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6446,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3707,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7237 u82 82),(R u65 Z23 65)⟩,⟨Z967,(R Z4800 u72 72),Z967,Z967⟩,⟨(R u102 Z1959 102),(R Z5643 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2884 u24 24),(R Z6504 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z247,(R Z4038 u72 72),Z7484,Z247⟩,⟨Z1174,(R Z5102 u90 90),Z1174,Z1174⟩,⟨Z2142,(R Z5963 u82 82),Z2142,Z2142⟩,⟨(R u63 Z3127 63),Z6710,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z484,Z4312,(R Z7567 u94 94),Z484⟩,⟨Z1396,Z5255,Z1396,Z1396⟩,⟨(R u49 Z2510 49),Z6131,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6905 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4534,Z7756,(R Z721 u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5419 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2700,(R (R Z6362 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3560,Z7110,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7288 u82 82),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z4845 u72 72) u112 112),Z1006,Z1006⟩,⟨(R u102 Z1975 102),Z5729,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),Z6555,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4162 u106 106),(R (R Z7508 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R Z1283 u90 90),(R Z5144 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6000,Z2300,Z2300⟩,⟨Z3177,(R (R Z6765 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z599 76),Z4358,(R Z7639 u94 94),(R u76 Z599 76)⟩,⟨Z1455,(R (R Z5299 u107 107) u112 112),Z1455,Z1455⟩,⟨(R u113 Z2536 113),Z6164,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R (R Z6957 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),Z4640,Z7839,(R u79 Z747 79)⟩,⟨(R u102 Z1757 102),(R Z5482 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2750,(R (R Z6390 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3616,Z7157,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7334,(R u65 Z116 65)⟩,⟨Z1063,(R (R Z4888 u72 72) u106 106),Z1063,Z1063⟩,⟨Z2028,(R Z5818 u106 106),Z2028,Z2028⟩,⟨(R Z2989 u60 60),Z6594,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z360,Z4202,(R (R Z7527 u24 24) u88 88),Z360⟩,⟨Z1301,Z5193,Z1301,Z1301⟩,⟨Z2347,Z6042,Z2347,Z2347⟩,⟨(R Z3225 u94 94),(R (R Z6805 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4417 u90 90),Z7672,(R u15 Z634 15)⟩,⟨Z1504,(R Z5339 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2570 113),(R Z6211 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7037 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R Z4694 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1822 36),(R Z5529 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2792,Z6414,Z2792,Z2792⟩,⟨Z3665,(R Z7186 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z3996 u72 72) u90 90),Z7380,(R u76 Z181 76)⟩,⟨Z1096,Z5072,Z1096,Z1096⟩,⟨Z2084,(R Z5846 u106 106),Z2084,Z2084⟩,⟨(R u124 Z3099 124),Z6631,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4258 u90 90),(R (R Z7545 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1356,(R Z5223 u90 90),Z1356,Z1356⟩,⟨(R u102 Z2383 102),Z6087,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),Z6844,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R Z4486 u106 106),(R Z7701 u94 94),Z690⟩,⟨Z1520,Z5372,Z1520,Z1520⟩,⟨(R u113 Z2636 113),Z6302,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7083 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z922,(R Z4767 u72 72),Z922,Z922⟩,⟨(R Z1894 u38 38),(R (R (R Z5573 u90 90) u107 107) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6459,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R (R Z7247 u82 82) u94 94),(R u65 Z27 65)⟩,⟨Z973,(R (R Z4815 u72 72) u90 90),Z973,Z973⟩,⟨(R u102 Z1963 102),(R Z5659 u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2891,(R Z6527 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R Z269 u38 38),Z4126,(R (R Z7492 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5110 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,(R (R Z5974 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u63 Z3139 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4324,Z7576,(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1420 u12 12) u60 60),Z5263,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u49 Z2524 49),Z6139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4540 u112 112),Z7765,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2718 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,Z7115,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7296 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4854 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2001,(R (R Z5734 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u113 Z2946 113),Z6564,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4172,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u15 Z308 15)⟩,⟨Z1289,(R Z5168 u112 112),Z1289,Z1289⟩,⟨Z2319,Z6007,Z2319,Z2319⟩,⟨Z3197,(R (R Z6779 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4372 u90 90),Z7646,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1468,Z5311,Z1468,Z1468⟩,⟨(R u49 Z2542 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4654 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1772 36),(R (R Z5490 u106 106) u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2768,(R (R Z6395 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3620,Z7167,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7343 u94 94),(R u65 Z127 65)⟩,⟨Z1074,(R (R Z4898 u72 72) u112 112),Z1074,Z1074⟩,⟨(R u36 Z2036 36),(R (R Z5824 u107 107) u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u124 Z3002 124),Z6602,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4222,(R (R Z7531 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1305,Z5197,Z1305,Z1305⟩,⟨Z2352,(R (R Z6048 u24 24) u88 88),Z2352,Z2352⟩,⟨(R Z3229 u94 94),Z6822,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4422,Z7682,(R u79 Z648 79)⟩,⟨Z1508,Z5352,Z1508,Z1508⟩,⟨Z2594,(R Z6227 u82 82),Z2594,Z2594⟩,⟨Z3452,(R Z7043 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4708,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1830 36),(R (R Z5536 u90 90) u107 107),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2796 102),Z6422,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3680,(R Z7198 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4004 u72 72),(R (R Z7399 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5076,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2096,(R (R Z5853 u107 107) u112 112),Z2096,Z2096⟩,⟨(R u124 Z3106 124),Z6643,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4270,(R (R Z7550 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1367,(R (R Z5229 u90 90) u107 107),Z1367,Z1367⟩,⟨Z2401,(R Z6103 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6865,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4498 u112 112),(R Z7719 u94 94),Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5398 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩,⟨Z3501,(R (R Z7088 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z941,(R Z4776 u72 72),Z941,Z941⟩,⟨(R u102 Z1900 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,(R Z7220 u82 82),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R Z7228 u82 82),(R u1 Z12 1)⟩,⟨Z952,(R (R Z4785 u72 72) u90 90),Z952,Z952⟩,⟨(R u102 Z1952 102),(R Z5602 u107 107),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2855,Z6483,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),(R Z4018 u72 72),(R (R Z7407 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1141,Z5083,Z1141,Z1141⟩,⟨Z2128,(R Z5865 u112 112),Z2128,Z2128⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6663,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z465,Z4294,(R (R Z7556 u24 24) u88 88),Z465⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6116 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6880,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,Z4522,Z7734,Z706⟩,⟨Z1606,(R Z5405 u107 107),Z1606,Z1606⟩,⟨Z2680,(R (R Z6350 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3536,(R (R Z7094 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R Z7264 u82 82),(R u65 Z34 65)⟩,⟨Z984,(R (R Z4825 u72 72) u90 90),Z984,Z984⟩,⟨(R u102 Z1968 102),(R Z5692 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2907 u88 88),Z6536,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z281,(R Z4136 u90 90),(R (R Z7500 u24 24) u88 88),Z281⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨(R Z2157 u44 44),(R Z5986 u94 94),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4344 u106 106),Z7596,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5288 u112 112),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z6949 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),Z4552,Z7780,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5456,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R Z7127 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R (R Z7313 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1025,(R Z4878 u72 72),Z1025,Z1025⟩,⟨Z2009,(R Z5742 u107 107),Z2009,Z2009⟩,⟨(R u113 Z2956 113),Z6572,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u79 Z340 79)⟩,⟨Z1294,(R Z5177 u106 106),Z1294,Z1294⟩,⟨Z2330,Z6023,Z2330,Z2330⟩,⟨Z3209,(R (R Z6797 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4396 u90 90) u106 106),Z7654,(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1495 u94 94),(R Z5327 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6195 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z6988 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4660 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R Z5514 u90 90) u106 106),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2781,Z6402,Z2781,Z2781⟩,⟨Z3641,(R Z7176 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z3982 u72 72),(R Z7351 u94 94),Z141⟩,⟨Z1083,Z5061,Z1083,Z1083⟩,⟨(R u36 Z2047 36),Z5836,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3036 63),Z6615,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4238 u112 112),(R (R Z7537 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1311,(R Z5204 u112 112),Z1311,Z1311⟩,⟨Z2361,Z6062,Z2361,Z2361⟩,⟨(R u63 Z3238 63),(R Z6829 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4454 u112 112),(R Z7688 u94 94),(R u79 Z660 79)⟩,⟨Z1513,Z5362,Z1513,Z1513⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R Z7050 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z875,(R Z4751 u72 72),Z875,Z875⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5562 u90 90) u112 112),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u63 Z2808 63),Z6438,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7234 u82 82),(R u65 Z20 65)⟩,⟨Z964,(R (R Z4795 u72 72) u112 112),Z964,Z964⟩,⟨(R u102 Z1956 102),(R Z5635 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2881 u24 24),(R Z6496 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4032 u72 72),(R Z7423 u94 94),(R u65 Z238 65)⟩,⟨Z1167,(R Z5088 u90 90),Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z5955,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3119 124),Z6691,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4302,(R (R Z7564 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1393,Z5247,Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z6124,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),Z6895,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4530 u107 107),Z7751,(R Z718 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5412 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 Z2688 124),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3553,Z7106,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7279 u82 82),(R u1 Z38 1)⟩,⟨(R Z995 u24 24),(R (R Z4834 u72 72) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1972 102),Z5706,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2911 u88 88),Z6544,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u102 Z291 102),Z4148,(R (R Z7504 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1277,Z5140,Z1277,Z1277⟩,⟨(R Z2212 u44 44),Z5992,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6760 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R Z7633 u94 94),(R u79 Z555 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z5294 u106 106) u112 112),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u113 Z2533 113),Z6159,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R Z6953 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4634 u112 112),Z7827,(R u79 Z744 79)⟩,⟨(R u36 Z1726 36),Z5461,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2743 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7136,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R Z7321 u94 94),(R u1 Z92 1)⟩,⟨Z1052,(R (R Z4884 u72 72) u106 106),Z1052,Z1052⟩,⟨Z2024,(R Z5747 u112 112),Z2024,Z2024⟩,⟨Z2984,Z6580,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),(R Z4198 u90 90),(R (R Z7523 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1298,(R Z5187 u112 112),Z1298,Z1298⟩,⟨Z2343,Z6031,Z2343,Z2343⟩,⟨Z3217,(R (R Z6802 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z618,(R (R Z4408 u90 90) u112 112),Z7665,Z618⟩,⟨Z1501,(R Z5335 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2551 49),(R Z6203 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7026,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),(R Z4682 u107 107),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1817 u107 107),(R (R Z5525 u90 90) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u102 Z2789 102),Z6410,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3656,(R Z7181 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3990 u72 72),Z7360,(R u36 Z160 36)⟩,⟨Z1093,Z5068,Z1093,Z1093⟩,⟨(R u102 Z2059 102),(R (R Z5842 u106 106) u107 107),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6624,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,(R (R Z7542 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1350,(R Z5215 u106 106),Z1350,Z1350⟩,⟨(R Z2370 u38 38),Z6071,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3247 63),(R Z6836 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,Z4470,(R Z7694 u94 94),Z686⟩,⟨Z1517,Z5368,Z1517,Z1517⟩,⟨(R u113 Z2633 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩,⟨⟨Z888,(R (R Z4761 u72 72) u106 106),Z888,Z888⟩,⟨Z1886,(R (R (R Z5568 u90 90) u106 106) u112 112),Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6452 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3710,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7241 u82 82) u94 94),(R u65 Z24 65)⟩,⟨Z969,(R Z4802 u72 72),Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z5649 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2885 u24 24),(R Z6508 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z249,(R Z4040 u72 72),(R (R Z7489 u24 24) u88 88),Z249⟩,⟨(R Z1176 u88 88),(R Z5103 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2143,(R Z5964 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3128 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4314 u90 90),Z7570,(R Z485 u12 12)⟩,⟨Z1399,Z5260,Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z6132,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z6908 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4535,Z7758,(R Z722 u94 94)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5420 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2706 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,Z7111,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R Z7289 u82 82),(R u1 Z42 1)⟩,⟨Z1016,(R Z4851 u72 72),Z1016,Z1016⟩,⟨(R u102 Z1976 102),Z5731,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2932 49),Z6556,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R Z4164 u106 106),(R (R Z7509 u24 24) u88 88),Z300⟩,⟨(R Z1285 u90 90),Z5145,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,Z6002,Z2301,Z2301⟩,⟨Z3194,Z6767,Z3194,Z3194⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4360,(R Z7642 u94 94),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1456,(R Z5303 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R (R Z6958 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),Z4646,Z7841,(R u79 Z748 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5483,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2753,(R (R Z6391 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3617,Z7159,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,Z7336,(R u65 Z117 65)⟩,⟨Z1070,(R (R (R Z4890 u72 72) u107 107) u112 112),Z1070,Z1070⟩,⟨Z2029,(R (R Z5819 u106 106) u112 112),Z2029,Z2029⟩,⟨Z2990,Z6595,Z2990,Z2990⟩⟩,⟨⟨Z364,Z4206,(R (R Z7528 u24 24) u88 88),Z364⟩,⟨Z1302,(R Z5194 u90 90),Z1302,Z1302⟩,⟨Z2348,Z6043,Z2348,Z2348⟩,⟨(R Z3226 u94 94),Z6817,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4418 u90 90),Z7674,(R u79 Z645 79)⟩,⟨Z1505,Z5341,Z1505,Z1505⟩,⟨(R u113 Z2572 113),(R Z6212 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4696 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1824 36),(R Z5531 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2793 102),Z6416,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3666,(R Z7187 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z3998 u72 72),Z7387,(R (R Z190 u72 72) u100 100)⟩,⟨Z1112,Z5073,Z1112,Z1112⟩,⟨Z2087,(R (R Z5847 u106 106) u112 112),Z2087,Z2087⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6632,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4260 u90 90),(R (R Z7546 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1357,(R Z5224 u90 90),Z1357,Z1357⟩,⟨Z2384,Z6091,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z6845,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R Z4488 u106 106),(R Z7702 u94 94),Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5390 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6311,Z2645,Z2645⟩,⟨Z3496,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z934,(R Z4768 u72 72),Z934,Z934⟩,⟨(R Z1896 u38 38),(R (R Z5577 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6460,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3721,(R Z7215 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7251 u82 82),(R u65 Z28 65)⟩,⟨Z974,(R (R Z4818 u72 72) u90 90),Z974,Z974⟩,⟨(R u102 Z1964 102),Z5660,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2896,(R Z6528 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R Z270 u38 38),Z4128,(R (R Z7494 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1181,(R (R Z5111 u90 90) u112 112),Z1181,Z1181⟩,⟨Z2153,(R (R Z5976 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z6735,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4326,Z7577,Z512⟩,⟨(R u76 Z1426 76),(R Z5264 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z6942,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4541,Z7766,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5435,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3581,Z7116,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7305,(R u65 Z62 65)⟩,⟨(R Z1020 u82 82),(R (R Z4855 u72 72) u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2002,(R Z5735 u106 106),Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z6566,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4173 u112 112),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u15 Z309 15)⟩,⟨Z1290,(R (R Z5172 u106 106) u107 107),Z1290,Z1290⟩,⟨Z2326,Z6008,Z2326,Z2326⟩,⟨Z3198,(R (R Z6793 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z605 76),(R Z4374 u90 90),Z7648,(R u76 Z605 76)⟩,⟨Z1470,(R Z5313 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),(R Z4656 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1773 36),(R Z5491 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2776 u38 38),(R (R Z6396 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,Z7169,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R Z7345 u94 94),(R u65 Z128 65)⟩,⟨Z1075,(R (R Z4900 u72 72) u112 112),Z1075,Z1075⟩,⟨(R u36 Z2037 36),(R Z5828 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6603,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4224,(R (R Z7532 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1306,Z5200,Z1306,Z1306⟩,⟨Z2354,Z6050,Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4426,Z7683,(R u79 Z656 79)⟩,⟨Z1509,(R Z5356 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z6228 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7044 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4710 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1831 36),(R Z5537 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u102 Z2798 102),Z6424,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3683,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4005 u72 72),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5077,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2104,(R Z5856 u107 107),Z2104,Z2104⟩,⟨(R u124 Z3108 124),Z6647,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4272,(R (R Z7551 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1369,(R Z5230 u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6866,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R Z4500 u112 112),(R Z7722 u94 94),Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5399 u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2663 36),Z6326,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3510,(R (R Z7089 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z948,(R (R Z4777 u72 72) u106 106),Z948,Z948⟩,⟨(R u102 Z1901 102),(R Z5585 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6467,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,(R Z7223 u82 82),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29587 ok29587)
