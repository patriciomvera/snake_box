import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s11137 : Store4 := (node (node (node (node (node (lf 1589410) (lf 16175186152) (lf 123151745400860) (lf 1589410)) (node (lf 16308953267) (lf 8658067553) (lf 131948912214060) (lf 16308953267)) (node (lf 7047012421) (lf 3539325) (lf 107756703383560) (lf 7047012421)) (node (lf 794719) (lf 138549404860462) (lf 9002902928456405270596) (lf 794719))) (node (node (lf 10551960982613844508694) (lf 1135043461982863588) (lf 963862685005758504) (lf 10551960982613844508694)) (node (lf 1531963) (lf 3375389) (lf 1008908577555464250) (lf 1531963)) (node (lf 12322920488879407095882) (lf 123158389325852) (lf 115454224498696) (lf 12322920488879407095882)) (node (lf 1876131) (lf 1116999922454822970) (lf 1098987168514834502) (lf 1876131))) (node (node (lf 3825541159) (lf 13872528070710125199416) (lf 9298239969427482083368) (lf 3825541159)) (node (lf 68723839311917) (lf 3547567) (lf 9150566962934502342742) (lf 68723839311917)) (node (lf 12618104422856248573974) (lf 107214597963820) (lf 1044942872669356068) (lf 12618104422856248573974)) (node (lf 16577781927) (lf 138551552344142) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020251173) (lf 114852675792889672658288700) (lf 1116992771199516716) (lf 3020251173)) (node (lf 1581244) (lf 3490145) (lf 1044943972181205062) (lf 1581244)) (node (lf 137453652033738) (lf 138551552344108) (lf 107757508788280) (lf 137453652033738)) (node (lf 68726792429613) (lf 1080987068958376032) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 3959660571) (lf 7718199347) (lf 864783491727196200) (lf 3959660571)) (node (lf 2007219) (lf 8658034753) (lf 1135030259721961516) (lf 2007219)) (node (lf 7047012361) (lf 3441023) (lf 127550328602632) (lf 7047012361)) (node (lf 1843297) (lf 107214598209590) (lf 9002920942854914785348) (lf 1843297))) (node (node (lf 1335331) (lf 8121147479) (lf 1134999473395974184) (lf 1335331)) (node (lf 1126003273486450858) (lf 3522845) (lf 123151745450062) (lf 1126003273486450858)) (node (lf 62128917192783) (lf 92369915838504) (lf 91263223513124) (lf 62128917192783)) (node (lf 1990851) (lf 963877535526600768) (lf 1098987168515063878) (lf 1990851))) (node (node (lf 2751766537) (lf 2056315) (lf 5234868268) (lf 2751766537)) (node (lf 139101174472891) (lf 3490127) (lf 120952655151112) (lf 139101174472891)) (node (lf 16711950551) (lf 105564055535660) (lf 7248412708) (lf 16711950551)) (node (lf 8121032745) (lf 131954482479188) (lf 8121032745) (lf 8121032745))) (node (node (lf 4362461229) (lf 1056863) (lf 1080966172666970156) (lf 4362461229)) (node (lf 680003) (lf 3342691) (lf 1099005860212703327) (lf 680003)) (node (lf 53332555816989) (lf 105564055535662) (lf 108857020432440) (lf 53332555816989)) (node (lf 7584210991) (lf 1135039060579942512) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 10478164998020239958042) (lf 2007157) (lf 981877083783659560) (lf 10478164998020239958042)) (node (lf 12282380454) (lf 17249050849) (lf 963875879145439278) (lf 12282380454)) (node (lf 7047094281) (lf 10939121692) (lf 107757508788232) (lf 7047094281)) (node (lf 106390194929471084095471648) (lf 1135014320695902262) (lf 9002956971651933814852) (lf 106390194929471084095471648))) (node (node (lf 1466531) (lf 16712130743) (lf 7896071247040891846696) (lf 1466531)) (node (lf 1548349) (lf 3359035) (lf 1117010363385823310) (lf 1548349)) (node (lf 133605361377491) (lf 878301994170105896) (lf 846770192460890148) (lf 133605361377491)) (node (lf 16443580645) (lf 1135014321366990912) (lf 9003002010946742485066) (lf 16443580645))) (node (node (lf 7046766601) (lf 16980599003) (lf 123151745138732) (lf 7046766601)) (node (lf 532543) (lf 3359067) (lf 990895278490615868) (lf 532543)) (node (lf 16644833494) (lf 13086916652) (lf 846770195682263082) (lf 16644833494)) (node (lf 1117024664621465828) (lf 1008923977362178134) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7583834159) (lf 2105595) (lf 963875879145439276) (lf 7583834159)) (node (lf 1728707) (lf 3424633) (lf 108856349065224) (lf 1728707)) (node (lf 68725987057749) (lf 10939433006) (lf 127550328799288) (lf 68725987057749)) (node (lf 16175194343) (lf 3087368220) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 270359) (lf 16712114419) (lf 1134999473395957800) (lf 270359)) (node (lf 35737953558569) (lf 17249018049) (lf 1116998268757737518) (lf 35737953558569)) (node (lf 1810629) (lf 13086867484) (lf 945864778902454280) (lf 1810629)) (node (lf 1892581) (lf 963877535123947578) (lf 7748542346939895201862) (lf 1892581))) (node (node (lf 126455112851618) (lf 66528440393785) (lf 9150449844055423057960) (lf 126455112851618)) (node (lf 33539064438813) (lf 3408193) (lf 1135030259721961550) (lf 33539064438813)) (node (lf 64327672045637) (lf 1008913530189774888) (lf 7248216100) (lf 64327672045637)) (node (lf 16577798375) (lf 123156241842254) (lf 16577798375) (lf 16577798375))) (node (node (lf 1900713) (lf 68727732084845) (lf 864791188308672556) (lf 1900713)) (node (lf 4362575929) (lf 3375457) (lf 1044942872669577284) (lf 4362575929)) (node (lf 138003407855819) (lf 131954482479148) (lf 93465736773674) (lf 138003407855819)) (node (lf 7315742795) (lf 1008926176385433690) (lf 7315742795) (lf 7315742795))) (node (node (lf 7583834153) (lf 2056431) (lf 1116998268757737516) (lf 7583834153)) (node (lf 56630687948871) (lf 3375485) (lf 1044926379994693640) (lf 56630687948871)) (node (lf 15101305051) (lf 131952334995502) (lf 7748524331441874059332) (lf 15101305051)) (node (lf 7584194665) (lf 123151745122332) (lf 7584194665) (lf 7584194665))))) (node (node (node (node (lf 5570453523) (lf 17181843694) (lf 92362064101416) (lf 5570453523)) (node (lf 16308986035) (lf 8658067521) (lf 138546787287084) (lf 16308986035)) (node (lf 4765294601) (lf 3359103) (lf 108856349229064) (lf 4765294601)) (node (lf 778331) (lf 138551552344110) (lf 909834882237677636) (lf 778331))) (node (node (lf 4362346525) (lf 2023543) (lf 1008898681950552104) (lf 4362346525)) (node (lf 94905178124558541550665754) (lf 3391773) (lf 963875879145553984) (lf 94905178124558541550665754)) (node (lf 12322920488879407095878) (lf 131954482479132) (lf 127550328799240) (lf 12322920488879407095878)) (node (lf 1925351) (lf 1135014320964337722) (lf 9002956972751445442630) (lf 1925351))) (node (node (lf 2751782921) (lf 16712114409) (lf 100059182383148) (lf 2751782921)) (node (lf 68723839311901) (lf 3359055) (lf 9298140915524447191126) (lf 68723839311901)) (node (lf 14430134471) (lf 102265520603180) (lf 1044943972181000228) (lf 14430134471)) (node (lf 15503777959) (lf 117660831105108) (lf 15503777959) (lf 15503777959))) (node (node (lf 7315234859) (lf 114852675792889672121417788) (lf 864793387331960876) (lf 7315234859)) (node (lf 17181450428) (lf 3514795) (lf 134148203872319) (lf 17181450428)) (node (lf 1810525) (lf 100066497314862) (lf 945863679390810168) (lf 1810525)) (node (lf 13429734148749317144620) (lf 1117015865977405536) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 6107144219) (lf 16577896691) (lf 92364211585064) (lf 6107144219)) (node (lf 16376103090) (lf 8657969249) (lf 1117024657037197356) (lf 16376103090)) (node (lf 7047094341) (lf 3506559) (lf 134148203675656) (lf 7047094341)) (node (lf 12987084341976450695248) (lf 963877534855512118) (lf 945863679390908484) (lf 12987084341976450695248))) (node (node (lf 417827) (lf 8121147447) (lf 8855274917277769089064) (lf 417827)) (node (lf 137451571470514) (lf 3359007) (lf 136347495596110) (lf 137451571470514)) (node (lf 7584096337) (lf 107213658357800) (lf 1044926379994693668) (lf 7584096337)) (node (lf 1990819) (lf 981891934036115520) (lf 945866977925791818) (lf 1990819))) (node (node (lf 7046766629) (lf 8389615707) (lf 5637521452) (lf 7046766629)) (node (lf 16980091067) (lf 3424597) (lf 127550328922120) (lf 16980091067)) (node (lf 1843415) (lf 105557613084716) (lf 127550597431332) (lf 1843415)) (node (lf 136905372803301) (lf 136352529055828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7583686701) (lf 1007735) (lf 1135009369000722476) (lf 7583686701)) (node (lf 1614019) (lf 3178861) (lf 91262015537160) (lf 1614019)) (node (lf 68725718605909) (lf 107215269134382) (lf 945864778902454328) (lf 68725718605909)) (node (lf 7449927759) (lf 1135043458626453624) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1279072875734867994) (lf 66528306159701) (lf 1008898681950535720) (lf 1279072875734867994)) (node (lf 135252212596902) (lf 17249050817) (lf 981890277923356718) (lf 135252212596902)) (node (lf 58829979639883) (lf 13086605340) (lf 1044942872669356040) (lf 58829979639883)) (node (lf 12987084341976450596896) (lf 878307492936286266) (lf 9003002007648207601732) (lf 12987084341976450596896))) (node (node (lf 127005875314855) (lf 16577880279) (lf 8043645199630836695080) (lf 127005875314855)) (node (lf 35738222026797) (lf 3391803) (lf 1135024762163740750) (lf 35738222026797)) (node (lf 1089990970954113218) (lf 864783498371137576) (lf 891806189405683748) (lf 1089990970954113218)) (node (lf 15638241477) (lf 13086916686) (lf 990907372917112912) (lf 15638241477))) (node (node (lf 1384614) (lf 16980598971) (lf 131948911902764) (lf 1384614)) (node (lf 516155) (lf 3391835) (lf 891820484734795844) (lf 516155)) (node (lf 51133398278219) (lf 119859854393388) (lf 882798990822244394) (lf 51133398278219)) (node (lf 1117020816129425576) (lf 1080981571400237142) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 4362444841) (lf 2105591) (lf 981890277923356716) (lf 4362444841)) (node (lf 15302435010) (lf 3449251) (lf 5369004040) (lf 15302435010)) (node (lf 53332555767837) (lf 13086916654) (lf 9002893916859104002108) (lf 53332555767837)) (node (lf 131957436268774) (lf 100059182366748) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 778273) (lf 16980549875) (lf 864783491727212584) (lf 778273)) (node (lf 66524816023607) (lf 17248952545) (lf 1135012667535654958) (lf 66524816023607)) (node (lf 14765605060) (lf 13086916636) (lf 1044943972181000200) (lf 14765605060)) (node (lf 1925349) (lf 981891933633462330) (lf 9002920943954426413126) (lf 1925349))) (node (node (lf 126456052375714) (lf 13872528070710259515496) (lf 9298023796645367906344) (lf 126456052375714)) (node (lf 68723570860077) (lf 3440961) (lf 1135043453861691470) (lf 68723570860077)) (node (lf 12544308438262509879364) (lf 10939121708) (lf 103361341259812) (lf 12544308438262509879364)) (node (lf 15638257863) (lf 123158389325902) (lf 15638257863) (lf 15638257863))) (node (node (lf 32438747504683) (lf 68727329366109) (lf 100061195714604) (lf 32438747504683)) (node (lf 4362543137) (lf 3408225) (lf 107759388057668) (lf 4362543137)) (node (lf 1126020867820241098) (lf 136350381572140) (lf 1044928579286925354) (lf 1126020867820241098)) (node (lf 16040943787) (lf 1080983770423492698) (lf 16040943787) (lf 16040943787))) (node (node (lf 1466419) (lf 2023663) (lf 1135012667535654956) (lf 1466419)) (node (lf 126458200121538) (lf 3391869) (lf 882798990016725000) (lf 126458200121538)) (node (lf 16980353243) (lf 131954482479150) (lf 8117459212916736180292) (lf 16980353243)) (node (lf 7584194641) (lf 131948911886364) (lf 7584194641) (lf 7584194641))))) (node (node (node (node (lf 5838659603) (lf 140753663541480) (lf 819747494782402600) (lf 5838659603)) (node (lf 1548467) (lf 8658034801) (lf 1080981565829988396) (lf 1548467)) (node (lf 7047094343) (lf 3383707) (lf 5369167880) (lf 7047094343)) (node (lf 778327) (lf 878307492667850806) (lf 7748542345840383574084) (lf 778327))) (node (node (lf 6509830173) (lf 8121147507) (lf 1080956277062221864) (lf 6509830173)) (node (lf 94905178124558541550600218) (lf 3440925) (lf 1008911876090347584) (lf 94905178124558541550600218)) (node (lf 6510223439) (lf 136352529055772) (lf 134148203872264) (lf 6510223439)) (node (lf 1892547) (lf 107215269249088) (lf 1044943972449714246) (lf 1892547))) (node (node (lf 7046766631) (lf 17249018089) (lf 102258474074156) (lf 7046766631)) (node (lf 68723570745373) (lf 3440975) (lf 6375800840) (lf 68723570745373)) (node (lf 16577650887) (lf 107214866432044) (lf 108858899480612) (lf 16577650887)) (node (lf 1908841) (lf 119859854393428) (lf 1908841) (lf 1908841))) (node (node (lf 7315234853) (lf 1153060609606975708) (lf 102260219002924) (lf 7315234853)) (node (lf 2097345) (lf 3539297) (lf 990907373118521426) (lf 2097345)) (node (lf 53332555817045) (lf 107214597963822) (lf 1044942872669356088) (lf 53332555817045)) (node (lf 1957999) (lf 1135030264486920288) (lf 1957999) (lf 1957999)))) (node (node (node (lf 6107389979) (lf 16846332147) (lf 92364614238248) (lf 6107389979)) (node (lf 31339772796967) (lf 8657838145) (lf 105558351282222) (lf 31339772796967)) (node (lf 5436383241) (lf 3539327) (lf 1098981670956531720) (lf 5436383241)) (node (lf 12986944728738600452128) (lf 1008913531129298998) (lf 1044942872669454404) (lf 12986944728738600452128))) (node (node (lf 1368227) (lf 7986667575) (lf 864783492666884136) (lf 1368227)) (node (lf 137451571470506) (lf 3326259) (lf 981902372551442510) (lf 137451571470506)) (node (lf 1728595) (lf 92369915854888) (lf 91266713174052) (lf 1728595)) (node (lf 8929278100447367282850) (lf 1008913531800387648) (lf 1098989367538090058) (lf 8929278100447367282850))) (node (node (lf 3825541129) (lf 8389615675) (lf 117653515911212) (lf 3825541129)) (node (lf 16980123837) (lf 3408215) (lf 134148203995144) (lf 16980123837)) (node (lf 2040023) (lf 107215269134380) (lf 882796790993584166) (lf 2040023)) (node (lf 132506789388457) (lf 138551552344148) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 4362461225) (lf 974943) (lf 105558351282220) (lf 4362461225)) (node (lf 1630403) (lf 3482023) (lf 3758391304) (lf 1630403)) (node (lf 51133398294557) (lf 10939383854) (lf 1044943972181000248) (lf 51133398294557)) (node (lf 7449731119) (lf 92361929850908) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1279072875734892573) (lf 68727597867093) (lf 1080956277062205480) (lf 1279072875734892573)) (node (lf 16510279858) (lf 17249018097) (lf 1008911876090232878) (lf 16510279858)) (node (lf 15772377291) (lf 107214597963804) (lf 107759387836424) (lf 15772377291)) (node (lf 17181712604) (lf 107214866595898) (lf 1044942872938086468) (lf 17181712604))) (node (node (lf 100066833784994) (lf 16577650871) (lf 8265006128515753967656) (lf 100066833784994)) (node (lf 35738222026781) (lf 3506491) (lf 1008926169741606990) (lf 35738222026781)) (node (lf 64327672045651) (lf 107213658636328) (lf 93463857414180) (lf 64327672045651)) (node (lf 16443547845) (lf 117660831105102) (lf 1098993765584617552) (lf 16443547845))) (node (node (lf 15570641062) (lf 16846119099) (lf 136347495284780) (lf 15570641062)) (node (lf 516151) (lf 3440987) (lf 945863680263340100) (lf 516151)) (node (lf 67626072694859) (lf 123156241842220) (lf 8560172049193664806954) (lf 67626072694859)) (node (lf 1117024664621465768) (lf 1117010368419266646) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7583670313) (lf 2105583) (lf 1008911876090232876) (lf 7583670313)) (node (lf 1630279) (lf 3539321) (lf 127550328438792) (lf 1630279)) (node (lf 68725987057693) (lf 119857706909742) (lf 9002902924058358759484) (lf 68725987057693)) (node (lf 1974385) (lf 105557411594268) (lf 1974385) (lf 1974385)))) (node (node (node (lf 221207) (lf 16712114405) (lf 92364211601448) (lf 221207)) (node (lf 66524279136297) (lf 17248952513) (lf 963870381587415094) (lf 66524279136297)) (node (lf 44535523139655) (lf 117660831105052) (lf 108858899480584) (lf 44535523139655)) (node (lf 1990885) (lf 1008913531397734458) (lf 945864778902536262) (lf 1990885))) (node (node (lf 1384489) (lf 13872528070710259515448) (lf 1008898681950814248) (lf 1384489)) (node (lf 68723570860061) (lf 3506497) (lf 981902372551442516) (lf 68723570860061)) (node (lf 1531274456545771588) (lf 13086605356) (lf 891820483057057828) (lf 1531274456545771588)) (node (lf 15638257831) (lf 131954482479182) (lf 15638257831) (lf 15638257831))) (node (node (lf 12483649698) (lf 114852675792889672658419804) (lf 1008906378532012076) (lf 12483649698)) (node (lf 8657575993) (lf 3440993) (lf 1098986069003329604) (lf 8657575993)) (node (lf 137453719216338) (lf 136352529055788) (lf 945853783786258482) (lf 137453719216338)) (node (lf 68726792478765) (lf 1117012567442522202) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11289920815357025861650) (lf 140754267586798) (lf 131948912164908) (lf 11289920815357025861650)) (node (lf 15436669122) (lf 3416479) (lf 93463857414152) (lf 15436669122)) (node (lf 16980386013) (lf 136350381572142) (lf 8560181070686570725444) (lf 16980386013)) (node (lf 7584161873) (lf 138546786959388) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 5838921751) (lf 17181843688) (lf 837761893560320040) (lf 5838921751)) (node (lf 16443220147) (lf 8658034785) (lf 1080987063388209196) (lf 16443220147)) (node (lf 5436399625) (lf 3408255) (lf 115454224302088) (lf 5436399625)) (node (lf 778319) (lf 107214598160438) (lf 8117477227315245695044) (lf 778319))) (node (node (lf 6510092321) (lf 8121147495) (lf 1116985074618056744) (lf 6510092321)) (node (lf 103366643826858) (lf 3490077) (lf 117653516222542) (lf 103366643826858)) (node (lf 7583965263) (lf 138551552344092) (lf 127550597431304) (lf 7583965263)) (node (lf 1925315) (lf 107215269298240) (lf 9003056051943247773766) (lf 1925315))) (node (node (lf 3825541157) (lf 1153058410315284712) (lf 105557411610668) (lf 3825541157)) (node (lf 12953559227) (lf 3457359) (lf 107758515421192) (lf 12953559227)) (node (lf 135254360342726) (lf 105557411594275) (lf 127550328799268) (lf 135254360342726)) (node (lf 8121098345) (lf 123158389325908) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154485289) (lf 1153060609606975676) (lf 1008908577555300396) (lf 3154485289)) (node (lf 1597507) (lf 3162467) (lf 1044956066809110620) (lf 1597507)) (node (lf 68725987057755) (lf 102265520603182) (lf 1098986069003108408) (lf 68725987057755)) (node (lf 7584211023) (lf 1117024662070427760) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 10478164998020239958042) (lf 16443662547) (lf 963862685005742120) (lf 10478164998020239958042)) (node (lf 93696104730989123407855638) (lf 17249050865) (lf 105558753935406) (lf 93696104730989123407855638)) (node (lf 7046995977) (lf 13086588956) (lf 891820483057057800) (lf 7046995977)) (node (lf 12987084341976450695200) (lf 1080971125167358006) (lf 1098986069003206724) (lf 12987084341976450695200))) (node (node (lf 1400995) (lf 16712130775) (lf 864783493069537320) (lf 1400995)) (node (lf 137451504287914) (lf 3359031) (lf 1008923970718318670) (lf 137451504287914)) (node (lf 50033618231379) (lf 107213658374184) (lf 801734195516096548) (lf 50033618231379)) (node (lf 1876069) (lf 1116999922857476160) (lf 8117513259410799607882) (lf 1876069))) (node (node (lf 7046897705) (lf 8255135803) (lf 119852807602220) (lf 7046897705)) (node (lf 138551351550138) (lf 3424599) (lf 108858027065400) (lf 138551351550138)) (node (lf 2040033) (lf 10939433004) (lf 891803990382542886) (lf 2040033)) (node (lf 136905372803241) (lf 981902379597906006) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7583686697) (lf 115457138689183988937637950) (lf 105558753935404) (lf 7583686697)) (node (lf 1663171) (lf 3375481) (lf 107756703219720) (lf 1663171)) (node (lf 68725718605853) (lf 13086867502) (lf 1098987168514752568) (lf 68725718605853)) (node (lf 16175194347) (lf 1080956277062172700) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 270363) (lf 66528306045013) (lf 1116985074618040360) (lf 270363)) (node (lf 16510279846) (lf 17249018081) (lf 1080969471201902638) (lf 16510279846)) (node (lf 1810635) (lf 107215269134364) (lf 108857020432392) (lf 1810635)) (node (lf 106994141370981130044981282) (lf 107214866645050) (lf 9003056050843736145988) (lf 106994141370981130044981282))) (node (node (lf 1035927981128999074) (lf 2039929) (lf 8855301938875533361192) (lf 1035927981128999074)) (node (lf 68723839311931) (lf 3350935) (lf 1117015860944044110) (lf 68723839311931)) (node (lf 64327135158341) (lf 963877533915988008) (lf 127550328602660) (lf 64327135158341)) (node (lf 16040927463) (lf 119859854393422) (lf 1099005860212703312) (lf 16040927463))) (node (node (lf 15570641062) (lf 2072701) (lf 138546786975788) (lf 15570641062)) (node (lf 516143) (lf 3490139) (lf 990899676537126980) (lf 516143)) (node (lf 104576584825608357357961242) (lf 123158389325868) (lf 1044928579018293290) (lf 104576584825608357357961242)) (node (lf 1117024664621449384) (lf 1135024766928781398) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7583834157) (lf 2056439) (lf 1080969471201902636) (lf 7583834157)) (node (lf 5839118407) (lf 3187075) (lf 91263223513096) (lf 5839118407)) (node (lf 68725718556701) (lf 123158389325870) (lf 891820483728162884) (lf 68725718556701)) (node (lf 62129856946281) (lf 5637505052) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 778263) (lf 16980549861) (lf 92364614254632) (lf 778263)) (node (lf 66524816023593) (lf 17248821441) (lf 1008906378532208694) (lf 66524816023593)) (node (lf 61028197556295) (lf 119859854393372) (lf 1098987168514752520) (lf 61028197556295)) (node (lf 1876163) (lf 1080971125435793466) (lf 1044943972181082182) (lf 1876163))) (node (node (lf 2751782949) (lf 13872528070710259417144) (lf 8855446054063609479208) (lf 2751782949)) (node (lf 35738221912093) (lf 3522881) (lf 8265123247394833252438) (lf 35738221912093)) (node (lf 12618104422856248672278) (lf 100066497314860) (lf 107757508788260) (lf 12618104422856248672278)) (node (lf 16040911015) (lf 136352529055822) (lf 16040911015) (lf 16040911015))) (node (node (lf 15704875170) (lf 114852675792889672658419772) (lf 1080963973643681836) (lf 15704875170)) (node (lf 96718788228421268288241696) (lf 3473761) (lf 990900776048754758) (lf 96718788228421268288241696)) (node (lf 137453719216330) (lf 138549404860460) (lf 891820483057057848) (lf 137453719216330)) (node (lf 68727060930605) (lf 1135026965952036954) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12550856883) (lf 8658067577) (lf 123151745450028) (lf 12550856883)) (node (lf 5436399685) (lf 3506557) (lf 1044928579017981960) (lf 5436399685)) (node (lf 138553499295962) (lf 136352529055790) (lf 891820485607211076) (lf 138553499295962)) (node (lf 140753663541480) (lf 117653516173340) (lf 140753663541480) (lf 140753663541480))))))
set_option maxRecDepth 524288 in
private def p11137 : Prog := (q (q (ReplayFast.packedGroup 6 0x78a096c533039a14cc026849b004e0a1c13c827503ca09ec205819305ba0b6416d82cb05e20b0c15182fb024603d40a08147025a103409d8419043e03a413280cb02c6101c2ea83ec82770a1c10a817102760404120823b01b209ac130449b839a102221ac189086a0494036846c89330734247c125085910ee0cd843b00be10e2228c125039a107221dc19b00be14d2214c451085201a4033843a8853126c039842888a3115c20c806d08f510d6224812508a10b1600382c484a7094c130441f891e01cc20f44238846019c21a4423892a01cc211443980c201942ac443580d210d2162c0f7045a0b12213c42700e6019c24c4427884e01a421c41cb8396080222ac41708f201b422a44f988a201b423a404b809600fc27c45498ae215a408085608a8f15f42cb81050b0114ae092840a80a3014402180490a5507360e68200840f01fc103410f8aae043c2a9424784ea09ec12342eb85d6176a162c2c5024514fe0ba80c305cd14f62be858e89d701fc2f842cd804a02e416644538516062a037c4eb00d601bc23b806d08a5042608781090a7913ce279853f021e151a2a2c47500e21142299c19b033207ca293c5270b2a040c2d2450980fe101a275c06b00de1052131c12908250056005825304c5004e00980170029125e00485d2886f05d428482eb0029013613a80e48083013402084ea883714cc031854480eb0a1c2e3406b886e01dc0358075083510de24b843700d21092022c4eb008a13d229ac54900c614d211fc0df032e08fa2a5c22b031d125e0398067092d144613c82750bb9013e288804e87e3058c13241f983f20fc42a54087810e02522f1c5e308f107e60fd81f90a8d178e03884548283102c07b840e80f303dc0a0406f80de01c403c840280df102403784468bbb05f413242bd804e0af22bfc109021e15fa173c5d705ce0b0215ec28d057a0b02171c24f05c5171e2e381928b6f08ac11f43f183fa152217ac3f100e20fd2074c27904ea0bd2001c0e90005063e13f818e8b4f00942ee459f804a17ca291c0cd07e90c16093830485ef05b417b40a3817a028a284c0250bc50b0614682c086670ccc034806d06510cce19980670691013e2848047009e13d228dc1b7037209f228bc22b011d06460c882c7858e048a289c1a5033e0742288c04d0a11143e28785110a46042428d45118a1e145c28881050a25143e28785230b3e146a287c5170a1d167e29181110aed146e28d858c8a470434291457d8afa040407f85b68afb169c08585a08a47043c081859e8a370444083857c8a2f146c29181010a2d146e08580ff0a3517ce0b485da8413009400840038006082403e430384760bc418145c78b8e08fa019c095012e020401981ac80ab00b402a418f830205c410a818f0b8e08f22f8c0cb01550a5e14b819485eb087c13342ad846a051a0cbc2bf05e901f603e82ad032d17be069824d05d10a7614e80e48bc30a6c0ca415d84aa0572176c28105d9028e004824d01450316062805b0bc117760ba80108a6f0a6407245098a12014402485368a13142402584ec8b9f173c2ed41d7819a0a4a0eac1d50332075a131c24b04c50b7e2f7800e858f0b1c16f42ed8bb60bb413042c58bba0b1214fc29f0329094e12980108bdf0a9c15a41578016055a2f6c1c500ad17ae16782dc8bd30b4c16d45e7853a038a2efc009017a177a2f2c1ed02410af615e82e10325178e0ba82810321178600485df849a02922eec2cf02810c2e148830a8b7309540b0430181ee08b4003814084a7094c180430d83ca080a0dec1bd00710c2e0be8194860b079c17ec0f702450bde005824b025e055a179c24b02ad0bb617d82da85c70ba416c40218302008200cc2290031063e143818e801b060c00642d781a20bda0c8c181032101f6015807c858303442dc40df81a2037a090c18702410afe16082be854f0b8c15342c985c60b2215bc2e305ad0ab615b82ac858f0bb416342cb85e60b2a167c2f3059d0bee17e82fa85a70bf416942b385fa0aca174c30505d10b4618282d085870c1416142b1860a0ac2157c305055d09be186826e860f0c1c1374309861609ba181c30904dd0ba6181826e832f0ba40cb40a381a6028a052c0d30149055e0c18156827f061409f4141830a0502091c1870245176e0c0818e831706040c5418d830206322ebc0270bad06ce0d980f280bb00bc02e405f805e017a099c0f1026500de0168036807700b401d4035805a00d207ec0ed01f903ee07680fa8bb3069401c45d783020a340c745d5804602d4166c009001d00661438185001a04bc16882d3060a0bf416c82cd031e006409f45d3850e05cc21985d1804a173e17282a9801e094e16082a8801b0034127812f02ad02a612980a8832706040c945cd837a074a2e5c1f103de06b22e4c02502e60604143818f0476171e16e82f185e60bc2219c181004a05cc0c741c1885e10c40978432837f07040df827c8157094c05545c581da06ec07e45c38b02162408e858e8b830a7c07245bf853e038a149c29301c50bde14180de811f035404742eb85b60a8e17e82a2807300b401c42e7857a0b8617182e085570a3c13241e383c6065c17582f705cd081e11a809480430094010818f05560c1416c4201840209d410340f381d603ca2dec2b1060a0be22ddc02d034a00ea2dcc02701bd) (q (ReplayFast.packedGroup 6 0xc8a04ec401016a1282028c2630815012e04f809d08b10116028804b0089019e02981d703b6001c0e5830b084604ec033807301b104ee092848f00d21072087c10f09f613fc08584fc821f043c08881c880a70164029802d0326073c09d8000832700b41858193005a09ec0a8814701e200020ecc549021604142af41c9821a1552019c0930065070610a817105d906de14382290b8d06be28581030acd069e2c785a1020614920cec2e904b208ea0cdc22b01360666144823e832703b4000418f804a10da09dc1a5034d03d60b982e681b3072424a40ad80ca1542041c14702a102060ba80c5056a0a9c166407983020b8c2cf405781e205741ef404d82ea0bac2d3403b80c614c2003c00700ae00ec0e780588077001c29b8057029e076402681e500f202040a6803a81030794204840b035e009c146808280f307c413d813a807700ec04080f500da009c146822d0892064c2f5807880af001c02b80ad029e121a056c14d090a14dc23b81e5004e0a3423e8089824a03dc041c2c70325020623681250111013621a852a807711c4207806d0899008609282c4800f00840f88007009a020c185803b03e207bc074827b0126020404a8001033602b403d807f069a0c3c1a28023044902262368471058a1162041c02103e203a40e9820080df151c29e404d8b82001a010c00701d2170403781b700b1001e120804d000e115407481ef03e2070413d80810111001e120804d03e603a4003847503b20fe413d81ef03e20674040845d013608ac1448023032e122411e8467016a037c15d82f10332071402c4007848201340f980e9000e008404d80d904f6020c04080f50113087c029408381d209ec0f18093012a172c03f830f092e0d12010c241009a07cc0748007004e0a1c13c82750042063c0418089043607d413c827507e107d617380b104cd03d6221806d080902260f881ef01d2022407a8191805a014a07ac1e3050e07d42e582dd0b760bc412b4089811206b4199833a81130cf4036832a81070ff40b982e7016202d4044846a804303a413d8093010202540fa85cb00fe0b941878227057e02d4160400787ea09ec1a481f103de0d340d6808108b208ac223846d01ae0a1c0c081e5004a05cc21982d905d2020c23d823d08c60024127802108e6001c07a8470810708ac14381e5030205cc13c821505a6118c041805f015d03d6098814701ea04940c841f381d211fc23781f103de066c13d808108b6026c23781f103de066c13c827507ee07cc241821b047a119405a83f105cd090602b82750916121c24080e500de0fec13a80e508ee0a1c13d843302e60b7416d82f10546090422f821f04af17b40cc4241812a01fc2ea8468832f008c06182d7032e073211ec0cb0111089e1a183450b9507d60f881ef0336172c219830e831f07cc0c7822b08b214fc1f941f388de14fc1fb41e386820cfc2e540ad86be0d840d6408983de09e402f80ac80af015c0a780e903ea01340db81f500b201ba01dc03b00a5015e02680570a8a078c0a6824105160bd421982d905860c140f94057809a089c12b808903ea01bc074821f036e015a10fc27904ea0b7a044c04d04f602540448085043d089e02681e30a8a09ec11e817106960534120812b08a60b7416c82cf05620bd41138347060207ca1a5c04d03c608f42f182f5009a07d40378215051609e413a827b08660b641588227068e08ac2e481c500ae0b7e0df803a83e70b7c23641a7834e07ca113c22701290d1e221807108b10b7e0388448812700b4018809283b7076c02f422780f601fc051822685a717bc12680bd05f20982135c18505ee092c1698306848311340388470847b11ec0388456844b05dc112422788c601c42224225814602f400482de836f06dc0e8421f84ea09e410f807104ce11ea10fc27504f2099c22b41e3889601c423741cd84fe085411e4079800e01e20e0c35b06ba06b20cec35506ae06b20cdc34f06a206b20ccc09b0b6d04ce0bc815a8103020404a412d8a86040c2a040e98a66073410f80e9009a066c0cc842300be052c0a780fb084e089409681b1026601cc0348421083a03dc288841b0852019410a85a8826714cc09681b101d2013410f8423044a053c2138199029603ec2f0819d0a2205e42148133042a078c033842d0862070407b85a283c71234248849301ee078a112c41f00ce01a4217421f8a6607340ce8533009a03a40ec85e10296066407d814f08aa04b40d882250a2205e42148133044e01b42078141081a087c208422788921134225844f01ee087a112c46d08e211bc288817901ee11ec2398133043f08540f1c12f0b45076627c8412839710e429a412d840214ca074c04d0a66078c0ec8533039a14cc02681e3025a03a40e5842683c710ec29981cd0a6603a402681cb08a906be0a6814081d3013429980e9035e07660ec807300d211420ecc435039a14aa0d7c0e9009a04b40d780670393049424641af8a66013424c80e8825b049423640e988760a1c0cc827b025a00f40e480e900da027c01385c70456110c09dc039012d03a6026828704f209d409d847b043e03a429182650162032c012816308c6064c00485d0827701341a583470a6611b4223812d03ea06bc23781c9050e08540b8818b05ba0b6416d82f105860bec11d85e504d60894113825d03b2) (ReplayFast.packedGroup 6 0xb6c15180bf83ae0482038c0d3009a0ecc00c817b045601e418c404d827a0f8c0c081b105b2013409c83e7022e06cc03882e9044603b4078808280e301341f3837f017e01c406240bf817e0f7412783a104960fac06482928367035c1bf41b1827a0f8c1e580bf07ba0594026813907ce062c09483be817f0c941e5813d07c6041c1f580f101de16e41d0824d01a601341f3811702720604076843305b20ba41118082809b04f41f180ef01e202fc2dc810707420fac1408325004a02f4004804c817f03ac077811b07ba06c41928105027a0f8c1e58165001606cc16d82a3027a0f8c1ae80bf041106ce09e83e30bae04ee09d80c4836305fc09ec1d902fa05e41ee814b07aa0c941e583eb02ee04bc17b82d505960efc1e580ed01e204f407b859d0357043428c41a18b8203120cdc3bb024e0f820ccc2870b3d045607680f1045204520aec0ef01e20ba42f7824b02b9065e0cf81a5053a0742034c19700d201dc1bd419786b201c419e408983da02220cac22b071506360a1815f02b6071c181414381da03c4114822b028505ee07680f1070e0ab41da411584560452098c0ed01e208a4115813082eb0c842ea839c82bf035c1bb415d87b216e41ce415b83ce0eea0acc3990b720f3a007c0230016003a0abc09906c9048e29b80c482431754062411783ce0efa08ac391055a0f5a082c1d7018b04141d680ed074a04941b581ed030203141d880d701d603c408383ab062e05a4012818d05b20b0c091812101ee0ea40a38223045e0ebc14382e902aa1484081858a820b031418583b0818b0c5c082836b01ae04541d7811704fe055c0ac815b060e0acc062834c82b7061c1d2415981e203bc1c985b9075604541d7827f022e0dac06b815702b20eb40a583a904d60e9a082c0ef01e20934082415982ae04541d7827f022e0dac06b80ef01e2060401281750bb60b6417083090bde04120abc36b03da0e9208ac14f075a05d4012828101de03c408a85b90726002405e85ce822b0e9c0a783ad075604540ba802505020bdc2f485da829306040c28187077605160a583b482870e3415683d0827304e41f1828b07cd04e6142828707c104c618a82ad063904b6096817702ea0f1a096c31b02e20c8208bc0ed01e208ac1148385055a0ea208ac14d0751041e07780f104a204e2082c393049616e41d540fb87120ab41e140f3816e0702043c07f010d02ae00381fe813f08c404b401582de005204ec29b0405023e14c80e2811704b404540878462025203dc16d02ad00ce01285ce803706140c18187003607cc00d814b003605e4083814f053e06140c384a3094e09b4258830b032a12cc1ff82730186050c0bb849d010e134200fc1bb01f5006e01981850302061c2578145038610040988107042209b400d801f04d212a404781c5048606ec25b81d10476025c14e82ef093e1294157809b0336145c0a180b1013a01ec05584b8811f045c09880f2806704c407981870302041c0a48131030a12bc0a6822103ae129425b821104da006c00f8269020a071411d82ef055e00cc0cc80b1013a02ac275807b011e127a019c1870306060425a813107760614257809b013e127c21e8235022a00ca0a4c20f0416086404141438136065a098c107036206d408bc20d022d04b60d081ab04410416120810b0209045e11684d8822b04540bd811a820f061c0c18181022e12d40c38181022e0614257812d0262041c25c8215029a12da083c10702f609440af413982f6056a098c117030e06042544117829e052c096811702f2060c0c284c102fa12f410a84c2822f052c119814b025a061c0c284a7030e0614258821504ae12ca083c187030a041c11f8117026212c40c084af025a095c2598215094d04c60c28181030e053c2574107847e045c096818702860574098814904ae12ac25d81070272096c0d984da820f050c0c38131029212ac0ae8117025a087c10d84df020e1322098c15d028608fc08a811703ea04b40c38181077212dc12284a902b204c4272821f826e06cc26b413181de04c20acc187030208fc0a184b70952057412283b9022a03bc0fa812d027204d40d984d502630564098822682bb050c08b821f03ea04b40ae8187029208f42554143822e087c0fa812d0286052c0aec187030208f4254414383ea03bc11f81150302061c0a583b9044a08dc08b821f025a096425c825103ae12940a1815d055607520aec181030e0ee41128033093e026c26781070989050e0c3801b0302050c0e1815d012e02740cd849e84b306040c382150951095e148825104c908fe08b8233029608fa120c4e101fe136211fc1810306061c25a423d89ce04e407984d8846706140c1812d0466130425e81830302061425f82150616130a119c1830302061414b84be845b043426542278a3606b2112c1b9046606b210fc20d03ea03ca106c10b0419041608284d28437050c272420d8222131a0fac1a1033e00020f9c14b095904b62668111021a13a40d984dc81d303a4101410983e6042409641c3838603f20f9c4f509de040427840a58b7a02920f2c20d041609f20f1c24b02d609720edc51b03a106be0d7856e83b303bc075811a839309e413881fe832715240ec856501fe15b200cc165003101f611a8096805700ac03e405180a2105209dc0cd0bcd03661cf80b5816a))) (q (ReplayFast.packedGroup 6 0x3b42af810d0ad1006607f85048027004c00c8005013e176400b80ed01d600140e781928033001400b814f07c20f2400c80f50645006e00b80eb01da03c42b585630206141a00cc005010e036200bc0050246037406d8005002e05340a78019066e0cd419c8089065d006600b85d9000a027c0368156802f016400281cf00d1004e0918004801f049c09583ba800b00140a8800f0a2603ac076850e801f03b40788147001309ec1398202800b00cc00980f101de00241d185b907be006c00283d7025e007400780ed01ee1672002c013000a052c1f24013802600ac0d4819f0442003c00d804d042a015c2718017003a016c08f827f030e052c033824b04c2006417c82e904520652033c01d001203dc07780f102b1006602b81a9033e0884007801b009a08542718017003a016c08f827f030e098417c82e90296006202dc0ed0b41015e00d804d042a09fc002801d030e002407780f1073a057c0a185b907b2092c13082f902ba07b41bb402b805600140588057018a030c190405781e203b40718273010500ae058802b0b7e0312015c14b0186006c0268215003a003c0d4819f044203b42d080f706390016002806680330024026822304520e6403f8094800b01341438189003a061c00d800f001203ac07680ef01e2085410b8213074604542dc83df02ca016c16e82e1059e0064089800507220354015813702aa15dc08f8308805703c40778009074616e4007817f0b65001607880ef074616e41ef80e701da0ab403f83d7025e167409f855d01f20014015401d8036013400e82150781007602b801b001e002402680ef01e20f041ca83bb04fe16e40c0817100b60edc16e82d905b60b8412582cf05e20b4417d81e304c202c4037817b045204bc09f801d05e501be13f80d5045608ec18481cd03ee026c1de85e70189019e00781a9033e088407580ed034d015e00d800f0352067c1108009009a03bc07883c1072a08542dc85b5076e04bc0a2401b8766003c1e680670036015c07880ef00120e5c2dc83c50496060c026827f00e20c2416482fd02960f0a033c0f101de00241cb85b9078a060c02683cd04fe003c1e3816700b60b64125807100ae006c174405781ae0dca00dc1ed06e5003e02b83cd06360ecc00d80f101de00241cb85b9078a092c026827f00e2049c1e4837301ae07b418482a700f603c40778009072e16e41e2816f0186003a02bc1a9033e088402b806f01fe03b4033406f80ae03b4078813701fe06aa033c10d0a3d015e03381a9033e088402680eb01da01bc04280a5016a0854193805702da01e42bd40b581d603c42c9859102a60c7c0bb8056814b06a40cf82210012013407583a3073608540b58592810b06a40cf82210012013407580ed01de03c42dc83a3072a08542e1406f80ce06a40cf8221009a03ac07680f100de16442bc821500f304741e0406f8352067c110800901d603b407780f100de170c03c817f0b720e5203cc0eb0352067c110806f01de03b42e18179029601e409783b680f303ac07780ed0b860ed2037c009009a03bc078821500f20e8a033c1a9033e0884004804d01d603bc078806f0b0a162410a81350746019c03cc5b907be04bc1eb814b02fd01be07680ef01e201bc09b80ff0b3101be0d4819f044203b407780ff0b35019e07580ef01e2161c2d781370b61016e143818a803303ac07780f10b0604dc2d5401781de16b2006c0670405002600b800d00b6031405b804d00120c6c10a81a9033e0064110806f01d603b42ba857302061432037c05b018a00340268009063608540d4819f0032088407580ed010a06bc04d8315012a09cc13b827b00de02740ed405b80120034026831b042a06a40cf8019044203ac076819700dd005e004804d001a0c8418d8215025a09fc126805b061e02ec0e08261002e029202dc0090626016c1874025849a009c079400d8012006419340098032013407780f10012004c00683e5050e00942ed82d900f20924127816107bd01e61438181022a034c174838303da0f02006c04d0032002403c800d050a0a241f4807b853a031203cc0ef01e20924127813307bd003600c80090782013400c8009079a004c08a81d902f20f7c1c1818701a607b418482b7001a052c1eb40098012004e0b181d88013004c0048025004606841e340098292004c1d98071009a09fc1b980bd049a002406981ed055209ba009c24d009a09fc05e821504c20bfc15380128033041c019801880e3013407680f101f500ce07580ef02fa046a00cc04d00320f641a9828701d603bc08d831f02c6002405c80328033006402680710286093c0c1828f0142034c07580ef0236058c09d828902ea0a8418682e880e30134038831b03320b6c1518169017d01c60b2804d050e093c0c180d300e204c418c831303da0ba416c8125031501c60b2804d0192066200cc04d01da03c403883c907c20f6c00c816507a60ab41c78105013602d41734071827201c41e283d9063e10cc16d82a3020a05cc2ea407181a6093c0388183027201341e38079078e04e402680eb0a26066c0e3818d026e163203cc18302b6050c18482b700f60c82038c07103ce07a41b740718272013407680f100e201e407dc229045603ea03cc0d300f20c6a038c13900e204a4127818301a601340b2818b05b20ba4098818b0193) (q (ReplayFast.packedGroup 5 0x7c2b7800701d2004a00cc00b000210640158417053a102410081c5004e00a40db82bd0032103c05b8405040e101a015c00b000200ac0e7814f0826102c2e28125029a05042b4402d80160a7400081cf0812053c2098027051a102c044814d081d00ae000800b000900a600580010a55001614a8205000a01541944023807206f40e481be80430c2c2094019804e152c2064001807a013c0de829d0002002c00e8019012e01f413d809d02a1007600184ed008614a2001c03f0092011c27b4001801614dc000800300da0d2200dc00b01550066025847901321182002c1ef03e20012009c1e504410036147800c8013002404a400b8016003c00b8012801f005c0078000802f0644000400b8402002c00d80e504e6005604980008017006c02c800b018e033400a811900ba0a7c00c8035008a005a00cc1cb03f207ec0fe80610ab5005600c801501fa01840d1805f021d006e02c806a8033042403285270afe1454080851c802f10ac21283ef087e0204220401589e6005427781110a810056085810d09e9001600282468017002c00040138a6e0a740ea4011813e074c0dc8096800b087410c8010800300140004011800a06b2005c1910016003e19980028017023c01881d70115000e0058019002e0044001800f019d004619d801706d201dc0398379065a0a3c02982028017005c1b480230621000e1c083750496060c00b836905060064009833b01a200c4014802f002a07740f081df06f20c44067800b02de0284008825300e6018c03282a505420a8c100832d0a5e0bc416882b9038a073c17980df06fa000c11c836d03d6067200ac01706d20a0c009801506210066009833b005e006403080ac803300bc01d853a80270cec00b8369016603041b380130701005e018802d002e02441b140178a6e0c4400b836703ae0e04126837d053a0de4142801b003200b419d81df04be0be415880a3003a14b40468538803b006c1be829d06f20a1400c801706ce075c1c0824d0676077c12f82f905620cec00b8367062201842ef401b802e0d9c0eb8381017a0c4200cc01903ae0e0200cc53706fa08541b84017806200bc06380a6802700c401780cb0151003e018802f04aa02ba002c005029e003c00b8018801f003c0094017802e03ac00e81030ac1004e00b80ed01d6064c07580050026005c00d80ed0abe073c0a683d301ee0ef200dc0050486008400b80eb01da06bc09b801a8043001400981cf0791004e0098019802e03ac07685010032140a009c013000a05340a7802b06620cdc19c8335065e07b4010402b8026069401b8043002e03ac076854f0206153200ec01701d6) (ReplayFast.packedGroup 3 0x170002003c2e081d701ca038413980b1002a00d4001800b07da104c028818f0831000e00e80030081000600b8001001600140068418800b002c14e800108120344141800708260a6c0a7814b000a100c20b840d081e102c00d8215030a08a40f681c5060600241268508800f002c000829d081200140038417001201fc20380250819001e14a8023013d0016000800b053a102400384050136105c002802d0805001e00b8007051e002c14e800108120804015840b0042105c0e28027024a01d4074822b0b9a004420240078002002c20c802b082e0064209840d042a052c14d82010282))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11137 : (runProg 5 (evenMask 217) (s11137,get4 s11137 0) p11137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u77 := (R u79 (R u71 Z748 71) 79)
  have u75 := (R u79 (R u71 Z751 71) 79)
  have u95 := (R u79 (R u71 Z754 71) 79)
  have u111 := (R u79 (R u71 Z755 71) 79)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u7 := (R u71 Z300 71)
  have u67 := (R u79 (R u72 (R u71 Z331 71) 72) 79)
  have u87 := (R u79 (R u72 (R u71 Z334 71) 72) 79)
  have u103 := (R u79 (R u72 (R u71 Z335 71) 72) 79)
  have u74 := (R (R (R u76 (R (R Z612 u68 68) u75 75) 76) u80 80) u92 92)
  have u108 := (R (R (R u76 (R (R Z616 u68 68) u75 75) 76) u80 80) u92 92)
  have u44 := (R u108 Z2242 108)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have good : Claims4 f s11137 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z5168 u78 78) u103 103),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u90 Z1265 90),(R u63 Z3267 63),(R (R Z5400 u86 86) u106 106),(R u90 Z1265 90)⟩,⟨(R u36 Z1821 36),Z3879,(R (R Z6819 u68 68) u92 92),(R u36 Z1821 36)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z4366 u87 87),Z7740,(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u15 (R Z741 u7 7) 15),(R Z3012 u106 106),(R Z5216 u87 87),(R u15 (R Z741 u7 7) 15)⟩,⟨Z1447,Z3451,(R Z5683 u103 103),Z1447⟩,⟨(R Z2001 u7 7),(R Z4176 u78 78),(R (R Z6863 u68 68) u104 104),(R Z2001 u7 7)⟩,⟨(R u113 Z2529 113),Z4508,(R Z7781 u104 104),(R u113 Z2529 113)⟩⟩,⟨⟨(R u24 Z975 24),(R Z3097 u44 44),Z5311,(R u24 Z975 24)⟩,⟨Z1515,Z3620,Z5855,Z1515⟩,⟨(R Z2214 u44 44),(R Z4264 u86 86),(R Z7254 u82 82),(R Z2214 u44 44)⟩,⟨(R u113 Z2635 113),(R Z4648 u103 103),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u24 Z1077 24),Z3200,(R Z5350 u86 86),(R u24 Z1077 24)⟩,⟨(R (R (R (R Z1653 u80 80) u88 88) u92 92) u95 95),Z3762,Z6591,(R (R (R (R Z1653 u80 80) u88 88) u92 92) u95 95)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z4312 u86 86),(R (R Z7645 u92 92) u104 104),(R (R Z2347 u77 77) u111 111)⟩,⟨Z2771,Z4712,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u15 Z621 15),(R u49 Z2932 49),(R Z5197 u86 86),(R u15 Z621 15)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R u63 Z3271 63),(R Z5414 u86 86),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u36 Z1828 36),Z3883,(R (R Z6826 u68 68) u92 92),(R u36 Z1828 36)⟩,⟨Z2454,(R Z4444 u106 106),Z7747,Z2454⟩⟩,⟨⟨Z811,(R u63 Z3024 63),(R Z5221 u87 87),Z811⟩,⟨(R Z1495 u95 95),Z3458,(R (R Z5819 u103 103) u106 106),(R Z1495 u95 95)⟩,⟨Z2038,(R Z4190 u86 86),(R (R Z7176 u82 82) u92 92),Z2038⟩,⟨(R u113 Z2537 113),Z4532,(R Z7796 u118 118),(R u113 Z2537 113)⟩⟩,⟨⟨(R u24 Z982 24),Z3124,(R (R (R Z5319 u86 86) u87 87) u103 103),(R u24 Z982 24)⟩,⟨Z1530,Z3686,(R Z6015 u68 68),Z1530⟩,⟨(R u108 Z2274 108),(R Z4270 u86 86),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u108 Z2274 108)⟩,⟨(R u36 Z2667 36),(R Z4664 u106 106),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u24 Z1184 24),(R u63 Z3235 63),(R Z5360 u86 86),(R u24 Z1184 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3774,Z6707,(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2352,(R Z4326 u87 87),(R (R Z7653 u92 92) u104 104),Z2352⟩,⟨(R u63 Z2815 63),Z4728,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨(R Z695 u6 6),Z2965,(R Z5203 u86 86),(R Z695 u6 6)⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),(R u127 Z3293 127),(R Z5458 u87 87),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨(R u36 Z1837 36),(R (R Z4130 u78 78) u87 87),(R (R Z6841 u68 68) u104 104),(R u36 Z1837 36)⟩,⟨Z2478,Z4468,Z7758,Z2478⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R u127 Z3051 127),Z5262,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1500,Z3589,(R Z5826 u103 103),Z1500⟩,⟨Z2121,Z4204,(R Z7191 u82 82),Z2121⟩,⟨(R u113 Z2569 113),Z4552,Z7814,(R u113 Z2569 113)⟩⟩,⟨⟨(R u24 Z989 24),(R u127 Z3153 127),(R (R Z5323 u86 86) u87 87),(R u24 Z989 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3733,Z6519,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z4288 u86 86) u106 106),(R Z7442 u118 118),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z2694 u100 100),Z4680,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u24 Z1191 24),(R u127 Z3248 127),(R Z5367 u86 86),(R u24 Z1191 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3860,(R (R Z6755 u68 68) u82 82),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2360,(R (R Z4342 u87 87) u106 106),(R (R Z7670 u92 92) u104 104),Z2360⟩,⟨(R u127 Z2837 127),(R (R (R Z5073 u78 78) u86 86) u87 87),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩⟩,⟨⟨⟨(R u15 Z727 15),(R u90 Z2995 90),(R Z5207 u86 86),(R u15 Z727 15)⟩,⟨Z1399,(R u127 Z3297 127),(R Z5462 u87 87),Z1399⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z4160 u78 78) u103 103),(R Z6850 u68 68),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u113 Z2525 113),Z4492,Z7770,(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z3075,Z5266,(R (R Z966 u67 67) u87 87)⟩,⟨Z1508,Z3615,(R Z5834 u103 103),Z1508⟩,⟨Z2153,Z4240,(R (R (R Z7236 u82 82) u92 92) u118 118),Z2153⟩,⟨(R u113 Z2622 113),(R Z4634 u103 103),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),Z3182,(R Z5341 u86 86),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R u24 Z1617 24),Z3758,Z6559,(R u24 Z1617 24)⟩,⟨Z2338,(R Z4304 u86 86),(R (R Z7472 u104 104) u118 118),Z2338⟩,⟨(R u49 Z2706 49),Z4696,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z1200 24),(R u127 Z3254 127),(R Z5371 u86 86),(R u24 Z1200 24)⟩,⟨Z1782,Z3873,(R Z6776 u68 68),Z1782⟩,⟨(R u102 Z2376 102),(R Z4358 u87 87),Z7735,(R u102 Z2376 102)⟩,⟨(R u24 Z2872 24),(R (R Z5084 u78 78) u86 86),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z426 1),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z5193 u86 86) u87 87),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R u63 Z3268 63),(R (R Z5402 u86 86) u106 106),(R u90 Z1268 90)⟩,⟨(R u36 Z1822 36),Z3880,(R (R Z6820 u68 68) u92 92),(R u36 Z1822 36)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z4368 u87 87),(R Z7741 u104 104),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z761 15),Z3018,(R Z5218 u87 87),(R u15 Z761 15)⟩,⟨Z1470,Z3452,(R Z5726 u103 103),Z1470⟩,⟨(R Z2002 u7 7),(R Z4180 u78 78),(R (R Z6866 u68 68) u104 104),(R Z2002 u7 7)⟩,⟨(R u113 Z2530 113),Z4512,Z7786,(R u113 Z2530 113)⟩⟩,⟨⟨(R u24 Z976 24),(R u108 Z3111 108),(R (R Z5314 u86 86) u87 87),(R u24 Z976 24)⟩,⟨Z1516,Z3680,Z5856,Z1516⟩,⟨(R u108 Z2217 108),(R Z4266 u86 86),(R Z7262 u82 82),(R u108 Z2217 108)⟩,⟨(R u113 Z2636 113),(R Z4652 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u24 Z1080 24),Z3201,(R Z5352 u86 86),(R u24 Z1080 24)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z3763,(R Z6649 u104 104),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨Z2348,(R Z4318 u87 87),(R Z7646 u92 92),Z2348⟩,⟨(R Z2776 u38 38),Z4716,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩⟩,⟨⟨⟨(R u15 Z622 15),(R u113 Z2940 113),(R (R Z5200 u86 86) u103 103),(R u15 Z622 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R u63 Z3272 63),(R Z5415 u86 86),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u36 Z1830 36),Z3885,(R (R Z6828 u68 68) u92 92),(R u36 Z1830 36)⟩,⟨(R Z2475 u44 44),Z4448,(R Z7748 u104 104),(R Z2475 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R u63 Z3025 63),Z5255,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1496 u77 77) u95 95),Z3460,(R (R Z5821 u103 103) u106 106),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u36 Z2047 36),(R Z4192 u86 86),(R Z7185 u82 82),(R u36 Z2047 36)⟩,⟨(R u113 Z2538 113),Z4536,(R Z7797 u104 104),(R u113 Z2538 113)⟩⟩,⟨⟨(R u24 Z983 24),(R u63 Z3127 63),(R (R (R Z5320 u86 86) u87 87) u106 106),(R u24 Z983 24)⟩,⟨(R u90 Z1533 90),Z3710,(R Z6019 u68 68),(R u90 Z1533 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z4271 u86 86),(R (R Z7290 u82 82) u118 118),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2684,(R Z4668 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u24 Z1186 24),(R u63 Z3237 63),(R Z5362 u86 86),(R u24 Z1186 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3810,(R (R Z6748 u68 68) u82 82),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2354,(R Z4328 u87 87),(R Z7654 u92 92),Z2354⟩,⟨(R u63 Z2823 63),Z4732,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨(R (R Z696 u6 6) u10 10),Z2968,(R Z5204 u86 86),(R (R Z696 u6 6) u10 10)⟩,⟨(R (R Z1389 u92 92) u95 95),(R u127 Z3294 127),(R Z5459 u87 87),(R (R Z1389 u92 92) u95 95)⟩,⟨Z1885,(R (R Z4132 u78 78) u87 87),(R Z6845 u68 68),Z1885⟩,⟨(R Z2479 u44 44),Z4472,Z7765,(R Z2479 u44 44)⟩⟩,⟨⟨Z952,(R u127 Z3056 127),Z5263,Z952⟩,⟨Z1502,Z3591,(R Z5827 u103 103),Z1502⟩,⟨(R Z2130 u106 106),Z4210,(R Z7193 u82 82),(R Z2130 u106 106)⟩,⟨(R u113 Z2570 113),(R (R Z4624 u103 103) u106 106),(R Z7819 u104 104),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R u127 Z3154 127),(R (R Z5324 u86 86) u87 87),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3735,Z6535,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2300,(R Z4296 u86 86),(R Z7446 u104 104),Z2300⟩,⟨(R Z2697 u100 100),Z4684,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u24 Z1193 24),(R u127 Z3249 127),(R Z5368 u86 86),(R u24 Z1193 24)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z3861,(R (R (R Z6757 u68 68) u82 82) u104 104),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2361,(R (R Z4344 u87 87) u106 106),Z7696,Z2361⟩,⟨(R (R Z2855 u87 87) u103 103),(R (R Z5075 u78 78) u86 86),(R (R Z2855 u87 87) u103 103),(R (R Z2855 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨(R u15 Z730 15),(R u90 Z2998 90),(R Z5211 u87 87),(R u15 Z730 15)⟩,⟨Z1401,(R u127 Z3298 127),(R Z5463 u87 87),Z1401⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R Z4164 u78 78) u106 106),(R Z6853 u68 68),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u113 Z2526 113),Z4496,Z7775,(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z3092 u44 44),Z5267,(R (R Z969 u67 67) u87 87)⟩,⟨Z1509,Z3616,(R Z5837 u103 103),Z1509⟩,⟨(R Z2157 u44 44),(R (R Z4254 u86 86) u87 87),(R (R Z7246 u82 82) u118 118),(R Z2157 u44 44)⟩,⟨(R u113 Z2623 113),(R Z4636 u103 103),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z1025,Z3194,(R (R Z5345 u86 86) u106 106),Z1025⟩,⟨(R u24 Z1623 24),Z3759,(R Z6563 u118 118),(R u24 Z1623 24)⟩,⟨(R Z2342 u111 111),(R Z4306 u86 86),(R Z7486 u118 118),(R Z2342 u111 111)⟩,⟨(R u113 Z2739 113),Z4700,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z1235,(R u127 Z3257 127),(R Z5372 u86 86),Z1235⟩,⟨(R (R Z1812 u100 100) u103 103),Z3874,(R Z6783 u68 68),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u102 Z2382 102),(R Z4360 u87 87),Z7737,(R u102 Z2382 102)⟩,⟨(R u24 Z2875 24),(R (R Z5085 u78 78) u86 86),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u15 Z525 15),(R (R Z2910 u88 88) u104 104),(R Z5195 u86 86),(R u15 Z525 15)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R u63 Z3269 63),(R Z5405 u86 86),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u36 Z1824 36),Z3881,(R (R (R Z6822 u68 68) u92 92) u104 104),(R u36 Z1824 36)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z4428,Z7742,(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z762 15),(R u63 Z3019 63),(R Z5219 u87 87),(R u15 Z762 15)⟩,⟨Z1471,Z3454,(R Z5728 u103 103),Z1471⟩,⟨(R u36 Z2035 36),(R Z4184 u78 78),(R (R Z6868 u68 68) u104 104),(R u36 Z2035 36)⟩,⟨(R u113 Z2532 113),(R Z4524 u103 103),(R Z7794 u118 118),(R u113 Z2532 113)⟩⟩,⟨⟨(R u24 Z977 24),(R u108 Z3114 108),(R (R Z5315 u86 86) u87 87),(R u24 Z977 24)⟩,⟨Z1520,Z3683,(R (R Z5983 u68 68) u92 92),Z1520⟩,⟨(R u108 Z2223 108),(R Z4268 u86 86),(R (R Z7263 u82 82) u118 118),(R u108 Z2223 108)⟩,⟨Z2647,(R Z4656 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u24 Z1089 24),(R Z3224 u118 118),(R (R Z5356 u86 86) u106 106),(R u24 Z1089 24)⟩,⟨(R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95),Z3764,Z6659,(R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95)⟩,⟨Z2349,(R Z4320 u87 87),(R Z7649 u92 92),Z2349⟩,⟨Z2806,Z4720,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u15 Z634 15),(R u113 Z2943 113),(R (R Z5201 u86 86) u106 106),(R u15 Z634 15)⟩,⟨Z1343,(R u63 Z3274 63),(R (R Z5456 u87 87) u103 103),Z1343⟩,⟨(R u36 Z1831 36),Z3886,(R Z6838 u68 68),(R u36 Z1831 36)⟩,⟨(R Z2476 u44 44),Z4456,(R Z7751 u104 104),(R Z2476 u44 44)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R u63 Z3037 63),(R Z5260 u103 103),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1497 u77 77) u95 95),Z3561,(R Z5823 u103 103),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2083,(R Z4194 u87 87),(R (R Z7186 u82 82) u118 118),Z2083⟩,⟨(R u113 Z2540 113),Z4540,(R Z7802 u104 104),(R u113 Z2540 113)⟩⟩,⟨⟨(R u24 Z987 24),(R u63 Z3128 63),(R (R Z5321 u86 86) u87 87),(R u24 Z987 24)⟩,⟨(R u90 Z1539 90),Z3718,(R Z6027 u68 68),(R u90 Z1539 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z4272 u86 86),(R Z7333 u92 92),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2686,(R Z4672 u106 106),Z2686,Z2686⟩⟩,⟨⟨(R u24 Z1187 24),(R u63 Z3242 63),(R (R Z5365 u86 86) u103 103),(R u24 Z1187 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3830,(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2355,(R (R Z4338 u87 87) u103 103),(R Z7657 u92 92),Z2355⟩,⟨(R u63 Z2826 63),(R (R Z5057 u78 78) u86 86),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩⟩,⟨⟨⟨(R (R Z697 u6 6) u10 10),Z2977,(R Z5205 u86 86),(R (R Z697 u6 6) u10 10)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R u127 Z3295 127),(R Z5460 u87 87),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨(R u102 Z1905 102),(R Z4140 u78 78),(R (R Z6846 u68 68) u118 118),(R u102 Z1905 102)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u111 111),(R Z4484 u103 103),(R Z7766 u118 118),(R (R (R Z2504 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R u127 Z3063 127),Z5264,(R (R Z964 u67 67) u87 87)⟩,⟨Z1503,Z3595,(R Z5828 u103 103),Z1503⟩,⟨Z2142,(R Z4224 u103 103),(R (R Z7195 u82 82) u104 104),Z2142⟩,⟨(R u113 Z2575 113),(R Z4628 u103 103),(R Z7822 u104 104),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R u127 Z3166 127),(R (R Z5325 u86 86) u87 87),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3737,Z6547,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2312,(R Z4298 u86 86),Z7450,Z2312⟩,⟨(R Z2698 u100 100),Z4688,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u24 Z1195 24),(R u127 Z3250 127),(R Z5369 u86 86),(R u24 Z1195 24)⟩,⟨Z1765,Z3864,(R (R Z6761 u68 68) u82 82),Z1765⟩,⟨Z2364,(R Z4350 u87 87),Z7704,Z2364⟩,⟨Z2859,(R (R Z5077 u78 78) u86 86),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u15 Z731 15),(R u90 Z3006 90),(R (R Z5214 u87 87) u103 103),(R u15 Z731 15)⟩,⟨Z1403,(R u127 Z3299 127),(R Z5626 u103 103),Z1403⟩,⟨Z1978,(R Z4168 u78 78),(R (R Z6854 u68 68) u118 118),Z1978⟩,⟨(R u113 Z2527 113),Z4500,(R Z7776 u104 104),(R u113 Z2527 113)⟩⟩,⟨⟨Z970,(R Z3094 u44 44),(R Z5288 u103 103),Z970⟩,⟨Z1510,Z3618,(R Z5838 u106 106),Z1510⟩,⟨(R (R Z2158 u10 10) u44 44),(R (R Z4256 u86 86) u87 87),(R Z7248 u82 82),(R (R Z2158 u10 10) u44 44)⟩,⟨(R u113 Z2624 113),(R Z4640 u103 103),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z3198,(R Z5348 u86 86),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u24 Z1624 24),Z3760,Z6567,(R u24 Z1624 24)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z4308 u86 86),(R Z7612 u104 104),(R (R Z2344 u77 77) u111 111)⟩,⟨Z2762,Z4704,Z2762,Z2762⟩⟩,⟨⟨(R Z1260 u26 26),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z5394 u86 86) u103 103),(R Z1260 u26 26)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z3875,(R (R Z6786 u68 68) u104 104),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u102 Z2388 102),(R Z4362 u87 87),Z7738,(R u102 Z2388 102)⟩,⟨(R u24 Z2878 24),(R (R Z5087 u78 78) u86 86),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u15 Z531 15),(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z5196 u86 86),(R u15 Z531 15)⟩,⟨(R u90 Z1321 90),(R u63 Z3270 63),(R Z5412 u86 86),(R u90 Z1321 90)⟩,⟨(R u36 Z1825 36),Z3882,(R (R Z6823 u68 68) u92 92),(R u36 Z1825 36)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z4440 u103 103),Z7744,(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u15 Z768 15),(R u63 Z3023 63),(R Z5220 u87 87),(R u15 Z768 15)⟩,⟨(R (R Z1494 u77 77) u95 95),Z3456,(R (R Z5817 u103 103) u106 106),(R (R Z1494 u77 77) u95 95)⟩,⟨(R u36 Z2036 36),(R Z4188 u78 78),(R (R Z6881 u68 68) u118 118),(R u36 Z2036 36)⟩,⟨(R u113 Z2535 113),(R Z4528 u106 106),Z7795,(R u113 Z2535 113)⟩⟩,⟨⟨(R u24 Z981 24),(R Z3119 u92 92),(R (R Z5316 u86 86) u87 87),(R u24 Z981 24)⟩,⟨(R u90 Z1527 90),Z3684,(R Z5991 u68 68),(R u90 Z1527 90)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z4269 u86 86),(R (R Z7275 u82 82) u104 104),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u36 Z2664 36),(R Z4660 u106 106),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u24 Z1183 24),(R Z3225 u118 118),(R Z5359 u86 86),(R u24 Z1183 24)⟩,⟨Z1659,Z3765,Z6691,Z1659⟩,⟨Z2351,(R Z4322 u87 87),(R Z7651 u92 92),Z2351⟩,⟨(R u63 Z2814 63),Z4724,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R Z694 u10 10),(R u113 Z2946 113),(R Z5202 u86 86),(R Z694 u10 10)⟩,⟨Z1364,(R u127 Z3292 127),(R (R Z5457 u87 87) u106 106),Z1364⟩,⟨(R u36 Z1834 36),(R (R Z4128 u78 78) u86 86),(R Z6839 u68 68),(R u36 Z1834 36)⟩,⟨(R Z2477 u44 44),Z4460,(R Z7753 u104 104),(R Z2477 u44 44)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R u127 Z3050 127),(R Z5261 u106 106),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1499 u77 77) u95 95),Z3572,(R Z5824 u103 103),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2084,(R Z4196 u87 87),(R Z7189 u82 82),Z2084⟩,⟨Z2541,Z4548,Z7804,Z2541⟩⟩,⟨⟨(R u24 Z988 24),(R u63 Z3140 63),(R (R Z5322 u86 86) u87 87),(R u24 Z988 24)⟩,⟨(R (R Z1550 u78 78) u86 86),Z3719,(R Z6459 u92 92),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z4286 u86 86) u106 106),(R Z7334 u92 92),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2691,Z4676,Z2691,Z2691⟩⟩,⟨⟨(R u24 Z1189 24),(R u63 Z3247 63),(R (R Z5366 u86 86) u106 106),(R u24 Z1189 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3858,(R (R Z6754 u68 68) u82 82),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2358,(R (R Z4340 u87 87) u103 103),(R Z7659 u92 92),Z2358⟩,⟨(R u127 Z2834 127),(R Z5070 u78 78),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩⟩,⟨⟨⟨(R u15 Z726 15),Z2979,(R Z5206 u86 86),(R u15 Z726 15)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R u127 Z3296 127),(R Z5461 u87 87),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z4148 u78 78),(R (R Z6849 u68 68) u104 104),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u49 Z2524 49),(R Z4488 u106 106),Z7767,(R u49 Z2524 49)⟩⟩,⟨⟨(R Z965 u87 87),Z3071,Z5265,(R Z965 u87 87)⟩,⟨Z1504,Z3613,(R Z5833 u103 103),Z1504⟩,⟨Z2144,Z4232,(R (R Z7235 u82 82) u92 92),Z2144⟩,⟨(R u113 Z2621 113),(R Z4632 u103 103),(R Z7831 u104 104),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z3177,(R (R Z5326 u86 86) u87 87),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3739,Z6555,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2318,(R Z4300 u86 86),(R Z7471 u104 104),Z2318⟩,⟨(R Z2699 u100 100),Z4692,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u24 Z1197 24),(R u127 Z3253 127),(R Z5370 u86 86),(R u24 Z1197 24)⟩,⟨(R u36 Z1770 36),Z3866,(R (R Z6767 u68 68) u92 92),(R u36 Z1770 36)⟩,⟨Z2367,(R Z4356 u87 87),(R Z7734 u104 104),Z2367⟩,⟨Z2860,(R (R (R Z5081 u78 78) u86 86) u106 106),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u15 Z737 15),(R u90 Z3009 90),(R (R Z5215 u87 87) u106 106),(R u15 Z737 15)⟩,⟨Z1412,(R u127 Z3300 127),(R Z5628 u103 103),Z1412⟩,⟨Z1989,(R Z4172 u78 78),(R Z6855 u68 68),Z1989⟩,⟨(R u113 Z2528 113),Z4504,(R Z7779 u104 104),(R u113 Z2528 113)⟩⟩,⟨⟨(R u24 Z971 24),(R Z3096 u44 44),Z5307,(R u24 Z971 24)⟩,⟨Z1514,Z3619,Z5853,Z1514⟩,⟨(R Z2212 u44 44),(R Z4262 u86 86),(R (R Z7250 u82 82) u104 104),(R Z2212 u44 44)⟩,⟨(R u113 Z2633 113),(R Z4644 u103 103),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z3199,(R Z5349 u86 86),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨Z1629,Z3761,Z6587,Z1629⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z4310 u86 86),(R Z7643 u92 92),(R (R Z2345 u77 77) u111 111)⟩,⟨Z2768,Z4708,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z1262 90),(R u63 Z3265 63),(R (R Z5399 u86 86) u106 106),(R u90 Z1262 90)⟩,⟨(R u36 Z1819 36),Z3878,(R Z6790 u68 68),(R u36 Z1819 36)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z4364 u87 87),(R Z7739 u118 118),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z5166 u78 78) u103 103),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11137 ok11137)
