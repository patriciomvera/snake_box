import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 8707908119275567382548) (lf 57349)) (node (lf 12953329817) (lf 100060390408208) (lf 1062968272603676742) (lf 12953329817)) (node (lf 12322920488879339913230) (lf 9298023804341949300790) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956185305) (lf 7231754255613330292744) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9740205143287027277828) (lf 107212853051420) (lf 115454895603748) (lf 9740205143287027277828)) (node (lf 131403384971431) (lf 783709905562746904) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 1116998268758130752) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 846751502910849032) (lf 2056383) (lf 2056383))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 1098971775352143914) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 837755297430192156) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 1044909887320743944) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 8560054939110678544396) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 136352529055822) (lf 134148203970616) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 117653516173356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 6567806583544469602324) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 107214061027344) (lf 93464662720548) (lf 1335431)) (node (lf 12282355879) (lf 117653516124176) (lf 1044950569250947154) (lf 12282355879)) (node (lf 51132995625029) (lf 864793388271534138) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 972858892499451912) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 882796790993584166) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 864774696573861912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 1135024762163740744) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 8560199052099731406856) (lf 17249018049) (lf 17249018049))) (node (node (lf 85771907383428) (lf 107214866546746) (lf 8560172053591711318066) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 85767544750108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712016103) (lf 1044912086343999500) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 1062926485121597452) (lf 3359023) (lf 3359023))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 909830484996472892) (lf 51131384569869)) (node (lf 11953940565910847266882) (lf 1135043453861691436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9224480056519836713138) (lf 118759873044540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359067) (lf 846758097833099284) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 119859854393360) (lf 111055640920100) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 1117010363385823248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804250415315) (lf 1116994970222968890) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 1062924286098178056) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537246853) (lf 10939334700) (lf 8707664936990316838954) (lf 10537246853)) (node (lf 7852204053) (lf 1116976278525296664) (lf 7852204053) (lf 7852204053)) (node (lf 1892515) (lf 119854284357710) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 666609714423037964) (lf 3326217) (lf 3326217))) (node (node (lf 14429642887) (lf 107215269249088) (lf 945859281344233528) (lf 14429642887)) (node (lf 8389140541) (lf 1116988373152940076) (lf 8389140541) (lf 8389140541)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 9002902897670079692812) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 963853888912556048) (lf 7748524331441874059332) (lf 846763051944411276)) (node (lf 126458200121538) (lf 963865983540854830) (lf 126458200121538) (lf 126458200121538)) (node (lf 138554908754148) (lf 108858027245638) (lf 138554908754148) (lf 138554908754148)) (node (lf 3309929) (lf 8560136008302017871892) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208302727) (lf 864780748853870616) (lf 891820483057057828) (lf 11208302727)) (node (lf 59927477723173) (lf 783709901133545496) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711884953) (lf 1116998268757803072) (lf 16711884953) (lf 16711884953)) (node (lf 1056887) (lf 9002812823478508863496) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784712) (lf 138549404860460) (lf 8707709972986590625834) (lf 1224996691971784712)) (node (lf 855784546461073558) (lf 85766739165212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564517) (lf 9298276025712291807322) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 945832893064970252) (lf 3473689) (lf 3473689))) (node (node (lf 88520954912905) (lf 119859854393416) (lf 108857825738808) (lf 88520954912905)) (node (lf 1135012671898730652) (lf 105557948629036) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7584211023) (lf 1044926379995160614) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 81367618846740) (lf 3260741) (lf 3260741))) (node (node (lf 1269911) (lf 105557411594256) (lf 1062968272469459012) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 9150548926545760272430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150697582724241866934) (lf 127557845188703) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3309941) (lf 7748542319452104507412) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 90119) (lf 3441023) (lf 91263223513124) (lf 90119)) (node (lf 319523) (lf 102259413696528) (lf 8707908146763358076998) (lf 319523)) (node (lf 102158438002440724053245970) (lf 100063074910262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1121531563521933528) (lf 8559919828922833928200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1138699) (lf 837759151358033948) (lf 127557845188644) (lf 1138699)) (node (lf 1573038) (lf 819738700300075032) (lf 1573038) (lf 1573038)) (node (lf 1567320846287716380) (lf 117653516173384) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058960071049406) (lf 7748515291257270468616) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1946361877) (lf 107214598111286) (lf 846774590507515954) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 864776895597117468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 76972189581324) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 6936777489418304241676) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 10939662420) (lf 7305793462074738245692) (lf 14698127515)) (node (lf 1597507) (lf 138546787237932) (lf 1597507) (lf 1597507)) (node (lf 8255332435) (lf 108858027065400) (lf 8255332435) (lf 8255332435)) (node (lf 3457359) (lf 8560054943508725055508) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 107214866432016) (lf 97860293378084) (lf 1597579)) (node (lf 15503646887) (lf 138546787188752) (lf 9003074072938827055186) (lf 15503646887)) (node (lf 46734814781461) (lf 9150449853951027707962) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 9002677715489687502856) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 107212853608476) (lf 7231970444888118886438) (lf 1155085)) (node (lf 7852204083) (lf 9150449835259330035736) (lf 7852204083) (lf 7852204083)) (node (lf 942187) (lf 136347495825480) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 9002956938666584981512) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 963872585778118714) (lf 9002902918560800620594) (lf 3691192343)) (node (lf 4362575931) (lf 1116978477548601372) (lf 4362575931) (lf 4362575931)) (node (lf 7315742795) (lf 747678908379611156) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 8560136003903971360780) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663780156267462668) (lf 136352529055856) (lf 8560235109484052758588) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 9150404811357684154414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566579) (lf 891820484734795844) (lf 8389566579) (lf 8389566579)) (node (lf 3244381) (lf 945837291111645204) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000343173) (lf 136352529055760) (lf 127550328602660) (lf 10000343173)) (node (lf 837765199679471754) (lf 136347495825424) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415255) (lf 963872582355566650) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245757) (lf 6936741458422261956616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154255887) (lf 10939433004) (lf 891806189405798442) (lf 3154255887)) (node (lf 7852040213) (lf 1134990677303263256) (lf 7852040213) (lf 7852040213)) (node (lf 1990851) (lf 117655261069396) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 7748299120674179547148) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 963877535526600768) (lf 1062952873400696888) (lf 13745439023113)) (node (lf 4094009373) (lf 100060793061420) (lf 4094009373) (lf 4094009373)) (node (lf 62129722712109) (lf 108858027065380) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277117) (lf 9002956940865608237068) (lf 3277117) (lf 3277117))) (node (node (lf 270351) (lf 1134990677302771728) (lf 8707755023276515573828) (lf 270351)) (node (lf 1035945575395639430) (lf 1135002771931070510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147447) (lf 945866978798223434) (lf 8121147447) (lf 8121147447)) (node (lf 3260781) (lf 7453367392674450538516) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11208417415) (lf 89620398850072) (lf 107758314094628) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 83567715909656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 67626206978123) (lf 105560633098304) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 909801896486043656) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 837765199141748782) (lf 882798991627550762) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 85769423519772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 666607518017028104) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 1062926485121433612) (lf 3391773) (lf 3391773))) (node (node (lf 720660063086346376) (lf 13087146056) (lf 118760812396600) (lf 720660063086346376)) (node (lf 516155) (lf 981890277923356716) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 93462716678186) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 945837291111481364) (lf 3211591) (lf 3211591))) (node (node (lf 1564823) (lf 117653515894800) (lf 1098986069003305028) (lf 1564823)) (node (lf 1663173) (lf 1116988373153480750) (lf 1663173) (lf 1663173)) (node (lf 13872528070710259515496) (lf 129749620613212) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3449251) (lf 972892978165727252) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939662403) (lf 1062940778772611108) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 105558351282192) (lf 1044953874362597450) (lf 1400995)) (node (lf 120410953375891) (lf 1116992771199713334) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 6272559592575707807752) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033271307) (lf 85766739091484) (lf 134148203970596) (lf 5033271307)) (node (lf 7718002739) (lf 9297978751853001097240) (lf 7718002739) (lf 7718002739)) (node (lf 778327) (lf 138546787237960) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 8707745983091911983112) (lf 8658067521) (lf 8658067521))) (node (node (lf 5704491029) (lf 963877534855512118) (lf 1044932977064607794) (lf 5704491029)) (node (lf 138001394393267) (lf 9150449837458353291292) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 76972189745164) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 846753699786588172) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 138551552344148) (lf 8707746011679214305340) (lf 14698111115)) (node (lf 680003) (lf 136347495596076) (lf 680003) (lf 680003)) (node (lf 16846332147) (lf 14496292920) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 6936777493816350752788) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1089541) (lf 13086818320) (lf 118759201587236) (lf 1089541)) (node (lf 1908903) (lf 7516831760) (lf 1099005866923688040) (lf 1908903)) (node (lf 64327672045589) (lf 981886979388538938) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732019261) (lf 846751500763168776) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 24740152582149) (lf 95660598984739) (lf 972885282792177702) (lf 24740152582149)) (node (lf 3422855189) (lf 981868287690866712) (lf 3422855189) (lf 3422855189)) (node (lf 1892581) (lf 119852807913550) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1098997065461956616) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 1116994973108994106) (lf 1044953872751984690) (lf 5838921751)) (node (lf 4094124077) (lf 9298275991627431346204) (lf 4094124077) (lf 4094124077)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891)) (node (lf 3506485) (lf 972885281047347212) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186381) (lf 702645106632753168) (lf 1062968271932588092) (lf 103914386186381)) (node (lf 47834058006599) (lf 837765193840148526) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389566549) (lf 107758515617860) (lf 8389566549) (lf 8389566549)) (node (lf 3318163) (lf 1062930883168108564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 878287699444989976) (lf 891816085010481188) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 6715317487938654404632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108004270019068102) (lf 1116994970223247418) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224653501) (lf 8707628889501600137224) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745222791) (lf 119857706909740) (lf 93464662835242) (lf 11745222791)) (node (lf 31339772796967) (lf 981868289167409176) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 136347495825492) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 9002677717688710758412) (lf 3457297) (lf 3457297))) (node (node (lf 10330320810210796666888) (lf 1116998271643877440) (lf 945863679390810168) (lf 10330320810210796666888)) (node (lf 95509714830349899919622172) (lf 1116992771199516716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314407980) (lf 6376095780) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440961) (lf 1044912086343974924) (lf 3440961) (lf 3440961))) (node (node (lf 778267) (lf 85766739034128) (lf 9002920942854914785348) (lf 778267)) (node (lf 57729259970569) (lf 1116988373153202222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 1062960569982378058) (lf 16712130791) (lf 16712130791)) (node (lf 3408241) (lf 8560172037099036901396) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 963877532842246168) (lf 118760543928356) (lf 1122313)) (node (lf 11142328850567594819598) (lf 981868287690637336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 981890277923520576) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 1044909887320424456) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 95668451049518) (lf 7748524317148222898218) (lf 10403094675)) (node (lf 35737953558553) (lf 783712101901647900) (lf 35737953558553) (lf 35737953558553)) (node (lf 1099008067021611204) (lf 801715506838388744) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 7231871351402665394188) (lf 3359007) (lf 3359007))) (node (node (lf 972865490711134344) (lf 138551552344136) (lf 115454895603768) (lf 972865490711134344)) (node (lf 1564859) (lf 5235081260) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323242088) (lf 93464864456746) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 1062930883167944724) (lf 3342663) (lf 3342663))) (node (node (lf 2214830097) (lf 138546786959376) (lf 972888583474593862) (lf 2214830097)) (node (lf 15906463885) (lf 837769591484006454) (lf 15906463885) (lf 15906463885)) (node (lf 13872528070710259417144) (lf 1099005860212703295) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 107212852920336) (lf 882798990016725028) (lf 1335429)) (node (lf 1368103) (lf 1116998268757737488) (lf 118761349414994) (lf 1368103)) (node (lf 981902380672499858) (lf 963870383332311094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 7231790284410349322248) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476770955) (lf 107212853329948) (lf 7231889380094826070054) (lf 11476770955)) (node (lf 837769598262853778) (lf 837753101091291160) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17248755873) (lf 136347495596104) (lf 17248755873) (lf 17248755873)) (node (lf 17249050873) (lf 972886380290555912) (lf 17249050873) (lf 17249050873))) (node (node (lf 702645114753925252) (lf 1116999922186387510) (lf 8560136024794692288562) (lf 702645114753925252)) (node (lf 138001260109995) (lf 981870486714122268) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642313) (lf 909804096918732812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 945832893065134092) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069845) (lf 1117010368419266646) (lf 891816086486958140) (lf 51129237069845)) (node (lf 1728707) (lf 119854284357676) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 134148203995192) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 972875385979420692) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 13086916624) (lf 1098976173398310948) (lf 4630585349)) (node (lf 1400875) (lf 7516880912) (lf 9003074085033454960744) (lf 1400875)) (node (lf 12617996332616565440534) (lf 102260219166778) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68726792364093) (lf 945830694041714696) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9887652997286160605194) (lf 107214597963820) (lf 8707908129171172032550) (lf 9887652997286160605194)) (node (lf 4094107669) (lf 83568521494552) (lf 4094107669) (lf 4094107669)) (node (lf 1876131) (lf 981902372551442510) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935))) (node (node (lf 14429659287) (lf 105557948629027) (lf 9003074055346641010738) (lf 14429659287)) (node (lf 68723570860077) (lf 95662746484780) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726059) (lf 118757188689940) (lf 15906726059) (lf 15906726059)) (node (lf 3473719) (lf 9002893890470824935436) (lf 3473719) (lf 3473719))) (node (node (lf 103914386137229) (lf 864774695634010128) (lf 8707908141265799938108) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 9297996778346138517550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135043461982863588) (lf 909835982755938374) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3260771) (lf 7453331363877431509012) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4764803079) (lf 878297595049787416) (lf 103360267517988) (lf 4764803079)) (node (lf 33538124898317) (lf 702645110390882328) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108003719927611542) (lf 105558754000960) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606910140) (lf 7231925392399170682888) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10035172900632860393480) (lf 7516741676) (lf 7231970447087142141994) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 783712100156801052) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 1117010363386036310) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 76969572335628) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345582600) (lf 13086867528) (lf 1062957271447273528) (lf 10330428900450345582600)) (node (lf 139101174472861) (lf 102260219002924) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980484325) (lf 882796792805621798) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 9003056020057410568204) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614215221262) (lf 1134992876326060048) (lf 8707809066472044118084) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 1116988373153251374) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247)) (node (lf 3506545) (lf 972886381095862292) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852274697) (lf 1116999920173121560) (lf 1098987168514752548) (lf 40133852274697)) (node (lf 11745419407) (lf 6715398552731947221016) (lf 11745419407) (lf 11745419407)) (node (lf 137453651968154) (lf 963875880890449984) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105583) (lf 7305757404690416893960) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 95668451278894) (lf 9002920928561263624234) (lf 14161207443)) (node (lf 8120705081) (lf 7084369465202851627036) (lf 8120705081) (lf 8120705081)) (node (lf 7986798631) (lf 909801897895477256) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 6936741460621285212172) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 119859854393422) (lf 129756868476984) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 7516782636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723048) (lf 882803389875388466) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 7231871355800711905300) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 95665028186128) (lf 8560235114981610897478) (lf 4362346513)) (node (lf 129755929673868) (lf 864791189650931766) (lf 129755929673868) (lf 129755929673868)) (node (lf 136905775456473) (lf 630578717038575624) (lf 136905775456473) (lf 136905775456473)) (node (lf 3416479) (lf 1098997066267262996) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 9003056024455457079316) (lf 90117)) (node (lf 1319065) (lf 100061195714576) (lf 1098997069622706246) (lf 1319065)) (node (lf 50033618231379) (lf 100060793208886) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812360920) (lf 7305541231908302716936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268778631) (lf 783715955829489692) (lf 1062964968028782628) (lf 10268778631)) (node (lf 131403384971407) (lf 9150368770466037219352) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 1135012667536048192) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 8560136001704948105224) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 864791194952532022) (lf 8707908131370195288106) (lf 1220629)) (node (lf 67624059232299) (lf 837755298235498524) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257831) (lf 1062924286098661384) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8707628891700623392780) (lf 3260709) (lf 3260709))) (node (node (lf 10537361555) (lf 138551552344142) (lf 1062977062656868408) (lf 10537361555)) (node (lf 12953559201) (lf 119852807864364) (lf 12953559201) (lf 12953559201)) (node (lf 7852679219) (lf 1098976173398679602) (lf 7852679219) (lf 7852679219)) (node (lf 3342667) (lf 765693304271880212) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 100066497314832) (lf 1044928579017981988) (lf 1597575)) (node (lf 11745419399) (lf 119852807815184) (lf 1062964968028864594) (lf 11745419399)) (node (lf 64327672045651) (lf 864793388674187322) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 666607517815701512) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624369291) (lf 981874339434151964) (lf 118758396330022) (lf 13624369291)) (node (lf 4094107699) (lf 864774696976515096) (lf 4094107699) (lf 4094107699)) (node (lf 942181) (lf 119854284357704) (lf 942181) (lf 942181)) (node (lf 2105537) (lf 972892977360420872) (lf 2105537) (lf 2105537))) (node (node (lf 85772108734596) (lf 102265520767034) (lf 9002893911361545863218) (lf 85772108734596)) (node (lf 9224227824150619963546) (lf 963856087936253980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016101) (lf 1062926485121916940) (lf 16712016101) (lf 16712016101)) (node (lf 3408175) (lf 1098955282677432332) (lf 3408175) (lf 3408175))) (node (node (lf 85835946946058649289785356) (lf 1135026963804553306) (lf 8560199080687033729084) (lf 85835946946058649289785356)) (node (lf 11953868501719538221060) (lf 819750794525327406) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2007157) (lf 103360469106748) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 882786895388934164) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 10939662352) (lf 115454224302116) (lf 4630683653)) (node (lf 102816082649227) (lf 1135024762163740688) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748119) (lf 1135009369000886330) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 1098953083654012936) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85771370446980) (lf 13086818348) (lf 9002812842170206535722) (lf 85771370446980)) (node (lf 4093943829) (lf 963853888913047576) (lf 4093943829) (lf 4093943829)) (node (lf 1990891) (lf 136347495825486) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 6936642381429482881036) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 105564055699520) (lf 118759872757816) (lf 14429905047)) (node (lf 35738221912093) (lf 1135002771930857516) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772246187) (lf 91265840758820) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 9002920912068589207564) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413179532) (lf 981868287690473488) (lf 972886384317087812) (lf 846764701413179532)) (node (lf 117661100425350) (lf 981880382318772270) (lf 117661100425350) (lf 117661100425350)) (node (lf 138555110105316) (lf 1044943972181205062) (lf 138555110105316) (lf 138555110105316)) (node (lf 3178861) (lf 8707709960891962720276) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 909834881834975268) (lf 13355786375)) (node (lf 59926403915789) (lf 819738698689380376) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354006220952) (lf 1135012667535720512) (lf 136354006220952) (lf 136354006220952)) (node (lf 1056879) (lf 846751500763332616) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971768328) (lf 138551552344108) (lf 7305793452179133595690) (lf 1224996691971768328)) (node (lf 1107989974220161190) (lf 85767141818396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560549) (lf 1135043453861691504) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 118756651335692) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394325) (lf 7516782627) (lf 1044943972181000248) (lf 119307817394325)) (node (lf 138551150198940) (lf 105558351282220) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584210991) (lf 1062940778772815910) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 846758097832935444) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 4832198672) (lf 1098997069488488516) (lf 1269903)) (node (lf 15772377291) (lf 9298122879135705120814) (lf 15772377291) (lf 15772377291)) (node (lf 2039929) (lf 129756868477023) (lf 2039929) (lf 2039929)) (node (lf 3252619) (lf 972888580119150612) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3473791) (lf 846767993437601828) (lf 155655)) (node (lf 352291) (lf 102260219002896) (lf 9003056051943247773766) (lf 352291)) (node (lf 102158438020455122562727954) (lf 1116992771199664182) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315186392) (lf 8707493781512778776584) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1006739467) (lf 878304192388087836) (lf 129756868476964) (lf 1006739467)) (node (lf 1466419) (lf 819738700702728216) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 119852807864392) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105473) (lf 972885280778911752) (lf 2105473) (lf 2105473))) (node (node (lf 46731190542357) (lf 100066497511478) (lf 882803388063350834) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 864776895999770652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 747674510333100044) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 801717705660317708) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 13087146068) (lf 7748515319844572790844) (lf 12550627475)) (node (lf 565315) (lf 117653516222508) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 111057050353720) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 8707628896098669903892) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 105564055535632) (lf 846774590507466788) (lf 1335443)) (node (lf 15503515783) (lf 5637783568) (lf 127557845188700) (lf 15503515783)) (node (lf 64327135158293) (lf 9298023806540972556346) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 765686706262540296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944059559947) (lf 1116999920441557020) (lf 8707709970787567370278) (lf 15944059559947)) (node (lf 4094058533) (lf 9298023787849274884120) (lf 4094058533) (lf 4094058533)) (node (lf 942147) (lf 138546787516488) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 118756383358984) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 963877535123947578) (lf 9002920932959310135346) (lf 5838675991)) (node (lf 35738222026797) (lf 1134992876326518812) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 81370236256276) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 8707709956493916209164) (lf 3522863) (lf 3522863))) (node (node (lf 85837127663781805736230924) (lf 138549404860528) (lf 9002956967253887303740) (lf 85837127663781805736230924)) (node (lf 15369543813) (lf 7084387489496965791790) (lf 15369543813) (lf 15369543813)) (node (lf 68727597867093) (lf 909834883244310596) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277149) (lf 118757188370452) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221568645) (lf 138549404860432) (lf 129749620293668) (lf 13221568645)) (node (lf 1053944579064422562) (lf 138546787516432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 7231889363602151653384) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5301739535) (lf 13086916652) (lf 909820588183715882) (lf 5301739535)) (node (lf 11363716799950966112276) (lf 963853890657894424) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990819) (lf 1117010363385823316) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 972858892767887372) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301641) (lf 981890282822516800) (lf 1098981670956531768) (lf 31337759301641)) (node (lf 8389107757) (lf 100061195714604) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930605) (lf 111057050353700) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1044953870201847820) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 85764859985936) (lf 9002902928456405270596) (lf 778273)) (node (lf 57729259987013) (lf 95663149400110) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986896983) (lf 118760812568650) (lf 7986896983) (lf 7986896983)) (node (lf 3309933) (lf 7748515297854340235284) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 107212584894488) (lf 1044942872669356068) (lf 13355901063)) (node (lf 1433647) (lf 83568118562840) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 1116998268757852224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 945830694041878536) (lf 1007711) (lf 1007711))) (node (node (lf 5570256915) (lf 878304193596047406) (lf 8560172049193664806954) (lf 5570256915)) (node (lf 4362543159) (lf 1116978477548273692) (lf 4362543159) (lf 4362543159)) (node (lf 16443613413) (lf 74773166325768) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1098955282677268492) (lf 3473693) (lf 3473693))) (node (node (lf 7969714099905612644488) (lf 136352529055816) (lf 111056849027128) (lf 7969714099905612644488)) (node (lf 516151) (lf 105560632983596) (lf 516151) (lf 516151)) (node (lf 131407344877742) (lf 882798991828877354) (lf 131407344877742) (lf 131407344877742)) (node (lf 3227975) (lf 118757188206612) (lf 3227975) (lf 3227975))) (node (node (lf 855771900466610318) (lf 119852807585808) (lf 8707908145663846449220) (lf 855771900466610318)) (node (lf 1941707) (lf 1135002771931398190) (lf 1941707) (lf 1941707)) (node (lf 113643749955258445950943288) (lf 134148203970623) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3473785) (lf 945837291782946836) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 89620398407696) (lf 801734195516096548) (lf 1106053)) (node (lf 1466531) (lf 105558753935376) (lf 1098997069891141706) (lf 1466531)) (node (lf 133605092909203) (lf 1135007169977630774) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 6567707497755597504520) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033517067) (lf 89620667236380) (lf 1062977062656868388) (lf 5033517067)) (node (lf 102816619585683) (lf 7084387477402337886232) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 117653516222536) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 9002893888271801679880) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980732527781374738436) (lf 981891933365026870) (lf 1062947375842525234) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 9298023790048298139676) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642343) (lf 846753702135431180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 882782497342423052) (lf 3326247) (lf 3326247))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 9002893916859104002108) (lf 14698373275)) (node (lf 1614019) (lf 138546787287084) (lf 1614019) (lf 1614019)) (node (lf 16443662547) (lf 6376095800) (lf 16443662547) (lf 16443662547)) (node (lf 3227987) (lf 7231925398996240449556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 872488965) (lf 10939383824) (lf 97862709297188) (lf 872488965)) (node (lf 15637733513) (lf 136347495546896) (lf 1099008065946943596) (lf 15637733513)) (node (lf 64327135043605) (lf 102262098165818) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 882780298319003656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 24740957921293) (lf 95668450738220) (lf 972886382303821862) (lf 24740957921293)) (node (lf 7852154917) (lf 83570400493592) (lf 7852154917) (lf 7852154917)) (node (lf 1925349) (lf 7516880974) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1044909887320719368) (lf 3293443) (lf 3293443))) (node (node (lf 10268893331) (lf 1116999922454822970) (lf 1098997068280528946) (lf 10268893331)) (node (lf 4094124061) (lf 819750793317302316) (lf 4094124061) (lf 4094124061)) (node (lf 16040960235) (lf 891794096455729172) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 882782498953134092) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 83565836697616) (lf 1098997068951617596) (lf 88521223348365)) (node (lf 56630151028807) (lf 7896044228741662457902) (lf 56630151028807) (lf 56630151028807)) (node (lf 112434676557187077582389332) (lf 1044942872669577284) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3514795) (lf 1098959680723943444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882786900221427845) (lf 89620398571544) (lf 909830483788398628) (lf 882786900221427845)) (node (lf 33538124898341) (lf 7084252369413516525592) (lf 33538124898341) (lf 33538124898341)) (node (lf 972895731106496662) (lf 1135009369001164858) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104664527037) (lf 9002776794681489833992) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95667109314694) (lf 119859854393388) (lf 1044928579018096682) (lf 95667109314694)) (node (lf 65424633258007) (lf 1116976278525575192) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852597349) (lf 138546787516500) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 747674506507878412) (lf 3490065) (lf 3490065))) (node (node (lf 10330428900450345598996) (lf 1116999922857476160) (lf 118760409694264) (lf 10330428900450345598996)) (node (lf 106115557187741) (lf 864793387331960876) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788191944845590572) (lf 127550328922148) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473729) (lf 1062926485121892364) (lf 3473729) (lf 3473729))) (node (node (lf 188431) (lf 85767544340496) (lf 972892981386952772) (lf 188431)) (node (lf 1477237857281687620) (lf 1135002771931119662) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712130775) (lf 1098989367538212938) (lf 16712130775) (lf 16712130775)) (node (lf 3441009) (lf 8707745989688981749780) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13745036271623) (lf 981891931351760920) (lf 108857825738788) (lf 13745036271623)) (node (lf 11745452199) (lf 83570400264216) (lf 11745452199) (lf 11745452199)) (node (lf 137453652033738) (lf 105560633147456) (lf 137453652033738) (lf 137453652033738)) (node (lf 115457138689183988937637950) (lf 1062924286098341896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 107214061338670) (lf 8560181056392919564330) (lf 12013707411)) (node (lf 66524816023607) (lf 783712102706954268) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892455) (lf 74773166489608) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 8707610877302113878028) (lf 3408159) (lf 3408159))) (node (node (lf 972865490711117960) (lf 13086916686) (lf 1098993765584617528) (lf 972865490711117960)) (node (lf 1564855) (lf 5637734444) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323242088) (lf 1044928579018416170) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375433) (lf 1098959680723779604) (lf 3375433) (lf 3375433))) (node (node (lf 4362346525) (lf 837765192095219728) (lf 8560199086184591867974) (lf 4362346525)) (node (lf 1941701) (lf 837769593765707830) (lf 1941701) (lf 1941701)) (node (lf 13872528070710125199416) (lf 1099005860212703327) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 3219847) (lf 118757188665364) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 10939105296) (lf 891806189405683748) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1135012667535654928) (lf 1044953874899468370) (lf 10846928735012479320070)) (node (lf 1089988771729391762) (lf 1116992771199991862) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 7305577260705321746440) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624254603) (lf 89620667334684) (lf 8707628905994274553894) (lf 13624254603)) (node (lf 1089973376620322978) (lf 9150422813661565763608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2105505) (lf 138546787287112) (lf 2105505) (lf 2105505)) (node (lf 2105597) (lf 891787499184635912) (lf 2105597) (lf 2105597))) (node (node (lf 702645114753925252) (lf 1135014320695902262) (lf 9002857882564526833714) (lf 702645114753925252)) (node (lf 138001260044443) (lf 85769423749148) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196226605860044900) (lf 945832893937762316) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 118756651499532) (lf 3309867) (lf 3309867))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 8560181066288524214332) (lf 33537050976269)) (node (lf 1613893) (lf 1117012562409111596) (lf 1613893) (lf 1613893)) (node (lf 16846315731) (lf 882808887433527356) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 8560090972305744085012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 117658683621392) (lf 103358120001572) (lf 1409392645)) (node (lf 32438747504683) (lf 136347495596048) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248672278) (lf 963872580610670650) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 118756382900232) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887652997285959254020) (lf 102265520603180) (lf 9003074048749571244070) (lf 9887652997285959254020)) (node (lf 7852236857) (lf 963853888912998424) (lf 7852236857) (lf 7852236857)) (node (lf 1925351) (lf 117655261069390) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 9003074032256896827400) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 105564055601216) (lf 882808885621522488) (lf 12282159251)) (node (lf 68723570860061) (lf 95663149137964) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 81370236551188) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 972886380558991372) (lf 3506487) (lf 3506487))) (node (node (lf 720662262378037388) (lf 83567715745808) (lf 9003056046445689634876) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 864786791604420654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135043461982863588) (lf 945864779774967878) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309923) (lf 7748479269057321205780) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 1044938474622779428) (lf 4765048839)) (node (lf 59927477723179) (lf 702645112269930520) (lf 59927477723179) (lf 59927477723179)) (node (lf 16711885015) (lf 963875879145504832) (lf 16711885015) (lf 16711885015)) (node (lf 1139548161054703804) (lf 7305712368694143107080) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10035172900632860393480) (lf 13087146028) (lf 972880885014036522) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 819740897712635932) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 1135024762163953750) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 846753699786424332) (lf 3375385) (lf 3375385))) (node (node (lf 84122774184073) (lf 10939433032) (lf 1098986069003108408) (lf 84122774184073)) (node (lf 105565801365660) (lf 102262098051116) (lf 105565801365660) (lf 105565801365660)) (node (lf 138554371817700) (lf 909818390569893926) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178821) (lf 9003074034455920082956) (lf 3178821) (lf 3178821))) (node (node (lf 1319067) (lf 95660598984720) (lf 9002956971651933814852) (lf 1319067)) (node (lf 12175256455500754599946) (lf 1135002771931168814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 1062964968028889170) (lf 16577781975) (lf 16577781975)) (node (lf 3539313) (lf 891794096254402580) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205138888510980100) (lf 1134996726496591896) (lf 118760812396580) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 6862972505321892069400) (lf 16040452263) (lf 16040452263)) (node (lf 1126020317460381850) (lf 9150548936441364922432) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105535) (lf 7453331357280361742344) (lf 2105535) (lf 2105535))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 9002956957358282653738) (lf 12013756563)) (node (lf 8120639513) (lf 819740898920677404) (lf 8120639513) (lf 8120639513)) (node (lf 6912794663) (lf 945830694914506760) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 7231889365801174908940) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 10939662414) (lf 134154915053624) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 136347495497772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200706664) (lf 891810589130145842) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195211) (lf 972868788909555732) (lf 3195211) (lf 3195211))) (node (node (lf 10805813401) (lf 1116988373152940048) (lf 9002956972751445442630) (lf 10805813401)) (node (lf 61028197556295) (lf 7896071254737473241142) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303956283625) (lf 6272523563778688778248) (lf 141303956283625) (lf 141303956283625)) (node (lf 3441021) (lf 1044916484390486036) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 9003074038853966594068) (lf 155653)) (node (lf 1581217) (lf 963870381587218448) (lf 1044943972181180486) (lf 1581217)) (node (lf 102158438020456222141603906) (lf 100061195862070) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284712) (lf 972854494452875272) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268778629) (lf 878297595318222876) (lf 1098993765584617508) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567320846287716436) (lf 9298276011418640646208) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2023615) (lf 8707709954294892953608) (lf 2023615) (lf 2023615))) (node (node (lf 1946329107) (lf 878307492667850806) (lf 9003056036550084984874) (lf 1946329107)) (node (lf 94902964506261946789871642) (lf 9297996768450533867548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911047) (lf 1098953083654496264) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 9002776796880513089548) (lf 3309861) (lf 3309861))) (node (node (lf 10537361547) (lf 117660831105108) (lf 1099005860212703288) (lf 10537361547)) (node (lf 17248559293) (lf 7516831788) (lf 17248559293) (lf 17248559293)) (node (lf 7986896979) (lf 107756703440952) (lf 7986896979) (lf 7986896979)) (node (lf 3359055) (lf 6936741465019331723284) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 107214597963792) (lf 1062942977795899428) (lf 1204363)) (node (lf 15503581351) (lf 7516782608) (lf 1098993765584699474) (lf 15503581351)) (node (lf 51132995624981) (lf 7896071256936496496698) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 8559955857719852957704) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624500363) (lf 981891931620196380) (lf 1062940778772758566) (lf 13624500363)) (node (lf 3825623077) (lf 7896071238244798824472) (lf 3825623077) (lf 3825623077)) (node (lf 876647) (lf 1117012562409111624) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 945830694713180168) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 107214866595898) (lf 972886383109128242) (lf 1237015)) (node (lf 9224227823600260169882) (lf 981870486714220572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355080093924) (lf 1098955282677751820) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440943) (lf 7305757406889440149516) (lf 3440943) (lf 3440943))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 972892980850081852) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 819750794927980590) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121131123) (lf 1062952873400983612) (lf 8121131123) (lf 8121131123)) (node (lf 3490139) (lf 891794094777892884) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 13087146000) (lf 14495973412) (lf 4630814725)) (node (lf 129205167055019) (lf 1117012562409111568) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415303) (lf 102262098264122) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792886373586534460) (lf 972868788104249352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1171471) (lf 10939383852) (lf 846770192461004842) (lf 1171471)) (node (lf 7852236837) (lf 83570400591896) (lf 7852236837) (lf 7852236837)) (node (lf 1925315) (lf 138546787516494) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 107215269298240) (lf 103360267518008) (lf 7896026202252887867526)) (node (lf 68723839311917) (lf 864791188308672556) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224444023324234301610) (lf 93464864047140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 972892977628856332) (lf 3506491) (lf 3506491))) (node (node (lf 270363) (lf 83570400100368) (lf 891820484533469252) (lf 270363)) (node (lf 126457193447558) (lf 95665028399150) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543)) (node (lf 3195245) (lf 9002857866071852417044) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208351879) (lf 89620398800920) (lf 945863679390810148) (lf 11208351879)) (node (lf 59927477723149) (lf 837753097467297816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 105558754050112) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 882780298319167496) (lf 1056863) (lf 1056863))) (node (node (lf 1204243) (lf 819750800632234030) (lf 7748515309948968140842) (lf 1204243)) (node (lf 1107989974220161174) (lf 85767544471580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15906709733) (lf 630578718850514952) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 76971988254732) (lf 3522841) (lf 3522841))) (node (node (lf 119307280490633) (lf 10939662408) (lf 1062958370958917688) (lf 119307280490633)) (node (lf 138551351550108) (lf 105558753935404) (lf 138551351550108) (lf 138551351550108)) (node (lf 7449731119) (lf 1062940778773078054) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 882786895388770324) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 5234851856) (lf 1044942872669552708) (lf 1564827)) (node (lf 14698504331) (lf 981880383795314734) (lf 14698504331) (lf 14698504331)) (node (lf 66528440295481) (lf 134154915053663) (lf 66528440295481) (lf 66528440295481)) (node (lf 3375481) (lf 909808494763917332) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 882796790993436708) (lf 155659)) (node (lf 417827) (lf 1116994970222805008) (lf 9003074066341757288518) (lf 417827)) (node (lf 102158438020456222074355730) (lf 1135007169977581622) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410180968664) (lf 9002641686692668473352) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1812045835) (lf 864780749122306076) (lf 134154915053604) (lf 1812045835)) (node (lf 3959873587) (lf 819738702581776408) (lf 3959873587) (lf 3959873587)) (node (lf 1567320846287667228) (lf 7516831816) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658067577) (lf 882780299929878536) (lf 8658067577) (lf 8658067577))) (node (node (lf 5704458261) (lf 107214598160438) (lf 891810587452309554) (lf 5704458261)) (node (lf 103916399648939) (lf 7896071240443822080028) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 765688908842614796) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 8707664920497642422284) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 136352529055828) (lf 972885284268572732) (lf 14698111123)) (node (lf 581699) (lf 119852807913516) (lf 581699) (lf 581699)) (node (lf 111830139851395719213236274) (lf 115455096930360) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3539279) (lf 9002776801278559600660) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 107215269134352) (lf 882803388063301668) (lf 1597587)) (node (lf 8486322024707295297670) (lf 117653516173328) (lf 134154915053660) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 102259816464442) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 801715503818375176) (lf 2072701) (lf 2072701))) (node (node (lf 24740152582155) (lf 1134996726765027356) (lf 7305793449980110340134) (lf 24740152582155)) (node (lf 4094058517) (lf 83568118792216) (lf 4094058517) (lf 4094058517)) (node (lf 942115) (lf 1135043453861691464) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 1044953869933412360) (lf 3227907) (lf 3227907))) (node (node (lf 5838659603) (lf 102265521045562) (lf 972892980178993202) (lf 5838659603)) (node (lf 35738222026781) (lf 1116978477548830748) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960491) (lf 846758098034458644) (lf 7449960491) (lf 7449960491)) (node (lf 3391797) (lf 9002857861673805905932) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 138551552344176) (lf 118759873019964) (lf 86322065875085)) (node (lf 125357547602052) (lf 837765193034842158) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389599349) (lf 945863680263340100) (lf 8389599349) (lf 8389599349)) (node (lf 3293533) (lf 81370034929684) (lf 3293533) (lf 3293533)))) (node (node (node (lf 10000375941) (lf 138551552344080) (lf 134148203675684) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1135043453861691408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 981886980865081402) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 7305676339897124077576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5301985295) (lf 117658683621420) (lf 945849385739550762) (lf 5301985295)) (node (lf 11363716799950563344404) (lf 9150548914451132366872) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8929278100447367282850) (lf 119854284357716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 666609716838957068) (lf 3408145) (lf 3408145))) (node (node (lf 31337759285257) (lf 105564055928896) (lf 891820483057057848) (lf 31337759285257)) (node (lf 8389107741) (lf 963870381587218476) (lf 8389107741) (lf 8389107741)) (node (lf 13429788193594314408036) (lf 115455096930340) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 1062968268711362572) (lf 3375425) (lf 3375425))) (node (node (lf 221207) (lf 783712100156669968) (lf 7748542345840383574084) (lf 221207)) (node (lf 40136939708425) (lf 981880382318821422) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 111057050501194) (lf 7986667575) (lf 7986667575)) (node (lf 3285391) (lf 972885281584218132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 107212584943640) (lf 1062957271447273508) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 83568521216024) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357895706) (lf 1135012667535769664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 118756383064072) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 107214061240366) (lf 8707746001783609655338) (lf 5570453523)) (node (lf 3825655833) (lf 1134992876326191132) (lf 3825655833) (lf 3825655833)) (node (lf 15906676933) (lf 747672311309844488) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 6272640659568023879692) (lf 3490077) (lf 3490077))) (node (node (lf 972865490711134356) (lf 138546787188771) (lf 1098989367538040888) (lf 972865490711134356)) (node (lf 516143) (lf 1116998268757737516) (lf 516143) (lf 516143)) (node (lf 62129856946281) (lf 909820589593149482) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 81370034765844) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 7516553232) (lf 9003056050843736145988) (lf 1318945)) (node (lf 1663117) (lf 9298276001523035996206) (lf 1663117) (lf 1663117)) (node (lf 13872528070710259515448) (lf 134148203995228) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3506553) (lf 8560235087493820203028) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 107212584452112) (lf 93462246801444) (lf 1138821)) (node (lf 6778363941) (lf 963875879145439248) (lf 1098989367538188362) (lf 6778363941)) (node (lf 133605361344659) (lf 100063075008566) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332411) (lf 666607515399782408) (lf 8255332411) (lf 8255332411))) (node (node (lf 9597722763) (lf 107212853280796) (lf 1099005860212703268) (lf 9597722763)) (node (lf 133603213631667) (lf 837753098406936600) (lf 133603213631667) (lf 133603213631667)) (node (lf 2105561) (lf 119852807913544) (lf 2105561) (lf 2105561)) (node (lf 8658034753) (lf 7453376393276635529224) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657363) (lf 100066497790006) (lf 1098976173398360114) (lf 86321931657363)) (node (lf 138001394393259) (lf 85767142047772) (lf 138001394393259) (lf 138001394393259)) (node (lf 66527500755017) (lf 882782499154460684) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 891789696731381772) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 117658683834454) (lf 7453376421863937851452) (lf 8043618171440365453450)) (node (lf 1630403) (lf 117655261069356) (lf 1630403) (lf 1630403)) (node (lf 16443662515) (lf 127550328922168) (lf 16443662515) (lf 16443662515)) (node (lf 3277139) (lf 7305712375291212873748) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 13086867472) (lf 1044932977064558628) (lf 1409359877)) (node (lf 1908873) (lf 117653516222480) (lf 1099005860212703324) (lf 1908873)) (node (lf 1761367) (lf 1116994970222919738) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 891787497707962376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9887580933094851559428) (lf 95662008287276) (lf 972892979373686822) (lf 9887580933094851559428)) (node (lf 7852154901) (lf 1116976278525247512) (lf 7852154901) (lf 7852154901)) (node (lf 1990885) (lf 136347495596110) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1098953083654471688) (lf 3318163) (lf 3318163))) (node (node (lf 10268893319) (lf 1135009371618508858) (lf 1098976173398655026) (lf 10268893319)) (node (lf 8389107771) (lf 837765192095219756) (lf 8389107771) (lf 8389107771)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 8560172032700990390284) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638229) (lf 819738698689216528) (lf 1044938474623041596) (lf 103914654638229)) (node (lf 47834057990151) (lf 837765195719196718) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104933028083) (lf 1062957271447494724) (lf 139104933028083) (lf 139104933028083)) (node (lf 3162467) (lf 7231970434992514236436) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 107212584615960) (lf 945859281344233508) (lf 1105927)) (node (lf 24741897609229) (lf 702645109585575960) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108004270019068054) (lf 9298276008120105762874) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606975724) (lf 801715504221143048) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9346855575561) (lf 7516553251) (lf 1062942977796014122) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1134990677303492632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 1135043453861691476) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 765688905285795852) (lf 3522833) (lf 3522833))) (node (node (lf 10330428896601853558792) (lf 1135012670153392192) (lf 107758314094648) (lf 10330428896601853558792)) (node (lf 139101174472891) (lf 102259413696556) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314358828) (lf 129749620613156) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506497) (lf 1098955282677727244) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 981870486713761808) (lf 945863680062013508) (lf 778263)) (node (lf 1477237857281687560) (lf 963865983540953134) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712130743) (lf 118761349439570) (lf 16712130743) (lf 16712130743)) (node (lf 3457393) (lf 9002893894868871446548) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133315338247) (lf 89620399128600) (lf 1044943972181000228) (lf 40133315338247)) (node (lf 11745452175) (lf 1116976278525018136) (lf 11745452175) (lf 11745452175)) (node (lf 120410617757850) (lf 1116998268757901376) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105595) (lf 1098953083654176776) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 963865988708352046) (lf 8707755008982864412714) (lf 14161191059)) (node (lf 66524279136281) (lf 783712104586002460) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274567) (lf 846751503112175624) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 6567806579146423091212) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 117658683621454) (lf 14496268344) (lf 1269787)) (node (lf 1564847) (lf 117653516124204) (lf 1564847) (lf 1564847)) (node (lf 1657386792662171752) (lf 1098971775352168490) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3424585) (lf 747678905762365460) (lf 3424585) (lf 3424585))) (node (node (lf 2214797329) (lf 95662343831568) (lf 972892981521170502) (lf 2214797329)) (node (lf 1613965) (lf 864791188845625398) (lf 1613965) (lf 1613965)) (node (lf 136905775554793) (lf 1099008059235991647) (lf 136905775554793) (lf 136905775554793)) (node (lf 3375485) (lf 1044953870738718740) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 13086588944) (lf 945849385739436068) (lf 1138823)) (node (lf 10847144907794593103878) (lf 5235081232) (lf 1062968273408983122) (lf 10847144907794593103878)) (node (lf 1089990970752647314) (lf 9298276005921082507318) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 7453151213295266594824) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476787339) (lf 107212853379100) (lf 9002812839971183280166) (lf 11476787339)) (node (lf 1089971177395601554) (lf 9297996766251510611992) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 17181638816) (lf 117655261069384) (lf 17181638816) (lf 17181638816)) (node (lf 17249050817) (lf 8707754990291166740488) (lf 17249050817) (lf 17249050817))) (node (node (lf 85772108734610) (lf 864793393975787578) (lf 7305793456577180106802) (lf 85772108734610)) (node (lf 7010609527555859234970) (lf 1116978477548503068) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282160193960349040712) (lf 118756651819020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391789) (lf 76971988418572) (lf 3391789) (lf 3391789))) (node (node (lf 51129237020685) (lf 119857707090010) (lf 8707755018878469062716) (lf 51129237020685)) (node (lf 55531042054213) (lf 136347495825452) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846315699) (lf 891816086688284732) (lf 16846315699) (lf 16846315699)) (node (lf 3473751) (lf 8707664924895688933396) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 117660831105040) (lf 107756703383588) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 138546787287056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 981886979388588090) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 74772964999176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9887652997286160605188) (lf 105564055535660) (lf 801734195918815274) (lf 9887652997286160605188)) (node (lf 3825508373) (lf 981868287690915864) (lf 3825508373) (lf 3825508373)) (node (lf 1990887) (lf 1117010363385823310) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 666609713080860684) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 107215269199936) (lf 891816085010481208) (lf 14429642899)) (node (lf 4362575917) (lf 963865983540641836) (lf 4362575917) (lf 4362575917)) (node (lf 16040943787) (lf 1044916484390510612) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 8560181039900245147660) (lf 3522871) (lf 3522871))) (node (node (lf 846764701413228692) (lf 83568118398992) (lf 9003074060844199149628) (lf 846764701413228692)) (node (lf 98531217821732469624815622) (lf 95662746697774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138555110105330) (lf 118760543928383) (lf 138555110105330) (lf 138555110105330)) (node (lf 3178857) (lf 972880883537641492) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 837759151089598488) (lf 1062952873400696868) (lf 9597689991)) (node (lf 59926403964941) (lf 9150287705672744402968) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564384921) (lf 981890277923422272) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204256956) (lf 972875385174114312) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1224988445433233416) (lf 136350381572140) (lf 846770194608521258) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 837755296490553372) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 9298276023513268551766) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 882782497342259212) (lf 3408153) (lf 3408153))) (node (node (lf 119307280507029) (lf 13086916680) (lf 945864778902454328) (lf 119307280507029)) (node (lf 138551351550138) (lf 1116994970222805036) (lf 138551351550138) (lf 138551351550138)) (node (lf 1957999) (lf 945847187588923430) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 765693303332306964) (lf 3195205) (lf 3195205))) (node (node (lf 1319063) (lf 100059182366736) (lf 118760409890884) (lf 1319063)) (node (lf 12175328513094792527882) (lf 8043744282121173909550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781943) (lf 1098993765584724050) (lf 16577781943) (lf 16577781943)) (node (lf 3539315) (lf 8560181044298291658772) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205143286557491204) (lf 1135014318682636312) (lf 111056849027108) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 783709902878392344) (lf 16040452239) (lf 16040452239)) (node (lf 68725718605909) (lf 981890279399964736) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 7748479262460251439112) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1135002774548742190) (lf 1062968270724628522) (lf 14161240211)) (node (lf 66524816023577) (lf 9150404801462079504412) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 118756383383560) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 7305676342096147333132) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 13087146062) (lf 127550328897592) (lf 3959644179)) (node (lf 96718788228421268288241696) (lf 138546787188780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990771) (lf 97862910967858) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 747678908178284564) (lf 3244363) (lf 3244363))) (node (node (lf 12953329821) (lf 1135002771930857488) (lf 118760544108614) (lf 12953329821)) (node (lf 12322848423038629232654) (lf 864791191529979958) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303956283609) (lf 630578718380752904) (lf 141303956283609) (lf 141303956283609)) (node (lf 3473789) (lf 1062930883168403476) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 765703198936973348) (lf 286725)) (node (lf 303139) (lf 1116992771199516688) (lf 1098987168514932806) (lf 303139)) (node (lf 102157552558725185994768402) (lf 963870381587365942) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284696) (lf 630578720796672008) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83572078723204) (lf 878301993364799516) (lf 14496268324) (lf 83572078723204)) (node (lf 1581231) (lf 819738699897421848) (lf 1581231) (lf 1581231)) (node (lf 1567303803656110108) (lf 5637783624) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1958079) (lf 9002857859474782650376) (lf 1958079) (lf 1958079))) (node (node (lf 46731190509587) (lf 100066497462326) (lf 9003074050948594499626) (lf 46731190509587)) (node (lf 94905178124558541550665770) (lf 864776895194464284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911015) (lf 666609717040283660) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 801717703244398604) (lf 3326245) (lf 3326245))) (node (node (lf 12550643867) (lf 119859854393428) (lf 1099008059235991608) (lf 12550643867)) (node (lf 1153027620231151776) (lf 136347495546924) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986896947) (lf 107758515421240) (lf 7986896947) (lf 7986896947)) (node (lf 3440975) (lf 972870987932844052) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335435) (lf 102265520603152) (lf 1098971775351734308) (lf 1335435)) (node (lf 12282290311) (lf 136347495497744) (lf 9003056058540317540434) (lf 12282290311)) (node (lf 64327135158341) (lf 864793390553235514) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 8707529810309797806088) (lf 16846250171) (lf 16846250171))) (node (node (lf 7453250302387237781643) (lf 89620667564060) (lf 1098969576328593446) (lf 7453250302387237781643)) (node (lf 3825623061) (lf 864774698855563288) (lf 3825623061) (lf 3825623061)) (node (lf 942183) (lf 1135026961187029064) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 8560235080896750436360) (lf 3187075) (lf 3187075))) (node (node (lf 1677910035) (lf 107214866645050) (lf 8560181060790966075442) (lf 1677910035)) (node (lf 1548349) (lf 85769423847452) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 81370236092436) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 972880883000770572) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280076) (lf 136350381572208) (lf 945859282015502396) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 819750797209681966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727329415253) (lf 1098981670956818492) (lf 68727329415253) (lf 68727329415253)) (node (lf 3178845) (lf 909808493555810324) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9463472261) (lf 136350381572112) (lf 6174474276) (lf 9463472261)) (node (lf 129204361715851) (lf 1135026961187029008) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441649815) (lf 1135009369000935482) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245805) (lf 765686707202113544) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1140973575) (lf 13086867500) (lf 882798990016839722) (lf 1140973575)) (node (lf 7852236821) (lf 1116976278525345816) (lf 7852236821) (lf 7852236821)) (node (lf 1925283) (lf 1135043453861691470) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 963875884313002048) (lf 1044938474622779448) (lf 1253401)) (node (lf 68723839311901) (lf 100060390408236) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 107758515421220) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 945832893736435724) (lf 3522875) (lf 3522875))) (node (node (lf 270359) (lf 1116976278524854288) (lf 8560181070686570725444) (lf 270359)) (node (lf 1035945575395639430) (lf 1116988373153153070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479)) (node (lf 3244397) (lf 7305793440084505690132) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 107212584845336) (lf 118760409694244) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 864774695634173976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133398278219) (lf 963875879145553984) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 891787497708126216) (lf 1007735) (lf 1007735))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 972885283060613162) (lf 3422724115)) (node (lf 1107989974220062870) (lf 963856087935975452) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 630578720997998600) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 1044912086343516172) (lf 3375389) (lf 3375389))) (node (node (lf 119307817394313) (lf 7516782659) (lf 1098987168514752568) (lf 119307817394313)) (node (lf 532543) (lf 963875879145439276) (lf 532543) (lf 532543)) (node (lf 16040943791) (lf 1098969576328912934) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 891794094777729044) (lf 3162439) (lf 3162439))) (node (node (lf 1237135) (lf 5637505040) (lf 1062957271447470148) (lf 1237135)) (node (lf 1053962173196812426) (lf 9150566940944269787182) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528306077753) (lf 127550328922204) (lf 66528306077753) (lf 66528306077753)) (node (lf 3424633) (lf 9002920916466635718676) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 91265639432228) (lf 286739)) (node (lf 1368227) (lf 105557948629008) (lf 945866978596896842) (lf 1368227)) (node (lf 133605361377491) (lf 100063074959414) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 878307490923020316) (lf 129749620588580) (lf 2885787659)) (node (lf 7717969971) (lf 9150404799263056248856) (lf 7717969971) (lf 7717969971)) (node (lf 778331) (lf 136347495546952) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 8560172030501967134728) (lf 8658067569) (lf 8658067569))) (node (node (lf 46731190509573) (lf 107214598209590) (lf 118759201636402) (lf 46731190509573)) (node (lf 103916399648923) (lf 864776897878818844) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870068535266164902) (lf 801717705861644300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 9002812825677532119052) (lf 3260711) (lf 3260711))) (node (node (lf 12550627467) (lf 138549404860500) (lf 8560172059089269456956) (lf 12550627467)) (node (lf 614467) (lf 7516880940) (lf 614467) (lf 614467)) (node (lf 16577896691) (lf 14497079352) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 801722101290909716) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 10939334672) (lf 891810587452260388) (lf 7158066364012550996100)) (node (lf 1368201) (lf 119852807864336) (lf 1062977069904658536) (lf 1368201)) (node (lf 51132995510293) (lf 102260219117626) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732019293) (lf 74770549080072) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944059559941) (lf 1135014318951071772) (lf 7748515307749944885286) (lf 15944059559941)) (node (lf 7852236851) (lf 83568521445400) (lf 7852236851) (lf 7852236851)) (node (lf 106994141370981130044981282) (lf 117653516222542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 1062968268442927112) (lf 3252619) (lf 3252619))) (node (node (lf 5838659591) (lf 107214866874426) (lf 9002956961756329164850) (lf 5838659591)) (node (lf 68723839311931) (lf 1134992876326748188) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255266859) (lf 846758100181942292) (lf 8255266859) (lf 8255266859)) (node (lf 3424565) (lf 7305793435686459179020) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 1135043458626453624) (lf 1044953873423073340) (lf 103914386186389)) (node (lf 1630279) (lf 837765193437495342) (lf 1630279) (lf 1630279)) (node (lf 8121131093) (lf 118760409915460) (lf 8121131093) (lf 8121131093)) (node (lf 3342685) (lf 1044916484390191124) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 882808885621522468) (lf 13221601413)) (node (lf 1053944578863022218) (lf 702645107706527768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116066455) (lf 9150566947541339553850) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 8560054936911655288840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745222795) (lf 117660831105068) (lf 118758664765482) (lf 11745222795)) (node (lf 1499191) (lf 9298122867041077215256) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 1117012562409111636) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 8707529812508821061644) (lf 3440913) (lf 3440913))) (node (node (lf 31338296188937) (lf 107215269527616) (lf 909834881834975288) (lf 31338296188937)) (node (lf 68723570745373) (lf 100063074762796) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429734148749317144620) (lf 14496292900) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408193) (lf 1098997065730392076) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 864776894657298448) (lf 972888583340376132) (lf 221199)) (node (lf 57729259986953) (lf 95665028448302) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130803) (lf 1044946171204460618) (lf 16712130803) (lf 16712130803)) (node (lf 3375473) (lf 882786896999645204) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7305658333200028598407) (lf 963859940656201752) (lf 1098986069003108388) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 963853888912719896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855819) (lf 963875879145603136) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 74772965163016) (lf 974943) (lf 974943))) (node (node (lf 10134659219) (lf 95668451000366) (lf 9002893906963499352106) (lf 10134659219)) (node (lf 8120639543) (lf 6862972507520915324956) (lf 8120639543) (lf 8120639543)) (node (lf 16443547845) (lf 765686709819359240) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 6936723446222775697420) (lf 3522845) (lf 3522845))) (node (node (lf 972861642219094152) (lf 138546787188803) (lf 118761349333048) (lf 972861642219094152)) (node (lf 1581247) (lf 1135012667535654956) (lf 1581247) (lf 1581247)) (node (lf 70926084186217) (lf 118758665084970) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 1044916484390027284) (lf 3293511) (lf 3293511))) (node (node (lf 2214830105) (lf 136347495268368) (lf 9003074065242245660740) (lf 2214830105)) (node (lf 13624713357) (lf 7084387493895012302902) (lf 13624713357) (lf 13624713357)) (node (lf 13872496543863466164280) (lf 1062977062656868447) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 3539321) (lf 8707809040083765051412) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 89620666875920) (lf 846770192460890148) (lf 1204357)) (node (lf 10773348923200854310916) (lf 105560632983568) (lf 9003056054142271029322) (lf 10773348923200854310916)) (node (lf 1089990970954113218) (lf 1116992771199762486) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 6936642379230459625480) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403029131) (lf 89620667285532) (lf 1099008059235991588) (lf 10403029131)) (node (lf 133602945163411) (lf 837753099212242968) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777825) (lf 7516880968) (lf 1777825) (lf 1777825)) (node (lf 8657969217) (lf 7748524298456525225992) (lf 8657969217) (lf 8657969217))) (node (node (lf 86321931657349) (lf 107214598438966) (lf 972880885550907442) (lf 86321931657349)) (node (lf 102816351084699) (lf 85767544700956) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 891789698409218060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 909804095509299212) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 117660831318102) (lf 972886383780216892) (lf 1286173)) (node (lf 1663171) (lf 1117010363385823276) (lf 1663171) (lf 1663171)) (node (lf 16577880275) (lf 129749620613176) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 7748434233061047418900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 10939432976) (lf 1062947375842476068) (lf 2483101701)) (node (lf 15570616456) (lf 119852807913488) (lf 1099008059235991644) (lf 15570616456)) (node (lf 47834326425623) (lf 1135009369000837178) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 909801896485879816) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9887652990688889487364) (lf 100066497314860) (lf 1098969576328888358) (lf 9887652990688889487364)) (node (lf 4094107685) (lf 1134990677303164952) (lf 4094107685) (lf 4094107685)) (node (lf 1876163) (lf 138546787287118) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211))) (node (node (lf 12282175639) (lf 1135014320964337722) (lf 9003056040948131495986) (lf 12282175639)) (node (lf 33539064438813) (lf 95662343831596) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726091) (lf 945837291984273428) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 8707745985290935238668) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638221) (lf 837753097467133968) (lf 1062952873400959036) (lf 103914654638221)) (node (lf 98531217821735768226848834) (lf 9150422825756193669166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104933028069) (lf 1098986069003329604) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228003) (lf 7305757411287486660628) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617319431) (lf 783715955561054232) (lf 118759872757796) (lf 2617319431)) (node (lf 59926403964965) (lf 702645109988229144) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108004270018969750) (lf 105558351347776) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606975676) (lf 6936777487219280986120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 18143082815497) (lf 10939662380) (lf 1098971775351849002) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258149) (lf 9298140915524447191126) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 801717702841630732) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345598984) (lf 10939383880) (lf 1044942872669356088) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 102259816349740) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980484331) (lf 134148203995172) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 8707908114877520871436) (lf 3522881) (lf 3522881))) (node (node (lf 778255) (lf 85769423388688) (lf 8560235113882099269700) (lf 778255)) (node (lf 1663051) (lf 95665028497454) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 115455097012306) (lf 16577880279) (lf 16577880279)) (node (lf 3482023) (lf 7748524305053594992660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 107212585173016) (lf 1062958370958917668) (lf 13745036271621)) (node (lf 16040452267) (lf 1134990677302935576) (lf 16040452267) (lf 16040452267)) (node (lf 137453652033690) (lf 1135012667535818816) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105591) (lf 7231970428395444469768) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 981880387217866798) (lf 9002902914162754109482) (lf 12013723795)) (node (lf 4362543129) (lf 9150368772665060474908) (lf 4362543129) (lf 4362543129)) (node (lf 7047274535) (lf 882780300131205128) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 765688906225369100) (lf 3473695) (lf 3473695))) (node (node (lf 1946378259) (lf 117660831105102) (lf 127557845188664) (lf 1946378259)) (node (lf 1581121) (lf 119852807815212) (lf 1581121) (lf 1581121)) (node (lf 1657395039200723052) (lf 97862910672946) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490121) (lf 6936723450620822208532) (lf 3490121) (lf 3490121))) (node (node (lf 4362346521) (lf 95663149137936) (lf 945864779573641286) (lf 4362346521)) (node (lf 1941645) (lf 864791189248278582) (lf 1941645) (lf 1941645)) (node (lf 136905775554777) (lf 5460866824533992112136) (lf 136905775554777) (lf 136905775554777)) (node (lf 3391869) (lf 1062968269248233492) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 95668450738192) (lf 118758664650788) (lf 1204359)) (node (lf 10847144912192639614982) (lf 5637734416) (lf 1098997070428012626) (lf 10847144912192639614982)) (node (lf 8929206034056095482002) (lf 864793387868880954) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 7748299118475156291592) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624270987) (lf 963859940924637212) (lf 846767993437749286) (lf 13624270987)) (node (lf 1089973376418857106) (lf 864774696171208728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843877) (lf 1117010363385823304) (lf 843877) (lf 843877)) (node (lf 2105593) (lf 9002902895471056437256) (lf 2105593) (lf 2105593))) (node (node (lf 83572884127876) (lf 102265520717882) (lf 972885283597484082) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 1134992876326420508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196222757368004680) (lf 76972190040076) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506477) (lf 1044912086343680012) (lf 3506477) (lf 3506477))) (node (node (lf 51131384569877) (lf 119859854573658) (lf 9002902924058358759484) (lf 51131384569877)) (node (lf 46734143692805) (lf 138546787516460) (lf 46734143692805) (lf 46734143692805)) (node (lf 16309182643) (lf 909830485197799484) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 9002812830075578630164) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 119857706909712) (lf 108856349229092) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 117655261069328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748167) (lf 102262098214970) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 1044909887320260616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537246859) (lf 107215269134380) (lf 801734198334734378) (lf 10537246859)) (node (lf 7852204069) (lf 83570400542744) (lf 7852204069) (lf 7852204069)) (node (lf 1892547) (lf 1135024762163740750) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 12282159239) (lf 105564055650368) (lf 909830483788398648) (lf 12282159239)) (node (lf 4362575901) (lf 95665028186156) (lf 4362575901) (lf 4362575901)) (node (lf 16846250187) (lf 1062930883168428052) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 8707754992490189996044) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228684) (lf 83568521052176) (lf 7453376426261984362564) (lf 846764701413228684)) (node (lf 98531217821735768159698950) (lf 95663149350958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355885498596) (lf 118760544133190) (lf 136355885498596) (lf 136355885498596)) (node (lf 3211625) (lf 846758099980615700) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 1098981670956531748) (lf 10134560903)) (node (lf 33538124849165) (lf 9297861658262689251352) (lf 33538124849165) (lf 33538124849165)) (node (lf 136903762043033) (lf 105560633049152) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056891) (lf 8560090965708674318344) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784716) (lf 136352529055788) (lf 8560136020396645777450) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 864776894657429532) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564549) (lf 1117012562409291866) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 891789696731217932) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 117660831105096) (lf 118760543928376) (lf 119307280507017)) (node (lf 1135012671898730652) (lf 1135009369000722476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7584211051) (lf 118758396649510) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 801722100888141844) (lf 3227973) (lf 3227973))) (node (node (lf 1319055) (lf 102258474057744) (lf 1044953873959944260) (lf 1319055)) (node (lf 12175328519691862294538) (lf 963865985285799982) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577650871) (lf 14496292956) (lf 16577650871) (lf 16577650871)) (node (lf 3277173) (lf 9002902902068126203924) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740205143287027277830) (lf 89620667007004) (lf 118761349333028) (lf 9740205143287027277830)) (node (lf 96218744414351) (lf 783709903683698712) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 9150566950839874437184) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 972880882732335112) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 1062942977796309034) (lf 14161436819)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 74773166784520) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 972870987395973132) (lf 3195173) (lf 3195173))) (node (node (lf 3959644171) (lf 136350381572174) (lf 129749620588600) (lf 3959644171)) (node (lf 11806492703664705601568) (lf 5637783596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986913395) (lf 1098976173398417458) (lf 7986913395) (lf 7986913395)) (node (lf 3260747) (lf 9002758786880050085908) (lf 3260747) (lf 3260747))) (node (node (lf 1319069) (lf 864791188308672528) (lf 1044953874094161990) (lf 1319069)) (node (lf 12322920488879339945998) (lf 9150449851752004452406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641238745) (lf 6936606350433440595976) (lf 136905641238745) (lf 136905641238745)) (node (lf 3506557) (lf 1098959680724238356) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p36184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45bc25584a9042e022401284cf096e12d48ba842d07660e843ad86a70ef216a478d809b258645a2974d2850eb54b0e1ef8465083916a61cd92c90a2216a427852b3a58645e42769153071641141038217259245ec26783b325661d6c35387b50b523c6c04d809922d2433c29892f08b53133c964917b042e13b48a983b325661d8c35a8705208a4ba401284b9096a4bbc867924b04be0acc8a185a9221d4bbe3b186b50e0a411427692b722a54b0e9619044a5d712dc25883c4a587151c10b92c90a2213c495f916925de085c04d8f1b007a0294867852b2582081c00e84cf096e12c427b924b0dfa1a9c3da84af071a4b0a10bd2c922f6085c9759044a5e312bc27b92ef845e428a976c5290a9d4bae25c84b705920acc7d5910f009203cc01752e58a5609742a752d783f605b210bc217208a00f478d92e525ae450a974c4ed208a01148a952e7858a45ea972d2c922f60b1482252e3818606b40d981eaa5c30c4c0f552918ebe0fbe3f187c6842f0fbc03090a3042e454c9489044a5af017c02e80131b1e4b5a96fc1b701854b5e06192d5836e06c40f5529180be017400f8013259245ec25c84b51b1e0b2416282b31f56450c887829f061a0c3c86781eb256e05840da92911e35085e10492c922f6133c25c84b309da41148bc821704ae1d9e13082b325ae433a1f7d045003e0154031915f0ece454c27691790dfa1a9c3da87150e120184851820909ea0e34964917b099e12e425a821f059e4b54867852b04ae12bc2c1910f05420bfc11f808f01263c6c1f791688ecf1c1435a87630dfa1a9c3b384f5071a4b248bd84cf096e12d41e583bd074e10d4213841b22dd4b5625984b900c6457c27a806121461bf4353870900aa082410e826b04994b2626784ef208a454c1c5804525924b5496ec7050d6a1d8c1d252d5a08a13bc8a98045099e492c96a904509d645e425c84b304c6095c1308f1b219e450c12792db861a443c1588fab25b301340dc80c2a59313bc9649152a5af093c8a1830d221d4b5682284ef22a601141c584cf25aa0ecc1d252d5a08a13ac8bc92c109de454c02284cf25a71d8c35a92d18e0a492a964c4b709620f2c1e8915f1cda018c1e252c5899e492a958d2b107514ae62ef814305c916a6186829e87670ecc8b480a50136433c78d85a904aa41122d4c3b322d24b4c3b186b50e0a133c96443b3a5a20e2c26784b1011200a400e92b90eb61d7c35386af0ef21ed43e392c522ee1394273904522f245ec10392c10a52154c1ee85a9095e0f141d9915ea58b12c496252d19b1e00fc02180391e363eac73692c7812e4ad295cc4b10052007495c917b09ce4b1a95cc38b099e0ea425a8029004a363c95684271f5645bc20e819125a2457c1e692b91cda4ad478d52b9879a4ae473652d38716133c04d8f1b007e0ea4968915f079645dc27392b122f54b4625892cf805200741e252c58052007496252cd8ef21fc43ad52cb8c6645d2964c09b1e3600fc05290cf0416085c82252c7a2ee4b161e592c3878a457a960c25704c6433c04c8f1aa57f13b48bc8529071e4114277917b099e12d40448029004a0fd478d826322ea18cc94b87c30d4e1de41ef846508ce10748b752b98322119400e8015010e02246c7816102b607ac04f809d22d2433c1c7820b0a624ae48a992bb099e13b48bc904504ba00f41ef8217257b1de43f886fca57700a400a83aca57314c41c783df0ef21a9c37e9045256f00fc105825509c6085a95ac01d002a02549578086a5670e2c1d092b1885a45d2957c16102b607aa956c4df008610cc1d452ab8b3a18a414f52a98bbe050c22a52a78ef21fc436152a58bea17ec34452a38256171c0ab92a18be24a7e37187b30fd94a7639988050fc9048e30e8476823b048c00b811ca537026406152998a4a15562fc86010d1115462aa84a10aa14a5e2948552a52b0264949c27304994a4608c928f804a030a940c0f101de07aa003c4f7000e147c94087088cbb096c810465b8cb619d432e52538426494a389d26103d51ae635c8712a51b1c443b7c7b10edd49be9378714a51719cc2bc8803251320143e752878fe21de2942c6a70ecd001e003800109ee0872941c76725031fc43de527f8fe21c5293ec02502411e5609c81ea8d631ac43ca527b89ea0eea93cc6ab0f7d1da63558768a4ef1c5c38d527587260eb2939c55324e31de4937c7f10f8549b634785788f0303cc09047178d6a1e02385c70b0fe61c5a935c7f10e111c663f18718a4d313dc28f526781ea0482368c7d70da1499609e8141005d498e09f813b005d498609a8133005d497e30e925d831211da92dc0c901c12a3e39f88050fe90dfe1b3837e8b8703cc14e40d9816603622dec5c3096a16f2542ca8f24b60bec1778a84a4b72a3c5ff82ed15512a3e17c82eb05ee2a3a92cc20f04fe092292bc331184549568a9842122dd494e0798595053949460ef81e3037d493e216842122e549361e583d11d31492e1038216a48f083c25e82950459490e9229243248e417c152911aa48b491415d82a3056e40e2924c67b0cea061c190524785520afc8155243a486491692282af058a40a2922d04d05564452921d03b22120acc8a5524180ca01a40f5523f826e05ba91ec04d024148ee91d923d006600dc75e523da476383c01e8df6a47700d401d80411bf1) (ReplayFast.packedGroup 6 0x42383c74b0e0d1b263a586c88d831d2c36046b38f621aca3d6c7b10f591b1e3d886c68fab1f5c3ea47898fae1e22393c7d70e4d1cbe3f4872e8f371fa43cd47758fd21dd23efc7f90fed1e8e3fc87a28e831fe43a0472d8ff21cb238ec7f90e391ede40287b68d6f201435b47a1900a1e823cbc8050f2d1e1640287848e7f201439f4733900a1cca3e6c7cd0fbd1eae3e687aa8e931f343a447a98fc61ea23bec7e30ef91b163f186c48df71fc437d46a58fe21a923c7c7f10f1d19ce40586729007203c33947dd900e19ca3ddc80d0ce51ee640486728f6f200c339458d8fba1632257c7b9095d1ed63db84ae8df71ed425746f98f7612ba0ecc6f903b11bde37b81d88deb1bec0ec46f18dea076235bc6f103b1004635b80108d671acc00846ad8d5a0042354c6a900211a963528010860b0da4182430986d20c22185c369061511ae247846a8877124421d4439892210e221ec49108790ff624983fc8803124c20043db871e0f6a1efc38f07bd0f661c783d888170e44205535584224d529a0c37126810eb61c983aca63b0dbc98e532b8cfe4caa991c37126454cc61cc9330a60714c498152bf8b3e4afa956c38b25594bae03192eaa557084c95546b586d21ad2353c38d0d4d4d7e2749274850b0dd4142424984220922126c2110499092e108824a87cf0e5c1f345c38426170a171c37305c50b9e1b982e685d30dcc17444178732105a192c37106490c7e1b8831e863b0dc418e422d841e08b2127c211049d496604e92588533084c14c429d84260a7220fc399083d10661cc841885c30dcc17042e586e60b92150c21305410a6e109829a853f084c14f4251842209421e4c39507910f161ca83c487830e541e043c3872a0f0a20ec39908390e1e1b78386a627084498946ab84261aaa95cc37325711b7e3f486de8de71bcc0ec535d835e07aa9adc043074d4d6625e85ba8e771cec3cfc7b30f3d1cde3f48736a6af01940f547e18ec61f829aac275013a09329a9c50b0a0618129a8c0d1019e00ba1d3c38b074d4d3e9a7842b084e3f329a7cfe90866474a9a6c61d0cad106e1cc841aa69707cc196934982f206929a3c42b23a94d16219842b23ad1bbe3ac86eea687060430b840308d54d0630f831ea6434c848328f65084a41a21d6c04b07594cfe1b9813705c11f9e3f487e6a67b31cc63c840318f94cee139824aa6733ffc8f4842924494cde33b867d0ca9106e2cf841aa3573f148d584292325106e07f841aa66b013494d432186e20c82999c1db03c205a2998c0f508394cbe83f842120cd4cb6150802f0486063c191532b8cf214cc32c53298a16141c3445327972e100c5cd5325873203d420d53238c3e0c82990d31f1ed210847b6531f885e10a4840531d8d3a0e1a98dc39908351f0627a80590a3e01f43e086bf8f621afa98cc3950a020f12944c5790e434a243905317819209c2191c37106454c560c381bea627150c052824ea623135428f530f8ad2159c26643a387160e8a986c20b011e08fa8ffd1ff23be0f3c8e151ff87a20f348ff530b87a213541d353098cfa19d4305530782721152982c03f26014c0e1058093047d4c0626d83a88ec71ec43b152ff83b607840b852fd89d6194c2dd46d98e961b6297dcea51d6a109c74652f9a5f210c42128ea8a5f33a942158eb4a5ef12cc25a862aa5eb04440d252f386de1a8c1028386a5e312443c28789100a1f5c365879d01be071c21e52ef8d3a196296ec56306da032413752cb8fee1fe43e852c98ac6152c2bb52c58d220df2961c7c70d321a22960c093047905ce0b984e109ba47ba0b9d06d09b241ba0b7c16f03ba05ca95fc0ff083d0b561b582d4878f0f1c3ae52b780720e9214bc02f24c60a5c17252b3805e060c0f552b1900a1c82374c7f90dd14a4e1008d8f827205c23f9d2890f091f1e30d861909991efe29d856a8ef3073c06f47678c3a196238ac5630af11c260269281005d1af609b820102e11ad630b818106111abe1b886290d111aae2cf80ff0539070e2c784cd0ba216fa0e0c1c103b6070a353c4fb00b60ef2306c6ff078f1fcc35e4217878e1c1435a8763042e45dc27491530716411402284e722f6133c958458381e612ae02681b902410f1e10b917709d2454c822804509ce45ec2729179099e12e4259924b04ae4b043b342178a22085c11b82171cda41142c184cf078e13b48bc860d24961c0435787c7095645a4964917b25964a5a306c4b90966095c9609293219d0f1e10b9045259245ec28884b9096a454c27883c70c1a0b2416282b31f56450c88780f3053e0a741868143219e4adc78d804d037204640b882010ab20d92306c2171cda454c1e88583095645a41c784cf25b90f1e10b8e6d22a60f4428892c909e2160c2559169071e45ec2678559078e0e948af875d09ea1aac3df851f0b5a18262d78c9a878f12dc258806d078d16a630686770c11160e01b9044895712ac1f49152895b0fbc38044aba5920e6c28883eb09e1112e3cb88050db50ece3198552842f4b248bd84b9096e12d42588d8f042e007401280892566129c25484ad0b02160c8b7910f0766454c276904522f24b042559169014a026c8678f1b007a4b1437e86a70e121c5411f822f05fe428c15082cf043e016c8af83c7089a112c17344ab842e0ecc95f915287674b248bd92b30b02)) (q (ReplayFast.packedGroup 6 0x3b420454d581ea047aa69c4ef07595346024811f299f007c04354cd89d20eb2a65c593266153262b18576a98f0d043f854c586d2184c3db54c3866a0d0460f54c18e661d32a5fc697274307e49d04413897a0f142098458a7d716749f554bd840604e424e867708ad52ee2e385e8a7db03349f654b9827205aaa5bc1930c5211daa5ac69f0c0d52ce34f94aca9634df41c054af82f2184c18454ad83fe127216bc5cd02620b5a9edc34f04764f6aa55c12b0b8e10eaa54c7410fb9529e3ea8672a94b138c1d354a38ac215da375c7d50dd51c2604c82110e11528617a81290b920b5a61ec6130c2230f2a4fc14308b152762e385eca93704a40958b4ca93303f407c81eaa92f012408d4c4d8c261844626549583ee0d0434882f706f9524e0e68150a9230dc40c381eaa91f061c19143e383120f8c23c540380f2500aa46c2210509510e0989442a72b08ec9ca548b8a4a08daa44c1b52501514ea299242a90f014408f54858616520e1bf87410e9d520604c947ea84350841d2547f8a720932a3ec187264551ee1758a06a8f316542df547783fe4c5297ac17b08fe4bd2a3ac1e326aa0c8aa39c617288d4ff63db93fc8ef307c436986ed0ef151c69ff80dea8df011c061546d83e2042403c93f902b14cee99d81a2a8c351840c68298a8d7015c10f546980f2055aa30c6ab28c20a6aa33c541049d519608481ef0349518e3088640a5570a7c955859f08ed51862ce8476a8bf0124043545d82760b82a2dc0c926ca2022a2cc29326a1515e00480baa8ab0a3435a544b8262512aa29c0f3053151460a18456a89f1f7c391544d8272115aa25c49106d2173414682d50e7a200aa03c1f5280d51261cc839708e9511e11d92dd285e0c2aa22c23b25b9510e2e682d4a8830f94a1fc19108f150f600f8118a87716c40888ffea6df4dbc0d154398d1e07c42a5943781664b129e4d3c90f0d1bd637a878ca86b05a403880e0a8674d8c0704c4f8c26184462754318dde069aa17c7410e4550b636f86f0a857015c27b92dea8531bbc31f5427809a030aa12c28b05c9508e3648764847f08fc02b81778d661c6a082c10502ed508628f941fa4f21d72340c6810cb1507602492e3005d506e36f87510701506628483c8a82f04dc0b65415831206faa09c1650239504625984c30b7d4e5e12682490a864e5a985d30b1011503e27385bea81b0dfc0d3940b8dda1d52a04c0cb01bd501e2b080cb25894f660bc93d8a80b060c0c2802ea7b30cec9ec54038252055aa00c59326494ffe36886f6a7fb1f3c2bb53fba5e60a229fcd3bf01c14fde27785bea7eb19dc33e8658a7e71a6c30f8658a7e31e141ff53ef8bae1a229f6c56507fd4fae2cc8688a7d3159413753e783fa4c529f2d2790dfd4f8e01f80baa7c3189c191538d868e4e329efc0c901bd4f763418284a7b705e49ecc61306154f5e29c824aa7ab13bc93a53d386fe19049e8c7df0e9d4f3e08b8115005d4f3611d830aa7971e2c3dd53c98f3610f26c7c45d1b1d4f1e03c80e0a78b040c0a853c387ae0ffa9e0c0b327754e7634b939ca77f1b7c36753bd8e0e1d929ddc0c90476037c9dcd2dd276f4ac436553b5840612729d9d26305cd4ec60668400a75f152c96253ad8c5211ea0bbc17703494eae098843ca75304dc17253a78ac24dea9d2c0cb08020f3c2bc53a381924e861bf937d01bd4e7e3558324a73b4e049cdd3710aed4e663d086e6a72f064c23c46ef8dde20029cac1810c2e0c2a9c9ceff04c643f2996c1a7265a037a9c8c13705cd1de63bc81a6a71f4df41bf538d8d220dfa9c5c18908f14e2628683c888db05ec240861108d94e1e3bb87fea70b12b42a953678c2620242b1823b0f9e4ac439f936704dd4e0e0c9862908f115ee08581a48aeb15ec3318574a70307cc9bfc69706fd4df63698754a6f7032c1ff53798da203829bbc7d50af14dd62b09373876210029b8c7570fb54dbe37486dca6db1b8c3aa536b876215e43f98400a6d30ec41ea5367839e0c2a9b2d2c101c14d8e3c286caa6c31594138534381c24b042bc533b81c64cb636886eaa62f1ac43b0446b8c2211aa985d2cb0c814c060f38170a5c7017402f81eaa5bf1acc37c52c983b21eea962c0df0aee4b0636a87daa56f032c070529581fe167c14f527b8026007c090480f8c7e1364320480d84264cb2405c04d25c50a5e1b982968f830f3c3e048098d1e4b221d9c4d9076503660f880d8900f123c9a1480580724c2a3fcc20f26751fde1b693168fe30d9c96247e987164c023f1c38b256d1f5e29892c08f670e3493d47b1808e4b7a3d2c21125290e061b3838084df0db4137423f841608fa120c20b048108f6105823c87c30e3c1f0475983f2496a1dbc38d076d0ef61c683bc85af0dac16b421f8412087a10ec2090439086e104821a84e30db4138426d86da09b21eec38f07b90c1e1b4830686fb0d9c1be437b86ce0dea1bcc36706f10e961c583a487430e2c1d043a987160ea2204c39108110ee61c683b887770e341dd43bf871a0efa202c391080910361c8840c880f0e44203446d891e11b21ffc49307fd1bd63ac86f48eaf1d643ab47478eb21d1a39ec7590e791cae3ac872a8dcb1d6437246d58eb21b520ecc7b303b11bb63d986ec8f171ecc3c547778f661e92369c7b30da51d2e3d987768dc71ecc37140118e96) (q (ReplayFast.packedGroup 6 0x47261e783d12391599e5c985ad1721599611082e6acc708849c85661821a2b9205ec5c90be102e605e80030171597601c965cacbf018c98c565d80f60f1e1e387e2acb71724b2cc5710be2595e3f387d2acab1f542b85653850215aa5afd65306820ca45af565396a60cd45b75651803a021ab27c5b10b5e2e82b26c0f70539592e03183c4ab2b56541d2429789920a5ab07c4212c1d547e2b1951ea80707d4a01536786724d9a9d1c1f9274550ee241943aac2b03ecb0a5541807a55029adc4d526b5592601f83a8ac8f136c94b550b86da542ab22c1f927bd579627195e4ac770974b1d561f827e587ab21c3432701590601b80eaaad70114ab554bd88ba52f2a57c33b295d4e360f9938ca82b07fca0a4d8f8406363a982c38b260920161c588048faf082c3eb563f84260844b1ec35d06ca061c19255d589aa5752b1dc08f0a5608f2b1cd281024158de0248165023d51462ef9450ac6b13f427f8688ac67172416a5631a42248ac233921aac5f47f48fa846723e158b615e82c11c8558ae25f84b70a4958a603583c2ac4f07840ee81ba8827007c09e8412ac4b14ec1f356238a0a0f12b10c06703d5587e11382e6ac3b047c0dd561b885a10cc7fd52898a564a22b0cd61905660ac47ef56199f2a0b248945617ac2e44dc1648f9aac2f0acc1589002ac2b0794b09d3eb053d21c60fb81528e7704c42e682eb051a10ec39d944290df21bc43884ccac2307cc0fc81f71361583e23395c509161ea43c9560d94ba0434594560bac1604440848aa2ac17294c0868b0aac13100c23f8feaac0f0a3416553a58ac2032c3aa87530da61e2c3ea93a501c158162a5868f0aed580e06585610801580610286a3093957fe04c824eabfb19e433f8654abf707f41c3535b87964d6a2ddc5950b7557e60dc9334abef1d6c1d255f5861a0d8aaf9d5772be31dbc38255ef83720472af6c147023d1aee93586baabd703ccaf4c04d023d579e04c824caa2f13aca8b55e5808a0e92af1c04f24e95786a0f83a0aa1f082c268950eabbf06e41b255dd85ee054c9b6837ca83f507c98855db871610b4a9f9291260957662d78cd2abaf009408c55a589d6194cad255d587a21f8aa94c3d12a51574e29c824eaa23135ca8855d1a7fe0382ae7c3f30ca9573637a83feab9750b40a8400f88ce0e3ca9d877f0e2e1ac437c800f0815572629c855aab8f00f492555c588ce556aae1c0f3053d570629c95bf89d6194c2ad5423a9ce508c3f447b98bd21f9c3dc43bb80b613ec1dd55bda59a1fa2addc5290f261ac43be876107be000c3f455b989de56de0289274aa7f0974a9f55b58986107aad9c0a50a860f9aad8c0f32b5f165414f55ad803a030a3f0c7e1075156ae186835cab530c341ad55a781e6047aad2c5950b814fa606693e8ab4703a42c092deab431a5c2b081f92b3f4ddc1c054a98c2e52a4a2a559d8d2e0dea9bbd3770ea5501e3b286c1280e5472acdc0f508314afe1cc92bea80f1d7493c87650d821d6c94284f52aee016428e940700f5566603183c2ab2f1a6ca5653d38d2218449e9538980da4e22acad41f0a39564ea4c931aab23016c10e553b812254eaac7c2551ca15636ac682b3056a383aac6ce13059238b2ac5c29f2b13130c12752d18d8e4b42ac3c30d262556162318eae8813102400583bcab070c3412755818c3a11caabfc27328fd03ae26b924a816f024405b408d872203ac04686a4aafb0bfc150557b89ee015c10e5579861a0a7aabac0912ae955de27a83cf00b20eeaabac52907b955ce295825d261955c627b946aaadf13d41e7851ea93f177ca4f5273812214a493983dcaadb0d5ca3b556b807a00dc7005569a62e0ea2ab3c37d2aae17b2ab2c4e70b2617fc2df5563887e0f02a06c1f32819556e076955aaac3138c022924aaabf138c02292d30751557628083c0aab7162c20555598a56154aaabc7570fdd55562f1851eaaa71a542f687ef0eae0e02aa7c04d2a9d5546259951aaa9f06e493346b98d721d92aa6d26b0439552e17a82fd17f155262808524aa8f1394292554580ae01f2aa1c0632a45533e00b94ceaa83098c925553f8a560ecaa9ec0932a77119c1ef454f87a20e92256c4ad0a9d54e61e7951caa6f120494b5535806e492a944c08f0dfa1c14380927f0d8e0fbc11e80b70a9e154c2b1868f25121fdaa99c0612a4554c638d952f8d8e539aa96c593263554ae2ff8524aa5300e43b2875d0d8249e403e82f52621549e17a82fd16895416125950504911bc639b86f0aa4b1e243ce55238092059404355218256527494fd29f02a5547ea6487210fed547602c807caa37130c2dd55198026007c08f55178ca61702a8ac29b053212f400f822caa27023c05b55118e0e492aa87c52b0df5543629883dc8c1b1834925550b892603340ec46a98ed21aa2a84c9b505e626e2a83c50d00da08b2a82c4bb003a08b2a05d40b0349540e04887050d8e02ea1dbc4f5076d540621f94ff80c60f22a7ec0930a620f7aa7dc091017553e62c985b8a9ef03fc2cf82a0a9eb01449af54f387de154aa78cc8105ea2ff2395c72b100553be1b8837529c953b65b682f116a153ae1b8837527ad53a62ca829aa9cf023c05d54e581320922a71c3cf09ea01641de54e1879613d498854df86ea0dbc14454dd887e4c92a6dc43f29b314041e454d78b16) (ReplayFast.packedGroup 6 0x39d41e6915aaf475e8c50c82fb13715e8e17b82f9138d5abea3d96af143151ee17c947aaf435d2422c579f8b920bcc92656c180b65b02a84c047010d27febcf950905fa0bd44ff579f9432271c1788a06af3b555c502579b8d2a1a4c50b578d89225e32b35c1ef021259aa901c3cd24051836306807c940b17c405e85c714095e661a396b2af2f2414179885aaf2b0f2cb0c57939ed600f47655791a2be45dc1e59152af1f1a1cb61c0f72d855e362e385ad298a1f94a5d578b8982131c2b557898d2a0df2bc3c0f502355b9e28c86932dcd5e161978b00af0716fc32a57819ee20ad481b573fae7e40d2b6fc59505395836b6f960caeff0acc7ce524d8d2a4932b6dca8d05e62a9aa78d6db29e101a6034975caefb317c65482fd156530662e385c918315dee07386a49d57477475583cd23f95de65428216aeef0d346425775a35e46341e88e7eaee714f4128577189d25c6abb7c50507815d962589764aedb008400e8013044e498c037576b94a60d3455556dfadbe04445635769ac4a0fe2603c12b0252301a14bd61f052d5d9e194833f06822c12605c2f918155d96259856aaec731646378bf927923192bb0c33f06822cc2b8fc4bf2e3d2ffe6308c7b18d64f245ff575f867e0d04597575d8d0e19fc33c9740aeb747a491a83cb240d5d6628c8eb32eaf48141e691e4aeab2fd48ff8bf6aea7025c04a81eaaea3013c061574f8d0e5cdcb7c92e0ae9b004c00a80d2ae9703ec1878298ae93019c1e251ff8b8e0ec48ff843cae8f14f41265745814207aaba1c67908ba1272ba0d329045938161e88e0492071f74481573f8b4617bab9ec5af2ddd5cee0bd81d8a73f52dc9cb939eae73595c2f757378a7a092ab89c2fb2e255cd602f8144920b218c17a8904ae670cfc97a573185da2d12b97c8c311821332b96c78b0ea95cae01083c4ae531724b8a5727897a130c2b5529f8252172494f572587320e54a4f88ce95bb0cfc1948adcae47063c12656f589065bd2b90c45b28a15c7e262856aae3b14cc2ad47dd841e084c17147a38f461f72b8dc4fd0a495c665748347173d3f6634685ab0bd938867e68fd9079a3882b8bc34d15bd4ace93092b2ae2b04c4b365713821a16bc94f5711844601bab87c2212d795c3622a845102820f12a93c399072a1142a76d52729d95c2e10983990b3e1332b84c85310aa1332b83c8dd11be1332b82c78b26e95c0e15a9030a0eb41d41e6906aa3e7032c9e44155821a16bc0aa4661ac2e29b40888a4e8be7164c2df45ef8be619842f751bf876247ea74ace9523e60f448df5701831206eab7fc32f0c265bf62d5863eadf7034c0f556d788ae5b5c22856f9813a0932304c60919595bde06693c982624f22b7ac63f0ddf1bbc0d256f38b5a16c45ec46f38e821bca183c613060d5ba63f387df0b5a5ba29e4c3b10b9a4f22b78c2f905f6299a31dc6670c755bbe11d828d21854a7e94f85ecaddb0c3412556eb891e52a2b4fc025003e034ab3dc14305d15986084810d164d585e0849660a9530daca545035ac2e5a7c81a9094ab1b5634b3d56e98c7a199c2f6565b8a32596ab73c5712cae17ca81ac2b5059240d2b72c6790d061812b71c355053d5b863b79590adbf051c084960ca7934f2420056dd8cc259b2b6dc2fd05e2306a225c44b02ad5b6634985190ae21d2c9b456598d265962b6bc13d08393fd67e68fd907963fd2b0ec025030a5872b6ac1292c655b4e23c8473031a4c6a39dc4030e754dbe084936eada34db443856cf8762171c21e569fac2e3dbab0cd6192d3d4dbe0f7936f02a547fe0e984009d5b47fc75656cd87a20f3c83056cb808a0ea2b64d28102895b1e2e482f50be15b16a168152ad8703ec0f546358c7218d48c056c189f60efab5fc19303161072b5ec14305cd1dce20087850ee55aee22d860aaa9b553437e474b8e961f62b5cd1e107964802904c3cd21e53ade75b91eb079a4822b5bc67f0cf20d5c32c56b5808a5ad2ac8c4fb2b215a4607d96908d771aecabd45a78b4e1beab5ad2d32bc9544e01e92d12a2502e601e92d101715ace0bd943128c55ac675791e1079a4802ac6d58d1c520ac473052bda57a0f7a0d5c111035306a40e281aa82b3010492541558be61fb43718159038e0552b57c2ef13fd5ab6b5682fb05de26d2b56ca0705da271ab55c2ef17f95aa6b5482fb05de2a32b54cc1b05da2b4ab53caa705f63202b52d1831ce60f448ac56a395960ec455f56a1856a3d72b4fd0791ece0ad4817470b812e1c2ab4ec185031e0d8ab4dc05f08b15a660c98324a54317249509402ad2f015cb2e567bab1a390aaecc69503ee59ea926c37d2aae17c275cc5ad2bb13ab6756924d1d153a7e74f8eb907963a4ab4ac19303120d8ab49c06b088e0f22b48c30f053d5a3e03c92faa897184ca25568d9fa2586c801568b8d1a16b42f656898b9204a496455ad802656b2b38d67116a20bac5b65679a07a59e47175687a12641dc1e5906c8e1706c4061421d8e1608723b7c7110ede1a9ab28c0152ca15a162e3967cad071174a2656819c860f3483c567f9c76419c1e69070acfb0ec49b4843d0f2e1dcab3dd4a129820df2b3cc3cd207d59de5c882fd16c9596e349965aaceb00d471956738626093ab38c2ef05f22d12b37d2311fea0ad4898566d876210f2b35c153039a068ab34d2810231)))) (q (q (ReplayFast.packedGroup 6 0x1e143d087d907fe58141eb8c6330260d5c62e8c1f100e11a41b487ba9b7b12f42924a4394860cf41948b589487495c5b24a3f949228fc17c85af293928c6aab837a94370ec450d48c1aff647b20b5c0bf018207fcb00849d2b2e19d433d869f07ee0fd41f6938b02d60e543a392611182018c9e7816c91830e5405f80c10e8e4984a5c8a3100ce4f3a3a3c4c12e5505ae33b867b0d1602fc06080a90e8e05ac4608a431b7a4bc69598b6106822df2959c33d0696318a6ded8352fb1290e05f80c1018a28c4c1d92609183083c460882f12ae24ec9c8833d019651ea0b5ca4302d6130425c85251d5905ae05f80c124c205ac518811526a20a22521d62b1d5928c605f880b02d51d1e33b944d0cf619e433a868b017e0304c1b98390e8d286e97893748e8f02a46de8747064e0cf41a583313062061c6154747810601c405f80c10152286c51881e1026e056c3a398312c7e498425b84c92c56170452193a12cde254c28c894e94875abcbc84a31817e202c0b64a1b8392074c9598a311486285c50d8a151432152c2b096d89487290c5248a4d0a964f2e2b097f694870be41be87510ea61e6c3ea96cf148628fc2a594a2946328b45188a111466171c28c82f924994ace0e480cb25664e3e9c780e2a567250449f92b29b7b01c4c1e8dbd03a64f2c0658b8116c62e24a638b86a79727944f689ef13d21464b424dbd9b7a0d9c9d089e513da27bc4f589e913e2124c2b093750c22171c9e5583d864e2d7c0c398309b7b2d9c5b58b6316d22dbc5b684910b8e0ec42b093750c2236f49e558398cee19d433c808301a6598c04180d303ce09d40b6854503720454a3a85bd0532490ac1bc0a9045e0a249c894a7307260f4062983728f560f6142983103d60844193926128f660ee41880cb12b160e60f081ad02d960de19381e304ea06f41918115053216f4922547ba74251ecc1b54a798c2315c5b08c5b18be318c62e8bf5092615842e3861106d6529cb025837a742289450e8a2913c6152c2b0939ab06b20c449e94bf12d160ce06594beb0634abc0de582f9182230c01754b9a97258a40b5582d896212ec2ad5819b03215e2c15c25b20b55cfe28c86932e7e60a6b2b8578b04f15848f94747842604cc09b8746b04b5dbc9c483c12c520f0c25d80672922608e1278284ad6707c41a780b32d65608629a855ab03f08bc0b45485865608ec34b8563303e09bc0e481cf2909607e39192b10e821d3418581c526fd60769f493ed30371e2c394539b8d2e4e6c1bd580f872a603ac0cd6570bd1594e29e9652afd3138cbf457d18a8e5f424e7c1f5139d605e30e8478ae1f1754b8756d585ea5b529d8c5652761104e2eb8412b02b1374aa058138c3a4e2ab5ec5df2d790f8e31283e2a8fb0d5ca3e5407879e501a944c25d2511573624995ccb0233c7c78a83cb1e255a6e031969ab01f141426657df84c64052870ced521c13bee77d826304ba406277dcefb04ae3b7277cc997133e100c4c54ed59daa3be280bd0932fbe3d5a76ac26504b6098476a4ef9a02e3b6c12b8ef8a02f098c80b580d81420c5c07d8194b01713f42b55809a0b63ca412a90deb00f13b41d6580582ae4db41bc58038a0a592ac00c4852fff1ea43af57fba44e10a48015393a7265fea9b8d3712f2d594e2839652affb412c790825521a9405e12e8265202d5f86bfe97e0a7274e4c80f825d1dc55ff612e82631c555fee87e8f4d04aa422abfcc5050ad55fde9b8937eae2b10b41d44e099c060f2c704520b87a20f349055371a6e25c52a86c0932a195fd6793905704aa436abf9c2531bf53aa621684211d511a1e3439592afe3096471552df80b64b7abf7d0811eda10ac84857ed89be4252bf5cfa31f66109c7d457e989b6135484951eb89ae137427191eaafcf41bc2f3903ca2e75f9c219842922e55f9e8ad842b22a15f963ad928707bd5f8e4b28969261d5f866fd82571bf12a261798a88afbf0954881558f9c16563c720539384ae4e4a140c2812e8d5f767b5814d20895f6e83690ed04a64642becd26102e15f5e12991b0a43b4784919842724395f561319384af4f167cbd357d380823862be8c4db02e55f3e72382571c5d5f36863825720795f2ebe58b0716c20cdc60f53778d2e4ddc9c057cbaf960d0c1968b54af972b841958b00af930bd45fb57c782f605e4618529f85ea4a7abe2cf2904c6416a870cf2b21c2095482e45ef8d2a17bc1c057c3a9321062be0c23b27d15efe28c8578af7b3fac2138fcead2f138cb4b57978d2e0e02b5ac4e32d692416bcb82fd12095eee0fb8150af733cd479ec3cd1e795c8e9b8937eaa270954a895341a6825c8c99157158d2e15da377c61302f21bbc32054c595ae0bc460e544b89d616ea401c68d0b5a512c24988030b8e124c346949d0fda1f943cf94c5183e5c545f7544b98422fdca258c668e7b124c39e4803984a2fec19a86130e791d1e14e84c924c11cf61b485c905de0a34401873d0e8e5edeb1981cd061117beaab85eeaf6b4a54a4f57b380b6087abc6c5192f1915ee241857aacfb01e428c85c7025659f2bd8c1dd09391ce6199833516251c9e3938738af5f5c9cbb285bea98f16b434681f905f2531cbd6d55729395eae22e816c939f07dc0f789cea6af3e8488482b1207501a6343806926ae08b2bd4c2fb153d5e9e07f841caf4b) (ReplayFast.packedGroup 6 0x1f0c2a6878d0ac201bc349855f08ba02a41fa82d503f2032c96294bf04c2290c2f7932085ab05ac24a83ed07ea0fdc0ff80c1017e118414496d9038e1d2c11788bf0f8615343c6856100de157c22e85ef067a1a4c1ba81ff05aa598c17085c50cfa1a0cb0a938b037a07ac1ae82750caa168c39b8a058a32606239bca21143e288c17c932108064e6c12b90cc85ab1a4cb57837b0ea21cdc3f38a050a3228845008a090b8e04c414682d4917f057c3a547c3818202fc0b5846105125b640ff8187037a0d5c19381c700de15341ba845d015207ac0628279297e1f0c170821328b11f0e34996af28f60dec28c979c8f1b153403786930abe05ac22e878d145a287451585c70a3216bc17c833d146217a23c6c1c700de153406080bf02d6118414496d903fe1d2c03882f903f202a4bcb87550da6038a3a5c8bf02d1071e037854d03fe030405f816b08c20a24b6c88df0abe117405481c70f1a1d2c41a895903f214643e1979f121a281e09b81688f870c9c19581bd030e24923a5c74b0ac21a4c28c85790fa61f643cd86d30f1647fc41e81f928111e363c6893c8e9720c4065833d3069071e1c983990d2601c40e3893d12ba256441893210ac2032c0fc983504c24b120e3c6930a321e340e38835107a15849b4874b0af11e364a4882d1282198e2e3951a838f146434981f901c61b3c36886d30fce1d4c3ec837f0af215d433682610bd20b1c7b7406f8a9a07fc06080bf02d6118414496d90abe02a4037895310921a5c0fc81c702d201c407186d10ea60dfc193832b037a061c49941c788c225ac22e8999026e24642e6951b130101be0b58461017e0304037815f117d01be2a6855f02d6118405481c700de2544423833d297e032c4bf41c78a9a157c06080bf02d6118414496d908ba02a45138c6103f20cf49bf87550eee071c06294be838f327c64c837503fe07aca4881b10312060c61a8ca508320fd44038403231610bc7dd406f8a9a07fc06080bf02d6118414496d911be157c1ba845d015201bc50c8c7518f6071c0f59491036206240c18c2918fe106401783f50806020c1988662838f31ec062827918d61584a8d8bff0b8a0b9a037c54d03fe05ac23082890abe0dd422e8697067a01bc52087c3036207ac0628279146615841d8937527921e1c3c68a070f361d5c173837f0b8a071c21e47c382d611742308a41147607fc06080bf2db2237c0de81890306291420c8a1b005d198e8c591a907a239f2037c1f906ea02fc06080a903fe4dfca5f8755018a1b4c0f580e3030601c40178223304a01ba2a6c1ff018202fc0b5846105125b6446f855f08ba02a43e1854d1952269c66c8c81149226a433181b1030e06240c18c5119be1064017832b1437100c04191a91cfa0f441fa918a8cc706f41938663198515363e181ff018202fc0b5846105125b6446f83f50a99237eb15823511b622fe5b192608fd70ec4201847d23ed1f0e2af816b08ba11840548c97147231cc19e86631965153606080bf02d6118414496d908ba17bc2a6471398be327451294c7195517be14481ff07da12542f7818930264e0c1ae81bc8bdf0dd420c84172932166c2cb827d0d1115362af80c1017e05ac23082892db211740ff85ef037a1fac2a68fcf23aa1c4c215925f0b7a4ce22a6c7eb04d602fc0ff88bf1f9610c48ed85bd0c5a194c99083ed23b247acc1291cd0a52153412b91c10f86439493582732b2242ba45fc197084610947ea85bd0c5a194c99083ed1fa647ac7e485290a9a119c3e587ad09111c4e1ba8fcf23aa3be421593390b7a194c99091e704ae43a410882750e251fae05f81ff117e237c213842926723fec2de84d50c5a194c99083ed1ffa60947f285290a9a1fac7ed48df917e02fc0ff8feb244210cc26a93390b7a18b4329932107da488cc12920f0a5215343f591f6917f02fc0ff842d085e10847f88fed0b7a1354316865326420fb47f798251fc214a42a68fd70fd71f2c1e587632bc917be05481b1030e06243f5933d184e0cc42f747eb8d2a16bc17c833d06f61d443f38a3f293a495c65d455f818202fc0b5846105125b641ba845d015207fc50d88bf037a07840c38189030610641fa88db0fd6157c4f68b6b172a2e3c5ad81f90d2a171c2d782f90652559a2afc6930abe2d845aa89e316ea2dcc2d782f9065207e4a4e955706f11fae5c88b6d264e2d7419485ef9f76469c217918a8abf14642af8b8b13d22d9c2d782f903f217ba2afc5190b8e157c3f548db846a05a22afc5190abe3f448f2842523ad1fae5b289e714860be40fc924c8abf1464349839f2c360e74a5d97fb0fd616f43ea862d2642492c2bc85750e02157ca7948bf864e06c40f58133026e04d40af982f11b62d8c93088bf103a237c45c81f90a325e7a5b1c20f2915236e46d88d724c1286e06281e3037a0c9c50d89ed16d62e143318b789437286c4f089e313de27a44f286970a3215849b54a1ba97e2db45b38b6116c6171c50d56d986ea04540ae816510165a1613c948b26a259beb158236a917130425c948aaa37032c50d54b989ce149425e940e8fdb28445078a17142a28642b085c72f3614642f487ed0f3e51363c591fea6e713aca8d855aa4af032c3318ca90f431a549d04663819607e49d080df0cc61a543658cd90f0a4dca234c4910196158406e86cb0da6)) (q (ReplayFast.packedGroup 6 0x614c128a45030628c459e802f010a05a25aeca1918d6032c5ff473b96ba32046688cd918a2337c39d8c1a96bb30645c085ed16ba1fbc63e875706f52e06bcd869517fa31e48f98c6896bb17b43f287ef0e7e1d5c1bd8bfd28aa309a5abc5192e72286a59ec211041e12e426582850b7e57f2522c0832e2128c61cb839307f1237e1ba811502ba045c0b28b631462237c1cb935103d606240c281af07ce186c32c4a3196c6045c08a83750ab25a140f58185035e28c4a5c85bf046e132411193ce9463195c33e966328a5237e1ba83f9072649d49a884ef03d606bc32d4713a7ba0ba2345c16b06ea01bc0ff849d0cee19e45188115022e1a2ca9381392d064c1c3a393510f2a52440c4818526624f3c261806d30451a2e0ff806f02d6565c24e868b0cee19e434f867511be291451881af022e0454b3182d506ba58fc9a894912c524984a208243014e106414283e907d608c475685bd294e1c4c59e939316f91c4e3898ca8967b2cf45b98c990a960be4bfe4b3da43a152c4f18b7b298e2dd2522c1ff25fe06fa46fc1ff00de05acacb849d0cf228c433a88df037e49440c28083045e0b549e782110509237e1ba81af25c64abc06782d511bd05ae0b58a43ac020a22033c067078529062b18a1a947f16bc899908d055646ca518d62702d9237eb1f93ce82d705ac401c2890f1b0d64979474b83f20dfa0b5c16b05111cde28c8563305252ea395cc63065230da331c1f90d2e157e9d2837e8a9b158c1388721143511a690b923508ce489a0b5c461092a16f41b7845d00de07fc1c3835302d606bc08a815d022e05940f580c508d212ec25984c307c65d2493a8525264a0a7c11b821900ca496411680d32752027c2e283f90a8e1532234c0c502ca04540d783530b7a5be4234854707e660b42ad83eb2e92551c25a8237264a0a7c10c8065045a11d49d485c50a9b153440196f30cc65d6c39587370c2211f42af8bcb038e2f5239bcbe5179a071c5ee472b97ce11f45ec454d8b7a1cdc2b282710e521e2c2a6874b0e564dd43c68cdc8a9b159413887290f164ec446f868d0fd631342a648df989e15343478ca90762336239bc5bd0e6e30f446f8b871462330a46fc68d0fd6157c64647eb8ac615dc39082708e6f16f43a58cc7198a146439b4469adf203140b28117022a16f423483d7013e0f9c06992ab00ce019499f87eb1006237c5c48cc71886304cb9e8cb691bf15949f6981d0f0a1f3c46f8a3f14361caa51fcc5504762e8250dc6932f7d237e5be823b186d200e5f58bed17922f4c0e38be28fd74cfc3f588df143615841ff87870f0a1e6c3e7960516662cdc40197291679286e5d28baf17a22ce414682ef0a96444a46fc8df14362e1c518d3671881286e2b18a1b0a964d9c6168bf10b5a0bbcb734a1b8d1e2dc45c0978d16ad237e2b1868f27da1e143e78579117f144411b480396f62e5c9e48b508fd71fac5ce8be9198631443f6c23b30391fae3f587ed170a32cc6078c3f0b565bba3f6c36d18321a34249856527da1e1c3c4879b0ce6184c6198bf32e5231223f5cbc5179e2f7cb798ba707620bbc8b347c38aca4fb4c0d827088d303140b285bd07f253d493a84b1099e12d4ba49325053e08dc23a821900ca08b49d485c508d21d2c33187c3191a3134654868d0a99198e3318bc68f87158c13892b10f9e20244f187c316e1198e5df85ad1782198c5e147c38d1e547c2a6854b0c262d523a5ccab195a30dc5e48ca719221a4c3a544698b7a11a4395878d17da31546638ba119aa3374670823b08060ec4878478d8d26146439b81c717c6312c66b874b8c2e153239bcb8918862f4c65b823b0b5e4412395c5bd18a6338c6628beb173e336c75c823b076243da234c469189a157c6688cd919be16c4331455f8d1a157c65d8cb3198216ac331c47d080648922afc54d17ae2f943f58bde8a9b124c1b685650e5609c2234c4690a9a14642d69239220a42547ac803d251260522a6cb91172e4c9c5c385b1237d11a62a5958f202e5ff41e7920d057e41da0b5c06f05aa07fc0dd9695030a060c9998083010a00bc26384b907ce49d40b542d5872e0e4c26284b702d7156c1fc406f83fe030405f816b08c21174037836f0d460a1c1c3835306b206e40d882d5097e131401184c92e3e512431580d30d1207ac09b85e085ab22fc3a581eb0106034a0e3c5610d2614642bc87d30fb21e6ca26406f82d6117423080bf018207fc14496d911be1534037982505aa071c5098a0f142a284428c83b10fda3f742189204838f0b540ff80c1017e05ac23082892db2071c45f806f0a9a237c2af80a908d2061ca4881bd018a0d5c2de866318ae319463685190b5e152c1fb92388cc71cdc038874a88d307fc0b5845d05120dd42af854d00de071c06080bf08c25b6445f82d50d2602a4331966304420b843a585c50cee1a0c038961507ee06f40f5835d018a4cdc06e85a30d9e1f9c2f4851918b2316c2348c568e6f1a4c2b080dd0da61f642bc96050a32318a331c0a90e6e1e341778bf50cc62fea3c6c2ef17ed1cde349873718ae319c6108bf70a320a3405e929d28851cde249856101965d8c39b8bef184a4f2460f47378d2616bc40183310e6e1464b9c85788e6f318c5fa85c929520fb4c098c5c8bdf52c406f42d583fe030405f816b08c20a24b6c81c7117e) (q (ReplayFast.packedGroup 6 0x5942b42c0a50a860932b2dcc43083958fe25e84b50a49586e27785c0ac2b585415882c3223558567e282ab1f3d575e06581f306ce124cbcb95a10eaa5cec3a987d50eaa1e2c369869703f2528c2b080cb09a20ffc06f8529016602ac2a99271a4e2336a9c7c1f9068602cc9c746f182521bc4b6a556d869a16b43225567865a4e02aabc2f52cb549be12d855324de4c0a91cc6a124715536bda92b8aa5312cc26185c0a70b4e149254739aece1ce457f551f885a5922a8dd0af249553ce1469108a9874fac15054bb8286177c11082e8a6bb4a0408f812102ba4d72a58c30f054152a62108cdea94f51f419086230b815276a788ad299bf138cb2440e38092337a06ec0dd0392038a5dec6930ea21d4c3f387d5177a17c2a27c61f0d3655b41ab83f70cb150ce0fc8ac9819650ccb014a59958a29b41438a7f137e513c52c80b303e24bcc9e093df152e1b4c1aa87d910122b22977c61f25dd513ea278ac4a91712c425e85c0a89f1e34564944f158e1a840fe838706a629b454b828726ce29faa27ca6d0f1a2b241a585ad0d1a0a1c4df8ac514fe513c54b947b86a64bcaa27c54b0c2608ec31e944f25b951a619a8732a8cf1a84afd47678312604c3b383f1037d51661249455813a5d12a26c5d50c154f060f893c0a2e745ccbf5541b83ee506aa21c5210a461332a1bd6c903d53c0e77482531e0550c61328ed8a853312c89182b11fa9502627184d722ad4f9626a97eca7bb454c8b784291f554f6625d84b30a4905ae108816aa75b16b416550ed8baa0b9279bc5d527213bee77d90ed20da095479b5399a4fe1bf4c0a44ad89ba12b4c0a536d8aca5bda9b5c20b011e1a9296fc20925bd4da6272855a8fe31a4417c87f10ea25ba43a753618b02102a7cbd3611f3e109c7cb5361886610a48975345811e08769a284a1093e087411e5345a4961f9437e84a524fe08f299ec4d72c824f94ab747e5aa9a492a399c2ef051a172430987330fca5a2a993c20302d91cce399873f2f6d15ce31e86690ae54c5e0ff81bca55711fc97a9399100d4a860649470a53b0d54991520f86ea15a434441918322483a944d4310c7d497631f93d12f11495e2c8859324b949360c98629064148e61008386900320043ab837ea44f120ca14857aa44b13bc93a80190999485e6da94d31a05462e1cb84eb2315483e0c6802ea4130bd4950520383264eb2310c6210c4a13328ffc493091e32c28f9c0190056046a8f3c0152bad000e249848f00054766a6e84bd2a01475e2168ddea39b3d648e0c19d237f1dfc8d3c7ab090d462e29b84cca20b00fc7ac92cd074943c6249848f012614c41f050eb9fa638d47f250e9a9ba376a872c707302942be295938480071dac942877d0eb60f6c00183a49eb3124c2478f588b4b169437d4fe5891e3f92840c48f092216042025075877e13ec1188d589fdb007c98d4fe1891e124421385811fc21fa27f2c63309093f8698b84049fa7124c247852907b10ede2498491076d3f2615e8d989eb302441ed4f0b833a121a725c48f092203a42034e3f87b638d694387a699bf03d40174cdd80b20ee266dc52907bd01ee019807a99b313dc02b875b2a5249aca3547c3819a1f0a66bc3730baa1a22636c06d18d933162e98604998349041164c4b98960b241598f92994b0f449044c9fa1c643ac1e78e4a98ff3cc479d83cb1e9531f677282b31e15316e62d96cd20e931b628683c498b738fc71983cb1c69314e5be85ad16f5313618a946698973d9415a902c98934fac14d46098c1216c42d68c989887166c2cb8688987f108c8324c3d884e4202616c42d08663db2547c68d0c264f64547863e985316442c78688984f07e434a97ad0701309630f8324984307e460cc34506fd304e0f89436981f07e4195837e97ff03349b04bfb8cda17c25fbc6e90e9e0de22e7c5d10b9e13325f9c38103a61d4436f8bd297e307e4178941b28052fbe2b187f697bb07e45ee4be7acae286a5f2d16f22f6109c8a94be383f2032c34b856126852f76a5880e097a707d4a344bcfa6da5e5a5e6c6990ca92ef63368578974b3af415a8ed697135a848094081889a01ac1e4407f8ba6115a000c081000201fa027c04f26bd2e1e1e0976f170314243444b5dac6a1492345c4b309861a2a395d4c30e552cf62b0856317792916276927491bf478c9018eb091835e948b3473ba4be1874a0086548e271a7c230849c822f045c08a837526a207ac0c293ce8d17186cbc142d591824d14b46416b841e0a12037c16b050e1a2c22e846102d60dd403781ff0e260b5439d811502ba045c0b28b6326a207ac0c29825148a00ba39dc1c10376061c1ae47138d16125422e846102d601bc0ff956d11be07040dd962703c606240c281830832609459e854707e6155c2ac86530c96093c5c4981f050a1a0c2d0981f050a15743898a4516ba5f8c19388db02d2021481a961907961cec4d489a7005d1ceebf3873b05f25aaa39dc73b05923e8a5aeca4508320c9c5ae86930aee1f4c3ec879b0f162e049cd8b8697130a64b0a86832cc52e1e46d8169010a5cfc49e893b005d2e0617c82ef02d208bc14286832cc65d545fd4b5d970205a411782850d06598c5ae96af03f25fda5c0d39b18c231d46358c7b18fe100c1d8915c967b05ac03781ff0d16118422e84952ada237cb1381bb03c6) (ReplayFast.packedGroup 6 0xb425b801b02420c042e097e312b90c0600d802d02420c041eed7e311950c06180821500520e4c1cb865328de0fe21dad10f056645ea180c301076a0e648d28393231a00b400d81211f7a10a446543b5873246941c9918d032e46b4210894486030c0415b96b50726454a1c4c39922dd0c0601484c5072e0e6483d907f0602407c127920319b2234a180c39520e20e6483f839720f60e4c83384c9005a0e2410580930a621c5c38d930305fe0a7c818830120ae39141da932f210d0ed607683a30eb64a1c3c786a507ba0ed4a6b4e458726419c10a8029007e010c7718f6b037251ba38bc39720f614c4049839920fe1c5c1ef8cd988ce421a388c2350429102e01e9344842b13240168393072a0854756823108160b3c388915f21660b4414e91248e23102c1678393072a08547568231099200b438883cd22a642c4168829d223d1c461c98395042a3ab420582cf046213240168e6d1c8a0b4414e8e5c8817102c1ca8393042a3ab4118962b005213141cb839919b25ac474583cd239e474c85897b323ba1c44233871729fa439c126824f04ee4da4901861f0d32335c4894e8b872a08541c9840b1d5a59fc11883991d163a8c72297fb09c63a6266cc40b07260e5410a8ead2cfe08c41cc84dd19b23a2c7518e452ff63a66bd987110ec60ea42108eaa99b300a41c983cd22a642c4bd9926b0dfa605415e82b71e623f3496c918c88170e4c1ca82151d5a59fc1188e99238642cc2718cd924020e541cb91f10a520e4c8e18039073247d48fe962f084256ec1d4875b24d64a1ca3583df094e00342054cd9872a42cc1cc91f50726470c1cb91f107ee47f479d84212c921d6c935928728d61294a9d48c399b2575210ac02d004600a41c9801b072a230c8e18e8b20ce00dcc17821522a63f8c17b82f90f82477c1c982312fe6454a461c395118641c4c0d97fb208a3f8c17b97f305f208c4bec90889fc731f452148c3aff6606c7f188c312d2290c63e822112b20cf441897f330661584131939a9fc71324016801b072a0a747f191252426607caf6951cb03f1b043b295e4a4270e648968f99085225727f1c909072e0e64158828d2f5a484c7f18fe908ce3fca909c909051a5eb415983970732607c909921f08ce48b2c0fc909051a2484264802d053a607ac11c69f2769607e264802d096e006c2e0947d0241606e71d8e6d07323a8c264802d072a0a9472e829d053e527c17f981992be5eb4201895caff700e40228e3aafe70bdc17582f910ce242479b896aafdb136c3f157eb8ac226021e3c3c700f95fa633e86750c0d5f9e23394fcaf6713ecbd946b98fc61ae4ac857e387260e649a7d34f23c63fe4214921eafb313543e057bf9236527c4cd57b782725eda96fc52925bd5ede1ca839908ba114abdac8732406217abd6c397073224849018960af3b2094a4f883cad8f1e340614be7908a20c428c88350ac20e541cc91c7076220f4a4f94bd104a20c428c8693102a2f9cb6351c787260e541cc9205238e10848fc5689935a24dc4c189a5135e21f448d85610d260da40c084930196185c819c1f52d1131f6143882c92a737fcbf98df8929f424481982a9208d252663e8f5492830e5c1cc9580927b2274bce8894911f04442d896f490c746a48da8421231d0b56264802d096e0e4c00d8399024216fc16a482d905a223c4a0894f127a01e44318203072a52f43898949038e254abd2c2030e25223e416894f12821584065888f01c21b2c369893d0f0a1f649ba8a1b1292254ca93c5d308b6549a447c1f103ea223c0378862af3f119c753521983be0a128eac3930732437287fc39307323f6c8ea842b1f9d3f6e1ca839921fe0f2c8fb84291fb543fe91084291ff5437690c91dd084e48b232ec65d236e437412b90588cbb43fc32e908ea1ff094c13090feaf3b214401183930036206404380791d4a5e6c74684291c455e6e21284211c313a961c983991c3e3a942178e88af1317fca07574583125122ae5c393072a479474691c5879e47124a2c89d128a5e240fa8838928b5d140ba8187124e0da40c48987091e25140e0810300de21b44b9895d2ec620e406580792b955e362b08972af074edc9f452c58a8e4b124a2d74510724bcc4a297832ec65e26037886caf0705d40fc8187124e0da4bb38189130e123c0549470aecf032c4b95763872a0e64094812b2eab243ca4f8984ae8b00b400d81ff037a01bc08f573fab5e4a5407d81228b37166c20b573d83f65242b0ad06f22b60af47ea42af855e0b14b0a42afae7a3dcc1578f5eae7b0ab41639038acb71a24237965aae7704dcb9cc2e72e5714242ef94fea853028c1f34c4b989650a2b94c5330a6a1a22b7dd7532df54b4e27192d2ae3f3fe47b582b31f315b9e15f82b723654eaeb30811114b5173634c860a88971734095844b27553d3e7a782ed2dcd5c46833907f08523daab7bc13d2db15bce2c9841ca3d71a0c33c860aa0db47acbf4906d09a241aab77c5b50b6e1332969c04525a60e9ab74c6a128995b9e1758aa697530bb45d44f4f951a0bdc5fe4f459e8a109c7a756d98ba61152b66c0430749565626a84f72b292a8e52c8aa288bf04e42e9845f08a95b2697495e4acf7177cb3d541f87a2507caea5429a85241baa98d5312ae55abe1008a06ad5709acac856a18a1a4ae4116568d82ce))))) (q (q (q (ReplayFast.packedGroup 6 0x480c4c3848f12d621244c589a112b910361b3836d08191e8e1cb92148bdb172417985ec8e8b51e432b437d872a0e64495949f12010d861b083950732216c037949f06fa21b4399ceb312b90df61b083950732216ca4f806f2e8a21243a28023097e006c1be8c7d045a021cb37437d8c260ddc197890506fa07e40fb881486fb16ac346837d24ba1d4423e87e712663f621b0c733099212dc3d185b9113a1d1442485ab10f220b417f8393065e0e644408361235522063a28879105a0cbc4248733113a16ac26484b70f4616e417f802d0036046c1b08393072a46cc8cf919302ca3a1c1e6889490f31ccc1bb8c7d110a1d14440936711511d1639987a3072a0e644578745293e216e03790328e8b1e8c39988af2e8a0bfc037968910991cce42487a30e66216c3a286931359216e1cb83990c1e185c23989a48e8b1e8c39989830f461ccc4d687a30e66213424988490f461ccc89283690ac21eec3c5817903e2032c964912d10fa5edc4cd937512e11cce1b48849072a0e5c1cc86130d1a1ccc2408483130e25ac41c898b289211cc0f0867d12e65d9cbc6845909261eec4c2878b26ea2572399c33b1092065c17f84c9005a006c42d874510da048414f8733121e080c7518a068e8b216c19d88490d1a05e4465874511e631f472e88388e8b5d8c0f7817927b61d14a85897290b7132425b87a30b7221242d58197005a0e4c00d8399100f048499c47a392820da44248981091e185c4cc87a312d625744d4898a8f4726044cc884906d2185c5f3818108fe216c43c8617091e0da44b4895f0d2615842e387a3100d21e64c08be708fe58ac0cb84c9096e16fc43c485b88fe58ac0cb848f109200b41c9801b072a0e64a4f97b710b6046c0858e8f1fb63f3a5f3c999109258ac5f3903300de22744548895114214641d891c6a067008c00d846324212f9e1b489810c2e2664b158181091e21241ca8399293e5edc42d8e8f17ce3ace42488391316243c753c6931d2b14649044e8f92d220c448486930ac2032c8194be78046006c043836917ce032c0fa8079135e245c09482f5285a500a4d7c393072a0e6428c97591d1e1084753485b891e212443b885b10ce26a634989a18ac214649454999933220d64248899106a01bcacb846310d625644be84350d26146490491a493332604424802307260e541cb839912e611fc4be962b12b21464bac963123ca548c7ed499383ee5e5a4c6c40312ed25ae4248395073225aa4c0c849133e1a4c4c3839507322104b15896112f214648e383b11326527cbdb8913241221ca4b5c5c70b925d52499c3950732171c2e490b492333ccc7a384271ea922ae941956e9093263426484b712d658ac48c85b9135e21244d097451156120c43cc02d0726006c1ca83992eb6475487f811b02ca4becae583d1079a471a424c919135e132425b85b92c5625ac4c6802307260e541cc847d1302266443c975b23aa43fca91968f109124664b58941134226044cc89412c5625ac4d497eb0046006c1ca83991266021c48c949f1d2924ce43c896b00460e4c00d83951092021c03c89331d373a3474d83cb1d6524ce42481f5019604a41b589411342123c4c6847f1156513c49981812b9a1adc23386db278a3a924ccc98d072a0e64bdb89990762100c8fb847f00de22aa90dc90900f22092909c35526394846043821491d70da41b688eaa403032c44c51f1924201e441447378d261cda40cc1ef03ea2062892c3950732171c89251df9eba3e041598f8c87bb0d4c1ee50bfa17e0acc8804ea19212146448b485b899212dc26284bf072a0e642e385c910de527c42d40db8d96036a74bc491091e264a74ac393072a0e6474a8ea10762477c74b920100f221148f88848a4030e4c1ca839910f221dc8f8c5192eb2119c8fc4e97872a0e6474d84671d2d477e420899f10e659f44d04ea1899212dc2628393097e0e541cc886f133220f44cb899300f21464bcf97589d2b132425b84c5097e0e5c74a83b110de266441e899700f214647504e9587260e541cb8e94a39f01e406581f502565b3c9bc879ca3870e5c1cc97b4a35b0cec9a451a5872a0e64486949f12ed45be1ca83992f3944b61ca8399025604a4bdf51258b925efa873c31d063e076c33a8386a16b264ca4f8912a1671a7c24e50b1adc64c72843c1f30d2e5e6283dc1e102d93fa61d893b09fc71a5c2bc4f459e6e05c4119860a9e77502c3a54eaba09a435c12a8f229d4708bc99f4e999256480c4c94e8b8c221a4431f4e5d81665032722c26320ad1c6e02284e30e3533667a28f30928b098c78d471baad2571238bc5d505c51c4693597b2881b31f447943dd830e0c721cfd197079646ba1cec2150036008c04343898922123c206430187260e5c1cc83dd0602473c8e9906708ce1c441cc839323a6006c0118215010e108c21291e31f9a49541c482a5223d0e2610a84b728f2494c1178f3686030c0410a83dd07260e541cc8717265e1084216842f073a0e7c8fa921f1fd20e2492583cb0dfa486c9358233216a016c27d821f059e0b44929912c8e2f0e6438b955f20fd1c5e1808215072a0e5c38b91f1079608d4908471787ba119c388c3970732261ca24847303b619d424e43dd86020e4c1ca91dd23fa0f2c388922a86030c04acb84c9096e1704016801b00de047c1ee43018992) (ReplayFast.packedGroup 6 0x231c1a1889888f7052c16a97a510291036206882d04021c4c16a440d8296132425b84c5097e5c240a58877105a205463e8859081a217c9e0936710a21e3443e440d829621dc41682d5102a31f442c80c90ac61a8431787a310fa50e4428437d8296219c128d7a505a9053e23082148297103416a8029098a0e5c1cc814f18fa0bc4128814b24360884373871703c2079c145824f050a19fc23d91f118fa07dc1be88450d2e2074195884129061ad21becc7d03ee0d9c01680230052006c03c895912d2212424980cb0d2e07643aa8c0f305d094663e81f706ce0e541cc82510e8a45bc403837d234a527c35b480798fa24ac4888977132e1a5c9d28c0f2e491d161288c7d0e8a20a449283b1286624ba3a2cc7d03ee0d9c3a2890d104a1ade06586b701c11d1616a84c9005a0884403425198fa07dc1b3839507322484484883112b2527c24980cb12be2124426414f881a0e541cc88eb0e8a527c0a78251124220c4476895f109207d40648491109b04acae84835afc2563a410c759276e1fda128c14f05aa1d142ea8373081a008c00d8147010e0854264802d07260e5414f82e50e2e0bdc0ee81e7046220b462d86a1057a0a941c3935d1c25053e0a7882100f223b20a7c8350046006c0a38087029e01e4014840d098a0944414884d0476207242dc67f0cad21361188393072a329464f47b987a243ca0a7c8350432052c0a7839507321d14a4f840d11d62484418895f0192124442481d90e5200b4011802900361ee41364849830205e44b09745112920d616a8745081a13240168807853e1c5a3dcc23b305d1d1620682f7105a0bb40118029098a094400d8147010e240490d882511ce1d1444380c3117208ec0598dfa8e8b12dc262878d123622e42ad89170476152c72846b783ee0b5436595271222124409586b7030205e44899745110d103617b882d081a4bca373c5d505cd103641682d50d421e8c3a2889d07320e5c901839518fa20b431782d50d421e8c3a287b9293e3a5c00d8029028e00b408c832703de0424061880702f6103489688ff11c621341b680c901661adc37381a2900f00a4262824d096e210446980b31d7a3afc12b855b1d9d10360f7817b090251943739763081a20e4bb386b68f730bb448747a386a657ea3a2c02d028e006c08d862f07320e5c90184c9096e0e542e08745293e04343d188af114a22842d884031fe11e8e016801b0236132425b85c1073250ec4d2960913351d1617684c9005a0a7431784b70b82051c00d811b1236221c2d8810b1f3e0a947b9462f905a0d5434e8c7d0c3e00a4262838703b6093419144698b5e0be461343fb8402484a1e3c039078d0d861aa828885ab0fec1b0802d004612dc00d82d52f6e18bc436885f238611a408d88512c5611fc04388671fb6572a317c2d52f6e0fec1b08849005a008c25b80290726006c1cb862f106224844ac81f508d225a4061982f0ac2032c399869307f202cc962462f85aa5edc011801b010e18bc1ca8399293e0fec4a08849005a12dcb158eb30e8a11a408d873302161e8c4cf884508fe01e471147a387260e5428c975908423f423a2c361109224bc3a288288c5f0b54bdb83fb06c22124011801b2c56021c317944f124e2484497882910be1d1603c89ae8c5f0b54bdb80230036021cb1583950732527c1b08849005a0e4c08d87330c5e21b48e1887710ce11fcbac4733805a006c08d893c8c5f0d843998393072a0e64752810b1fae3f2c7f583cd08fe5eb2234c61f0d360d5c3a2947c85ab0b5423483fb128221241cc895912e620d44bc897d2c5611fc28c922088d30b541fd894112e626344bc42d587f62504424846920663be4b15862f00de0b540e3898485ab212428c82d48c5f0d84c0c446988d20d8401680230052006c1cc903312ba5eb4418806f01862254c17847f01663d1a234c3fb06c22124014801b08d20ec44c2896b1256233c41e944f2c56265c45080c30a3211fc0598f5088d30e541cc91f508c60e641ca91f707f62504424806f2c5647e428c898b133e11fc45443fb86c221241ca8397073221e444083fb126e480c4d284691336100c4d6962b12e214641d891f888d30fec1cc839706c224dc90189a508d222bc0bd8881092621e44248395293e5edc48d887d06d604a417a81ef02165b14065884c88d30fec42483950732216c037949f10fa26b448d884d0d263a544b843fb90f20d8423484830f460fec2348879090618bc440836110920e541cc88a5133e216c0378561293e470c48995572f590fee308887908fa23cc1fd462f88d221e423e862f090621242d5868d1102124c26484b70b720d84b1597ad0f4624cc4cf85610a3237c43dc47a3872e0e649019745111511a643c88490b5623cc1fd8611099212dc2dc836107260e54bd6962b2eb50fee40384c9096e16e443c88490b5637ac3d18881120a0fec346849306c20e541cb83990c7e1fd43db85c70b920df490189332066527c4248397073258ac750846892d70e5c1cc8e98900f21e442485ab10f2132425b85b9005a0e4c00d839900de201a482c395240d23ce193834125e620b2442c1cd08d522064ac8879099212dc2dc836110920e5c1cc897d2c56260c49285190b56480c234897890f325cc4c88399072e0d844939203130e1844424868d081a0e641cb8361124e)) (q (ReplayFast.packedGroup 6 0xc7c41b88071036231446b972f119a207c4294837912e205c453884f1126227c40fc3b100f250ca403c4cb00564c6c25c801924ea1d1c40f8837100e255c41783dd12c920de41d897507ba265240fc81310ea0f7443448078422207c419897b016601e4bf08806903f0ec440f8843106e1584990810b273a098c763481f816601e4701431f8032009c0618747105624fc45e888d10c224ec4a380b300f20ec470141ed864e0c7c0f688bd111a0cdc48e41ed908a21fc19688ba82d71a7c00c8027018612e493a8747099600ac01084c7105a4c6c24e982303da076c0ef881f010e05ac2ae867f08ee0f9c1fc8547107259fc41e88412fee0adc9b8484586560d0c4444841a3e6132c015931b114e262443a89950c86267241ed1f3099600ac98d888d128621844a38643129520e64b2893b2f965fda418c211106920b6bd8807e905307e4bcb4825819650e240fc2130422076c0ef881f06490c7e1098211063a0c7c0f1881f8cfe05aa40cc0cb279622344a88693182520560fc93ca900f07e4a5f80c52fee15740b54735919a132c25c84c70982231445b93c92e5d190e085960885a30b4414443dd816660ca168c8b310322094472881510ae0b4447d82f5100e190c1ee88e9051a51a4b6a88fd0e6a0d6439688830212581a40cc82511ca205442b82d111f60bd440383dd11d2084ca7942d1904a23944038213004e083c00c86a1103e2064afd8883018602cc7778f1105a23c2240cc82510322392412c81510ae084c107967b11ea04ac40383dd11d200ac10880190e2e0b8c47d85c5104a23f43c68883023222cc0bc810905f63d849b782551f05209647d88070c860f7447486130d1a23e4412881d1165209624883dd11d20da43fa87b70ac223ba40ac213041e205499f88e4903b1a3c2a5863c902b205491c881987ba23a414686430426009c2638211003222cc47c88192072404cadf90370a96097447e96c71dad206647c88b30c86084c25c8027098e084400c8819057a209440e855b2b7e1e3486180c304aa3c3a412c8b30426009c10882570a96098c7c088fd1dea1e34a13481d8426009c1088f9d2182095496c8f0c9033084c2638211222a42f4adf825722252056403864307ba23a42658213042223ec14682ef222a442485e902925fa444c12b88b2900f0f7447483311165190e32188fd0b5a23ec1ee88e9042612e4263820f0e2e239414688b311f2156c2a59113057e40da321c6430f1a220a321c80710ae190c47d81970056006417d81090232084c7c782b31ec1201e32188fb032e0f744748213004e083c1088019267e239445982ef051a40a485e825501863c1a321c2130c860b2415a82c12051190e0cb83dd11d2084c015820f003204843218f3711ca0a347af82bf1f1d190e1ee88e9032e00ac00c88570232084c107871711ca0bb414681091f1d0f76109821121ce084c10883dd11060c0447b817b00560064193835511fa22cc2408611100e215c08c946502121bb43ff88fd0996084c25c821111e217042d891df1ee6095c321480786aa23f4109821107ba220c265802b0972006447885c1024204442d882131f3e083c7bf933f11ca0b447d9430183260c023a2c4b909961702399c56705091916322865f0c851c4e1d887850f2e1004336966c8af700640108086899310fc9c444c586420c742a095e6897f158412844b78bee17f434443a7aa464b1c02f805d10150e7697483a487334e24b9d4397885e10a48b8439589ee135c28f439382225822180c213042218a419242d583e607c441542afac220de2128c6972b3d053e0a78e77079e463a0a7c3cd07963a0a0a5d3a52f2d00b60fb8bcf10e100a626f83a6804741148bc8257219d006e12882d52a4e052c01680230036047c04383930052053c38988392ec601e45e9976703ea4fe2014c4b700360c04264802d005213141cb8399240611cca24974512820a7c12798212d2a030c1574393873a0b54a93857b2e8a1cca157c5c1055e4382180c30105aa008c00d8461010e006c18082d5005a118408f802300520e4cc1788cb10aa04341ca84bf00f22072399c01b005a047c0a5839912be219c4ae8961021a100c7d44713872604341ca84bf00f220f42018840897f5e6c711439587260e541cc8ea51fae0f347e5414f899212dc26284bf10da21bc4398403029d15ee16a84610e66006c016811f2a4e052c1cc895f10ce25740958819021258240a989612f5a1b744a0884906661ba42bd89708d6f1a5c5f8462f879e453223dcc4b2f2a40d2206cf1f07963c521bece67079639c210ac3cd07a2458a0e4d7cf1ce5053e0a58393072a0e648ae9151079a39aa0a5c14f05aa132425b814b08c2085411a85c10b51052e206814b102a215443e887703f20d142a593cb10d5069ebfb87d903925c120a7c14f02960b540d3846110ed069e16a802300360854c118086829f1034014801b0d2e11ec0fc89410d6e030c0a7837d0eaa1bb436981a7042a0c0403880e1271e48020d3c40d03f2052c16a846110aa21cc4368851068602cc0bd847f034d0df620686970c5e1d2a0a7c40d0d2e053c3ec94a30a8e28c20a7c0cb05aa549c1be840d03f2052c26484b7098a12fc369878b01c24dd4038814f10dd1ade16a840d03f21a5c1be814b2b2e118442a886b289e4e94607885e8c5f) (q (ReplayFast.packedGroup 6 0x1f4418087df11461adca3142d582d60b541af82d304d65e2c40f8327099600ac411836f06b20d5434e889710fe222441c823b1146607430e83d70d125804239844126350b56169835f103e05ac40b883305aa212c1ac835708da209c40d823b290a6074307861707ae4e2c41f42d59046207c0b5835310f6206a169c16b04d60d7cbc580270042034c1b082d31066209c16a881a8617171c17d968a85ab05e40b58563103e0c9c9b3823b109660749f4869b07ae1c8c95887410e9a1f3c18595670cbe183c30b882b0aee20fc1b782050a8e11cc34496010caa110442042d386c20d7c0f8844b05a602cc3a242d388960d7c1b088c511c21a3c24988bb0c2605e40f8816b0192158c1b68213041e0b543a186f70ce652bc09282d3106d112e1af83610aca19040f8816b0192158c01084c10afe0f1440388c52c02203c070807910a6112ca5e8734901f05ac2b184cb0972131c26086cb0da61e143ec93751436233422d9706900f1a7401084c1078a0dbc0f8816b019209acbc58563099602cc9e093df12461b2c36987850fb24dd450d89291262174c22d86890c3a5b5a320c16b117a4f0448e457f83e205ac064857f01be1b2c95892dd02d6190411d891e8c8300ac0108027003260ba2bfc02b0042009c00c80b3305d15960b580c9103e0c9c0158021004e006434b88b7118a198cc1744f9825204ac3b7436182d613e440f826b0aca0d84470456589f215940f8816b0602207c19380b327be1b34374857f13464bd44c7457f903e05ac13583608acb207c0b5826b06c2212a27cc35f0d1e0c0417f816b0ac6207c1938565019207c4a1c84f902f6184444788c88acb1a3c40f832702d620fc40d86110902152c98544f991760c04468446d903e0c9c0b5893f12aa0d5c48e88bd047660749f483d70e46604c3a0939512950d7e013816b04d60084069883112f62174453835f040a0dbc4d5881f099612e400c96010b8226249ae943a86bf26ac42188a703e205ac2b284931022207c193836d06be25341808691100e26749d187550e9a1d3c3088481015602bc37687770f164ac43ef87b70c7e1904082880f08da4ec45ff84f90afe4b7a42ec8431062229c0f8897b103e05ac13588d701664f7c36592b127d208ec1b0892c906305ac135881f004212e4263801900de21d442188d70af60a241ac855b010e259403c88308af715ec054881f02d62174421897b119e25341a9892d04764fa4394806f0da621d40fa93de919f05ac064881f064e4e84b2286910d9626ac958835727d208ec496485d82d609ac054857b0512207c0b5835306b22174425887ba6ce209a42ec81f06b20d4c3a281f500de05ac43d936710b91d160b593df27761b4c49a87d9101115ee40f81b901520c9c109802b0042009c00c88d710362314c1988bd06b201bc3a288530af660bc03c958c9197139c2e048c780d6588245fc4812d6522e634785ad05f218f49e8959c916f02cc9d048b3910206ea2ebd3f10d95157e309855e88a31144a2885d7053922beaa68c6d2d79036e065812b00f21c4c06d48a9821a0bdc09596d106f122960fa807911434d9450d489f80a253523b7c76f2f6522762828b8091374a34ac8401b80365bba071c01b01c5226600d9442912b006c9124621803618820c8c01b0321224e00d94048b9f006c2e741178036045a446c01b2765222e00d976c910f006c9e7470980361c22441c01b261d220600d941c901b006c406487d80364b0a0e1c01b03851f1e00d87c690f3006c931487780364982439c01b24c900be00d802e899b006c266486fa7a219122b8c5190ae219b42f4486d974a3baa435c25704c63bb2434ced304ba401a433d09b04aa3bca432c1f7300921860f286888e37108438d485f8ac63f8a42cc06d2d41211e13b884690af080cba1429789960a5a42ac0fb2961214626f951e909f138c9f2484d81323132424c01b04d605ac9a846ef86761bba0aac2fb02a9211e29e974e852f176414b48458d225bfa420c5932b2501a62838068907b07ccb99483b85e2576241cc18128e520de17088b6905f158cbfb4823903205aa40fc16b25e62066135828890271204a3247a186521e82403c6910e964e3440b47a185d653ca3a3c03f29cd1ade23e889a8abf05e4447444b8426083c99f43dd9ee20a9c81b431f87ae0ff216ac7d50da2083c2b092b70af20b4603888be84a330941ad41ed8d2230820b5c2d1050e0b440b5806f0042006404381ed041e094411b414b83f21a5c0a54251842612e410784c10a221494a59871708b617e4128895712ca24ec432890705e25682128c25112f6253443a8915132a07e403c82f10762112a128c251127e21a435b890a84a3032c2b0873504a2240c9e4894684a30cf433141ed8426083c419884310261584143882b03ee08dc5b185110e2e0944178882282d70b4414382d10e8e12e401384c1003249d406181ed02d6149418f82d512ae20bc449896507ba24ea16ac2d5106625ec49f889712fe1a5c05985192f724e3a16ac2d5108620ac40b88470ac214649bb42d58422157c4a6888d12a2158416a80b30a32206478082571dcd157e0658663114e269c05987a0863f132c25c84c70982206c46288d7117a5cbc46e81f90d26157a0b5c1ed0032009c06184cb004212e426384c102d6116c230808723e6) (ReplayFast.packedGroup 6 0x3a8c1b8889d1d460c4c43d4337866e1ce2752c4ff0bc130ae00e9318866f0d0c1a7833718553a8e125824909764b3a589c33d06920d2c5894ea188b63a723f0c7e10b653a761f58497302e5f0a74cc05114893a5e05096729d1b053421984311d193a560a68eb5085e3a4a5d4c30d0536130caff4a7994f20bec5d44a7994f22a0a748c0a1049d3a3e2728df08be31a4c2f84a8d951a2b54569946915313a0e26f84e32fa2425a4d4c4e70c922d72311c3250c4626a273fd61918960f34ac64e7189ca551cc1686510c962d72733c09b0a89393e34186790c0d189e3118627113136f633e8dbc9c9b456473983cd22c938ee97094589c33173c3014e09927a5942702d6b9245d37ee32984eb1be35ca42ad4deba6a618142ea822c94f30bbc53c4c278a82309a6dec5450bb1329607b8904993f18a4b4c45d18ba208b263ec5590aae1762613c31504953086621931a982759849d58ac498231a844534c0f918e0f22600c02501a52fde61485bf096217825f8d32919812f9e2ec8688979f413481482b51ec126d64da8e0907a23cf25d2c4bd26352e061649180932f412c4cb8fb096c73abc8f083d1245d28c634c8cd6936b3cbc79a83cf1c0104f6355813c935f10bc45649ad915a10cc99c45358a6a188c26649aba7de176c26648f9ae3e23e4b81908c85eb0bd4642444988c6125c22481ea9353189c26649a7823a0804b1c49a59e823ce41e68e0c9347310cac949a1934210bc218915a934345542199180933f10b47d6499d886610c48ee499b913a0f124ccc9991fa238941e68fdc933326641e883cb1c35266670c83cf1f8d17662ee85d909990dd6135816b06ea090c189887703d506460c884788a7f14fc34449978562444a4cad03d20920f2c81f4991a112419c1e59070931f38ec84483d120cd2636625958d07a240d24c5d03d208e10bc7b04989a91206d40d78954930f0c4c05095d2930b11240a249838c9619443444981aa8e4a6429a896492ff2fd41778c6092fb258473f497b9bfa3c4c1e68f14889f01ac2274979813a034a4bbceb723923a441e58e9c8f73327c4bb87b91c9925de1e583cd1c9d25d62e7860492e702cc583497182ba058c0f54951829e25448c4496b9e96381479844c58132131412442f598020bd45554969885a46ea4b2c94b0ab525860a68fbc92bf537c0f58879198103460f180d128dd257633e86750c0925064ae8941160d25761a28343163d25664ac834506862caa4accc77069e2c2a4abc059233925560a281ea92a3466c1e88e78929b452c1648fa081a3011c0ef80d1109206f408a95089297173c43e49478c9a30a24a1cc29099925061a78c62888f111c1e1493fa0b60f44718493d82be059c0f5493b8582417a49bc89303d524d6079802e926705ec3089288926324c40868111136124c64df810913a524be0f181e7020124b6ad7829b02762452495c7c70ca924a63108902924f21dc96b492594c629845348a6b26da29ba491d78324b511de0c8847692431884239491f857a0b04846491d8cfe1684441491ba9e25b6ca4e491798d60bc460849158dce0b9c27f8524922713742709004921b00f4968890c922321cc229490f8a725bb2486c03d016d242e2e9970c921314a495e49078146027c95746418c823d6a482d3eb053923ce47989051e7e095487a490584ae098c77e49038a7e0f9a2a8c6390aa12406295926e91ff188423c4807a52a4e0c95f47b589b214a41c784670b021ed4257877d0d62201a47ec26111f7097c7a648f9ae3e0b24158913291ef3b64823819d1ec123d615882bd221d23ce76f907704ba406a478d0211dca0974847418f831e062c017444f889e5062477ce7f079a465a476c373026e07aa475c4610d3e080c2ea81371e8911aea31938708d523a6186929491cf1a24463962291cb1a6c24e48e389062222322c5ab09061912470c20302725eaa46ec4e32d95235e424828491a709ccb4248cf80b20f3c46748d189a649a2467c14d006a01f2466d33f2d7a106a462c025023d22f60d681ea91770124b3448ad915a22ec7f8842d1f9522ee21084231fa922b6bde8ffe9157187c1aa8656914f175430248a389d654a42ad4897afba38ea447cdbd0b71222634696fc907b07cc19f8bf7107921fe2e7860690f7231c1e24875841e191c32685572652133242ec03d00763d82429c7ab0909212eb42938290871654abc483f89f61bea41bc4bd0b7d20ce13196b4906300dcaa2482b804a093a413c0132879208e4da82eb1371206e1e696b4902f0974a11481380920482408c2572ab1203eada83e6900f336c00693608e8b1c1cab046b78d6e2c7a3a1c4d500860ea23a0c3f30cb11cd60658561275d1c8e35a942f17fd1bce37993cc8def10742c986190cad036e0fa80da8d6f5e145834673af020b24bbf46419d9e0b24774457f9eb60954883457b8aae15642e74565836e4a6a228c8ab29c504f6228813d08a5132e13786692799130636980de88db3b64791844b85663c1a1b0c2c91f1d0d7e30e86548603174c30342d5a026097481b42d384ba425a015d0af302900860bd88128033208c16a835f05a60c0440f8353040a0dbc0b5826b2f16132c01580210972131c10784c1003201bc0439601046e4a642bd862b023e5c02180c8ad0d1e207c193816b10fe4d9c2a588091112)))) (q (q (ReplayFast.packedGroup 6 0xbb417d8b509d3f3a7c90591cb079e47b2415c541063220aca6152c3a5860be41758c16a5872fe41778c74a57f010c01c8e168bb317649c8528f802e4a3a95ed6f91c7521de06080bf10ed4aee0ae92abaea6509a945c0f32c254a0e2e996ba988f2b1c17c8aa28c5f2f6c11d8c4686fb274c51b848114790856317821506f949de60b82f118e949be220965a934339b44d0915297eb007c06996c296bf25dc3dc825718b50cde19b8b5e950f2a1c54f82ed17e9498632484b692e725cc5074637949e0bc456d46358c6a461c31b917e9ca3318c55b82f1181918ae18c862a9c5738ac7284ab5a4c20be455a5269991e0bec556526594c60bbc53a5263858a456a4d0c3cd22bd226e44d83ba933f26847d1899f1f653bd6a778ef52bfd4986bd48c60a4bb326455782fd18b118be8ab862f1cc9486e13096b49e9b079c7a64f3d8c3e0d6a777d67714d92aaebe6915895273bbc90d8f3c86570cac55583391525496673a82c91c2948be15f88dea05b40b4154906e9c5b48bc15f82a91c5948be73082a51c854886885903d0566456a477c8ef231947768a996b52089475689d96b5207542fe00f92208c5715043154f0d98da3c325fbd1dd23a9253e3248bf70d1125264a4894f04aa42fa915c0150241489e10891f0a44b0844026809929de21dc40550db870a309c344508383be4c0280ec501181d3b8680e8ee104ba420a123c2470509422e34496350ad522de23388b6a03f17641734f0dad7a0f04b14850905cd113e171844f05c12a7654e8f0d04c2095c86d4a9da03e422a195c34506562a722f0c689113a1782910c01d032a490290fc5d905c5409e95d824e85a73bac1699026a437096c1309014a427152c56b4fcd8a7a15049524f09a3ce509a777cf0920953bb67768fcd1dde412a908cab30a962ada904c3850706309ca82973724b21a2416f8e3aa403096480a51fdad860a82776cfcd1dda50c23f9d4a30fe6580a45fc54b0d1e22fa8fcc7530faa47928fbc78d0b7947d613b9746a03f407c12d9056a3e71654b4851f18bf617d443e8c29119547962a58574a3c30d2c2a5881d259615d28efce6f0c6639ca8eed6e720ae0aec846494d929a40ea8ead04525ce450a88fd6c3053d3f36788903b04c6452247ec8fd18c60d345834f579eae3f325c4d1df17120ac416490c29eaf419c158911e9e97097c7ab4ed39e963b4c9175107af8a46e2722c4c3220d23f61a0833f163d23ee47d8e4511f94726023822f11ad39161328e449e073b5478151c7883622b24acc95917262d941a38ae4a38719343238be69b7b1a0c6de51b3853e5c9cb09509ba502047a810d18505664442456d021115a10c484d51ab8d3e1a6c2de51a58d3e51328cfc6850cf618125c4cb89204d466e7d79049056244428cbc4eb2e52191c2ad51898c3a240c1fc517dadbe1654797c0fb01ee3cbc14d516f955e042458b5163ae4e30a229fc53b0a7d45760ce9456a25b240cb128cd6a24b21f44c1881e9d8b011476249758d3225d25f3c37317cd3d0601f8f409d8b00f40208ec4a21f108490f4c1f868e307a70cc6991c31441e25a855aa1ff4a0ca704ca5a45647741e591fc8ddf07bc08584830ddd22de3eb927729f921d62ac887486870d0c45b455f866a157a205c2550815045e0fd811695bb0cf456e4b6f96262dba0f4c1e91949204626e88108bdb1a542f64817807e205a7f1c59d1fc522ae34e88aaa1fb0114a524f3b83e23cea378c1ef244d0dae1b586f0a1eb061ca5350f383ee5772843c481210d39761a18e5ca1cf0974a9850e18d1a55b2256c2630959435619992aa951f0cec54750c585860b147d950c1a3ba478c2188fcca16b0b943ee8878a15f5ddc588509b884a26bc8ed508f8b3e5afc94a488d8fba2232844c2fb18e9302e17c82f7158d2ad617b8ab492ff25fc1758c0aa0e345548b083cd1cdd40de17e82f315212a1e17582f7150d40ce00d860688270a64209829a865b0cb461b5021a67226b49a388aca0272d8417c8b7aa023174c2e65007ade229d417b8b6c9faf0f2c8be49ab93561a22197c32f14cd2dbe7eb971716dd1fc61a087f09fd75e3c14c4e198b9e386432386889fc70c4414d4fdb88f62dca7ecc67f0cb10cbe53b832f14c9055e09581570e261b6a7ebc341067e2bb21bdc69506f53f464769691267d094612883649f9752dc20d8c9e9f8f537c9944f51913a303a454c1f71151392612a8e489e9b078405388789dff3c4481d825521893b8ebfa8f4d1dfe094c7714f4d84b2097c80f4f4583124bda4aad2e312a93d060218ebc8bb7176c2874415882a048a79fd0c71e26095481e4f2f86e207aa78acf2f04c23cbc12b90de9ca3390478a8e509e7b431481d82572291219e43390109e6b0114aca4f3184ae098c7804e2b9e6238ac12d8e309e63095c1308e489e5f60ac8114f03a1c23c0c12c825f204923f677188fd1e4d3c8625893589e2b094c7424f0dafae43f2784d0d504a6452277ed6bd08c53be62a0824a9deb150434448fba36223ec8454ef39bfa38bc1318e729ddf097c7904eed84c2098c7884edf84c64562769c26321113ade773825d2045111e463844703d533164ae8cc5170d3ad68c88e8507a246e2759c9b50f7209744bb4eafaffa3abc12e97de9d5f3b6412b8ef6928b45e44a290449d4704e42f04739984e) (q (ReplayFast.packedGroup 6 0x557c82254f1a08e557c8aa5255a4aa45d27ecc6791fb153bea6c90d8a9af5d9498046f386d20324379494b89ca252caa354c38842237298ec609263952c604192fe8c1b00dc30654af944e02cc58e441f988626ac20f54a78bfe223aa52c05d01a5176e21f85daa7672c6c4e88b15102a2c1a962cc9718b2321c40a8a1e9c931a6c2ac92c492d75dd44b5825f131d254e4a993b304be3922a4ed31307f1464e743919307a246ea5abc56316ad52162a0824ca9072e3c28c8b90864760b4ae48322a8e719443258557135551ae61388470d11519628287bea1e71a5c8794affacf6050ca0681ea9097212c64f483b96f62d1c5b0883b14d12b76b8c8b6a86672b7457f8332a8c7110cac9462ba7d618ac3445453a8a629b2a2bc35f12061952a29cb732c2e266283fc5ff2971419e83f9066a89b199c2f554499d220a12906c4dd2faa60522e6c5a90b9a17028f7c89d07913bd60488cda9d0747bc75d83cd24191786323864d0bc12186430831b1de905ce7418172a2ff4344823825722fd2476135816b087e31b4222891d05090c8e40f8322a24b15ac89254438986570aa1ec651285d49f600a927ca87745541cb8faca86309947184a07a9be281c9998cc0a85f537cb94942e9e7b195479e865aa85f1944325898304f64b7aa16c8351df60f4435d5427ab265c9c610542396e62efc6178c9726ce326a41bc4b1106d507632988a2a8331874b69540d81420c5cac4911ea81713bca3c54058a6a11627e8d33f272219dc2cc8fd1070d500e18b93508d0319ec34053f9a7f22b8419f8b60a7f30cf41a48b069d3f18cc8384c1b85d60be460d4b53906a3bec1e688f2901f085462d82bf1d3d0cce5a9833315bd03f69c4976f0509028e07e80a288e319f433a91968147028c238880ea7df1aec41a83cf11e54d9625e84b50a4a4d92950d01d21b34e2411b464184aa095c320501789ae134c26890968c4b52dc989824f0c4a11ca798c51917793ade1328ee68d77405c75b8f31202d000635d80009e0b095c782437584ea0dd284cc25721b13ce60fa92a096734adc07093ef167104f6a28813c9de33bc412a90989d27474479c8e9320de024412a805704394fc62e486932dd54d160fb81f9137d040600c802f0202030a482d345120904660d7811896b32d2c5c88b9328d22d629f7c0c9019a27929f3c09501a54f960598b308bbb177490753dbac22294a544ca8915414f462129150a78b5ad47d1532da2b60acc88549d58036173c90749ad9f8e08b24bcc47d13a909fe13f8978925f0a1449788d686e326b49e5924306e24faa080c8930201105e2be8416a4c70adc93149af858e570c9214917a78a245a39ac68f0e6926b6a2982c6882b26bc4d6418d831a1052941c35327cd467e34f928298331a4460c4247819e091a141c53d050524d61098934925b16544964e9583e24cb2015c4dd005533168cf8cc49353193c4d44e8d9d1a3a52499c4811265257e107895e8f6b108c3da488f89ce223a45cc3411171269e1b789a6935b0e6c4d649af873626ba9e7c8c52ba54f369c1861d2882574a835d06b096a4c929e5c2c70b86490a9e4c5ab15d94f1617e97c89e8f4de40d0819f1d813b367668f5508563d1a9d9d7f11c614ebe44981bea75708941424aff86922b741988afea74b088446b53a3a3ea1a229cac28701a54e1e1fb81c0a6f33e848a2819d1e211676079859ca6e3493c8ad459d8b86167414c42e59e9a0b929b7c2770ad5480677f825f24014d0629c934127ad4db64158688a5f70884144428385065be2905c27d05114316ae185c3026e5cf24a6c2212d7923462f388d092774134b5a915a858f0b1c15dd2fb057624ec7b142bb85760ae47b942c7929a431482682c71ec114d633b920a864714d419152fb857a0adc15f8fc49d133a2497d5365845a08da9b0c2e305c219dcbd8535984625af29a8d6c305314d36334939a9fc73f8cba58bf0a6935a440dd506bab36062447f491181ea24421cfc39f2319213e0da81af25c51386270884f20de134c83550e3a4fe49ac3eb90e32b2242629a3c4d52bc14d161b88298a6731eac246532f8a0a53fa72dc3cb1cb54ca62e396588e43532439092dca63b4234b5a91e2a62b191c3268b5c980349ecb1c8c0102414c3e01c80431c1d4c2e07a926ea603458c2df4cb1a7124aa4a834c1f98460ccc58548ffa64a566c25e88fe8d6f32c451b8c71102a3332174c8c5023e21e407982e88be314642ba96570be10cb635b832d183e0bfc19d86b6a15f5d8485747bb8ac61eea96fd2df0d114bf6b9497f90d11216e33c885aa5cf5b0ca61507fa0fe109c84652e19fd65f0c2d048c5802a231296fcfc70ad54b163e386568b3b1674a4751ed964e2c2c4e988151641166e30e859a987f2ef44c944e1909e138426b91ec987b30f49628c3ea3a73124b93829aa21f116c1e150dd99362c5c2408c949d53443c86e4c3f987e41ba4b4c969231d0cb61968c62987b424461e90689d133aa474484231d25443e887842d23a5443e88791e2a5af07ec96552cf8272115433b92ce8def4d3437b52d1831211d2967c67d0d0626aa965c1c1262a570a964c3d12d694b16216842121094a861b692a0a51b3dbc1639094a4cb4a34bd9520b8cfa1a0c34289aa9e5f3cbc14e51d38846474a8e5d0591ec6067476d4b51a4ca) (ReplayFast.packedGroup 6 0x194c32589190b421a0c905856904ee239ca4481eb014e22040928c5b0eea30f45c78b6521e629b2077d4df116e604c340814b003201bca2781032b2e125c34d84af0cb6195499b83f9064e0d640d7861b113e53d40289275290e5464462935d096203bca67824f01a621ec22c88f11dc20b4c9f7842304f22abc62c8c9705d2301c87944af80de513c9e79813029622dc2b3864b035e0d64193959707e6151c340806f092e065c57484af09c2168473882352416116c75092a126ba30f401886b711fe137cb4083a291ff41a4831846720c912be0cb9597302601bc0a58681116e159c1ac81af15d2192c2ac83f30032125c34d862d15ca41a48319019071e14c4144820b0b421a0c13d888311ce40342be88ff20c213ec99c84ae8b43604c340801900de565c34d85a095d3192c2ac80190d3616843b087ab0eb649ac32583f3092e1a6c316868311ce23fc2469073285e0a24b55900e91ff006461e88ff08862baa572d813029622dc2b3864b035e0d642ac959707e61a0400c806f092e1a6c2d0868311ce2b941d483a5187a546446288ff01c6116c7388c5a95cb06bc00c803f0072482c6fc9489014e22022d0c5a10d11159e340885b1006513cacb8497037e061492880190acd22dec098681003201bcacb84970d3656e41fc86530aae15640df81e5101732c445b46818d02565a0a5d8132b2e052c340c1b907ee02fc340865b27ea532c572804d0032116c4398459101620dcba44ae58d3606e41fb86590c36565c32d86811fb24fd40d6801900de125c231801b0bfe57a4a8c80ef25025bec1e182790a1d052e00c806f2b2e125c34d814b002e009400f94cf275e537c94080d30b4209f413c898307f22696a7a82368b4319f434185a10aae15645b445a18b4219524a1c03d2a06571a141cc4d05061a220a5d4df029524665b88b6113c620545bc414b82962e0c0d780190fc20614a2781e30ace200a45bc647135612dc23147e18cb61686adc83f88acf1a6c2ab85592ba60a1411289431c91052e00c806f3026565c24b869b0c5a1a0c33f8cb1037e239c1ac920b0512521c2d081eb04d6159c13d827707f23d340a195bf0ab200c40248e9d08c6220c2f1857d1232052c45b84e3134a10b43f049a5934a095487c90f71ca643ec1e68ae4934b3d0c7a489a515cb10842338c94916f3cfc77882bf1d2643ba0a5cae5116e052c15f914f08ce454245bd1d123b622dc8774ae5ad6a557c2168e8908420f348fd4919832e2ba45728919012202ec36186c721c61c14ab049199e662464aaf4ae5999e09545724ccfa2020afc8684cb18cfe1a0c00c806f0d36565c0f081af10b64cac7ec94cb09d632c422c846313aa200a658d5192c45168633f8683003201bca279597092e06fc0f583590512521c7f5856707f256fc2ac88830b42110c47f4b83ab2e125c0df806f290e0fe42ac85570c96006434d898316d326ac2bd846295d32ba490a907d057e45aa575d20b03d5052e5b489eb16ee2e645c182bf02952ba657481b92b72194c1fc4ae9a0fa468415b916a822f5804144960109d6139408b84b515d215641b293cb24860b1c11080f3292e08da574c2032c0213ac08b84b50ab212741b286772cc64f2a573d4ff21b12b9678e8f55057e3b92571cb2919aa22fc667467b83e202cc99d44ed84aa434a25cd31b1d51115e0d083d4822f115c27284b9050e13ac2d4878d07ee4a0c11b811709da2b8c756931c8973139422b8237022e0a2411084eb09ca16a4b38821688af580408b84eb09ca16a427684b9096a07fca5683f70cee19ec03792eb299e594445981e108ae4c6c10b8ea91ddd045eb00811695c74e24658929510b1045e2ac811695c3078c0c39448822f12c427284eb09da0fdc14485a9022e08dc1398223044201bc1e28a85042a1824755411785120fdc117811703822b6e1ae8a4f830e047e0ff81ba822f12e408f8083022d047e02484eb09ca16a4ad3811f28ba5de208bc15b022d272e35594b728c11dd6750954687ab2ba457087752a4e2bac349851907a91dd62b08ae287ab18dc5278ae515c2080c56d89cb0af21f4c3ec878b2a4e2bac57180cb26ea2b9c22e83d511ca4f221eac7750fce0f542f483af0b8a5a0aa93c6372f4a293a56dc0710c6e293c56d8d8f15cd2b6e574807115c22b6ca938aea95b72b845748637149e272c4758adb1b1e2b9cc138ae2aa4f071c57155259e6220a2a19c31106c518de31b89ca95bf04ac5e94ad983ee171c17e9552929f253c2de463795be2b6431b8ae715c201e406481f50256038436786df2c2e05429a1c0c90ac62292576d6cf2a4a3fa256fc28715be0bdc31b8ae715c2272c1438adf02562f4c36f875110522ba231bcae11396051ca938aeb03ea01e4574845b15c6032c2b0863715be08144728aed0d1e467c28893428c6f50cc0a583af2e4218daa93cae12a9a272c5f98adf15d2158ca934c3f85fa30faaa6c9cb17e62b7caa680c92a4d55364528ae897e707d403c869505fa2fcc5ee554584325af2a98c0cb256e1c4c3655527850e2b623dac4f70f69547e14c829b004a562276fd03d1dbe3c4a9d1c7dd05c61654266508b8a7e422a75fcc4d274514de29b95be9d7b3afc76782571d793d067628f4090cb0bdc432550bae46217a819c6990af6155c819550596924fb459954f3a2a6))) (q (ReplayFast.packedGroup 6 0x40e42f283cb07a244a48998e6100c60c5439d45e58a5a14bc8919039008a026c84e84f709ae0e943ad875d24d649e498885e51cc2445415e82ef1f3e44cc10f86ff80aa548a2f2c09b213a230c88a452fa0720fd4787826307e644e2296d03909ae5584ae391230a3b0fd4787431380920594bc3407b80b20f3403d409b813608c489b409b862609cc861826b2072360c6bf84d7045e398488a809b1e1e1f8412a95c70dfa1bfc93f92790ece1f5c11e912b094a14bc29687230a3a147c34985e527f9026e1898273218640e4430822f1cc244544018f9f0432026c9214803857a40e23cfc16325751c8e1e883e922451afe3cf81d9011a10ea306c4d7079e016430643138626202a18ac2bd22290c4e6c087231e1e1afc449903904be446c12a90c304c644e429c957f05120c54189835307060e148f392bd026e2fc235fc7231e1e08bc7308231226e445440190392c821c1435f803d079e4cf417d951c912740e4131825522724f5c86147238e46490a08ac115251d1c8e81c872310e7202c0dc93352186218612b885987ee44e2405d11520720af47cf4723a07208c489b822f1cc2590438286bf0e463e7c88a88cf100744a41e4c50d00da21641e44723846244dc10c809b045e398204dc04d03720c9c81c96410dfa49fc94380c3266a026c861912b29fa54343eb872326051d9e13582730ecd1f86048808f2256234c861477593660bb44ee4767ac76430a39dd5231f3d1b1604787190d8a0fbcab980bb06765562387c1b710f51bde023870b256a4b6235bceb123c60f449184681935647ba29ac689096e50440e14505988e302c844445991065dca209c595218a569a1d0c5b5113106fe5b98b7513c62d842348b7a830b4d240e04183888a3d42053c18307ea06fc20995fd03061a6c1d08357014e565c24b81bb03c6195430d818506b20064144828527560a0c49583ab1125104e0c183a106b2565c0df80a7092e1a6c32484ef07ea0fa403792750376589c00c98130026005c0f2899b2de6104c29a92608827118c1b994048743029c1fa81c0830b029cacb849703090dce25d84b3282224aa0c2d5ff0825060e0539597092e06140de81bf27ea3f640e0869b10c2060c060837311ae200a1b9d597014e125c0de881f03820304449878d0507088c1444185814e565c24b8283037606240c281e5037e1a6c1fc83e72c4a515c25984c324c216fa141c28306b2565c24b81b10742006403780c1017e2a1c55a887906e50e8622c81972b2e029c0df835706b20a0ca6f83a10362111c24b801900de030405f86810032118c43981eb091b0ba41444459814e0d6414180a9064e267c62c8c87192e60cc50f43a1874217fc29185210bf257f44cf895b10f90e8631689a927b2267c0b995ff0a0a12343d58761074240f422c91588a0b45fca7844598ec21f2487e870e85070d5c0df80a72b2e125c34d862d032e116437b81bb29be1adc1418447042a41c472689a927b259e44cf88c12bfe12343d587c9059220447c14447892e4b8c0379508850731b4786887b088e231c25e85050a1214040f3809505060f0cb7d829b046e10fc023892e8e1f204486346b7ab2e537c1ac81bf0d6d1bde22c81bf014e565c24b869b03c607940c2818903621bdc22d97c30e1e55745c3864919891c3e38784af2ed24982387c5ff0a4614842fc82352cf257f4456887d1c9a25ec13188c88def06c40c48185037e1a6c1fc83e72822515a22cc06f06b20d5c0df959708b2537c35bc0190d361adc0a5c655029612ba35bc0190d0349842db85358b6a14ea1b9c3730baa5994b0f96fa88b32a1410dc8af08c506fe05394df037e194c325835707d6604cacb84970d36086c2728e712c6a4a6422d85f90a66602c1fb80190376589c26681e32cca4b82209ce970375086e1f981bf0ca6138405394df0c960d641ab832707d6604cacb84970d36065c22c889d13362e1cb49964b2e9221ec02a844525aa261c97e923b04d610fc456974918da151c31685590d6e247420982cf0a6a0ea43ad876124d61eac10d848d1efa403c16490b68a6b22b447f853523a2476c23391e88a6b14d43d5848d05923f3a29ac70f0592086c7bc4459814e0fcca6f81bf0ca6192c1ac83eb3026565c24b869b0c5a065c03783f70aae156400c81bb2c4e060c4c3868108c626ac29a8459083a5e9cb9394bb150a267c2708fdb1e7e3d041d487610f5612344a44681803215642ab865312e9168600c853b91060a220dfd387014f029c1f581be8887518c0f541bf814e565c24b869b037e06bca6f868106b214ec90585a103d6497c221873a8d03029c34d95970d02497c985873a8d03029c34d95970d024cdc93094110b4316841f346818d12240c2d0c06f118906feacb84970d361d9c32c83ed0c3650a40df4567affe0ea2257c95d0ca9052e30d8619113103be786949e814f604cacb84970d02029c0df818301de1a6ca6586f681df565cc098681014e125c0df818301de052c03784af2c6e2dcc5c689e714da01e471b8e3d08ce38e2257d59730261a0405387e10ab2155c1f98497037e07940a5801900de1a6c4058c3c814f604c340806f2b2e125c1ac94df0512029c1fc94f500a2521c9ae94cf05d309e411b40a786b2604c340828929be06bc19380ef0296006403781032b2e125c34d854707e6) (q (ReplayFast.packedGroup 6 0x21b412e86729c8337e4a188e409d9b158c13842cda84a0b3232fc65f28993b2626687c72e52196245bc8d30d7514263298508848f10bc3a14027804e091a240c4dd090107960f181e48a7b14f445b479fa9be1e7a22cc21108b13ac61008fd0905719d441543a7a9be0e9a750d4df258d1c26a6f87089d3b52149cb435f8d360d7a74cc35525dd3a4e1cd8f4084ff019413f492d8a724d52061c04d018622f60d994df11791a1627391f088931a1422447dd89ce24b2172c7dd05c93a3e9378c2086df0dbc86d40d18c8e4622067c0cf01a100ae12b802a9d13537c955482b8cfe20aa1ddd2650775398678694508ba31a7c30591a50ba1394e40f81fb275d393602892669c931a4c3478cac9c7b07bc0f881f3137138de7668e37020210947a44e37884610c47644e29afde38a47b98425210938a621184311ed1252e29c88b729d61a6c1088539129612f4b1a84ff0c3e465c32595d3004a0a7c9214d83a9d6084471481ff0406360c34d8e371c7253ac33e91970c9604741634e398ab22d74b1a90329c6f58044974e2991ca360e08b95c89b030d6c42d4d41a48e1334114829c999f3d1c9bc8f1d03363eb24eac0ef08c51426a7589470b2a09dc9a044ed8d3227544ba42599dce408c12c980888ab13b4824445388aa114c28483c49753012c043491384ae435a2f0d1c30bc1242698491eb0a8904067fc81011ee51ae602b803909b657541e884f70eb65654b2e83c7283e49ac2b781f5253e55c222bc3cd0d710b4617d83c68203115c80289091faa333c6c18457200a333c4848fd5020238a4b5a82611f8a095c7c6891320060b4413994e51b023eca489c457200a333c4848fd52d6a095c7c6809923ea09847e2884d12263f9c6a08e390aaa3f7c5d493d90f4a3dfa667c9131fce24247ea81011c520f441e690031fbe14046678ed11c6e38e67ff85012d26115c80289091faa350412b82611f1a3f1404c884d23ea4a6425993552bfe4b5418695ad0136536c38d8ff09c6f557cab188ac999f115c80289091faa136c2408ffe922704047148457200a24247ea89132006333c1e68fdf0a020f041f6843f1da210546bfc2632abd333e4848fd508ae401426d95e50eca1c1c1f695411da1244e22b900512123f5416883d12d6a095c4698f8c820335fc768804708ae242411a84f11a82244c7ef80632a12059c0af9753199e011c7b98457200a24247ea8d412d6a095c163946f1f1a040496a4d7f88ae40147b98263046a400c4848fd52d6a557c1e588ad0a3a3f7a487c7c72531115e7d982bb08ae38a47b9890f200613941fb8ed107d63f9c048801912123f540228d4104623dfc02b8ff911fe39c42ab86510c9615542e788b71f1a095410e96b504d60f3497e8fde921f0fdc7688f7312123f541e882d11f665ad412a82bb054a3e34487809a88af3dcc1fb8ed112263f7cc0180191a823ffc975964b2b3260b4a3980a71f8a097c22b491392123f5411a900307963dccaf2875b0eba49ac93c8fb3046a400c4848fd529c20bbcbd98d7e921f09cc48749099ee60fa47f38fff07e640141fa8ed1122612060489815121214a413189430902483270cd5110f05360e4198ed09b030a94186809a9aff08bc7bf410180c609d49aa94e509760c34a808100999f08d480188e12b323f7c1e592751fa92ea67d9804509c60e943ad926b2d6a5ecc4198257058e0a941678ed11f1a2ea404d4cc588b601fa354c0590d52538a658c2552abd311e0f181df0375301e1ad836306de260a07ec59328c5019e03380fc970704fc170432f865e4dc48c0432f865e45c42139154865f493c211915086570cac1974b69a28a450489d91092c1e44fa575d3f51fb221f2574c6770cfa1a0c29a46358c6a452c8a2863322912b96a6794868bb308a42ec497b89d64c5247fc4e5305a23fc292495b827a106a4a4c23502dd21de00c8876863b061c2ce831c925f0a2448ec273046d23fe30085f91d1d23c6a459352919f1aec464c8f307963bea461cfcd244e22de13b980a83cb07840f28e3a823303c408c48939cea0acc72a4873a3d63862430d5f5058d2166ad782c69017523c150480385764dcc7e14247899a220c12347e1913225723b3c79f1e111cee0ef81e702d91c8e01280150486235a2f2c837078914b6280831589ce54aa04dd039062a1c143b1809b22462374af2852d1cc257541e69137226644a4297912f084244d2297c43f2ab914b618a87050ec640e404d91232bca237411a9137079644cc89480632a463e5c28ec43f2b31026e28e809b227214bc81c84dd062a1c041f786fd250e0fa4895913501224a5c4a1848119b5026e1f9809b07ee3c3a04dd1230032026c84e852d218640e42f29137046a398402b840b04d6139412a8d810e4644a42809547226618042fc92fd2e521f1c9b44723903640e22f2c3150e0a1d8c2f2452d862a1c143b1852d226e179689991352072138cb2495d52bca10bc73083cb0e76018c894452d8a72084481c8d8126d20fac46e9135279a1084217912f1f3e4cc425e8722862b40e42f28f0f302a44e4296956122463a6418a452d803214b489b90390bca3c3cc0a913909ca360412a825f2186446c29c95c90ca2192cb1a8723a6de252a2f2d03907ea448cab085e510e6446a18ac3151f3d179681c826110b114b6296852f2246) (ReplayFast.packedGroup 6 0x149c3308e251c46387c70e8e0f1c223864a9e4199aede157405383d707da0fa4b12812302ea0db475987ed0f9e02cc33d8e0719ce33940cc8e0086db0474330836d07a9251e00c8017004a007c947927508ee5da2343c6872d3e54b2418d4df040a239422d92612ede157432985ff050e0d5423080a7023a20c433083d5128e56041f683e906d9251e05383d5040a23942308661023a116c490894700f218da4a3ca7114de582452c492196e623265ba960916ed0db64cc83f913c62cdc5b88b5514d22dd41eb81f106da03240bc812b2b9920c6a6f820511ca116c9308355050e17dc33986490ca617fc2da85b708c2029c35186168fdb287450487ed13e91f3e5788b010fda2c5230bd4df2ede0a1c1aa8327003208dc96f8fc70a7e248485f975d10620fd493a93ef002a005cba686f5032a07ac09287cf0c2e02cc58d8af1160220e458c47cf823a1f3a418c355064e04745af83f901524a3cb7190ed024a1bd430b87cf926228844e896091445185e30b8ca316322f0c9e08c308c2f123c30b8a95175a2c04be38f388c2f123c0c086170f9e511c79c8ab28f9f29f45788bc103ea435237aca1f192e30bc64a8839177d18de1aa820511ca118422d80a70d461f3c2ff86530c6e1bd23e7c3550032029c3e785570ab215ec6038975050e602a3e7c0190d46052a37ad4df1d3224c408e801920023fec37a84af0b6e16d4930976f11065cdc7c487cf04ba095cb28946f1dcd1bd6a6f89e913ca0f544f383b108fe3f744f5861d170d18dea6f80a71262006428884af0b6e16d4930976f11065cdc41889df13d226cc4f2863713b60da40bc8491025603347f481ef0de920c6288811d0f9e5944a69946f11911f3e4cc878787ea4fba389c56126ea1c4c3c387cf0f365b742bb480383ea4f1a06dc803128e20c4349868f14322aa46358c8501b6029c0598b10928f31ec50a8aa518ce032c49bc561114920c64188aa1142231ac0fa80790a320bec95148318762071c3f98a1890072a9c50b8c8118f2473c63447b380921e02393d4df2a32034c84d4721a9be07ec49b4711a8be39d235fc017052642d2340c45b216506662178a1f1926321c5578b1701ba07c4065812b03324ffa107c4eb041e1654a2584cd0c8e19347e345e1a9be13942fd85f50a425ca400d8df08b4b1e0496b95a685773d8c2a48fb505763f0c1fa83e91d863ee42408fbe8a93169470b822f1eee0aec7e18f630bc21a047db86bf1f820a3e27d805b008a082426d838b2bca3cd479596b50eb6152412b928524d61bec3d983bd2b225ecc9f482ef051e04c439396328d03169470b86810bc23d8c0228f7705763f0c26d8fa1074a169470b806309ee1d7493c82bf262204042f185e48d7f169439045e18b4a385c2f08681846a3f022f0c5a51c2e0f2c7db98030a223e847de8fbf2c963c34acc85db25e6467c4708fbb08420bca2d2cf631f7a17847e083d105763f0c34082571f0a20cc761809923ea16947bb82730f4a5214a6f84c309660b1c25b85be8b4b57543ae92790eb60f4410384db07163cd427b86b9072a15242d246818bc24b247e045e19f7a0aec7e184db1f420b1c27385ff046214947bb850100ae3edc1e695e5078e1d6c17687108b9310b40804509a9be260215dc5c91c2e601c7d094df1f6a3d8c1fb8ec3007a1afc7e084d7103e17841d296b50eb6095415d926b1f0a13ac23885392b92142426688750c9a13cc7bb889d1e563edc17797b28bc3537c7da83f71d86172470b8f630d7e3f042a3881f07963ef47db806330063efc16384eb08e212dc2f0955f04aa3e1440185390c9a1a022f0d4df08e212dc275881f08424dcc7dd8557128e10fc2f045c99ec60fcc35f8fc11f6a0f4403885c92d691afe1f9823504621afc7da4721846a385a35fce171eee1afc1e68fb71f7a1404aa385ff058d1afea6f8f6309c6385c02b8547078e3e8416389610bfe25ec40145c99ec61afc2e48f768d7f3d8c40f83f71d8609547c2957f04e614e400e802527ae3e8416382a509d635047c845c99c2e57543b287072c824afc103875d24f21b043ad928724d60f4426a85471a5a34bc02b8ed12ae255ec1ca969710621a4c2e4812904d6032435f87f30e423b0c1f894811f7254347c2472184aa1c8235fc1f50d261d6c94294e32aee501ca5186bf0fb10b7ea6f82730706309c1c28fc703ca330471d82df2ca60dba796cf2d1e8e417c13191bc9e8f097c13290969e5b3bac7ad82611e590a8e15b82a305723d7a0b4c08302d13d0e1b3836d1775197e32f863c9e8346348d8883320ad1eee1b687ba9e67020c042818e85e73cccaa58a8b05e62a8a799d277158d2a260488529285521c6a0d8870922f245c5448ac09c7b38f44e793da9e1f0594787474781060214017471589c600fc92587050ec64c1438083ef0d8e1bf493f95130e2a1d1a795c4d528413c3ea8c95228e2b07c4972963b2ae61d1caac84830d1e46b437587149de3164ca6e4eef85920acc76085c31e0d3b96c0182849dc310fca964ecf9d9e09841298f8a9d9f3dc412d8f5c90db21b4bed419b83363f0c76781a11ff93b461e8959483373b440cf819b1ea53b46795819d236d2676860899d085e48b241fc38d107d291e1be89d908fe291a436c86d04c24262436d01904b6413a339d73706dd19065c4864105a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44925c3d4df26a12ddea6f936c96bb537c96f4b4da9be4b3a5a4d4df18012ce6a6f92e69633537c8e94b01a9be3a3a57dd4df25152bb6a6f92609057537c4154685a9be1a12552d4df18412a86a6f911e952b537c80e4a7da9be3f32532d4df2d852886a6f8df088e3537c2384a15a9be564a508d4df25a914fea6f853e9413537c8b149e5a9be37ea4c1d4df130526aea6f89aa92ab537c4aa49dfa9be3d424d4d4df13512776a6f8c0e9313537c4c44971a9be25c249ed4df127926d6a6f8e709337537c4cd49a3a9be2fc24b2d4df12c92636a6f924091cf537c47348bba9be22ea43dd4df10f521d6a6f8874918f537c463489da9be2272459d4df116512dea6f84b69303537cb944961a9be596a4a3d4df286d1556a6f8554921f537ca2c48dba9be5f0a45bd4df2c252206a6f8b5c90fb537cba94841a9be30a23f6d4df170d1f3ea6f8cc08f87537cb1c4795a9be1e5239cd4df255d1cb6a6f96348deb537c42046e1a9be4faa344d4df11011906a6f92e28b93537c43e447ba9be4a92221d4df25010eaea6f868883d7537c0f5436da9be268a1b5ca1f16e602cc58b42e5a9be110a0a2d4b32b5900aea6f8205014e05140158051050e3002015d4df040a239405392f3028a504c1aa862d0d4604743b3927b028e11740ae83c3050e3004a2c8015002e5d344b89427032a1874ac083d707d6195483f823720da0864015821b11e620d477d8059078d086e5b887c3166d00ae62d89b50f7200ac4bb4191885e17220a2c2e5043606443518205014e2394979836b0e5a0d540a28287040a1a8c1d5845d115e0db437a898d08f6018cb1184450e725424603864086db117462588ad133e0db421f847b14aa0bb457d43ab8dc21bd445683ab26351bd650f8c97185e2c5c9e08bbe8dc32634acc847a8757537cb938c42828b0b9410d86a3040a0514979836b0e5a029c1ea903518961cf41b6c99f0222040415f8c2c85cb0a1c97980a706da086c351820507e6195430c933706be0fd41f48191028a0dac396862d184e107437083ab05ca1bd2370c0a70caa186400c862d12560eb411b82290de90db610d86a3040a0fcc32a83f525e61cb41438c270c81086ea6f86a3028a086c277836c8baf29d428c8a7288ef3e0c228c2b121790b4615282bd1f363e4c1e58f9484374bcc32486530d46081405388e5028a0dac39683550c5a086c168439d854a0af47cd421ba9be504400a824f0026266c41b8287073a08dc503821b2e810e760388085008e118c1fc88af07ae114435d8eaf1df623cc53c96ad2d520f2c064856324d21f3c2eb80d885a3537c0a292f3106e504432486530d46081405388e506d61cb41aa862d050e535c980824b0d120b4411792eb073a118c99f894e873b41b421a845d115e5944043946f00aa114435d8efb11e63a4c27a83cb073a0ef2228c3d50cc22d4447b8f831d8a1b82168d4df046e31b45038463086a22bc2208cc12e821c2c02a83f905a2514c330932113322d449e242d1a0da22dc5af8eaf106a3bec47982d108a10646a6f86a3040a029c0a292f306d61cb400c8017004a007c94781910fda19249ea83f928220f9c23b9395293120c65bd82fb14d1063601294110b7e06341f347ed8d460814053814525e60dac3968191004a005c3168655266e186462690b5050e537c947801f004a034ca4c86410deb0f5481a8b890dea1cf40888e290f7f0afc080473da9062dca37ac99711ee14ac9068eef1e450646a6f801f004a005c1aa83270032194c1f983eb0c9606444cd828701a652644568fdb08f61bd2396c355082b0a1c1c9d4df236600945fa436ba9be4bcc1aa8327028a0814351963f1ce208c44d482870caa57f499b8c2706d642c462480f705cd0dae307933706be08c4b1f80a705c60dac1c98b7b16f22dc45aa8b47166e158c349873c872719041fa928f1896107420a86f486d7239411a80a706d619041fa95ad263239fa1b5d33704620b8c1af8235014e18b41ea836b08ba236c2cd955d024a2e2473f83f524761b843968b91172e0e4c5cd472d85de2ccc5a48aed16991b864cb88f70dbb1374a8d436bab1a0dac03c8a7514ca29cc5318a7114c2158c9f8436b93be26cc4f289eb13b627bc4ee818103de124c066828d06d506660cc8b788d0f57fca4e46378692044415d461783ce5e821b6c287260106660598b1a828b0814351838729be081400c88e5014e1a8c1aa8287028a06641b684af0a42148c487436d8af6301a0ccd6e52bfa14ccc054145a9be0814143835511ca1184053811d08b6178c2fb85ff24c2194c339976f028a5944a69946f07f21efc279819911e63bec35d8e9307963caa0ccd4df0ca608140a294d3014e2394230965128de0fe41eb85b50b6e4984324845b050e1a1c4a396e3045e1c5c03885a306aa0c9c33083d5124a07bca4d81510db61b7437087850e5a1b44a828b3905da581c31b8a08828b537c10288e508b60a1c2da92610d0e5dbc1aa85f70ce6192432985ff0b6e1184053811d0d46051400a944124ea185c33083d5133224820a2d4df040a239422d82870b6a4984343883106aa17dc33986530bfe0c9c23080a70d460664a0c8145217e08da0a2d4df06aa16dc93086530c920a1c2da8687128e50640ca96e30bee19cc2ff811d0032034c017803103d6051438b92df0c2e) (ReplayFast.packedGroup 6 0x4a14943878f0f560f6c1ec9081090a00242528d1b0c5a0efc2698d169aaf23746844d0d998a0fcc1fb84fb1b5e137c8eb8d671a3933161f584fb07ee34641f98dab086634d46e6848f10a210b43ad8761250a1e3c3d59081090e37240cb8cc51b722f6c67c83131aad33166d3842d10a21d6c3c790811b9218b46e584d39c8a5372219c3f307d60fdc27d848f1a1a134c6d584331b8d134e27d83f707d60fcc66284d31a1a36f46f28cc509a634346de8dd29a27123c7854d0d8926123c68a8d1908664ab468f875b0ec24a1c3d590f107b60f642438d0d0112149c0cf824f1a260c3415a8d0e998b37b46ee8d151a32348427292ad1a3e1d6c3b092870f5643c46628d0d0c5a57226eecded091e37746d58dc7a55a37346e387609bdb10cc6f2c4311b6137766e984df1acd374e2478f59238236c26e3c19d234d36f62198d669b6f123c67c91cd19fd369e2478851085a60026b3cf59259a59226abc4df007e0ea43ad92871eb2372a692c3cb21fe0eda014c3cb0052341697483b68603116c34f8300998b123c2424bd9885a10cc69d452f87960eda27dcd5709f637d45ec8d0507e636dc1f58dd307ee34947ac92870eb657546f9877b0ed22f6c6e38ded298637742978de497b313ec6fa98071b6e2f646ab8cc51ba60fdc6f68d251eb24a1c3ad8cdf298606446ee91d91bc9331627d83eb1be92f666ab8dc709f637d4c038db7092612441fb83eb1a4a374c7ac8bd90ef60f2c3b48df304665b046b34bd989c6441227dc4fb1aad1d1626d83a489f713ec3a28db717b2371c1e696c917b52f665ec8d250e8a36dc41984fb0e8a36dc1e88df30a0237945ec8d2504c60f046f6843f2abe10846ee4bd997b21bf49438fd319892f6e249849100b20f341dc4bd989f600dc26e924b17b601347e481008e8b36f41fa8d2489f734143a28df3299a36dcb2f8dc709f62f623a2c7451a4a369c6db8dbd87d237b42408dd29b4f37b43a28d251b4e1c143b193052bca06441e58de52a86371a6d3c745302a34926ccc4f50926124402d924b2be20efa6bac4932aea43943c147458e8a0fd46db47458e8a33161f68dd28e8b011c5ed8493091e14a41ec87450f052f6e249848f04ae09841f68d751b4e374c94d83f5037214a40cb8db71bda0f640c891be97b3011426d88331a4a0fb46e983a517af4b347e944fb892612441e58de51be636641198d6700b613ec1df87710e0e605415e8d25074e04025eac07910064efc0a84bcb8a821552487c24b0ce6243c25d84c3026e3a8a5dfd49115412eee73296b51c5d2ec6b40906e967713ac451864d0a6906f60c3835303792bce389933294ff20a4b9696028bdf07e42f749f7846a0e7a390d3dd2e220a9447a8f988e27006404280830e41055e5ec8a7f02ae1c4c17b8bba8e971d5c3a54937a3f207b2389cb3b17b229fc389878d15e6042408e89f706920aec1aa8bb102f219ec03c8bbe8e2724dc5ec8a7f13ee2f6c5eb8cc51676152c5df94b308b62f2c5ea80cb02561c4a662caf317b62f5c4fb8bd914fe07d459d80b30e6a2f2a0abcbcb13ee032c5ec8a7f03ea24dc5df80791006055c36786cb17aa1b7c3c28bd72c062f4c1d7812519892f8e10188e497b35e9449b4907920e038a49bcbd913ee2efc5e580cb17c629fc49b8bd697c727dc5e580cb17c62f5c2b0802b00de2cec5ed943915e52f8e5ec8be3177d31e6463931897c72eec5e589f717ae14640e38be317aa01c46c74b2587ae4e0a545c2f705d62a2a3a0ceb919a10bce4a682f28ba313749c2450fa7ea143c6214281964a1d043248c79003200ac34d85d1050214d483f82370dcf09ec14442818e820a04592865318f20064053802b0d3612741f481db03ba49d400b82510b2a5b7c2df8dbd0c1608c437345d198f20eb2140cb2529a62c943a0864918f21a6c2e882811be22bb444082369be31d04592869b0d064f5400a8c0085032c946f88281002a4f526f8c69b164a192463c80190a6917465928c79003200ac34d8df12ca61a6c42086491f8e029c93a8013099a16fc1ad8685048a17426f8c649046e26a4396853d0d091d0663c869b0e820fcc32c861b0c3e409a697ceed199e0f523a0cd2f164a00ac34d82890e8219fc14281df093a534c6a0d07f046d1d0634d87409a5f2c9463c801900561a6c144827b044a21043e388750cb134b615282bf0135339675e825d04c63d72660ce0f1c3a389c6fb84811c453256820904308ce411a5e7ceeb033a42422b4c56905110d865e7836102020ac404d436185660d82649ceab05923e0c12a8ec08ad315a49d54b25964a0fcc32d4b25814e00ac34d835b0c3e573a35ac6b5061205e45924c4b845e312a63cc5590d3613bc32a861f0cb6029c015835a968b2db45338b6b1d4e2d12634cc211899312e9c880869893537c71c4c43a9be3b22618d4df23f903f6a6f80fc95d3537c57448c3a9be230a616d4df213530a6a6f8e0890e7537c43948ffa9be23fa575d4df15d525eea6f897a920f537c48346f7a9be1bda427d4df109d1d9ea6f87668e1f537c3874c21a9be51524a7d4df129d14d6a6f85348307537c0c14c0fa9be4822223d4df088d301ea6f908a9803537c75f4bf5a9be51aa20fd4df083d2fc6a6f8fe29787537c8f74affa9be2bfa5cdd4df28052e5ea6f940c8c57537c3154b89a9be)) (q (ReplayFast.packedGroup 6 0x136408887928a130fa41f984931a7634fc69a84d90f26120c69384dd0a111cb60ce84d88d6306746ef44d989262c52242c029071256e424984851b6a351c1318b70890b00a4adc84931a8e2dc4014825f04aa366cae08d6a8867123c0d0863909110f661db86a71a010e2601484331a0e0f64adc8d1481db162c076838887b334741ec84d919cd0f6668e802908661214a538d2107b2348c2d195d50d721d6c685928517b631b468b44d988663c3c68344858c5a1214684848f11ba1d844298d1e890b1214014859309b1121601484852f123482242c48509b3346c2108d1e890b18b41ec8d2309b610cc683848f29ba345c68f83cb076e1db494287ab0eb612243f181970626339a1ecc4331a0e00a427583d9090a191c329864d1a3e207c2108d1b2802164ca6e84411a2e310c3968fc71a42342c26a83cb1a1a000c1f58d18890b0f6401484eb0866341ca538d211a3e108468d859329f253742f18d251a2d0f6601484eb07b212142198d0700525004a53919f29f112161ec84331a0e00a4a00843f1a2e123c31680a71a3e0c4c2428ce709b21e9a1ecc02909d610cc6838493091e124468d8d570eb64a14943878f080a556c20384a9094e15f4687800b07b2084ca3c95b1077e34648c585c10bfa187c44e8d1689f71dac3be8fd28867342415e8d10884f0f2c682935a805300a43588d1f00521ac43d48d070866348c21384fb086243ac1f48d188f5300a43588d0900521ac421380510866348c27d848f07d2346468f8fd30c661dfc3d582b30912343c0cb87808d630fd421346a78926124466e442789f6109c3fc45679fa636aa213c42709f610b46624427884e13ec3d480390f921a9c15f85668d4f1ea421380390d4e10cc3588de88acf13ec21985671b2d1f2621984fb1aa2159c6aa47a989f610cc6da8db121d636ac01483ed1a29109e014843309f6109c68a8db51b621ea487583ed1b551ea62138cf71b6200a468a84fb0862108c6d78d311b4e36b2213c4fb0f521f24216842717b2475c67f8dd71b4f548c1898da380be017445e47c98f5210cc3e48de91aa20114358c25d0d611f263e484fb0086159c21982c11b2d1f263d487c9086613ec6aa8d4f1a4e33ac7f295232a661e9c0318d43250a34346a447c9886613ec02285671a7e340c1d38de28f5313ec0148d1f085a1a9c0228d088d630fb46e6456789be159a353c4fb09be00a42198d231a3e159e2b38fe489b34a145ed425dab7a3f4a014c4fb00521364353825d007e3f841d487610f563f946eb86a704ba13ec35880288f27124c64346b1807e13641d487610f563f943ad927f1aa20b141598da31afa4a5447482ff2ae635c212ec4fb0d621f241f4825d02061ea212ec6b10f920fa46e6879304ba372a3d4cd4b059234d23c9c6b10d4e00a427d8da71b9242043c987a91fca37326d3c3e90f931ac46d586a7005210cc27d84931b6218cc7f287ab0f9254fc6b595b306be32da6a2d8151a8d1ac635384fb0052124caba877f0f563f946d884932aea1dfc3d58fe50d6242046eb8d51092655d43c186c9007a098c16494fb1a76065c7264d0d89261244b6046a78d4e13ec662cd51057e364a353c4fb005213642498633085a108c21886a704ba36b41f48d4d0a123722353c42d0c6613642498daf07d2353c2848dca84bb00a427d863309b202a4249825d198a343469383e90d4d343624983e92b6e12d4a6e8d490a1236e2662c4331b52028c1fc425d8c66136412e87f99a8e0afc6c3425d87d2124c12e8d270d4f34d4284c26324e50976249849129ea56dc25984b526624e0c2848d4b1aa655d493984f50ef609743b48d45077e1fe402d8d428a13124c01e826324e6373c6cc8d5b2a6633e4af984a4805310cc27d8493091e12440148db51bc614246f484230862376c69f95b707d253d425a8dd11bde537404883db1b8a1dec27a8769077e538c02a95231a0514262198de3005236d42848dc507d237446f48091086613ec249848f09a60f6c69f877f00a21ac493a9081096a43a2284c4330a1237bc6f180291b6a37a435383e91ba11a9e21984fb0926123c248809109a60f6c69f877f0ef61ac43d587692102121ca718ddb032e0c4c68144d38122124c24784d28a1310cc0148db50926123ca7a8d3f1bd20fa46e8809109a738fc68940298866378c27d84df086600a46e285091bb6028c6e884d31acd028e21f83c30146125c4634509886613ec21390810d621d844288de8805310cc0148def09f637a4428875b250a2f6c11a8d02805300fc27d84330052134e2168de8894b098cb20443387e6129468684fb07d633141fb8d15086634c46d88f590efe1dec35887ab0ed200642698dad08464202269c0f51b4e36a426984e51b8e0edc6d944d39b4e36a4249849109a60edc1dc86a71b6601646ac823319ed134e6d38da91b62134c6de85089b8f13946d983cf2c6e33da284c0f5083a369c6d484cd0c4214cc9c58509062636cc1e78cf69b7b124c24884f3077e015402c952319ed134e24784c3096a134c67b8313032e1224316855a89a7124c24883cf00b241d46d944a59a1a331427d84df094a359c8828427085a2f646eb80f509a637046d3d4dd087e12f41e044d3879a58dc67f44a59a1a331421983f709f6341c252842d1a3d129668f8493091e12446ab875b0ec2) (q (ReplayFast.packedGroup 6 0x28e05183eb0911028e6f180098a1212241c4819b091e169400481cb033a121c3d387ab0f1e1d843d4930507d612246e280a31bb5072e2448357033600a42d18d3318da0fac3378d291a7e33a435c852d1a7900261c4819b09120d5c29b80091a7a0fac69f93050bca1d6a004c389033600fc338866b0926123c0e881cb03aa075c248819d090e1e9c3d787ab24fe4a1436c86c90ec22f6c686930511ba59241d184a1093e0efc004800b27c602d408980e10d9e1b2c36686df25621cfc38e8bd304e20a9c15c83090482099a337c4950052018cb1192eb221e266c42091ff0c3a16e22d2cd5106ae34ec15e8d928a13066c284842f1bbe10a46eb85a51b8219bc29b8de68cdf066c284842f1bbe10a46eb8665aaca00a2284c357033634ec69c84211a6e169469985370a1234f22f2d28517b6343467482331a51169605184888a6f066c26a8389007e0f2c68283a48a1300a41ab819b1a76108469b85932f1234e2244c3570712066c014848f0912373469a8dcb033a10bc24387ab0ec21d0c9828dcf0bca3742244c3570712066c01f80291eb21dfc3d585090a6e097424485a50bcb17fc4bd94a68b4b066c1c48d6709aa0d5c6f38d131a7914de1c48f59250e1d6c1ab819b0a6e34ec2108d370b4a34f426a95d5220a33a41e5851d1a6516960cd839b0b4a00a229bc19b073600a421784291bae14dc6f385a5a94e17fc4bd83f88a6f066c26a95d52d9a33fc1e5851d1b8114261ab819b0712377c69c842f1a25134e1d089a8894b0f2c6f743e591d616f21abc0290926123c24884a504060d5ca658cb908be11741f243578052129410183570b264c9422e97a507cb23942de435786ae1294081920300de560423983e50cfa117498344a586ae066c1cd80290926123c24883f9094a194c13291ab023a16f496894ad08b632e2252c1030926123c0e581d503ae129455e8c8b17aa28ba252d41502390f9601485a30cd6124c0e881cb0cca12446578b23197e0f9461d43578052124c248846f08260d5c08e94bd2f4a28b46448cbd0b7a00ac65d8c6705f254921abc02908de104c8d5835703360e6c2498491014e52b403785bd08b6529c55d8c8928be28b410a807918b612161528cf088df49ec0379518882746ac20985bd2f4a443c219d4ad0239104e053811d2f4a17921f2c33b2de90d5e01492532b620f941ab8013002a104ca5b8484882700a4929859501e619bc24981cb03aa199499294cb0bbe11bc3c991ab12c2266c42b9721155a5c4c64743e587ca00a40cd839b2b621654929821306ae004c02484130baa10cc2e0861f0d3228c429f980f1106602c1f58976886700a427584e71bde0f4468144138b2a51e4a07883709d60f144bb4357ab6216543c085a52b4e0d5cbd285bc87cb00a4ad8925307ca52dc2198413002a12160148493091e12441f38cb92822116c95444338052124c247849103be027c1f38cb90d0250421f2c02903360e24ad882ff0b2a03cc109803f2996423c1f2843303be1a24242819724a2439c421835719de232c1e88d72890b00a49298595264a177c079811d0242598cba644338052494c2ca93250286423c0f58433023a058c786895a886700a484792530b2a4c940a181ff03d5104e209878084cb164ca8b419b8712121429b819b00520fa41f9826529a610ca244c4a51a7d10ce01495b9086634d469f8d751a4d10ce2198db7094a12246a884d31a9512966f484d31ba112262478d75094a3734382819d0f5a121a219c02909de49d400b84331b9a35446ba8de8886700a421284330a12164c98d872d087e12241e792171aea33e2396cdcb1aea378a284cdc91aea376a244cdc51aea36e2219c02919d6353c6a683cf0b264c6c21f8d4884cb373c6f78d751aa5066e29b83e9005214dcadc8389091209942198d3f1ba236940cd803b0a12097c6aa443387e614da132c4890a6e0e2401484ef2b721dc411880291a6a37346cf8d5b0076067c21982650f4e1ebc94286c91a1a539c6dc8d6d0a02230c29244898a6e533401484ef2b720e24247923b0e5a08c43b88d351b9a352c6ad819d04c6605437e8705250a1e3c36387ad1a1a1ea4a7384891b7237246b6862d0a02230ca7c47718052124c24795751aea1dfc6938d510f560674244862d294e353a396c0290e5a1db6adf84c70bc24f62396c0291bc617fc4d494a68a6f0e240148db10eda36cc27382311ab214dc6d58f590efe1dec3d587691a1a36a428085251a8e17ec2fa872d1b6a1f244c093688a6f36c40148b710ee214dc6da477197b208c46ac85011b5234343fc877097b300a427385250bfe36ba5b8cd9b07d636d421987af0ff31c1c6a2476d8ff236d41c4876d0e0635123b6c7ab0ff236d46d78db1090a0e245b88cf70eda36a46a384f509a2124c248803d04c603ac6cc86fd0e0a356494286c72a660efc8ae8d308edb1fe43b64b718a2201c41e78da910a731b411b47f99b5e36c41c4802909d60fac6d58f590efe1eac3e487e388e25c7425b93728f9300a4247862d0ca612240d08d9a8f531094725476d9b620e240148db50866366cb25876d0c92193c44e476d8052522cb25472d9aea36aa26cc189023d121624284d91a620e243b6872d1b611db6242876c89b3121426c876d83fe06ec0c48493091e322a284cf59254e53ea26cc3890a12) (ReplayFast.packedGroup 6 0x634149842903f62c0416e82db02460f9c04f81eb2d1a08da214c01b004e0fe4214818d8c9e165414f973f031910a61f085b70b2a5a4414997651092125c17288ed13a90f86013801b07f2193c324859504260f84a3c85d519ae17fc29f888316ba3cdc4468427aca208da1f0c02700360fe42ca864f0c92084c14e89cb004a589429a43dba08a45d48bc8f1b090245a2157ca5d05f2294a013c595004e0a7c00b93d4804f0c3427786490426009c0fd81c307d21512013c59506aa13bc109853a8037193c32480a70b2a0f6c1aa928f053a4bec14485dd003613bc01397508037165405383db251e0a741aa828925f656b400d946f008e1c8c3418c4a80370f6c1aa82890b2a029c947829d25f656b418680a9247a193c32482131336350424e801b03be3ab439984d280370c9c32786490bba0a2c10985a3093a48fc0ef873300362ad41f082af080f274458a9833160d0abe15782cb1262582c0889833190d0f865598b1b02120b2c157c7310e5e1bb437187512cd60abc54f43db8b2a029c947829e87b3193c896418d804a0f9c89684b303190efe1b983e6877309d412443b78af60eaa1d3d4d307f105ae135816b11050e8e00a961c871309dcb9b400380061eea1abc0030de50c2600196c484cf000ca3841d98006076212ec0030f6d07ee32786490755075eb5b929483ab07ec0dd962703c62bca0a5c6990295073e02f945e8337187c57d40ed814e16f2051d0c1133a06447f9407d8686073c72e402988a60f0a006c6050baa0a72005c4e710821332004c1b10e1d00165be89f100f229da001c029000a139c0018501001254ac05140098016377c00580090336000c00580050a0200a42738009001a08d44618cfd1a9e35bc01c82570a56557c2e88421085e18e46ea8d392a9e3682006c003000a140401484e70a49002e00280030a5a00a2001c0031a92000c6e08003000a36fc01485ff09ce002c2f98dba8017000c6df800500120fd46d480290bfe139ca61875b0f1e03b4a3c8d7a800b000c004800d000a0fd46d44005800600346e08003001a36246a48005057a34ca002c003001a00146c480f5000600346a48009056e12ac6ce4005800600346e1800500120fb4005400d800a01c4429400b87a200e4249848f0922075421088050eb61d943ae92870f1e1b0493c8407080a003400584a9094e01f41f0931105f6362a0eacdc903aa099a002c1d70006002424780051b2233cc6c4806307da364ca918d8b1a560fdc28e842f1b2e3634add8e4a800b00146758009057a0a9415b8ce919e2160c67a4005801200146a782bd056e34e437b8da0800b075c0018009000a09741d38d3284bb000c0eb8005057a3522002c009012a018c1f6952307ee14740028043057a4c7c6a5825d1aa900160048019008e34ec6938d37084200120ebc0030052028c0eb94d31b52351c03195231a620af46c341d7801200a40eb8cf68467095cb2041d789de578a0eacbd72fd9072e031950881ff139caa4400580060024249848f09220fb446e875b250e1e3c203800d01ca0f6c01780631b71000e07f8005000637841e5852f250a353c3ad95e483370fdc6f140ff8006028e0e58dae800b000c0e58daf00120fb40cd8003000a1dac3be8de31fa6372a002c51100062f6c68680a2800700a400285932f12000c00480ff07ee072c11940ff81fe072c0ea8dab09f60d5a0eac00301fe0f2c6e78fd30ef61da40ea81d6846712946da41d1927a1122002c003039600140048dad07960f346ec8cfb033608cc6ed8d5d1a1a1dac3be8fd307da3722001c0050396000c6d680ff1b92099c0e88d4c84cf00241fb8dda83a33f4c96695e481ff0fb400440038396000c07f8cf70d4e1dac3be800907ee0fb42b38db481ff000c0e5800907ee0fb46da8dab1fa61dec3b48d0d076e0c246ac4095812a025c6144003800600a42c980ff09aa13d429792850f7a00a4aaa85be81ff03fc942875b2bca19946a940ff892612445ed8d0d077201540eb81d101fe354c1198d4283a334341ec823119d903fe00480472a1200640af816710fa0af401782b101fe35da001c029099e139c0018d0d0a5e0f646a981d104cd000e004928500061d6caf283ed1a95072e1fa8008800b00241fa80050712072c6984389800a361c15e8d4686af34346ac84931b6655dc1178cf6839700146d781cb01da1e443b48d0d1ab20d5ca998cf686af00a4249849100b2538c1df8db309e60c520e5c009009a040c6bc80f30f0201bc0e54309846636ca0e5c0092bd200241fa8d30800b00142108ddf000a108421481cb01da1e443b481d68397072c5ed92850eb657540148de71afa139c2ff9478839733fc7878d3a800b00143ad92850f1e2f6c686852f1c960c22002c48f0922072c2038405000a128c1d441cb8f221da45ed8d0d039614bc184c0a303af14bc68681d7046a099e69e95331ac1075e5ed81d71a020f2c1ec41d78052139c2ff947919d6121467941cb8f221da46868bdb0052109c05181cb1a0233b427385ff0a0614920e5c043084e1e443b481cb03ab354c0e8c2bd1b29072e686823303361fa46b2419b87ee0022051ccfd1abe08cc6f0400986ae002469c80090a120d5c1c48493014613643588b208147028c0048489071256cc358850903360e2498287610f56123c24388171ae1)))) (q (q (ReplayFast.packedGroup 6 0xc64127403989523e9407f85011f5a00e476083f11f4608cc7b0955f03220c547d540ff80723b041f88fa304663d847d780ff2592385207fc4a91f4a00e476083f11f4608cc7d58f612abe31b407f44a980723b041f88fa304663d842768e15099612a47d844ed9f46206c7b044a980723b0441983cd079613cc70a43f180723b047b08fad07e63ec424083e91f4d08ce7b0826309da3ec201cc3f709523eac83f83f51f463eb401c84211f5212a47d58233045e0fc428e8fa487e30fc47d742339f5e3d841fa8fa31f62385411b83d104665ad47c18261013247d42968fa1189a12da1f8c3cb07e100e61fa8fa31f623eac7b084a90072557c13082571f423e0c426809923ea12dc296823700a601bc1df4039862a14047d282351c2a0f3401c44a987ea3e8c7b080451f5a3ec4080863303ae1d7c1f78811095114b604c87a504e655441248e99051100e670a839b0072486c7d045098c9a0eaa265d807099513ee00c84b109761762279c2351f5d132e1fb83eb1d823e9c7b084cb09db095406d8f8289973b047d68fa309c65584aaf89430dfa267c667847f250e13ac32994fd2b923e0a1f8cfb11eea3ebc1478f6081ff600c031964b1f5a0f0c2ed84211f5100e607f8fa3133e00e47d880db07ee3e0c6588ec0807303fc7d1899f2abe095c7c180ff1f4600e426583f101b63ec2269c30d06c1132e7d183cd1f563e9428096930996211c634855527b24d5474b81ea8997125c7d543f19f461d1441987651d821c1c26940ff87e2570407f43f19f06139c7d180391f5617fc2768ec10996194c1f894f90b763eb47d38fa90e363e3a276c51104aa1c543b68fb089973ec412b84ca81ff3eac7d88fa30bfe13b47608833079a03fc7d244ed8bfe139c4268495110108ce1e880390e8a4ef411944d39ec23e8cab08257095312a47c144cb9ec2558438287630e8a0f341e88fab1f4a3ebc280831508163eb20dec1fd037912a61638361094f0c34aff809909860ee414f8aa1002e1592252c11d0201128e2d88100893f07ec790449d807e00e40228df88927124c1499258892738bcb168e0e892304340888a54883f0bac531414b8032052a113c22717050c6e0bc823b09950b7e09581f500f254c2108c28b2499074634781d10fce197c2f587fd0cda59520e8c68f0fa61fec2b941c383b641ea08bc41b2d7a1aaa06dc0db28fe02841448539125a070c2ad9369022e4bcc16f8c29046d070ea3f80a1051214e4125869d09224a7206dc27301b6124c11b40db8a72036c08b855b03a21a6c0e141d18a72045c2ad95d317c6594206dc92d0a72124c48e80db2ba63a4461440db81b614e42ad84eb0926247413b892d03a2125c24a8211130e0c5c9214211927a07aca6784632e6a257466b41d184e6036c1f5938304ee1c8c29c855b09d6124c48e83f7050e24b4108831b127a533c24a8497233e22cc0e883650c56490a18dc94d01b614e42ad84eb125a076c4c38b9b2485036e249891d0ab2124c1fb827304ee0a1c29c83f3125a08441f593cd092a125c06d8c29127a07ac12794cf0c3e26ac5f3973481b7029c31685390422151c0f08987301a3a4418d818b05c23ccc4d584ed083e2a1445d8ccf16d20f549fc833d01b5124e29c894b26d1070e13b81170c3e0eac248947d03864ed408e88f8838714e410881c28923187c29c8211061a124414482770756195c27581c289230c3430f8657061a0e1c0ee8539042213ac2ca8875203e0a1ca3f80252dbd123e1009416891314a41c7924b0ba2169c37e448794d602cc52b44859796226222cc2931eda0b0484843d387621dcc1e9445380ca4f9a214ce0b1bf209846ff41cfaca2073ca2f805d01850a363048c05185e0a3404d440b8322557a1f0c0372fa50f66211842502010efeb2880472a120dce38587b10c810a4e15e87be8427080c47641d789be5c520dfc389116e00941dc8a6480a70264a374027a522204200dc0270b6e193c32481bf19ae084c329805300364e4c02986530036009c2db864f0c9206fc66b8213014e075a109c595061a210c012845883af18b44758661023a3dac7fb8f872f261b720dfc0270b6e029c324865300a6165432792532c9a53a414e86ab13965b641868017003e2f0c93a81bf0036533c9c983d50cc2388449041bf8c9e014c9da40278c9e194c2ca8213004e0a744e580250b7e0dcc277801b031b0f9c1fc402780a61654b488653031a009c0fd82dd05b651e427384ef0836048c11b80a700365ce43d9841b0966085c0df81d707aa2dcc088892083af4e4c18695a926aa0e0c55041bf93220af47fa40278ca6009c00d80a7031a014c2ca969128f2139c20d8123037e0a7c0129768837f1a0c18683550dce0a249c88067023a4e4c3308ff5037d06362ef81fb00a6514495486490c9e266c32981d724f60154636980304260dcc474801b2ff248fc13593930cc23b2c7c38f7b08163daa029c653004e006c14985952d22193c109818d07f2005400b96e300a623ac1f081fb0bbe54b409183be80a7194c2ca818d002e005400d802707f20a4cb488053045e5af4a96812307b2118a029c653031a029c08e801b004e014a1f0c6830dce4e42149c595053a005c329818d804e006c2ca83f907c212cc0c6829d139600941f3418d87c2139c259802700360fe42ca96910c9e) (q (ReplayFast.packedGroup 6 0xb2046c01d00260dca03dc05501b63bb202ac09324023abc04983f31e7e075c12a90d100aa3aac23895bf04ca0fac29384c70a662cec92a90cd2196337c966953a80ab3abc15a83f31e7e024c0eb825521a20ea422a802310a21d94360875b0f1e4a14216825507be01ec25e83eb21960acc85e859f219a015423390c9080a10d41e0407ba50a09541de90cd00aa43241f590cb0e3642f478685c280ab1e3c94282551ad2081c01f8103079613d4204843700aa02342258e4700f60354a8e80d70611112e0b28049092e533cb28801902321a2202ac05500b2548c72343bda64a537421a90c9079613d4a7183bd0dfe391a1efc57d0b02433499294dd086a432478794e31c8d0ea642887610f9a10b4271802311fe26d431686510bc617e42d989810afa0e2e00c889883af024c80a808f1d5e0fac8208531208e0ad41f98f3f03ae410c1328eab10a21d6c3b087cd085a137c105838b089612f42be8e450b2e18b432886fb0b66178ca179547201213dc22a41d7807e1084bf392870eb60ea40eb84d507be3aaa225c0f504ca3aac20e885108ca5f9215aceaf07e600e47578093056a112c1648eaa889700e412a84eb0af6114215aceaf283a0ad21efc76d08a90ad679f8093208e405442e80391d5e3aac0eb82b50eb640a494383eb208253f423297a71929024e7578ef707e615041f58f1d1e463c4c77b8f171db214c4049842d11ba1d6c94383df2fce119478c97a7089515062a08ed88bcb13ac3f1454189d60fac78b83f31e3a11c478982531e22194cb8e8023096e16eca7c8f070e363c62252c661094903fe2a080fe8bbb1a543498b6a8bb71a444008e8a8bb3593cb334259b0120964129825f1e01174615d91cb057a4de2262c81f266a02640d681b3126a00bc26282750885020e04194d3058d020e02594d30106048407992428107207c04181b3035a02fc3208887039d020e0258ae50106394a2dfc2bb26ae0af4153902a8b73441c2d38f4b2125169e1308eb68b4b23ec06d8ee28b07158c064925b276e09ba2bdc59500361702284c03309a22a22253c5012d2512463238508891f0804247873b22f912260128723053d0f6e08e8039043b12448b74217823a582c01c411b8cc2047401c404f8b7a128a01bc01911065292011c0371cda08bc011804f0af5008e0119045006e39b411a804f22f2454c02295610e0a1d8c08d8f1b0e8a4c14bc880632c96566425d821728be00e42179174842f085c01b8e6d009e00644708b4d120e0f6a08dc023208a085c01b8e6d046a454cab0870107de1c143b186fd008a0e2c851917709ee013c8bc84dd04120fb48b485290fd2591c24491dd0df618b48bd97910afa16e4bd281ca8047013c0118944809f0fdc78d80371cda601c82283eb01b608d48b490cf04aa45dc8a984d522ea4114a79894324aa10b40d0917b04ca450a01bc11b0b0645dc02782170b0645dc8a9811b07ee008c8ee83cd22be1404292904509c654d438287630dfa4a1c01b91752abe075c92a842f22f6164c01c88c32662433c1f6846529fa45a2011d179208a008c13091432bf200e425388f48237160c8bb85a5208a3c6c01982312146015c08d80db219e023c10e826b1485046e8228f1b22f215ec8a988331e36160c8bb85a522a60f348af82170a02149498c8013003e5e94a59811b22ea0f540ce80388b4b411478d894504aa036c86745838b4a45e42c190a3208a16fc2d3802304c20264139824925b6450a2d3c2170b7e578c2d391dc8b7f169c82285a522f23c6c419857b22a5169e2c190a3079e31b48af45a587e641148a983d101b6433c8ee825507ee3c6a2c1c51100e2086411b457b87d20fd41ed457389ba45621cbd43b072e4f422b3c9bf158a2a8cad08ab88acb224c717432f865e34b461e455b835e06d40f5455588b652ca29ec045261d010e02180412ce9121eb30811d05750f4e960880283ab121c14484870c0217fc2fc94f507e60fd427483d30382589c3d181fd299a08c40ea8bf5122a2c6422d84930aaa0d84492877505da01e45a343d3a5e6121c00c85ff29ea0fa41f983f509d20e6c288836327065334276853d2e4e49d4230845b002e4c6c1e985558a763abc0c882c105a5121ea7a83f5090e07041438ada890f0a1c2ff94f506ca0b1a1e9c3d507a6279c4d989e90c8627aa1e9c3d50aaa121c5c78b7f16e62e2c06583d2890f0f5471b92f90216121c06a8a7314d229bc1e9c56107a51556660892100f229b4538960914dd151634a869119c514ee6728ebd1ee209547c5453795a632a403c8a488a6b01bc1ea419185920a4c0c8452f87560c4445b43d987b248a42188fee8a5b1f3c11b451d85860b1408044f3851208c4399437d86fa291c241897889db189c2aa44cba51e4a6c46b44a995ae2a0c9b38a9a89170d8cb4a862928824e7a1f8c0c901c24d8c9f6431990d6219a119c23306320fd476c43198072534c1648190846700e4a6981910592601c82583e90466534c0c880a90072411c47b9041086218cc04883ad096a0c64a67841d08ca336c71a848a863302a40ea8281165508cea698232862b13741318942846708cc11794cd03220fa401c831500720b2482390492012410410487b4862b0b2482142338072534c0c898070592412a0c8d04d23020fd479183e922da0fcc240918681ff) (ReplayFast.packedGroup 6 0x3249ef86cb04aa31143a08933199a1c9eb00938308ba5a147e544d38bbe1a545938a39023602cc0f881ed0eaa1b4c26980de8bbf334c34a8cd1005631cc17c85df0abd19c634a87410b7a047460981008053117409c80850bb600a433846958d2a01bc56246958d2a31cc64b8a39014e334ca4a82f70ea21b7c56f8cc90aaa2fcc6684695992e28e40378ac500f207d408d8cb3256e1b2c958947b188a5f0435445df80de2c9c2ef8a390236134c1a145df8d2a5e94668455f823a304c01c407f942631cc2888c5918ca1584065855f1546177c16f880318de1b2c369845b0f0a1f64b01926d075e31dc03f81dd11c9157e101872718ee2394bd2845d0abe31d2393c0cb0ac2144493687d90f1608d49ba8d8f18dd1c6e1d187268e2301bc3c0470fa7064e2c1ad46ff913e01bc7264211887e0842379c39f2c965dd2371c3330c3e2dba027c62d009d1b76249829317620b047b383cd1ec91b6630d86190fc11b4671482631c6d1b2608e8931007100a693d812101ea00a2362c2fb004512962ec84a48d3b1a8434e46bf9226461a318c16718421d1a314c6291cb6397a314c3cd07a2449a2adc59f0ab5178627385e1111e17d42fd8a208bc325ec329881f0bc1176e037881285e70bf46324003800601c418182f302ae158c96180c90bbe176caa288208bbf31d462c88a515450bce17983030bb631d462c8aa318ca59f463745db8bb62b1c6658cb505be32622edc2fd155e2b0c0e38ab8860728ec4df82fd1425000e9618003143e28ec7868a2b0d7e071c51a4003a586176c0fc80710d2e177c07086d10ea64dfc36987d90d961e14958862902ae158c42f8ecd25ba53242688219272217140018631060624049d38cb51436321a35fc45d28a118a62ed81f900e21a5c2ef80e10da21d4c9bf8327003201bc96181372cca256463e93f48bbf01bc03880cb16424e3c5bf45db9426176c0658c648bb7284c0378b0b03e201c46328c7518b21584450455f838e31ba2adc43f1fda536a243c3c108770b4c1318f048803533ca2f884f292d0f0684b92330782548c20043c18782100608082bd230d0f0600f963724650ec64be91428597141401142718ab6209a108c3c1078612f47f6412f8a02551a096ca8500450496079948700de048208dcb79024a29cc08d8b9513da0b7c5c241258a6a27b45c7811b172a04945cf802b2f4a2dac2348b9c824b2de4bd28b9d069a2e3c08d8b95024a27b42e38b852cda032c1d887990f3a1f7c3c488e30cd21002092c203171e120c31689ed02362e5446c88d503a604940e68131025a04bc5a788eb173a16ac1088b6b25e62de41938e95015e02ac3529601170a3c3437e83b120e6481ca5380eb24090846346848303e20d1c9c68f3b0eaa040c369943482372e3c08d8a7308ba580408d8a7304225e945ce421196d6046c53989ed00de0f540f88271173e2b74241938d0b561d442ed872f173210ec1b2811105f208441654271823629cc22e8be28237046c053827108b627b45c78b9f173a16ac5bc814700f216f408682fb020254643884271ac022dac08d8555173a1afc4f6411b8abe046c56e814706ca121a08dc3d50212157c5cf834d040a1a8c0a392f306c6046c2ef81432d7a4ae43148219051614bc187855d04f607ac59f80c5046209c48cf8725173a1cbc17d93ac8d7f2fcc5bc455f828e157c08dcb4f05da046a2afc55f064e0cf49798b6a8abf00ac0a384870bbe2e3c34d83d503de2dac1ad82f706f2187c41e875507562e643c5855d0326605c1eb89ed26f62e1221dc3d5173e2dac34881f30abe2d6a1b0c3830511026e1b0809b057e10ea35ccacb159e152c53746b195a6484c53a46a9850e055a353cb911476334465a8cd5104a2ca2202c9a7050e101234ec5cf0c151a161b192f284274bfc8418212847f1fdc11f826e8d03076c0f08e892665001e27b80071e5519c601289108cdf41ac96842d59a5a102416982a905a919ae4a88c5b056e0852332c7cf296208b232fcf411e4d0cf619f833d07a9190e0158f3c876b34b41da45a78b4e5f12010c34d004105a609a81688c57082441f41838cfa060a07cc273181d020607c80808a67005429942b59d260ad22a2c6970a890ee604e83b887c301141f04629804a1afa0f2c1db03c915260f185488a83078c2a04627941213322ffc38d0d5117ce12d86c48b2f34b499641838cee060a257c699095d03f60f380fc8a93076c5cd454183b62e5a269c0cb196511b626982c688d7241416d852e889b0e141ac87a3116e0a7c25a971c88770aa41608f5e85bb0b740f5409b8202026c1538360810311345d28080881311b469684091dd507169e981c508d510c621884230346073421d414d906a3abc0a6853a88530a1c116425f88523904131825f1d0914ce012809911ad14c601c82c32291137e15e82b70a91135616082bf1ee1131e02380532bf2368c262449dad4e0bdc17c8ad288cf07e40fa8aa688ab306c5fe82ef190111461bf937f0a89112e52e82f7162110de34f88a688130aa476b4405ae9a2d221efc69f0a4611ec43f43bd893a55ac71980331db90ede34c83b687535fa418d930886e703c4090431b8a421a12184c36501050ad67628edd00763d92132c4f51e550956958873f0635075e96c801928de011c49383be81af175444640938256))) (q (ReplayFast.packedGroup 6 0x218a3b9c9512eea46d44318ef112d11bae081871507d2463a354c5a71e52416c8dc85b90206137498983e9231e56cc6bf91b5296e49344b485930d52494a26ed8150e020fbc38286c70dfa4a1c26e803d234612040488529016e53ecaba92ed0aa6336c0f8817b0ac20694375926c8b4f416c26383f501b64cd4262918f237206cc0d688c712a25ad409fc5a70132416c3b9804d228e0a9415f9119237624d4929813f266a030c053935500ca035caa84773a0b60aec15e9146898b01342624771885e557a013c0270fd11db642c82ac890f179c243476ba9a6233a3b0c201121d06fe18681be8ebb006c2de475b9fea0674652474b933e54b41cb43f187ae0fc20e7c1cf00de3a84a37474788c65af4961412580a204920ecd3df0d9a1ba412a834f0357120c0d541bb9c9232ac3468ca881ab02a406a81bb02ea07623a2c61311c51d0e54f89bb15662ab4908881482472ad403793f9202625fc55a894d040601bc110933f0836598c3418745291a03140f1812305f21d0c6474123941e317c583897318ae31643a085612872037c63186cd02461ba497a8c5c8e8b25fc55a933f0a8209d4476474385f2289c65494af30651d060f881f9160d1cc627a84f7215907b60fc81ed26fa4ada396ce9b2eae0f448e245bf897a08a42e1418ba99e062c49e42d785e20b5a151c2a3283a16fa156c5bf05470a8c01c82c3055a40a238dc06f0e3506460c880388e2305e40ec46cfad7a106c38b46a9ad7a106ca2e931a8d43087415d469580260462121c2431801197e45c83412699188e27285210bf22e2201dd7230ae900d601a8e1b00663b1a01ac0350076380a2fdcf311325177634b85dd16d917d675693090fd917b69ac84628bbf46942ea800b296915e690e8cd904c6419a18cc867063221a2292c279045913fe0dc876689fb1c44ad3411589560454af744d386f61d443f385ec894713fc27e8983305905de04781772c750f7684a906f079641e21d4cfd722c10c6e1ee904a8613098c4cb8161857a0a947ce415b821a128a090c16102ca2392078c69909a500de2de806f247200dc1848049024203d40b296f701e205840ad8e890a4900de0378049024200940b087c3003216d42db80370636191c1db431b803201bc0b0815b1d1223ac92980490f86048401280f101ea0594b7b85b50b6e00dc91c93230666020c34c831b0752197c4ef839e8a4b2dbca4589dd114627dc32f44e784ee2dda22fc5430e65112e81882a9211910ce2198a5305d62942219c2f705da2be2157c2af05f6112a1d8c5631135002e00594b887434f64126432b838234ba09dc2a51f31002e00c800b0a4208d42fa845f20fe139cb0082890bbe52cc1b28b6f023a0ec2005c00b0a4217d483f84e70276580400c82890bbe0d9209dd07f2965002e00585210bc2139ca94881f15d5002e292813b103e4bcc1e98521046217d42fd845f20fe139c28883a111324e8c00585950aba15e4219832b21ea5daa219c4330b7d15e634b82eb0af22a443ed83410e9514961e992f30a4208c42fa845f09ce14949d188228a4b0f4c979823108be208c53e84e7122a1c5c0f093e10fb904ee1e992f30a4208c422f85f509ce3d3c48a87172746078409d8a7d27c256ba22fd07f129219c427386230a0241fc292823502de01bc34a845f24f653ba34ad07f09ce188c2808525046a05bc84180190b26500444c929314fa13ca311d07f1292188c83f8be28c4708d483f92ff00de08c44478f370c461a8434a46238462223c79b92530a4217d42fd907f21064bfc037801909ce0804979844306c6188c9158c008d4319fc2f092532b7241fc1b2832107120cdc78188ef16c22d543d08b468d2b223c2fd8841119519c603781152479181e03782508bbf16d40b585c88ae73b3c15d4397872e00e225cc5610971010e0218f6489731a4c2bc43d3a0fe008a06cc4e30ae5028e25c8ea901ea028a066c0d503450086bd28255005600840668a3d0d52326c064826b06ee2a8c35088030d964ac496e87a30c5e2e4a066c02106ee5e945518255019a155406c83d30d420a1c3d1815726ce30e21e9c25506ee5e945518021019a155406c854b03ea1a3c01580cb0e6a528c05487d925061b4c4018287284503665b98b8b05be2dfa066c0210d4203343d18a0a819b279c2ef82548043036458b825506ee5e94551802b00420334498807903ea0a1c0ab945b2c2d03661bb97a51546042401040cd82122caa010d7a500560ddc55192f3064e00845958a3d03de0a1c0ab8b93019202cc06c8c9a80435e941bb8aa304aa00844e9828702ae0f540648b1707a62022010c3772f4a2a8c979811d007200ac176828702ae0d8c3038a0313ce00840668a2a804309542a583772f4a2a8c34788090fd61f6410c86ed0e2e5af4010841b296e28da303c255050e055c2b180c90c0e50e45a5460784aa03242b181ef0c0e2dcc03c80e10d961b3495886e925ba1fdc010823904322e34b5e8fca8c0f50e412a45dfa6ce1aa20b4d27b02d1134e72786072fd20edc99b425584aa5e9408d8695164e0d2451c80b303e22b14609855f09a631cc14381570192325c06cc07901b21b3c36686df0dd2524c0d144d384aa0bdc1758ac511d6305212ac5df0c5a19c434a8b270236177c1a78cd10d1a18b451c80b303e2134c639828702ae) (q (ReplayFast.packedGroup 6 0x23343678462857311a426f90470572416226fc2c3057a4512234cfcf1eda137c01c43e19fb211a2021c53d07c2010a276d60b183e0aea00cc0190c61138e00c869c81e3006407844dd80321b62267c0190c4d133600c866e876f00641db43df80320f7a242c01909d911fe00c848488d30064287446580323cca21fc019189110f600c8c42831f00640c7443b80322ba221ac01910e510b600c8974884b006449544238032487a20ec01920d5106600c8928882f006463e43c3803225921ddc0190c410ee600c85ce8767006434443a3803217221c4c0190f8d0dee00c8878805f00640174357803213321a0cb6f0dc6196218dc5ab0de10c4e437959c86033bfc8ea42f38d7e4132137c35324921e8a136d03d0592456a12fccb505e62ae212cc3690e21050e0a1830082c3265c0b0831a841b1d6c63f41d980720e5cc0894f1033a47b20c0c53f07cd053e5548c6b05be31ea07ac8e1078503b607a80490bb65352022c0451cee03b41f98e8481db011473b83e91cf603b46ff8e81090238c2022ce3101da01140ec825e808b0e6c0768259007e083438287632d6a557c4a897751d0203b46ff8851295210bc0a74027808a18cc2168026829f3a1c13782ba81db03b40c08767029d06061fa8e7704da38c20a7c0ed07ea39dc12c803f1c62135c022814f074a1d9438381811e110b4e2a58028829f09641fa97751cee38c4076876704d903b61fa8e771c620304136814f00de398cad380ed1c5909be7788e7c84db137c731414f9cc6053c74382bf1c61053e718826f04da398c12c814f07ea3a0473b97750332557c77884211cf909be73183f71c5609bca339335033109be12c892e84db0fd4b5a8e7684b3002c7438e31057e398a108c289037a53920a7ce7907ea053a106c4d72c82571c6ff4199857a0aea0c0ce6302de01bc841818103320fdc0ecc0db12a506660cc825e830338c4ab08e7700a206020ccd2251c55060615287811cad05fe8c382b3222505f6169843b0afd05263149121223a0f3c72c413f83ea1d040378a9e8227047435040e9853a026a014c11b027e32ac0898ab3005209541a5814918be0bdc45480e90abd052612a81131566043408d80290d3e4bcc0a487a302fa00e40dc9519118a0154a5983b9189a0e2422d8cd7131105f609f8cab00521a7c0a487a31866184c10292f302360d2c12a8113156604344b1896700320bb460482870baa177c5128bc50ce6116c0fa80c9193a04ac1ab818102fa05fc65181990db61b2c0a893df00e601dc05486a50746076426c8c110cde148460385231251076605488a32a52522c92b85c1112a133cafb8efa833308ec95887972f8209bc136866d077610f20a4c11b027e32ac0898ab3163607bc1438a25178a06640ec41438016467a09fc02b18be029c0898ab305ee157a089d7a5005300a409f81132efa157a014c113163604fc62f8a251952095400c811105f211a401c8c9d0052363a09fc02b19520a1c12a85af02262c6c09f8ab3144a06640f892f3064e32ac1b181bb12661c9c651413f827e0bec654413f827e00ac655413f82262c6c65482550c5a16ac9798a25033216f40888f23022a00e2089c06f19522acc17d8ca9014e32ac0118463027e4bcc62f8341022504fe559802303fe118c0538cab19520954193811318be1a8c1a98b790b7a30cc0ad94690372302402a81bf2571044e0ff82550b562acc1bd81f72aa6134c3a6874f0cce302495887df1112050cb5e847d0432328c0c481eb191a2ffc13c8bc481d3155464e40e78206052406a40b5801608da02cca8b15460bb45fc40578b0a162412e40338886521a008c09528dd003e82b800f07ea3b6a007c059007e02a40418e3107e60fa482e905320b2134429480112b6e56e425a905f0cb618cc0078c9b0066108c82a80f5282a1072007c3cf20a2537482a953b084616043bf800f0f9a14542d940338c6614a40488b1f1452326c059847f24e20eca008c3f320ba0fa4829852901220e3c82c80831c6200cc05482bb0382472c02b813f20aa1b0c36b80e92a76109405a81130f0601e4039889100210166a7a82bb20fe417c160903a80af41748298edb0122015c66d821108ca00fc9af8017083a106422d963e80af015c76d9053012200cc3bd877d0ed20834073902b083610d421f905129c600fc118811680af015c02c900b09924142106d053071e1ab4104820d201640ac264841b20a210d4a718231007d08462948091071e13440198cdb08ca0844bd390512056016427a820d01ce1acc2ff86f9086a105a09fc52901220e3c01992872a76336c82a846504225e9c828902b00b20834bbd40e3a7063a7477c943e807f451c01f84dd057502960fc803a807f00fc82d813f014a09648da83f3231e557c07196b4827f0fdc01f85a723723c5409f83f5231d04fe1cd905b236a557c09f80e392d2218cbba8ef112a100fe01f81cf014a073c7948083231e416c27180e32b8e1c143b191af062646d4a5491a8807f020c8c7806f007e06cc0d681cb0c82548c1cf83f7027e46e201fc083231e416c2718f29007e065c052825901b6571c86f952f0e09137615e905a827f416cb5a813f1e29096605280e381b60962052cf290206416c8dc85b909ba1bac86f80a507d2463c6bf88330ee6038c1cf95330d51038e40f806301c6) (ReplayFast.packedGroup 6 0x1a6432c832702d602ac0ab82550d2e0dfc3a692b10aba1fdc10c92dd01921d5436985e30c5a0a04417950b297e1d641a1851109a202a40ce80712ab20fe4a328999006902ae00683290d3219641938255014e0cfa02bc3c3027a00842da85b702d609540ab8057142631940f880c90156037c74a86cb02f205ec3c28c2318e22c949d340ab8b6a16dc0108057142631941e181f102d6055c00680a92f4a2a8c1408c5907f201e41f84057878604f42da85b702d609540ab80a703e64e043aa874d0dda4ac402b8a2b27d208e4bd2811d12620aec0d2934b003605d46128a0a80af0f0c09e85b50b6e0954010816b27021d540ab8f430aba168c02b877901662dfa02bd3810e9a4ac496e820b0fee03240f987550dda04143c586d30eae1a5c40a9833256e4e9cb01937700fa14ac05780ab071e08242ff823f0b96185414880570b190f0e09e802104aa029c4e98b0b067f2c843318b16827b0084053813d067a2c2a09ec33f069204f2194c3c30e7e1d3430f86490042029cbd28e3d07ba0954194937e8787187430f86490c1e008405397a5023a0f7419482bb07861ad414597a5023a0ab21eec11d09d90f0e54b810916050ca6194833f16050a3e1e5828e878301bc4c4433b927e137a0afc33b0e8900660af801883f321dc029413f83f204fa1b5c09f29490ce6037879e86670f0475d40fd83ba03f2104c2090a110cbe5a289e0864707d45ea432190c2026a187c2570e290b767168564854f0f0474141d986da5a7c55241bb82ae4ec4632419b95aa0ce454c413d80422d9207dc4430b8601ecb4882dc80f70e14297400d833601ecad2801f03360c9c03d854707e6003428884e511fe26d4251864b014e00ac2ab862308c20edcb85813d023a1574456825523da01649bb8216801b0fdc0cd807b001a00ac0dd8363062203ea0ddc44d01e60a9a07dc01f00f60fac0cd800d00563914b4884792f4e0fcc07d801f00f60fac0cd800d00563914b4884792f4e60b424b887b07e612542a381d90b8a0a1c1878237282622b40ab81bb04aa158c35385f10a320a4c1ee82c11edd06ee2a3802903762cf42bb87d10fbe326c58b86a721ba4382187c2db13450766006802b003e125451083ab050e5d92006c01f092a125c0cd807b001a12f42cc859f1c8a1b840538d812b520c3c43d943d03b100361f5801f092a066c03d9691001a192c05385590aae605cad483572f4e22747e381d98ab2155c21680a707e60fdc00f819b064e151c11b9413115a095496291ed000623dc64981d8801b066c03d83eb07ee007c24a835d06ca4e0c03782a72f4e03cc2e180ef001a118a0cdc07b003e066c1fb8e4506424bcc24b92cb11fe0c8c16394130a290c8e0cd8e4500f60c849e5419b80f61a6c19182c710b6066c32b432380f61654275855706ae11c400f84eb0d364bcc21d920f05110c8623884eb003e5c7425b944a8597158450e42a7803e125c0538e4503090a8e10a83da851b25fc4cc82a70291077e787821481f71184010811d1159036e1fb80db00a901ee00f849507d601ec92180fb0c9600ac053870f0136007ca09924524860fcc2a3846f023a266c230845d136a566c407832f258903ee03d809b08de007c78783f708120fac1f988ff305a39141e2880f01b60a3408e81df0aaa10744ae80fa851b026c22e806f264a0cbc1b541df803e23fc1f9809b1e1e11bcc1683c5101e036c72292452486125c08e88c503be118ca3d81af25720a3419782e505d2034a0efc3f70a8e2ad402a891880f70a8c00f907f09d612541fb83f30a8e3c3c237843b0826077c979866b1146029c08e93f908c24ea448c897f00f5077e275801f0876279207dd243065e0084b1e401f803e03ec27282312c020a2411a81df2e364f6429e8d832431077ebf48e4f07be14e439981df21650a6601183b50895083e11686950f9d007e52180fb003e083c921809b080201bcb008be306c9083e07d85a9003e0fcc11b891d050e088410783f7004659c4542812f12d5083e11b821901f616a400f897f2486491404d812f2bde015441d412fa5fe181a07dd6011146194c00f83f30c8e193405384eb0aae10fc21a80fb066604bc107839f113a1bca107c123051104be45186470ca6029c00f80fb0666450a07dc32103b6239200fc12f003e0a7425a84c3097a5b7c07d8e4f078503ee07d812f003e0a74b6f82991c8a22ac09640fb825e007c14e820311ca391200fc2cb003e09ec07d8e450d361b8207dc2cb003e089407d85590aae0d5a07dc12f0536007c165827914ca0a1c07d80f303fe0d9419184eb058d007e09782cb003e0a241169515097a083cc1642cb802e291401180f301ee0b2c0b7812f0d5602d49a7960100b10b2e99394ce8427247c1498f6a841f21d4455413d86b60d9414a861f0ab2155c20b8651241e0d5a097c12f234a084c34d88e50aae105c09e81dd041e0b9a109c12f234a512c09e9601025e46941f983eb093639844038ea90596084c03781370f6605b209ed601025e46941f983eb276a39844038ea9059504be2ef954709f65804097813d0bc258fc1f980a3059514f647293688a2b4bec11b40a1814230a2287d4af16f5137e007904e81c75a1407140358f961f143b192790a3e13d4398803507490c6e346831a82b7271c316811d0b7a056c51d4469ad7a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce309824083a70a4c26a909681c3140404440c7818e03820a7c14f14310726828901b04b641da04fc09f01a506f63c38b5e83770fb49c141a19c1a0ccc1318e4282f7405c757817d106a23cc2f387c081db56a418680a706b903968ab9049230620cc78f40db917e322a046c0cb0ac207d406f87350d961b343c286e907fe0f5c06d8b1f0692042404681a302f64e0c65340db83ea1cd405c947b186d02e60fa93bb016f0a1c5e4408d83ea2c7c61b80b306d24eec0bc8bc904ce04ac0948ca1129a3032045c2f114022054601408998da5d24142405b88b65572020c0390736008c4cf8397085e3b841d4403d807a08d4013403d829240f40139157281202340069159016e00f48a7808b1e2602e411790a1039e00e406d804102b209ac37e80890fca49fc02d87d7229a431c0e5827503f21c4a06dd40900720564044828903fa06f4161913b070a0e4a044c70107de1bf494383d528de455404481d2811700f40138149001a45648a78529016e023481e940922ae08bcae38315095a243485086fd03e213dc93592872aea2b2495b80e52772564201ec0b70292009c0069159011a40f4a04915707da3c4c01e808b218e14ac06d836b045e571c85086fd0e0213dc144927f0be60394986913b229a0bfc1c2836130063c3459c40e5871a00f411795c721421bf402d862b24fe49ac9b5821f0afa4c3407282cf2af9036e00691590a560fb4789808f207a023413593990479022e0a483ed1e2602dcac3913b22aa068404540b78292009c05b83ed1e26036c37e91570172442c0069159207a502410382ab056244ec01c80ed22a20e442c586fb2a1e149c86393551d2e1ce420040db801a036c8ac40b78292442c013808d207a50248a780b71e2606ec86381c92496010401c82ab0dee44ea0e4c1c90df9074ea9b8cda839305248ab8027001a456404680b90a520e3c81e9409040e49fc37d8291260506ee885903d098e02ee1588038816f0524013800d22b2453c294838f2216023481e940922ae081c6c2803d0122036c37e87050e024a1c36383ef2aea3bd405d80b725da154c065861103e203842b7856d15921b2c12e84f50b0e1bea06dd815207902e627b80da81170524013800d22b218e481e803d011a50248ab95c701721c1438187010d8e1d241f780bb0aa2022c2b78bdd06a20b0c93182ab05fe00e4ad8910a81b708bc850408d81b640f48ac8edf1556098402384c70132014c89d8039036e0234108802f04ea2994158910a834b0b2401c4149804e08cc7878022804f009c732814907e639ca0a4ce2f004e39940a483f51bf905260138e651cde12041f48e68804f009c0068e72804f0e6c01381a51bfa39bc26d85471c5e3bcc0a481f323be2144159875f1caa0b141f78045252e0c349898e68804f38bc013804504c206ecaaf402783a638bc7378547073657e472381c9004e39d41e982372abe2eec21082150046132473541f3816a39d20e9c39b0072151c71781d31de609840e4804503e609cca72830d056239520f9c23707a6124a0e9ce2f1cca00e43b88e6e837739bc21784210072008c735804d067253520d2c1a51cea38bc0a480b4834b37f47238e652bb639ba0a4cdfd1cca20cc1188c6d0429028e152814881034b0c4bf80a31d5a27740408f211d51028eb1f888f0145067e22e93b4827b0d5c14a8422818b146434980c50fb61fbc5fd8a1a818b1b54372880303a62f4a052c13d08c2029c08e80c5006a0a040cf8511014a267c2b340a5833e0a0409e845b014e04740628035034a0294b058aa302020a4c45682a908363d7a0d2c11d04aa3d3c456823108d102960cf85110149067e01a84af12ba5b941db40a580ae0c9c01a80a50a8e052a0cec03502950316062813d8d3200d400f9337179a180c30c861b0715031605389cf08b6031409e8b0d05be2c2209ec07900ae0c9c09e87550da6200c0e98864827b0bdc1bc40c5892e116c03c8057064e042409e80c506460734095867b16cd03160538147023a00d406280cb033a00341af88da833b0a044568c64827b01e443282f703a651b2089c0350b5102be36883d91ffa488c215923680af00d434c84dd0cad00d6005802b00ae029cbd2819d006a192414086e32eea044a01ac5b7033a0e2432497a5015e015c01a80a708b60a042cd8397016a08ac11494ef027a2a1a0cec5b50b6e06742d084b6833b0a04bd28057014e1a6480891a50fda17d454382a2827b25444cc872d033e10ca082c48d0ad102be05397a5023902ae015828880af015c0558aed0bee124483f85b50b6e1a648cf822f2b320f82055c05729a641fc2fb8035014e00347ec801b2f4a0474c0194cf0056467c117952d0e960b8c99082d1150d015e055800b003e16d42db85cd07724c240538057008e51bc94d8e6680af534c2db85b50b9a17548089309006a029c02b97a5023a533c3a59601150e083421940ab801647aa02bc699113a592a01ac329006a12dc34c83ab0ba611ec66b80a700ae5e9408e8a8b00720a0410e87ed2f21015e1948699006a335c01080a72f4a016410b4035804216d42db869902d6055cbd280351426319455180c900ae1b2c3c281bb075e316416f8c6f08b620b202bc0211426200c62c4035814e5e9401a89bf05ee1b2201ac021014e015cbd28e3d023a16dc2da800d0652) (ReplayFast.packedGroup 6 0xa242a5855501a625344ff40d3a7362712055c0d30286034414480d30d3e07fc4e080ab13864e0c7e594b70a864d5413b836c815726cc4e2854b080602aa069c9c51366152c06889b9138e16acbd1831281a326e41a289b28157271434781c51371029626684d8811b103c2088189001a07fc23795e9011a008c24a844105ca258413e809e811b11d437f83f880f71de43ec406d8e4254b447c405d840a050c00196012f4a0084036808d00f6029411b8ba900960eb4b2894d300ba12d406b8f2f0135029603d86a3050e000c47880a52a5213bc26740a580060814351960125e6050c010828700da02346088bf1013501ee006807a814715ec8e3407b80061a8c10292f302865804010828700da0234051807b23e6580400186a3040a4bcc0a18021050e01b4bd2808d014617dc03d96952d3a060405283bf074d029603d960100061a8c10292f302860084143806d2f4a023405196952a52522c0528ae701c501ee102802100da1a8c0a196012f4a0a1c00192f3011a028ca4580a515ce54a4055807b046e034487680d301c715ac2fb8841096e0dbc2e092f704de038c5af80f181220582071c66107aa266446440d388ea212c1b183ed2c4d0346a45952905b207ac2b5969f08d501ee05582050d46050cb0097a5050e000c979802100da0234051948b2a5217dca67822f0e2e15ac03d40ab80060814351814300420a1c03696012f4a0234051948b0f9e02d410f94cf0c82034c4aa40a58dea106ca9680fd03c6533c876852c81475b940ec88ac811b41fc0ea88ad0836026a036c6a3050e5804979806d0a4614842fc94f5000623fcbd295ef118a0fe420c8c0680db5e9497984012bde1a8c14381430bc608dc10c9389001a11bc462811d1bd61e8cadc95b104920fe401583d704360186051821480570ef45a988f30d76099477d40258ae621b4217865c8007003401580ab050e000c32d869b0cb218649fa8057106e10f4277868b27e63f6405380d10d0e0054012927d1e064e94b38832a8057000c05393f3251e48f43b64003801a1a6c053806100065e94101819f050200ac0468649003601b434197af0d160d6c1218169026230947e5808528521a041fc406d80da253a046c0a7011901b699f939100364cda001c0a7023a000c140869b00da00d4078845b042101b6015806d150a000c14080610d365af4231821100364d82001c281005601b4030832704aa06743a3925d25860c0c001825f1e1a3ab4331807e80db0c9c053802b1c7a0474364855f042e0f6c01c8379014a3cc4b06406180c20a040158231043a08f2030c281045600d44d482410d3619247e380a7047e038c030822300da08541ed8203140d038e1158035048208fc01c869b0c923f1c2d18327014e08b414380e31c7a0f6c10b855f06f21a5c3a887530fce1f54b068a1b0a3219b42f540e38d3608ac3248fc7045a00d407142418d3619247e38035014e49ec08e822d01c7067c13d80e2847f1a6c3248fc7006a26a400d822b047e08b41438c6d045e0a3211fc223015508f634d84f1084908ae11080aa8147028c62d421faca202d210ec2250511084632a859b11590836054873484170bd481b94c4832f178c2de4151813611b4ac54131831e0c92095c49d0e2e3d3a094cb2d01662922085ceaf057a14ea071c64f129d03563b381b318590336852915908ae459205cc06f251d02de4eb854b13b1024e4e4854b13890246169802c811b1a6c321407d91820acc8864077947a095463b8663196d00b60168ab72f4a01cc631807705f232b203bc07318c628a401480772b42324203bc51100e6318c0168ab700de2c7c514802900ee32b4475919f181a328464881312bad01de0398c63145200a441487550dda1d443cd8697005a2adc0378b1f03e201dc0388c9b1b1e2df447e8ca1016601f42e384312aa501de0398c63145200a434b802d156e01bc58f938f16f901ce514802d156e4bcc0378b1f16fa02cc3518203001a01cc64d86090b7a0444080811502fa06fc2044073805a5e9455b402d945200a401680730d461e8c5be8b1f01660234648402d805a28a40fa8147005230dc0498b1f016e318c728832d2ace1d443aa874d0dbe4ac464d80910216328409580772f7502de3428093986e0da40168a2903ea00a40ff807325e60c9c5be82fb195a050c1438ca119362f24095810d1072511465387250e521b7c3c581510172035426683d7274e3242039c02d05ee318a016ca29005200b40398c630126329c05b8c3725e60c9c41c8b7c816f051c0398c630d4602da049c14700e6318c3518093186e02de3d183da812700b451481f504d628a40148b7d01c6015405493ba80e700b41bb8818805b02dc6318bc9005a32b4014869700e630340948871021a326a039c0292e1e32840498c9a805b02dc6318073163e07fc0148697005901ce0cb8a29005202dc63188290eaa1bb43a886df11fa01ccb354091945200a4b5e894d04322fbc5e440778dda05e4066825880e702cc5be402d83ee0bf41c0802d1e6228a2016c1f705fa0e043a987d50eaa1e2c36987510f360d9c5f9896f12da324406592b714fe12fc9d394a30bde01dc03985170a2614a40738091041617fc093802c84170bf40958ad92956568c0164093821a0bdc04942098ac20ec2103cba127ca29320fcc37b05c1)) (q (ReplayFast.packedGroup 6 0x24065ceaf005f0b0429d402b81aa0024015802f001a3abc0be80cb017e4bec09197a5150d0356004802b005e00340be800b045e31b49f740cb801a0024015802f051202fc0be402f8006002413980c1051201742de84088057000c004802b001a00bc0be8eaf1e06002cadc80bf05120a0c97d8365045e09e41e0806f285a050c55a40bf8006032a017c00304e60a2402e85bd04e608bc11880c1079200340018009034200bc1318091212a0f3c83c402fa12e34b48c3402b81aa00bc06080090262002c2ca802b017e08bc2779601020a0d5c06d83f31e05036ead28909281502fe005802f0182002405f95a5272502fe01780c1000600249798ed525f60704117816f12d600a44b989410602022c3a1402b818202fc01540c184e603049fd402b8016000c00485e51d5e16f41178143271200aa06ac02f00120b1c060800d02f9030600180c0817f000c00480bf058e0fcc0be80c1861a03e4ad540bf8006002427785bb0af6179402e869f0bee3c0c37392fb16ed00be001809b001a00bc2de961b00ba1a7c373884080b3000c23085bc805f002409883f8804b12c425d85030a0e142c271849e801300bc01280090a0e142c0fd948a801300940178009014a02fc94795af2b5a016427f80d5045e0e0c2148a0725720304231406984ae01a423b40c1806a0d8a05fc0d5045e00bc01280090706002c0d880bf018203f4004878d291600ba06ac28700130fdc012802f051209e40cd822504e608bc14186e700b20fd400580a900120d6c64f80d516be53bc22281fb06c9035619380d50052000c048802d01b6288c8438a0e81b700a409f873501b5035620380288013002c27f800916be000c078406984ae0a9415e8f8080b300bc1fb800b045e0164139892f014a539202cc02f0016009411780592612044c034848d033658f2034c059005e002c14396e900d10166b00805880d300941c280a501d208bc1fa802f001653a4a83816116be02443c686492b5a26b202cc02f0016009411792fb091a066c097812c804b00bc01280e9055a0294ad7928f28ce47da012c3f7004a051c117828904e600bc1fa83f71c56002c836886d000601bc6368b5f078e02444a08956804b0a24139802f001608bc17492fb07ea2a4c54e8069004a0162034c04d01a900be03482c701d20a24139822f04621234141802f0ece03de00f8a9c805f0b1c0d98443005d01a6117823100d20a0c246819d0372284404d80f7005f030405f802e833b01a40cac00306c901a6143845300d1025e052951480d303a404d8383070a0294143809703d60b640348b38812f06c4074809b070629940528097032a08c41c297510262067433f929508e50676074809b014a2ce411482db07560eec1fb84f08337006c97d8365031306dc8be4131845e0fac46983ed04623abc1f48c6d00573bec35d88352baa1d9436083bd11e600ac17d953881fb08dc229895e81df00843c680cb80ba16f2032c0650a490086074878d01960fd4052809b252a22b40988021036201bc2238a5908c603bc07e413181d2026c05281fd0f1a032c1fa9295115a00e409880c1017e0dec50880bf01820294074809b052e0a7c143969e82630954010829b2a3e2e1c5ac8e4505e60e1416486e1202a412c13e854b0c5d03f617682fb182e3074746804e81971e340749467019503a633895ef1e12519c3c680e901e616f492140e98ce257a2071c68f0a961fca052c05d25e602941a9928f0955029697983532b5a4a3c06980a501c65abc143936501d1038e979835300225802052d2f3077e4bcc1a98355014a003406981bb07ea0c8404d84932f4e038c456837d21ba01e452c40e388b245fa065c5bd058d02962de84a4811b000c56a811b014a296c1a78093016607c40468abf0196037c36686e9182606a2052c08d00062b5412a811b014a01745698abf0d1a16aca3d8a990336184c31f87f525625f0407140a5811a000c56a82550236024c2338aa718320d143a887550e9e1e6c3bb878b0fbe0294568861111122b4c2aa802915965a8c2018885087102961a2869104aa024c55f80cb014a2b4c4228889153219a49e19382814b024c55f80cb0aaa00a4b5193a107fa02a41eb80a4811b000c56a82550236024c241847d14b62b4455f80cb011a01742aa8467154e00a4b51869118320d149d0875501521e2c18f80a4811b000c56a82550906296c046947b2c02118c4578a8c811b0954569809300062b5423e8ad1157e1a34065848314b6046c2338aa7068a4e84054941509b20d7424e87f1298e52dc04686b881c70a1c54040d3800616f2068c28706b20d4c02e84a8812700044d889c51366000c4e48093069e26f42b080d300ba271cb0287d10fbe0342069c9c5137a158400089b11366000c4e4834f012626e471e97f681a319144df400181a2017400189c9138e16b400089c5137614648f089b281a326fc00189c901a2155406940018006272430989b728f600044df40d3938e00044db8613137227144d9854b1171034631680d1012626ca068c9bd01a2271434789c1137227144dd80ab8ac2069c2bb4001938a26cc2a5828904d607fc055847d13860f8c9c194b7137a158406989c11f96234c9aa8277001a28541b685b10b261a7c19990bb138e5e8c0e385c700025962069c9c5137a15844dc80d11366) (q (ReplayFast.packedGroup 6 0x3400480e3008a3ad401f83d109a242a427b957b24d61ef428d854b01f2331a071c00701820d9206fc02b003a012c1018170805700740258007000200ac0b78139026a04dc0ee81e129de037c040c0811341037e00489a4805700740ae804b03ba04e409b81e70012125406f801d027204dc0f381dd0182012c0048237016a026cb1f8c31083652dc456802a81bf08dc05a809b058e58fc752977118620c441d540c180de0072045c01d00de001c045401d800e000400e80030182037c03c8a19068a293206fcaa9068a2b5a060c001003a14dc00380c081bb0fd447d401d803a012c003804501ba029c04540dd800e012c00e8045004e0d2c56b82f7190901ae0d988bd00d61c2200ec00301ba001c00e83270096000407180df001a561206fc36503fe003406f81bd106a002caf7849281bf0a24004827515fe037a071c0e301f2292464081ed19c503e62a58c850cc62932071ccc30a96331a06fca85004d03760038327000214dc060c0dd1432024c51981f70ac25fdc00180c081bb01e45548663158103062a586b100f2293200ec04b000e0a24004823727b2007406080df150a037206fcc2b25b103760258009000e08dc14493d9003a58fc05a809b10aa008c280849710f5030600382890096002411b93d9003a14040068a851d5e09d474b80232d2602ae24b81ea803b0024b5e806729de0074ac18226810719e49da404b8096020c0038194809701bc04180070156012402583bf2ca20302068c3af1e1a246c10589ff01c6245a060c289001a002426c83f9188e117c1f340ab81060efcb288235000e01c40008009010e018c42780ab03f20034542803d0736103418489948157021c04183bf000e003405580c1061a2a1475740c181060efcb2894cf064e001c00082a129ee130c2cc969b049e053c02a891b13fe198c48b40ab8516021c02f8083000e0a24a678849064e000400680092d7a0b9c2e286770cfa1a0c142823910860c34ac386552716053c1b3854503fe19040ba80ab03ee11443a6873f01820c1462a40c18e7e313c12e830718a2158462040ab8a8a1ac4566808d01562b02057c1cf055a0b1c2ca8047001251bc94795ad09965944341867f27222032041c083001a02bc037805300222a72057c0070106073c15682c70b2a011c14480092a12533cb2895ad015e4724341867f111a202a057c007051209dc04181cf058e5424ad680a700124c5caa88ae0810700340038eed010601bc54288fb0153002477e4083800e0a240068f0304ea020c47d9413015218dc63a40a9801a3c0c7769413055a18dc2a0893d1815020e003808b01060a240068f0304ea3bb411a800100120abc58882eb15fa5af41cc933f073e150449e408b867a0d245884007850e0004003808b01522fa40948b2d149207c4979832727be1b3437481ab04a902a60008007011602a405780c115062bdc0f780b30e6a2f42060c563101203243ec94390da6200c52e40af81520004003815b011502a600080070116152c97982050d46000c006800906c658040cf80590e4e05a406d80f9005608dca7785b129ea0a9a045c0031662338c10380c100062fb452681f10192037c36686e925e60c9c0458ad7000629340f88cd50e4e4bd4670408b83e2037c36686e90212068c0e68322800f1a8c001800100de1e8c045800715ae2fb45268c55047601e40fa858281171a8c3d1806f149202345f4853718a207d411d89231985001e97986a30f4601bc000800d0012152c00380d1011627ec03c802714f25af45f082df17a1022e9b38a0d00f207d4a2d40018052000c016800100ba1a8c04587a3186a0a1c9b38bc68117000402e8a27000600b40148b1d0a1e07c439a8c8e800f4bcc351806f0f4603f2000c001020a08d4144826b000600b40488029000e23f41a2872b141e315ca3b813f0419001e006800920ba00fc855808309ae001c8c84001820a08d4144826b000600b40488029064e04b40a195990002022c047d7a5077d022e347800d00121aec757831911e613dcac882090e1a49ac2bb87190f7a1f441ca88d10a3e1f7c77490250c7a128404781f280030c9c0968143020a08d4144823904ee09d4098867d0baa1a7c1938071000600b4048800d01ba02a400080b3276607fc03794b306da100496284b7015d00060148a0f143a15849ce939b13a2022c037800081bb00a4134871f0e3a1b4c3e880dd05965812098c69f001218143058c0108c2087a096c003012204f40144105800600b401480d50a2205340828a27126e3182082c00b0006024400683652f4a036c098812d0209053606a800b00060244006814d20ba452415f91bc829b000c959413d944e318440a8c8e82630034048904b0a42148c00492f1150e417438b891506ba56ac0f384f3027904b600681b92b563abc15f817c820b34b40bf40fd8802533c06d95af02c103e6a0980da81e30b5475740db83a6412c0d2918681ab002411b40c197da2cc462a93c1149900ae12a8ae314750026006802b0b46002413980c10512026c351820525e603e461381e506a6268c08e827f11d90026015800904621aec11785a301aa053491d8c6d02f50356117823101aa123497d828300123c0c757800306ca0f0403781431509035606a805d005600247578231045e168c00182d5024a50b430440d58056) (ReplayFast.packedGroup 6 0x20600180512b7201bc97984fd215e28fc4ac407f8b56000c2de923480ef14749464067854a44c202fc2930321015e24b83f5023a014438d4055ae62299a029c3fb0b79013600680cb02f9012e006809b01d203c2017c1f103de024a015d2f3000f00241a9802b0002001c2f1824b04921d849ec842680570a1c0158353070a03bc0fe800d072603c2015c003032e0002014c00b058d006600c8007050e00042f18029001a0024017802b27263b4c28c802301da04ac99f8454805700bc003800d2726006400085e32c7e4f64015800b000e0a62017c0190002178c02593d9001600bcafc95ff061a026a017c3f50096013401795ef003101360058287046a0064003800d001205bc84182850cf219fc32a95de80970064003800901aa075c1df80830a65006600385a507ea001c00c804b0b4a011c029808700c600a4026839e80a7012c00385a500de02ba026c04b0032001c0148047015e01bc006808700c626441308e0480970064003802900965dd4006805316c5012e00383f50b490066003800d11f600040148007050e08d407b827500160b1c2f18099266a131402580c3036606b4053814111160fd40404007800e013400c8009046e00461df806f0021013600383f5001600bc19c95ef009900be00580010bc64f64b1f8287046a00a4006809b058e5a44015800306ca07fc63c86dd05e600e41649678800f0034003800b00ae3abc781817d00aa00ba02bc287000e002c00085e32c7e4f6413a805700563a5c04d897129ea017c24a84490485017e0068686805709dc004802a80af178c0068eed135e490c1638f2d062e16bc4b8850480ab001c11a8029001a53d45a9806701c2140425383c51b1e09f41384007800e0152019c1b500650156000800d0012015411b86bb1d5e534c2434055805200042f1800d00aa1aec77d8eaf0bce0f2c0be88f3106e592a02ac055005200347598067050e00042f180031b1e034200cc00d000e3c0c003805700be002403b8019046e00a40068009039e2a4c43685730796033c77282bd20a101de014800700ae000402f8519001a002403b81cf152615cc0678ee5057a5a1a03bc287005200042f1800d2d4a25dc786845480330984014800100be015c00382870bc6003400c8011152621b41e580a7039201bc068401984b600a4000805f0a32015c00382870bc61ee424a8f0d00ce067c00180191236009a02fc0071e2a001c01f800d2206094c8494057800e00341fa8f0280a709844c74029850e00a400085e30246008a014c0010bc6048c014826b0006125c048802d0cbe000c016809100a600040148693141e24e462b813f0ac21fcca5187350fa61f644b986df0fce1b4c03792b7153e015c18580b1015a003400496e10bfe358c09380e702a5015e006800921724ca4b704053800200a4349800d001214440298a0f18ae158425c87d30fb2000c3f3878b012202f4b0190a526521dba029c00100522ef461f96431052024c03789d08077000c5b74019811a01e450b83451495001e06a80070032073c0b282870002178c0068eed0b722ad428c849c803309d400c8007055a0c5c16385950316025413b803b2b661894580849905c900eea69800d07f2111c0294019800e025413a80010bc60024989824f0966130c01d82ad003224f4a678efd054100ee00681cf2b6e0fe200cc1db000e09d400085e300120ab42a48a652d7a00642314007800e00042f1800300de00ec18684010b7a026a01dc007012a4c4c12784b300de0efc00683ad07f1001e14381948003015c02f800306ca017c1448077000e0024a59845b00ce01bc01d8057000200340de83bf08021dac62396e5050901de00394b303fe017c144827500ae01dc2598e9703d601bc01d8007001208dc09894cf0c8217544c24077800e1a7c001805f051201dc02b403b800e1a7c001805f0512015c291803b00ef02841ae403b800e0304037814300be148c11a800b0a22000c1448057064e00040068067296607545a980890136028c12a807700fe152c9a2803a8183017c001836500ad028612182450771027691085972059022600492d909fe393c299406b949e0d9202fc05d000d015e003800d00ae01ac7818089012a47d404e804900bd027615682c701fe12da02fc057001a01ac7818089012a0024003805f01ae0274a0982ac813b003478191f51056152425b82c701e6125c1d94095813a028202fc057011200340358f03000e0024a33828900de594404380d700be02542fe85f709ce3c3c1564095800e00340358f030112519c144827524861524055408b89fa490a044c00d11f601ae02b800700d6017414480af00de0514a84406b80ae011c0e780070012004404a82ad058e035c2ca806f299e0a7202bc00900ae02d4163804da486013427e4057801a001c02b8f0301aa002c97986010512490c13b86e108fd015e00688fb00d6001c004805700de02d492195eb058d015e02b8b1306960cc41a480a5160901ae00680dd000e0004bba88ef00164bcc2808e4f058e0a242d28089009709d4035933480570c34244824e800f000c003401d801202d2003c04b0012001c0718237016a53d4163400781be00ac060801d000e0a24045800b27b20d9400682c70ece058c7818275184207ac1278193301a490a045c08b0096001c144826b0002)))) (q (q (ReplayFast.packedGroup 6 0x2762f18001056a0034836924b0e0a01d63b1807480ff0524a69829280eb0ad4006807480fb0adc0cc407b873a466a03ac07101360a4c06d8117007a45cc3f4404f8d26158c5024031850e00b603a828900ba000c016803102362cdc5a18a610a3216b403783d502ae16f42418111230201fc02782ef046a001c35e8b3280630a24018800d014a017400180ad00f64bcc2de817d061a0c84003829880f701d42d7815680eb0a2402e80a6805b055c0868157005a0a2402e807500f60a2401880a52506000c4fe8483139900b6001807d000216ac17d8beb005a03144fe407d851201740018b430b562d0203ac1570512017403a807b80f6046c59b8b410d26028a03dc1f500060024000807d253e0beca90807b17825af45d1407b85f600240628ba72d7a2f7a03ac28900ba000c4fc89fb13fa27d44ed85190a9627e4144805d13f61a4c00189fd00ea1f4c3e887e70fbe18ec2f440758aea27e2029c2f105ae5304414403180ba00c403d80a114c2000c08d8053168622d445889db16820cd4037868f0c260f540bc8157166e16ac0af84832dea1ffc04e8a8f2512043c08386d302ee01d406340a1800602b4342407b800601ec02e8bed16864bcc050836280f700c403d805d17d2046c19a861302ae02b457a8179063502b6351802b295901ee02e807b014f00045a0407b8d1e01ec2a58157166e028e4ed851900f2055203dc1570d1e00c419a86130b561bbcb00807b005616ac347863d013b2cdc3fe87d50ff61f9c2b8407b87aa0d2c40e87fd15e21f5428c91e4806302745db803115de01bc53d807b166a028601586c480f702745db803115de01bc53d89f317562fcc5d64031975a00c404e8bb700062ee45da89f30a322cd41a580b300f64792018c00300622ee204ec9f3000601745dc809d15de01bc53d855517662eb416f8bae813b2eac5da89f3068e2eb43318bae8113042417d80838046001c01c4081ad5e001c35e407d8d261a345f5405797ee001c163405393b607d40f8853514c100c62418156802f00c4a6694f5001605bcb008045002e014c5344017858e0c9c0b7801700a7017c44b40178236299c00b80928097084c0114031a0fe53d41638031013658fcb48800307ea53d42748495023e50cc4404031a0fe0fcc0a581d4802f198c535400fa00e008a003c00502ca001c0078d8f2711003e002816500de49ec0039319046d001e0028165028e001c0188051001e0024118801716e6012c02982dd013a13841d287650d8211845bd85af127634b4a8e907880a70164002404b801e002400b8b73000a01bc1ea800700a20574081846116f616bc02592fb05b6015c02995b080af00245bd85af0236278c10c8221166e158c3fb872500064bcc3978b7d064e0b3424196b523d1012e9298b4705de24ea00bc005001e08c4003805102ca19ac407806100360f94929400f800e01440028165002e003c030800b05ba02741e680571a5a01f2007c005002e001c0b2816300de012c11b963f0b864e44001800f0d060d9407d82872e99012e2308004802f001c0288017000a01bc93e833902ca058c025808308c22dcc11b8b7b0102002c2d78b4700ee404c143974d1d61020e00680190002011406a85e3016a4f64b1f824d216218240be404b82ca020c00c8001008a03542f180b50742012a041d33f00a205945b98b4708c2020611b8b7b001616bc1778076800f00142308005000e01bc0b187c303c613f40b2823700164f649219355080a094202bcbb12cf20aa4817403b80060d8a003c00502c601bc3e1827916910016002805d000a0474053951928be001c144803b016a17dc2fe891d091a088437383ab1082170422d81ff0782251c18e8f4480770014003803b02865b9408e95190d3e10dc1e0837080770a24a8c945f000e0ba2002c0070076001408e948703fe533c2468442800b00ec02280030b7a0034803828900ae550c01380050c6a13fc1ae8365036a061c463818307f2588c24a88e718da1c8c357890280af00ec02280030b7a401c003810303be0114001811b0bba401c9788b6116f629a4629887109a6459c27c8b4725f6429a01dd2f30802000c2de8007050e08dc636805701aa203c4188c5300ed001e08194f500760a2407482050d460e1c0068081000e0472040c28900ba002c28880810bda2d42040c3f92d0a0194791904d230e456c18790d680cb000c2ec403ba9ea002c001800d02e60064135823504620a1c01d9007004e00140328365036a06bc63c80cd00ee3a7c6294077918224ea032d63f001617b49e5403b850e003400594f50c0200a4462811d0076490c07986e12bd209dca0a859d225a0fe201dc8c508b618042fc8003001a53d427f835d18023f2c0c083f88053148c29085f902d60e8c242835d135d003e00792f30075003e0078065001600a201dc06f007500a6014806f001e0194b1f93d92486363c0799325135e003493e923d296e0632032c9512eea117486c402980de000c00792f30052034c032919305760b2419d4065a15e01dc28c975f161e0d34641404580320a22007c00f058e502c156400f80de014410183f32b6e53d42588065008a00fc00783cf07d20fd4040837310f502068ce91951e4a12048cc4065ab6e12c4a7a82030006014403792f30102057411b92fb00ca0cdc0f58283031d) (q (ReplayFast.packedGroup 6 0x114002881925f6587c01982e3016a07742ca8087008e06141b283d506821742013c69f0006001402b809b2dca10dc1b289050dc207a40ff94cf091a2efa008c027008a046c11b801b04324bec0088b6114d22d1c5bd81f72f2e5304a5040118022175a016c219005a2d844f18a69168e014c5ba40258dba0092016c01b004e0f3c00e4019803200b2014c029005900d6135848a801300245e74033acca00b2012c0092cf10086004898a803f00244ca401d801240fa00dc00920910056004904c8027002482b40118236051c03c94ed065e17ec4f740098012010c003801f003a03a4143801300220054031800b016a00d403380e4802b002402180172b720142004c013006600442888237001200741438383003600d400a804100c6009401080812dd20122010c665041d005628880350012004c003805f00ee008400a82fb00d9005602f801300720054885402180ee017c00480130c1a01aa00dc38500360104adc80628037004c003809b1412006a00ec01300420074921800b00d100760108043000e004c008828900c6002c05a801d006d010e009809b001601ea010c0130066004428882370012004c0108007051200de97d891d006e59c4011403782264c24b1e4035802600441e480608043004428882370012008402180eb0e0a1d8c02080130012026c97d807700be004402184d700fa178c01a933d06ba0d940258187006d01f6b38854f221501de02f80130022009c15e8e1280db4cf4035c3c9009501a601f82b705564442028c0131a5a4082010c021002600ce15680070026008c15b82a5222d008600880170026008400380510512123448e812f023200cc128406380260ed202fc2a50175012e0098f95057a4432020c01311ea04ec01140218026026c0088017046e0a24373891d0036163c2c881fb2c79005608692d2802700542ca80130037586c01a93f6802b004c092805e80270054009800b00ad005600d8013002208dc00482210082005200dc0210026004414495fb28ce07f43c686750036015c05a95b124a6554416c9475292100ee83f805680430084009803b0083494c02b403b8042004400382890d7a0472010c01300370b1c00580150022007200ac01100fa009c01c82c3227600fc1e891d48027006c00880210076002c118811509fa004c00a806900820e0c143804b26ca170a025c01b000e0044b5e86bd00c5010600d84fd002a01a408a803b0462045c0058021000e007c081804b008215e49618eae80d30c34a21824e80c7006c003801f002258fc0119691057e2a540be88df1061012e01d80210036001c008963f2b860c3414480752106598c341948c808359c4041403b80421d7400d8011046e16fc0048021000e040c01d84fd0026010421486bd0091010600d8103000e00ec00882370012008402086ab12fe2f945b940418022145201dc0110d6e0afc04140218036001c2f18021001600042ef86ab00763aa45b9403b8036001c01085df0d561484485801b0042001c00584fd00260044a6c922f1341008600d8007002208dc2d492532dd24bea00dc04100420044005803b046e006c14380972dd21d72024c83100450106010803b20fe006c1c18385014a105200dc011016a006c1b2848d25f6062201dc0212b4a00442ca9691016a00ec1c18385050e26345f882d903d6027c1fc403b8042006c035403789924e242869693088a185c0554021809600dc02080a5004200ea020c041008a0a4c01c840b1701010614981a52c2900de00884930526003401c80db059209b4791804b04c600444198d7f00ee0f448b9855b230900460388037039e01fc01b81cf045e00340388235002201f401c803d0a620b0c01f909f051e44f40e5806301e9004601b81cf001a0efc00881d70132012c0208045091e01a40b04041806e073c008804b077e011c05c873b0e160104100848f0f2a3d5c036955e808300dc00883bf039e010404a4011802200da020c037039e003403885e30002010403e82c7007200f406c800b0586056401f87050ec6091c15c4041811e00de02094d1010a012400180368093012404540858082534404280bf0082012400384fd07690216037812106c901d6022800e808301c403f800d014201d404e8235001a0104042873b0386028c1008385091e1e540b080a70032042c1848761184e0fec4ef809105a26042053c08500ea0104051848f0e76070c100879502da04cc036809d046a1cf403d40a3810a010404e8095846a08bc0118045057a59c4809973b1fe902160208075013a0ad40068167010a0a1c03780a30216025405640a3801a08d4836807124960f5438083ef014600e401e81112abd028e143800d046a41b415282bd0b7a18b41fd801b0ec20584aac8f80810b0a24042806f06b60d941ba84650036309203ac00d046a41b414980db00720b2479182632b8e1c1411780748083003404e82352ca208bc05180a7070a0a1c056810b0082008ca678831057a2d447fa96bd2e564cbc297844e815b0e0c1c281bf049a09240f2929d2aa1010604e8235045e533c0208efd16a1029ea678045200e0106038803d2d6a0104aaf40a3aca2533c11a800d00e20a4c06d8039007a0544164804d1e4646144198d7f021a175a04ec00d013a028603e832a813b017411a822f013a00d4035c06b06b9) (ReplayFast.packedGroup 4 0x2401580010016023417d855e80170014004800300564bcc00c800b0022295445f8ab1006a002400085e30151004600480010b5a006428c804f0cce4782005c005001200642b180010056032445282fb07b500260029601000a000c00589f100ba27bc2d6811b13c60024049803105f62d5a005c00500620024008800a8013001400392f300ba000c037805907aa0d8c2ec80a500120402008c0050192017408d801114ea29a42d6854d16ae1cdc10c8b512d7a29ba008c0c90236158c00880830026229400d4013800a020c086805d1721004600280c90236158c02e883116a2200c36592b10fee086477e400f8ac6276452f80c91149002e002811b00ba000c4f88ba114ee4d0c0394005800a01bc0018b6f06ca002c01d801280170014037800316de0d9401f8013000a01bc0018b6f06ca001c022846105760f54088873c800b00440028045001e004400e8005846a002c40c8005008a005c80380650029005e04d8045002e00a42cf88ad00b600945b94011802201d4008801d804601142ef8036803729a40868b728023011400e900700360014008823300421cf200ec00d0bc6011408d800500061a7c8cf80270bee522c5738033006e006c00e84f5003e00b405a401f80e2533c119803d0e96007c9a3403780aa0bdc20f40338006))) (q (ReplayFast.packedGroup 2 0x32005c00500165802007d6010009002e0028009000e00ac00192f306c60294005800d80b20c84026400b800a002c0018009005600040068b2f01122b52006c00500e6002400c80c90002290400787d9005e02cc260400b800a000c004802b25e60d8c0528007000200342d6800b00b20c840be400b800a) (q (ReplayFast.packedGroup 1 0x275c04480928007003c00280090002002c015800325e60c9c003809305f602244ec80b713a216b428c81d0800f0014004802b00064bcc1b180a5000e) (ReplayFast.packedGroup 0 0x1400580090002000c007802b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36184 : (runProg 6 (evenMask 217) (s36184,get4 s36184 0) p36184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [30] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106 h110 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,Z7170,(R u1 Z3 1)⟩,⟨(R u79 Z790 79),(R (R Z4828 u72 72) u100 100),(R Z7789 u44 44),(R u79 Z790 79)⟩,⟨(R Z2002 u40 40),Z5607,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3114,Z6721,Z3114,Z3114⟩⟩,⟨⟨(R Z167 u20 20),(R Z4128 u86 86),(R (R Z7279 u82 82) u110 110),(R Z167 u20 20)⟩,⟨Z1168,(R Z4963 u120 120),Z1168,Z1168⟩,⟨Z2358,(R Z5750 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z6835 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z455,Z4424,(R Z7485 u110 110),Z455⟩,⟨Z1452,(R Z5128 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z6019,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,Z6943,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),(R Z4644 u103 103),(R (R Z7684 u92 92) u110 110),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R (R Z5391 u86 86) u103 103),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,Z7069,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3992 u72 72),(R (R Z7198 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R (R Z4862 u72 72) u100 100),(R Z7837 u110 110),(R u84 Z948 84)⟩,⟨Z2141,(R Z5655 u103 103),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z6743 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R Z7333 u92 92),(R u65 Z237 65)⟩,⟨Z1287,(R Z5004 u103 103),Z1287,Z1287⟩,⟨(R u49 Z2510 49),(R Z5778 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),Z6860,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4476 u100 100),Z7594,(R (R Z510 u90 90) u106 106)⟩,⟨Z1496,(R (R Z5165 u103 103) u106 106),Z1496,Z1496⟩,⟨(R u84 Z2682 84),Z6091,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3536,(R Z6980 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z691,Z4704,(R Z7708 u110 110),Z691⟩,⟨(R Z1733 u38 38),(R Z5417 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2961,(R Z6515 u44 44),Z2961,Z2961⟩,⟨Z3733,(R Z7107 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u72 72),(R (R Z7230 u82 82) u92 92),(R u1 Z43 1)⟩,⟨Z1049,(R Z4892 u72 72),Z1049,Z1049⟩,⟨Z2218,(R Z5685 u103 103),Z2218,Z2218⟩,⟨Z3201,(R Z6762 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4274 u86 86) u100 100),Z7421,(R u102 Z291 102)⟩,⟨(R u26 Z1304 26),(R Z5034 u103 103),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2533 113),(R (R Z5829 u103 103) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6889 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z556 79),(R Z4524 u103 103),(R Z7637 u92 92),(R u79 Z556 79)⟩,⟨(R u26 Z1513 26),(R Z5325 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,Z7008,Z3591,Z3591⟩⟩,⟨⟨(R Z722 u110 110),(R Z4745 u72 72),Z7735,(R Z722 u110 110)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5467 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6587 u110 110),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3799,Z7125,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R Z7248 u82 82),(R u65 Z117 65)⟩,⟨Z1094,(R Z4937 u86 86),Z1094,Z1094⟩,⟨(R u112 Z2287 112),(R Z5715 u100 100),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u63 Z3233 63),Z6817,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4310 u86 86),Z7442,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),(R (R Z5078 u86 86) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2550 49),Z5868,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3436,(R Z6911 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z602,(R Z4572 u100 100),(R (R Z7656 u92 92) u110 110),Z602⟩,⟨(R Z1550 u86 86),(R (R Z5363 u86 86) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 Z2814 63),Z6283,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R (R Z7041 u82 82) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4788 u72 72) u86 86),(R Z7761 u44 44),(R u79 Z747 79)⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨Z3068,(R Z6679 u44 44),Z3068,Z3068⟩,⟨Z3848,Z7146,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R (R Z7176 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4839 u72 72) u100 100),Z7794,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R (R Z5614 u100 100) u120 120),Z2107,Z2107⟩,⟨(R Z3121 u92 92),Z6728,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z194,Z4142,(R (R Z7284 u44 44) u82 82),Z194⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R Z4983 u103 103),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z5762 u100 100) u103 103),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6842,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4432 u100 100),(R Z7567 u92 92),(R u26 Z471 26)⟩,⟨Z1470,(R Z5140 u103 103),Z1470,Z1470⟩,⟨(R u113 Z2634 113),(R Z6035 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6960,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4662 u106 106) u120 120),Z7688,(R u79 Z648 79)⟩,⟨Z1659,(R (R Z5396 u86 86) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2929 49),(R Z6459 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3684,Z7079,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u72 72),(R (R Z7215 u82 82) u92 92),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z4867 u72 72) u100 100),Z7842,(R u84 Z952 84)⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z6747,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,(R Z4180 u120 120),Z7343,Z247⟩,⟨(R u26 Z1292 26),Z5010,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2518 49),(R (R Z5786 u100 100) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z6873,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),Z4490,Z7604,(R u15 Z518 15)⟩,⟨(R u26 Z1501 26),(R Z5176 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2706 49),Z6107,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z6989,Z3542,Z3542⟩⟩,⟨⟨Z696,(R Z4724 u120 120),Z7720,Z696⟩,⟨(R Z1737 u38 38),Z5441,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u26 Z2972 26),Z6535,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3745,(R Z7112 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u72 72),(R (R Z7235 u82 82) u92 92),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R Z4901 u72 72) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2225,(R Z5695 u120 120),Z2225,Z2225⟩,⟨Z3210,Z6782,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4286 u86 86) u106 106),(R Z7425 u92 92),(R u15 Z308 15)⟩,⟨(R u26 Z1308 26),(R Z5041 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2537 113),(R (R Z5840 u106 106) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩,⟨⟨Z567,Z4532,(R Z7641 u92 92),Z567⟩,⟨(R u26 Z1517 26),(R (R Z5344 u86 86) u103 103),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2757,(R Z6199 u82 82),Z2757,Z2757⟩,⟨Z3602,Z7026,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z728 15),(R Z4750 u72 72),Z7739,(R u15 Z728 15)⟩,⟨(R Z1817 u103 103),(R Z5472 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3025 63),Z6607,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3814,Z7129,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4090 u103 103),(R (R Z7253 u82 82) u110 110),(R u65 Z128 65)⟩,⟨(R Z1100 u24 24),(R (R Z4942 u86 86) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2303,(R (R Z5729 u103 103) u120 120),Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R Z6821 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4322,(R Z7449 u110 110),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5085 u86 86) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2570 113),Z5959,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z6915 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4580 u100 100) u120 120),(R (R Z7662 u44 44) u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5368 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),(R Z6301 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R Z7047 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4793 u72 72) u86 86),(R Z7765 u110 110),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5506 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3092 u44 44),(R Z6695 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3861,(R Z7158 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3963 u120 120),(R Z7186 u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4851 u72 72) u103 103),(R Z7809 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2122,(R Z5630 u103 103),Z2122,Z2122⟩,⟨(R u63 Z3127 63),Z6733,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4149 u100 100),(R (R Z7289 u82 82) u110 110),(R u1 Z201 1)⟩,⟨(R u26 Z1242 26),Z4990,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5767 u100 100) u103 103),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z6846,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4448,(R Z7575 u92 92),(R u26 Z478 26)⟩,⟨Z1480,Z5146,Z1480,Z1480⟩,⟨Z2647,(R Z6055 u92 92),Z2647,Z2647⟩,⟨Z3505,(R Z6971 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R Z4672 u106 106),Z7695,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5401 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z6475 u44 44) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,Z7096,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4012 u72 72) u100 100),(R (R Z7222 u44 44) u82 82),Z35⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4880 u72 72) u103 103) u120 120),(R Z7847 u44 44),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2155,(R Z5667 u100 100),Z2155,Z2155⟩,⟨Z3186,(R Z6753 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z259,(R Z4253 u86 86),(R Z7357 u44 44),Z259⟩,⟨(R u26 Z1296 26),(R Z5016 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2525 113),(R (R Z5818 u103 103) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6877 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),Z4506,(R Z7624 u44 44),(R u15 Z531 15)⟩,⟨(R u26 Z1505 26),Z5192,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3569,(R Z6996 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z705,(R Z4733 u72 72),(R Z7725 u44 44),Z705⟩,⟨Z1770,(R Z5447 u106 106),Z1770,Z1770⟩,⟨(R u26 Z2984 26),(R Z6555 u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3756,(R Z7116 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R Z7239 u82 82),(R u65 Z70 65)⟩,⟨Z1075,Z4908,Z1075,Z1075⟩,⟨(R Z2236 u111 111),(R Z5705 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3218,Z6791,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z343 79),(R Z4294 u86 86),(R (R Z7430 u92 92) u110 110),(R u79 Z343 79)⟩,⟨Z1343,(R Z5048 u120 120),Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z6900,Z3395,Z3395⟩⟩,⟨⟨(R Z587 u44 44),Z4546,(R Z7646 u92 92),(R Z587 u44 44)⟩,⟨Z1524,(R Z5350 u86 86),Z1524,Z1524⟩,⟨(R Z2777 u38 38),(R (R Z6219 u82 82) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3616,(R Z7031 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4758 u72 72) u100 100),Z7747,(R u15 Z734 15)⟩,⟨Z1834,(R Z5486 u103 103),Z1834,Z1834⟩,⟨(R u127 Z3049 127),Z6623,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3827,Z7134,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4100,(R (R Z7260 u44 44) u82 82),Z141⟩,⟨(R Z1154 u24 24),(R Z4947 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,(R Z5733 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R Z6826 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4342 u106 106),Z7455,(R u65 Z437 65)⟩,⟨Z1400,(R Z5092 u100 100),Z1400,Z1400⟩,⟨(R Z2593 u82 82),Z5979,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,Z6922,Z3460,Z3460⟩⟩,⟨⟨(R Z616 u92 92),(R Z4588 u100 100),(R (R Z7674 u92 92) u110 110),(R Z616 u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5374 u86 86) u100 100) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2880 u40 40),(R Z6335 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3651,(R Z7051 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4798 u72 72) u86 86),(R Z7771 u44 44),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R Z5590 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3096 u44 44),Z6705,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3866,Z7162,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u72 72),(R Z7192 u82 82),(R u65 Z22 65)⟩,⟨Z917,(R Z4857 u72 72),(R (R Z7833 u44 44) u110 110),Z917⟩,⟨(R Z2131 u106 106),(R Z5640 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),Z6738,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u103 103),Z7297,(R u65 Z226 65)⟩,⟨(R Z1282 u90 90),(R Z4999 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u112 Z2499 112),(R (R Z5772 u100 100) u106 106),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3291 127),(R Z6851 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4464,Z7585,(R Z506 u90 90)⟩,⟨Z1491,(R Z5152 u100 100),Z1491,Z1491⟩,⟨Z2664,Z6071,Z2664,Z2664⟩,⟨Z3521,(R Z6976 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z678,Z4688,(R Z7701 u110 110),Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5409 u86 86) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R Z6491 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R Z7102 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u72 72) u106 106),(R Z7226 u82 82),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z4886 u72 72) u106 106) u120 120),Z7852,Z1023⟩,⟨(R Z2211 u44 44),(R (R Z5680 u103 103) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3197,(R Z6758 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z271 u38 38),(R Z4264 u86 86),Z7395,(R Z271 u38 38)⟩,⟨(R u26 Z1300 26),(R (R Z5029 u103 103) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2529 113),(R Z5823 u103 103),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z545 79),(R Z4513 u100 100),Z7632,(R u79 Z545 79)⟩,⟨Z1509,(R (R Z5319 u86 86) u103 103),Z1509,Z1509⟩,⟨(R u113 Z2733 113),(R Z6151 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3577,Z7000,Z3577,Z3577⟩⟩,⟨⟨Z714,(R Z4740 u72 72),Z7730,Z714⟩,⟨Z1787,Z5453,Z1787,Z1787⟩,⟨(R Z3012 u106 106),Z6571,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3771,Z7120,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R (R Z7244 u82 82) u110 110),(R u1 Z92 1)⟩,⟨Z1084,(R Z4914 u106 106),Z1084,Z1084⟩,⟨(R Z2241 u111 111),(R (R Z5710 u100 100) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3227 u110 110),Z6808,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4303 u86 86) u120 120),Z7434,(R Z374 u24 24)⟩,⟨Z1381,(R Z5073 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2546 49),(R Z5860 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z6905 u82 82) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4560 u100 100) u103 103),(R Z7650 u92 92),(R Z591 u44 44)⟩,⟨Z1542,(R (R Z5356 u86 86) u106 106),Z1542,Z1542⟩,⟨(R u102 Z2796 102),Z6255,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,Z7035,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z741 15),(R Z4767 u72 72),Z7757,(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R Z5492 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3831,(R Z7140 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z159,Z4116,(R Z7264 u82 82),Z159⟩,⟨(R u88 Z1161 88),Z4953,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5740 u120 120),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3250 127),Z6830,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4358 u120 120),Z7467,(R u65 Z447 65)⟩,⟨(R u26 Z1407 26),Z5116,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2609 49),Z5999,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,Z6935,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4632 u103 103),(R (R Z7680 u44 44) u92 92),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5379 u86 86) u100 100) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6411,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,Z7058,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4810 u72 72) u120 120),Z7784,(R u15 Z766 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5601 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3105,(R Z6714 u82 82),Z3105,Z3105⟩,⟨Z3875,(R Z7166 u44 44),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7171,(R u1 Z4 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z4831 u72 72) u106 106),(R Z7790 u44 44),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2084,(R (R Z5609 u100 100) u103 103),Z2084,Z2084⟩,⟨Z3118,Z6722,Z3118,Z3118⟩⟩,⟨⟨(R u84 Z175 84),Z4130,(R Z7281 u82 82),(R u84 Z175 84)⟩,⟨Z1171,Z4964,Z1171,Z1171⟩,⟨Z2367,(R Z5751 u120 120),Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z6836,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,Z4426,Z7486,Z459⟩,⟨Z1456,(R Z5131 u106 106),Z1456,Z1456⟩,⟨(R u113 Z2624 113),Z6023,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z6944,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z645 79),(R Z4648 u103 103),(R Z7685 u92 92),(R u79 Z645 79)⟩,⟨(R u88 Z1646 88),(R (R Z5392 u86 86) u103 103),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2921 49),Z6447,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3670,(R Z7070 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u72 72),(R Z7199 u82 82),(R u65 Z27 65)⟩,⟨(R u84 Z949 84),(R (R Z4863 u72 72) u100 100),(R Z7838 u110 110),(R u84 Z949 84)⟩,⟨Z2142,(R Z5656 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z6744 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4170,(R (R Z7338 u44 44) u92 92),(R u65 Z238 65)⟩,⟨(R u26 Z1289 26),(R Z5005 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2511 49),(R (R Z5780 u100 100) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6869 u44 44),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4482 u103 103),Z7596,(R (R Z511 u90 90) u106 106)⟩,⟨Z1497,(R Z5166 u103 103),Z1497,Z1497⟩,⟨(R u84 Z2688 84),Z6095,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3538,(R Z6981 u92 92),Z3538,Z3538⟩⟩,⟨⟨Z692,Z4706,Z7709,Z692⟩,⟨(R Z1734 u38 38),(R Z5433 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2965,(R Z6519 u110 110),Z2965,Z2965⟩,⟨Z3735,(R Z7108 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4038 u72 72) u120 120),(R (R Z7232 u82 82) u92 92),(R u1 Z44 1)⟩,⟨Z1063,(R Z4893 u72 72),Z1063,Z1063⟩,⟨Z2219,(R Z5686 u103 103),Z2219,Z2219⟩,⟨Z3202,(R Z6763 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4276 u86 86) u100 100),Z7422,(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 Z1305 26),(R Z5036 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2534 113),(R (R Z5835 u103 103) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z557 79),(R Z4526 u106 106),(R (R Z7638 u44 44) u92 92),(R u79 Z557 79)⟩,⟨Z1514,(R Z5326 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2745 113),(R Z6171 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,Z7015,Z3594,Z3594⟩⟩,⟨⟨(R Z723 u110 110),(R Z4746 u72 72),(R Z7736 u44 44),(R Z723 u110 110)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5468 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6591,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3810,Z7126,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R Z7249 u82 82),(R u65 Z118 65)⟩,⟨Z1095,(R Z4939 u86 86),Z1095,Z1095⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5716 u100 100),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3234 63),(R Z6818 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4312 u86 86),Z7444,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),(R (R Z5080 u86 86) u103 103),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2551 49),(R Z5872 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R (R Z6912 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z604,(R (R Z4577 u100 100) u120 120),(R Z7657 u92 92),Z604⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5365 u86 86) u103 103),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u63 Z2815 63),Z6285,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R Z7042 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4789 u72 72) u86 86) u100 100),(R Z7762 u44 44),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z5498,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3071,(R Z6683 u44 44),Z3071,Z3071⟩,⟨Z3854,(R Z7147 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R Z7177 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4842 u72 72) u106 106),Z7795,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R Z5615 u100 100),Z2108,Z2108⟩,⟨(R Z3122 u92 92),Z6729,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z195 1),Z4144,(R (R Z7285 u44 44) u82 82),(R u1 Z195 1)⟩,⟨Z1235,(R Z4984 u106 106),Z1235,Z1235⟩,⟨(R Z2373 u38 38),(R (R Z5763 u100 100) u103 103),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3264,(R Z6843 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z472,(R Z4438 u103 103),(R Z7568 u92 92),Z472⟩,⟨Z1471,(R Z5141 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6039,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z6967 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4664 u106 106) u120 120),Z7691,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5397 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R Z6463 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,Z7080,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4006 u72 72),(R Z7216 u82 82),(R u65 Z31 65)⟩,⟨(R u84 Z953 84),(R (R (R Z4876 u72 72) u103 103) u106 106),(R (R Z7843 u44 44) u110 110),(R u84 Z953 84)⟩,⟨Z2146,Z5662,Z2146,Z2146⟩,⟨Z3175,(R Z6749 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z249,Z4184,Z7351,Z249⟩,⟨(R u26 Z1293 26),Z5011,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u49 Z2521 49),(R (R Z5787 u100 100) u120 120),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3320,(R (R Z6874 u44 44) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),Z4492,Z7611,(R u15 Z519 15)⟩,⟨Z1502,(R Z5177 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2707 49),(R Z6123 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z6990,Z3543,Z3543⟩⟩,⟨⟨Z697,(R Z4726 u120 120),Z7722,Z697⟩,⟨(R u102 Z1757 102),Z5443,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2977,Z6539,Z2977,Z2977⟩,⟨Z3746,(R (R Z7113 u44 44) u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u72 72),(R (R Z7236 u82 82) u92 92),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R Z4902 u72 72) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2229,Z5697,Z2229,Z2229⟩,⟨Z3212,Z6783,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4288 u86 86) u106 106),(R Z7426 u92 92),(R u15 Z309 15)⟩,⟨(R u26 Z1311 26),(R Z5044 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2538 113),(R Z5841 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z6896 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z573,Z4534,(R Z7642 u92 92),Z573⟩,⟨(R u26 Z1518 26),(R (R Z5345 u86 86) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2768,(R Z6203 u82 82),Z2768,Z2768⟩,⟨Z3613,(R Z7028 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4752 u72 72) u86 86),Z7740,(R u15 Z730 15)⟩,⟨Z1821,(R (R Z5481 u103 103) u106 106),Z1821,Z1821⟩,⟨(R u63 Z3030 63),(R Z6611 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3816,Z7131,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u103 103),(R Z7254 u82 82),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z4944 u86 86) u103 103),Z1129,Z1129⟩,⟨Z2318,(R Z5730 u103 103),Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z6823 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4324,Z7450,(R u1 Z424 1)⟩,⟨(R u26 Z1395 26),(R Z5086 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2572 113),(R Z5963 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z6916 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z613,(R Z4584 u100 100),(R (R Z7663 u92 92) u110 110),Z613⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5370 u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6311,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3645,(R (R Z7048 u44 44) u82 82),Z3645,Z3645⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4794 u72 72) u86 86),Z7766,(R (R u79 Z757 79) u111 111)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5507 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3093,(R Z6697 u110 110),Z3093,Z3093⟩,⟨Z3862,(R Z7159 u110 110),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u72 72),(R Z7189 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4852 u72 72) u106 106),(R Z7811 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R Z5631 u103 103),Z2125,Z2125⟩,⟨(R u63 Z3128 63),Z6735,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4150 u100 100),(R Z7290 u82 82),(R u1 Z213 1)⟩,⟨Z1273,Z4991,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5768 u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6847,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z481,Z4452,(R Z7576 u92 92),Z481⟩,⟨Z1481,Z5147,Z1481,Z1481⟩,⟨Z2652,Z6059,Z2652,Z2652⟩,⟨Z3506,(R Z6972 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z660 79),Z4676,Z7696,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5402 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2946 113),(R (R Z6479 u92 92) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3701,Z7097,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4018 u72 72) u103 103),(R (R Z7223 u82 82) u110 110),(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),(R (R Z4881 u72 72) u103 103),(R Z7848 u44 44),(R u84 Z1006 84)⟩,⟨Z2156,(R (R Z5669 u100 100) u120 120),Z2156,Z2156⟩,⟨Z3194,(R Z6754 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z261,(R Z4254 u86 86),(R Z7365 u44 44),Z261⟩,⟨(R u26 Z1297 26),(R (R Z5018 u100 100) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2526 113),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6878 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z539 79),Z4508,(R Z7626 u44 44),(R u79 Z539 79)⟩,⟨(R u26 Z1506 26),(R Z5314 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2727 113),Z6135,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z6997 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z708,(R (R Z4735 u72 72) u86 86),(R Z7726 u44 44),Z708⟩,⟨Z1771,Z5448,Z1771,Z1771⟩,⟨Z2986,Z6559,Z2986,Z2986⟩,⟨Z3763,(R Z7117 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4058 u86 86),(R Z7240 u82 82),(R Z87 u82 82)⟩,⟨Z1081,Z4910,Z1081,Z1081⟩,⟨(R Z2237 u111 111),(R Z5706 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3221,Z6792,Z3221,Z3221⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4296 u86 86),(R Z7431 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,(R Z5054 u120 120),Z1357,Z1357⟩,⟨(R u49 Z2543 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z6901 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z588 u44 44),Z4548,(R (R Z7647 u44 44) u92 92),(R Z588 u44 44)⟩,⟨Z1529,(R Z5352 u86 86),Z1529,Z1529⟩,⟨(R Z2778 u38 38),(R Z6223 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3617,(R Z7032 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4761 u72 72) u106 106),(R Z7754 u44 44),(R u15 Z735 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5487 u103 103),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z3050 127),Z6627,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3828,Z7135,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z146,Z4104,(R (R Z7261 u82 82) u110 110),Z146⟩,⟨(R u88 Z1156 88),(R (R Z4949 u86 86) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z5735 u106 106) u120 120),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),(R Z6827 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),Z7458,(R u65 Z440 65)⟩,⟨Z1401,(R Z5095 u106 106),Z1401,Z1401⟩,⟨Z2594,(R Z5983 u92 92),Z2594,Z2594⟩,⟨Z3462,Z6930,Z3462,Z3462⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4624 u103 103) u106 106),(R Z7677 u92 92),(R Z617 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5375 u86 86) u100 100) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2881 u24 24),Z6339,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3652,(R Z7052 u82 82),Z3652,Z3652⟩⟩,⟨⟨(R u15 Z761 15),(R Z4801 u72 72),Z7773,(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5595 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3097 u44 44),Z6707,(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z3868,(R (R Z7163 u44 44) u110 110),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u72 72) u86 86),(R Z7193 u82 82),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z4858 u72 72),(R Z7834 u44 44),(R Z938 u20 20)⟩,⟨(R Z2133 u106 106),(R Z5650 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),Z6739,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4162 u106 106),Z7305,(R u65 Z227 65)⟩,⟨(R Z1283 u90 90),Z5000,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R (R Z5773 u100 100) u106 106),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6852 u110 110),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4468,Z7587,(R Z507 u106 106)⟩,⟨Z1493,(R (R Z5154 u100 100) u120 120),Z1493,Z1493⟩,⟨(R Z2669 u20 20),Z6079,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3524,(R (R Z6977 u44 44) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z688,Z4692,Z7702,Z688⟩,⟨Z1712,(R Z5410 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2955 113),Z6495,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,Z7104,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u72 72),(R (R Z7227 u82 82) u92 92),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z4887 u72 72) u106 106),Z1025,Z1025⟩,⟨(R Z2212 u44 44),(R Z5681 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R (R Z6759 u44 44) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z272 u38 38),(R Z4266 u86 86),Z7397,(R Z272 u38 38)⟩,⟨(R u26 Z1301 26),(R Z5030 u103 103),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2530 113),(R (R Z5825 u103 103) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6883,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z550 79),(R Z4514 u100 100),(R Z7633 u92 92),(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5320 u86 86) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z6155 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z7004 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4741 u72 72) u100 100),Z7731,(R Z719 u110 110)⟩,⟨Z1788,(R Z5457 u106 106),Z1788,Z1788⟩,⟨(R Z3013 u90 90),Z6579,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3773,Z7122,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R Z7245 u82 82),(R u1 Z104 1)⟩,⟨Z1085,(R Z4918 u120 120),Z1085,Z1085⟩,⟨(R u112 Z2274 112),(R Z5711 u100 100),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3228 u110 110),Z6809,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4304 u86 86) u120 120),(R Z7439 u44 44),(R Z375 u40 40)⟩,⟨Z1382,(R Z5075 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z5861 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R Z6906 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z593,(R (R Z4562 u100 100) u106 106),(R Z7651 u92 92),Z593⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5360 u86 86) u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6263,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3632,Z7036,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4784 u72 72) u86 86),Z7758,(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R Z5493 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3061 127),Z6667,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3832,(R Z7141 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4118,(R (R Z7267 u44 44) u82 82),(R Z164 u20 20)⟩,⟨(R u88 Z1162 88),Z4954,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2347 u111 111),Z5741,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3252 127),Z6831,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4362,Z7478,(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R Z5117 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2610 49),Z6007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z6936,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4638 u103 103) u120 120),(R (R Z7681 u44 44) u92 92),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5380 u86 86) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6415,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3663,(R Z7063 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z785 79),(R Z4811 u72 72),Z7786,(R u79 Z785 79)⟩,⟨Z1989,Z5602,Z1989,Z1989⟩,⟨Z3108,Z6716,Z3108,Z3108⟩,⟨Z3876,(R Z7167 u110 110),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7172,(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4832 u72 72),(R Z7791 u110 110),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2104,(R (R Z5610 u100 100) u106 106),Z2104,Z2104⟩,⟨(R Z3119 u92 92),(R Z6726 u44 44),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z4132,(R Z7282 u82 82),(R u84 Z181 84)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨(R (R Z2369 u38 38) u48 48),Z5752,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3259 127),Z6837,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4428,Z7487,(R u26 Z465 26)⟩,⟨Z1468,Z5137,Z1468,Z1468⟩,⟨(R u113 Z2632 113),Z6027,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6945,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z646 79),(R Z4652 u106 106),(R Z7686 u92 92),(R u79 Z646 79)⟩,⟨(R u88 Z1647 88),(R (R (R Z5394 u86 86) u103 103) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2926 49),(R Z6453 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3680,Z7071,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4000 u72 72),(R Z7200 u82 82),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4865 u72 72) u100 100) u120 120),(R Z7839 u110 110),(R u84 Z950 84)⟩,⟨Z2143,Z5657,Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z6745,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4172,(R Z7341 u92 92),(R u65 Z239 65)⟩,⟨(R u26 Z1290 26),Z5006,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2514 49),(R Z5781 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6870 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4484 u103 103),(R Z7600 u44 44),Z512⟩,⟨Z1499,(R Z5173 u106 106),Z1499,Z1499⟩,⟨(R (R Z2694 u100 100) u120 120),Z6099,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3539,Z6983,Z3539,Z3539⟩⟩,⟨⟨Z694,Z4708,(R Z7718 u44 44),Z694⟩,⟨(R Z1735 u38 38),(R Z5435 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u26 Z2969 26),Z6527,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3739,(R Z7109 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4040 u72 72) u120 120),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u1 Z45 1)⟩,⟨Z1064,(R Z4896 u72 72),Z1064,Z1064⟩,⟨Z2223,(R (R Z5690 u106 106) u120 120),Z2223,Z2223⟩,⟨Z3203,(R Z6774 u44 44),Z3203,Z3203⟩⟩,⟨⟨Z300,(R (R Z4282 u86 86) u103 103),(R Z7423 u92 92),Z300⟩,⟨(R u26 Z1306 26),(R (R Z5039 u106 106) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2535 113),(R (R Z5836 u103 103) u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z6891,Z3375,Z3375⟩⟩,⟨⟨Z562,(R Z4528 u106 106),(R (R Z7639 u92 92) u110 110),Z562⟩,⟨Z1515,(R Z5341 u86 86),Z1515,Z1515⟩,⟨Z2750,(R Z6175 u82 82),Z2750,Z2750⟩,⟨Z3595,(R Z7022 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4748 u72 72) u120 120),(R Z7737 u110 110),(R u15 Z726 15)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5470 u100 100) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3018,Z6595,Z3018,Z3018⟩,⟨Z3811,Z7127,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u100 100),(R Z7251 u82 82),(R u65 Z126 65)⟩,⟨Z1096,(R Z4940 u86 86),Z1096,Z1096⟩,⟨Z2295,(R (R Z5725 u103 103) u106 106),Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R Z6819 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z406,Z4318,Z7447,Z406⟩,⟨(R Z1390 u92 92),(R (R Z5081 u86 86) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2568 113),Z5953,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,(R (R Z6913 u82 82) u110 110),Z3439,Z3439⟩⟩,⟨⟨Z606,(R (R Z4578 u100 100) u120 120),(R Z7658 u92 92),Z606⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5366 u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u63 Z2826 63),Z6287,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R Z7043 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4791 u72 72) u86 86) u103 103),(R Z7763 u110 110),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R Z5500 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3080,(R Z6687 u44 44),Z3080,Z3080⟩,⟨Z3858,(R Z7148 u110 110),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7178 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4847 u72 72),Z7796,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,(R Z5616 u100 100),Z2109,Z2109⟩,⟨(R Z3123 u92 92),Z6730,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z199 1),Z4146,(R (R Z7286 u44 44) u82 82),(R u1 Z199 1)⟩,⟨(R u26 Z1236 26),(R Z4988 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R (R Z5765 u100 100) u103 103) u120 120),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3265 63),(R Z6844 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4440 u103 103),(R Z7569 u92 92),(R u26 Z475 26)⟩,⟨Z1478,Z5142,Z1478,Z1478⟩,⟨(R u113 Z2636 113),Z6043,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,Z6969,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),(R Z4668 u106 106),(R Z7692 u44 44),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5398 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2935,(R Z6471 u92 92),Z2935,Z2935⟩,⟨Z3688,Z7081,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4008 u72 72),(R Z7217 u82 82),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4877 u72 72) u103 103),(R (R Z7845 u44 44) u110 110),Z969⟩,⟨Z2153,(R (R Z5664 u100 100) u103 103),Z2153,Z2153⟩,⟨Z3177,(R Z6751 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z250,Z4186,Z7353,Z250⟩,⟨(R u26 Z1294 26),(R (R Z5013 u100 100) u103 103),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2522 49),(R Z5788 u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3321,(R Z6875 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z525 15),(R Z4502 u120 120),(R Z7618 u44 44),(R u15 Z525 15)⟩,⟨Z1503,(R Z5190 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2713 49),Z6125,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3564,Z6991,Z3564,Z3564⟩⟩,⟨⟨Z702,(R Z4728 u120 120),(R (R Z7723 u44 44) u110 110),Z702⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5444 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u26 Z2978 26),Z6547,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3747,(R (R Z7114 u92 92) u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u72 72),(R (R Z7237 u82 82) u92 92),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z4903 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,(R Z5699 u120 120),Z2230,Z2230⟩,⟨Z3214,Z6784,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z320 15),(R Z4290 u86 86),(R Z7428 u92 92),(R u15 Z320 15)⟩,⟨(R u26 Z1313 26),Z5045,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u113 Z2540 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z6897 u110 110),Z3393,Z3393⟩⟩,⟨⟨Z579,(R Z4542 u120 120),(R Z7643 u92 92),Z579⟩,⟨(R u26 Z1519 26),(R Z5346 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2774 u38 38),(R Z6211 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3614,(R Z7029 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z731 15),(R Z4753 u72 72),Z7742,(R u15 Z731 15)⟩,⟨Z1822,(R Z5483 u103 103),Z1822,Z1822⟩,⟨(R u63 Z3037 63),(R Z6615 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3823,(R Z7132 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4096 u106 106),(R Z7255 u82 82),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R (R Z4945 u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2319,(R Z5731 u103 103),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R (R Z6824 u44 44) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4332 u100 100),Z7451,(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),(R Z5087 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2573 113),Z5967,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z6917,Z3456,Z3456⟩⟩,⟨⟨(R Z614 u92 92),(R Z4585 u100 100),(R Z7666 u92 92),(R Z614 u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5371 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2860,Z6319,Z2860,Z2860⟩,⟨Z3647,(R (R Z7049 u82 82) u110 110),Z3647,Z3647⟩⟩,⟨⟨Z758,(R (R (R Z4796 u72 72) u86 86) u120 120),Z7767,Z758⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5508,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3094 u44 44),(R Z6699 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3863,Z7160,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u72 72),(R (R Z7190 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R Z4853 u72 72),(R Z7814 u110 110),(R u26 Z882 26)⟩,⟨Z2128,(R (R Z5635 u106 106) u120 120),Z2128,Z2128⟩,⟨(R u63 Z3137 63),(R Z6736 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4152 u100 100),(R Z7291 u82 82),(R u65 Z221 65)⟩,⟨Z1274,(R Z4992 u100 100),Z1274,Z1274⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z5769 u100 100) u106 106),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u63 Z3271 63),Z6848,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z486,(R Z4458 u120 120),(R Z7577 u92 92),Z486⟩,⟨Z1482,(R (R Z5149 u100 100) u103 103),Z1482,Z1482⟩,⟨Z2655,Z6063,Z2655,Z2655⟩,⟨Z3517,(R Z6973 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z669,(R Z4682 u120 120),Z7697,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5405 u86 86) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2947 113),(R Z6483 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3703,Z7098,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4020 u72 72) u103 103),(R Z7224 u82 82),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4883 u72 72) u106 106),(R Z7850 u110 110),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2189,(R Z5670 u100 100),Z2189,Z2189⟩,⟨Z3195,(R Z6755 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z269 u38 38),(R Z4255 u86 86),(R Z7383 u44 44),(R Z269 u38 38)⟩,⟨(R u26 Z1298 26),(R Z5019 u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2527 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6880 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z543 79),Z4510,(R Z7629 u110 110),(R u79 Z543 79)⟩,⟨(R u26 Z1507 26),(R Z5315 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,Z6998,Z3574,Z3574⟩⟩,⟨⟨Z709,(R Z4738 u72 72),(R Z7727 u110 110),Z709⟩,⟨Z1783,(R Z5451 u120 120),Z1783,Z1783⟩,⟨Z2992,Z6563,Z2992,Z2992⟩,⟨Z3765,Z7118,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,(R Z4060 u86 86),(R Z7242 u82 82),Z88⟩,⟨Z1082,(R Z4911 u100 100),Z1082,Z1082⟩,⟨(R Z2238 u111 111),Z5707,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3224 u110 110),(R Z6806 u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z354,(R (R Z4301 u86 86) u120 120),(R Z7432 u92 92),Z354⟩,⟨Z1364,(R Z5055 u120 120),Z1364,Z1364⟩,⟨(R u49 Z2544 49),(R Z5852 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z6902 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z589 u44 44),Z4550,(R (R Z7648 u92 92) u110 110),(R Z589 u44 44)⟩,⟨Z1530,(R (R Z5353 u86 86) u100 100),Z1530,Z1530⟩,⟨(R Z2779 u38 38),(R Z6227 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3618,(R Z7033 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),(R Z4763 u72 72),(R Z7755 u110 110),(R u15 Z737 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5488 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3051 127),(R Z6655 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3829,Z7136,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z148,(R Z4110 u120 120),(R Z7262 u82 82),Z148⟩,⟨(R u88 Z1158 88),(R Z4950 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5736 u106 106),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3248 127),(R Z6828 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4346,Z7459,(R u65 Z441 65)⟩,⟨Z1404,(R Z5099 u120 120),Z1404,Z1404⟩,⟨(R u49 Z2597 49),Z5987,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,Z6933,Z3463,Z3463⟩⟩,⟨⟨Z618,(R Z4626 u103 103),(R (R (R Z7678 u44 44) u92 92) u110 110),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5376 u86 86) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6347,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3654,(R Z7056 u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4803 u72 72) u100 100),(R Z7782 u44 44),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5598 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3099,Z6711,Z3099,Z3099⟩,⟨Z3873,(R Z7164 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u72 72) u86 86),(R Z7196 u82 82),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4860 u72 72) u100 100) u103 103),(R Z7835 u44 44),(R Z940 u20 20)⟩,⟨(R Z2134 u106 106),Z5652,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z6740,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4164 u106 106),Z7331,(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),Z5001,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z5776 u100 100) u120 120),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u127 Z3294 127),Z6854,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4470,Z7588,(R (R Z508 u90 90) u106 106)⟩,⟨Z1494,(R Z5155 u100 100),Z1494,Z1494⟩,⟨(R Z2670 u20 20),(R Z6083 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3528,(R (R Z6978 u92 92) u110 110),Z3528,Z3528⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z7703,Z689⟩,⟨Z1726,(R (R Z5415 u86 86) u120 120),Z1726,Z1726⟩,⟨(R u113 Z2956 113),Z6499,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3721,Z7105,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u72 72),(R (R Z7228 u82 82) u92 92),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z4888 u72 72) u106 106),Z1046,Z1046⟩,⟨(R Z2214 u44 44),(R Z5682 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,(R (R Z6760 u82 82) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R Z273 u38 38),(R Z4270 u86 86),(R Z7411 u92 92),(R Z273 u38 38)⟩,⟨(R u26 Z1302 26),(R Z5031 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2531 113),(R Z5826 u103 103),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6884 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z551 79),(R Z4516 u100 100),(R Z7634 u92 92),(R u79 Z551 79)⟩,⟨(R u26 Z1511 26),(R Z5321 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2739 113),Z6159,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,Z7006,Z3579,Z3579⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4743 u72 72) u103 103),Z7732,(R Z720 u110 110)⟩,⟨Z1789,(R (R Z5465 u100 100) u103 103),Z1789,Z1789⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6581 u44 44),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3793,(R Z7123 u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R Z7246 u82 82),(R u65 Z115 65)⟩,⟨Z1086,Z4919,Z1086,Z1086⟩,⟨(R u112 Z2275 112),(R Z5712 u100 100),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3229 u110 110),(R Z6813 u44 44),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4306 u86 86),(R Z7440 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1383,(R Z5076 u86 86),Z1383,Z1383⟩,⟨(R u49 Z2548 49),Z5862,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,(R Z6907 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z595,(R (R Z4564 u100 100) u106 106),(R Z7654 u92 92),Z595⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5361 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2806,Z6271,Z2806,Z2806⟩,⟨Z3633,(R Z7038 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4786 u72 72) u86 86),(R (R Z7759 u44 44) u110 110),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z5494,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3062 127),Z6671,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3841,Z7142,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4120,(R (R Z7268 u82 82) u110 110),(R Z165 u20 20)⟩,⟨(R u88 Z1165 88),(R Z4956 u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2354,(R Z5744 u120 120),Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z6833,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R Z7481 u44 44),(R u65 Z450 65)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨(R u113 Z2621 113),(R Z6011 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z6937,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4640 u103 103) u120 120),(R (R Z7682 u92 92) u110 110),(R u15 Z630 15)⟩,⟨Z1629,(R (R Z5381 u86 86) u100 100),Z1629,Z1629⟩,⟨Z2912,(R Z6435 u110 110),Z2912,Z2912⟩,⟨Z3665,(R Z7064 u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z787 79),(R Z4812 u72 72),(R (R Z7787 u44 44) u110 110),(R u79 Z787 79)⟩,⟨(R Z1999 u40 40),(R Z5605 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3109,(R Z6719 u92 92),Z3109,Z3109⟩,⟨Z3877,(R Z7168 u110 110),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7173 u82 82),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4836 u72 72),(R Z7793 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,(R Z5611 u100 100),Z2105,Z2105⟩,⟨(R Z3120 u92 92),(R Z6727 u110 110),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4140,(R (R (R Z7283 u44 44) u82 82) u110 110),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4981 u100 100),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z5761 u100 100) u103 103) u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3261 127),Z6838,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z466,(R Z4430 u100 100),Z7488,Z466⟩,⟨Z1469,(R Z5138 u100 100),Z1469,Z1469⟩,⟨(R u113 Z2633 113),Z6031,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z6959 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z647 79),(R Z4656 u106 106),(R Z7687 u92 92),(R u79 Z647 79)⟩,⟨(R Z1655 u92 92),(R (R Z5395 u86 86) u103 103),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2927 49),(R Z6455 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3683,(R Z7077 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u72 72),(R Z7201 u82 82),(R u65 Z29 65)⟩,⟨(R u84 Z951 84),(R (R Z4866 u72 72) u100 100),Z7841,(R u84 Z951 84)⟩,⟨Z2144,(R Z5660 u120 120),Z2144,Z2144⟩,⟨(R u127 Z3165 127),Z6746,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z244,(R Z4178 u120 120),(R Z7342 u92 92),Z244⟩,⟨(R u26 Z1291 26),(R Z5009 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2515 49),(R Z5782 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z513 15),(R Z4488 u106 106),Z7602,(R u15 Z513 15)⟩,⟨Z1500,(R (R Z5175 u106 106) u120 120),Z1500,Z1500⟩,⟨Z2700,(R Z6103 u82 82),Z2700,Z2700⟩,⟨Z3540,(R Z6987 u44 44),Z3540,Z3540⟩⟩,⟨⟨Z695,(R Z4722 u120 120),(R Z7719 u110 110),Z695⟩,⟨Z1736,(R Z5440 u120 120),Z1736,Z1736⟩,⟨Z2971,Z6531,Z2971,Z2971⟩,⟨Z3742,(R Z7110 u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u72 72),(R (R (R Z7234 u82 82) u92 92) u110 110),(R u65 Z62 65)⟩,⟨Z1065,(R Z4897 u72 72),Z1065,Z1065⟩,⟨Z2224,(R Z5692 u106 106),Z2224,Z2224⟩,⟨Z3208,(R Z6781 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4284 u86 86) u103 103),(R Z7424 u92 92),(R u15 Z305 15)⟩,⟨(R u26 Z1307 26),(R Z5040 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2536 113),(R Z5837 u103 103),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨Z565,Z4530,(R Z7640 u92 92),Z565⟩,⟨Z1516,(R (R Z5342 u86 86) u100 100),Z1516,Z1516⟩,⟨Z2753,(R Z6195 u82 82),Z2753,Z2753⟩,⟨Z3596,(R Z7023 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z727 15),(R Z4749 u72 72),Z7738,(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),(R Z5471 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3813,Z7128,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4084 u100 100),(R (R Z7252 u44 44) u82 82),(R u65 Z127 65)⟩,⟨(R Z1098 u24 24),(R Z4941 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2300,(R Z5726 u103 103),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z6820 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R Z7448 u44 44),(R u1 Z414 1)⟩,⟨(R Z1392 u92 92),(R Z5082 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2569 113),Z5955,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R Z6914 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z609,(R (R Z4579 u100 100) u120 120),(R Z7659 u92 92),Z609⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5367 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2847 127),Z6291,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R Z7044 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4792 u72 72) u86 86) u106 106),(R Z7764 u110 110),(R u79 Z751 79)⟩,⟨(R Z1923 u103 103),Z5501,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3086,(R Z6691 u110 110),Z3086,Z3086⟩,⟨Z3860,Z7151,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R (R Z7184 u82 82) u110 110),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4849 u72 72) u100 100),(R Z7804 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,(R (R Z5629 u103 103) u120 120),Z2121,Z2121⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z200 1),Z4148,(R (R Z7288 u82 82) u110 110),(R u1 Z200 1)⟩,⟨(R u26 Z1239 26),Z4989,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5766 u100 100) u103 103),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z6845,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z477,(R Z4444 u106 106),(R (R Z7573 u44 44) u92 92),Z477⟩,⟨Z1479,(R Z5145 u120 120),Z1479,Z1479⟩,⟨Z2645,Z6051,Z2645,Z2645⟩,⟨Z3503,Z6970,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z658 79),(R Z4670 u106 106),Z7694,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2940 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,(R Z7095 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4010 u72 72) u100 100),(R Z7218 u82 82),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4878 u72 72) u103 103),(R Z7846 u44 44),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2154,(R (R Z5665 u100 100) u106 106),Z2154,Z2154⟩,⟨Z3185,(R (R Z6752 u82 82) u92 92),Z3185,Z3185⟩⟩,⟨⟨Z258,Z4188,Z7356,Z258⟩,⟨(R u26 Z1295 26),(R (R Z5014 u100 100) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2524 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z6876 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z530 15),(R Z4504 u120 120),Z7622,(R u15 Z530 15)⟩,⟨Z1504,(R Z5191 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2718 49),Z6127,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3566,Z6992,Z3566,Z3566⟩⟩,⟨⟨Z703,Z4732,(R Z7724 u44 44),Z703⟩,⟨Z1765,(R Z5446 u103 103),Z1765,Z1765⟩,⟨(R u26 Z2981 26),(R Z6551 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3749,(R Z7115 u92 92),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R Z7238 u82 82),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z4905 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2235,Z5700,Z2235,Z2235⟩,⟨Z3216,Z6790,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z340 79),(R Z4292 u86 86),(R (R Z7429 u44 44) u92 92),(R u79 Z340 79)⟩,⟨Z1341,Z5046,Z1341,Z1341⟩,⟨Z2541,(R Z5845 u106 106),Z2541,Z2541⟩,⟨Z3394,Z6899,Z3394,Z3394⟩⟩,⟨⟨Z582,(R Z4544 u120 120),(R Z7644 u92 92),Z582⟩,⟨Z1520,(R (R Z5349 u86 86) u120 120),Z1520,Z1520⟩,⟨(R Z2776 u38 38),(R (R Z6215 u44 44) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3615,(R Z7030 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),(R Z4757 u72 72),(R Z7743 u44 44),(R u15 Z732 15)⟩,⟨Z1828,(R (R Z5485 u103 103) u120 120),Z1828,Z1828⟩,⟨(R u127 Z3045 127),Z6619,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3826,(R Z7133 u110 110),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z139,Z4098,(R Z7256 u82 82),Z139⟩,⟨(R Z1153 u24 24),(R Z4946 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2338,(R Z5732 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z6825 u92 92) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4338 u103 103),Z7452,(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),Z5090,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2575 113),Z5971,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨(R Z615 u92 92),(R Z4587 u100 100),(R (R Z7673 u44 44) u92 92),(R Z615 u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2870,(R Z6331 u44 44),Z2870,Z2870⟩,⟨Z3649,(R Z7050 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4797 u72 72) u86 86),Z7768,(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),Z5587,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3095 u44 44),Z6703,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3864,Z7161,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u72 72),(R Z7191 u82 82),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z4856 u72 72) u120 120),Z7816,(R Z887 u20 20)⟩,⟨(R Z2130 u106 106),(R Z5636 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),Z6737,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4158 u103 103),(R Z7292 u82 82),(R u65 Z225 65)⟩,⟨Z1277,(R Z4995 u106 106),Z1277,Z1277⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u63 Z3273 63),Z6850,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z496,(R Z4460 u120 120),(R Z7583 u44 44),Z496⟩,⟨Z1490,(R (R Z5150 u100 100) u106 106),Z1490,Z1490⟩,⟨Z2658,Z6067,Z2658,Z2658⟩,⟨Z3519,(R Z6974 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z671,(R Z4684 u120 120),(R Z7700 u44 44),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2952 113),(R Z6487 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,Z7101,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u72 72) u106 106),(R Z7225 u82 82),(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4884 u72 72) u106 106),(R Z7851 u110 110),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2204,(R Z5671 u100 100),Z2204,Z2204⟩,⟨Z3196,(R Z6756 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z270 u38 38),(R Z4262 u86 86),(R Z7394 u110 110),(R Z270 u38 38)⟩,⟨(R u26 Z1299 26),(R Z5020 u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2528 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6881,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z544 79),Z4512,Z7631,(R u79 Z544 79)⟩,⟨Z1508,(R (R Z5317 u86 86) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2732 113),Z6147,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z6999,Z3575,Z3575⟩⟩,⟨⟨Z711,(R Z4739 u72 72),(R Z7728 u110 110),Z711⟩,⟨Z1786,Z5452,Z1786,Z1786⟩,⟨Z3002,Z6567,Z3002,Z3002⟩,⟨Z3769,Z7119,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R (R Z7243 u44 44) u82 82),(R u1 Z91 1)⟩,⟨Z1083,(R Z4913 u103 103),Z1083,Z1083⟩,⟨(R Z2240 u111 111),(R (R Z5709 u100 100) u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3226 u110 110),Z6807,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z364,(R (R Z4302 u86 86) u120 120),(R Z7433 u92 92),Z364⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨(R u49 Z2545 49),Z5856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z6904 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4558 u100 100) u103 103),(R Z7649 u92 92),(R Z590 u44 44)⟩,⟨Z1536,(R (R Z5355 u86 86) u103 103),Z1536,Z1536⟩,⟨(R u102 Z2787 102),(R Z6231 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,Z7034,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4765 u72 72) u120 120),Z7756,(R u15 Z739 15)⟩,⟨Z1871,(R (R Z5491 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u127 Z3056 127),(R Z6659 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3830,Z7139,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z152,(R Z4112 u120 120),(R Z7263 u82 82),Z152⟩,⟨(R u88 Z1159 88),(R Z4951 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5737 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3249 127),Z6829,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,Z7460,(R u65 Z446 65)⟩,⟨(R u26 Z1406 26),Z5100,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2598 49),Z5991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z6934 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z619 15),(R Z4628 u103 103),(R (R Z7679 u44 44) u92 92),(R u15 Z619 15)⟩,⟨Z1606,(R (R Z5377 u86 86) u100 100),Z1606,Z1606⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6403 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3658,Z7057,Z3658,Z3658⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4806 u72 72) u106 106),(R Z7783 u110 110),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5600 u103 103),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3100,Z6713,Z3100,Z3100⟩,⟨Z3874,(R Z7165 u44 44),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u72 72),(R (R Z7197 u44 44) u82 82),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z7836 u44 44),(R Z941 u20 20)⟩,⟨Z2135,(R Z5653 u100 100),Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z6742,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4166,(R Z7332 u92 92),(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),(R Z5002 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2509 49),(R Z5777 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6855,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4474 u100 100),(R Z7592 u44 44),(R (R Z509 u90 90) u106 106)⟩,⟨Z1495,(R Z5156 u100 100),Z1495,Z1495⟩,⟨(R Z2671 u20 20),(R Z6087 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3533,(R Z6979 u92 92),Z3533,Z3533⟩⟩,⟨⟨Z690,(R Z4700 u120 120),Z7704,Z690⟩,⟨Z1727,(R (R Z5416 u86 86) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2958 113),Z6503,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,Z7106,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u72 72),(R (R Z7229 u82 82) u92 92),(R u1 Z42 1)⟩,⟨Z1048,(R (R Z4891 u72 72) u120 120),Z1048,Z1048⟩,⟨Z2217,(R (R Z5684 u103 103) u120 120),Z2217,Z2217⟩,⟨Z3200,(R Z6761 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u102 Z282 102),(R Z4272 u86 86),(R Z7419 u110 110),(R u102 Z282 102)⟩,⟨(R u26 Z1303 26),(R (R Z5033 u103 103) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2532 113),(R Z5827 u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6886,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z555 79),(R Z4522 u103 103),(R Z7635 u92 92),(R u79 Z555 79)⟩,⟨(R u26 Z1512 26),(R (R Z5324 u86 86) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2743 113),Z6163,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7007,Z3589,Z3589⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4744 u72 72) u106 106),Z7733,(R Z721 u110 110)⟩,⟨Z1791,(R (R Z5466 u100 100) u106 106),Z1791,Z1791⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6583 u44 44),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3794,(R Z7124 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R Z7247 u82 82),(R u65 Z116 65)⟩,⟨Z1093,Z4920,Z1093,Z1093⟩,⟨Z2278,(R (R Z5714 u100 100) u120 120),Z2278,Z2278⟩,⟨(R u63 Z3232 63),Z6815,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4308 u86 86),Z7441,(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,(R Z5077 u86 86),Z1387,Z1387⟩,⟨(R u49 Z2549 49),(R Z5866 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z6908 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z600,(R Z4568 u100 100),(R (R Z7655 u44 44) u92 92),Z600⟩,⟨(R Z1549 u90 90),(R Z5362 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2808 63),(R Z6275 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R Z7040 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4787 u72 72) u86 86),(R Z7760 u44 44),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R Z5496 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z6675 u44 44) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3847,Z7144,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4126 u86 86),(R (R Z7278 u44 44) u82 82),(R Z166 u20 20)⟩,⟨Z1167,(R Z4959 u106 106),Z1167,Z1167⟩,⟨Z2355,Z5745,Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z6834 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4368,(R Z7484 u110 110),(R u65 Z452 65)⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R u113 Z2622 113),(R Z6015 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z6941 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z632 15),(R Z4642 u103 103),(R (R Z7683 u92 92) u110 110),(R u15 Z632 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5390 u86 86) u103 103) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2914 49),Z6445,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3666,Z7067,Z3666,Z3666⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4827 u72 72),(R Z7788 u44 44),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2001 u40 40),Z5606,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3111,Z6720,Z3111,Z3111⟩,⟨Z3878,(R Z7169 u110 110),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36184 ok36184)
