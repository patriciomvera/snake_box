import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 9002857861673805905932) (lf 57349)) (node (lf 1564827) (lf 16913031292) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 13825065004) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 1004421475568648234) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740061028098481635332) (lf 3490135) (lf 8560054953404329705510) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 8264843990133075312664) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269854691524) (lf 14362001472) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104933028069) (lf 1044957722250641476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224988445433233416) (lf 89619861667856) (lf 8117414167024857743410) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 9298275989428408090648) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567305453124927516) (lf 860288693024784392) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507017) (lf 100066497314860) (lf 972880880853516348) (lf 119307280507017)) (node (lf 68723839311901) (lf 102266661453864) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 122606955347988) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8560280116893024223240) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335431) (lf 3506487) (lf 828753594659684372) (lf 1335431)) (node (lf 6510092321) (lf 1117012567442522202) (lf 6510092321) (lf 6510092321)) (node (lf 1810629) (lf 1135043453861691436) (lf 1810629) (lf 1810629)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033287691) (lf 3318163) (lf 7969840207837843128358) (lf 5033287691)) (node (lf 59927477723149) (lf 819738698689380376) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215052822) (lf 138552290541646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 1044957722384859206) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 837759151089598488) (lf 8560136028093227171896) (lf 1204243)) (node (lf 66524816023607) (lf 1080949679992438812) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810589) (lf 972852292678778888) (lf 1810589) (lf 1810589)) (node (lf 68726792364093) (lf 990866690986377224) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 138549404860460) (lf 1098987168515063878) (lf 6107389979)) (node (lf 516151) (lf 113254932676648) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 118753631862804) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 1044912086343385100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3547567) (lf 891813885987192852) (lf 172037)) (node (lf 30239321546759) (lf 85771570872336) (lf 30239321546759) (lf 30239321546759)) (node (lf 1974479) (lf 13825900622) (lf 1974479) (lf 1974479)) (node (lf 1974505) (lf 972882535221231672) (lf 1974505) (lf 1974505))) (node (node (lf 80999653353768227677749252) (lf 3178861) (lf 7453286339975785627690) (lf 80999653353768227677749252)) (node (lf 1425552) (lf 1135006072345427992) (lf 1425552) (lf 1425552)) (node (lf 1549304248486510616) (lf 8265123242996786741326) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 70926621024313) (lf 111057922941002) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1243006692703223812) (lf 107212853051420) (lf 945857084065988664) (lf 1243006692703223812)) (node (lf 1116994424628740248) (lf 10469507100) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450695256) (lf 860280996711710732) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609204125884) (lf 765686710691774472) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129505521685) (lf 1008913531129298998) (lf 1044956067077619804) (lf 51129505521685)) (node (lf 1614019) (lf 1080983764853276712) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 860290894061338662) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375377) (lf 7305676342096147333132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 945863679390810132) (lf 9597689991)) (node (lf 2751782921) (lf 117657408552976) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 123157516910646) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 891820491177246788) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 3424633) (lf 7748542331546732412970) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 122609640030271) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185305) (lf 1044953867785855064) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 882808888305942588) (lf 14429642887)) (node (lf 138001260109979) (lf 8855401011470265925660) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1004418175020449804) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 7748479262460251439112) (lf 2056431) (lf 2056431))) (node (node (lf 990895282651873420) (lf 123156241842240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504854511682) (lf 100059853537324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255283307) (lf 1044957720237375526) (lf 8255283307) (lf 8255283307)) (node (lf 3359007) (lf 7231952416195958210572) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3457325) (lf 891789699281633292) (lf 90119)) (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 16643981356) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 105014769844266) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122371432581) (lf 3277145) (lf 6936804525309719674918) (lf 84122371432581)) (node (lf 1053944579064422562) (lf 83565836828696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134155184259268) (lf 16643981376) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114357) (lf 1098986069003329604) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 10939924496) (lf 882803390747803698) (lf 9731956877)) (node (lf 135802102669479) (lf 10469310492) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 846751503112175624) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 6124949611188743929864) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428072601) (lf 1597484) (lf 9003002003250161090620) (lf 119309428072601)) (node (lf 139100906021045) (lf 123157382692904) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852630117) (lf 122607894986772) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 1098953083654602760) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1098969576328445972) (lf 1597579)) (node (lf 10805780625) (lf 1117015865977405536) (lf 10805780625) (lf 10805780625)) (node (lf 120959836651660) (lf 837769598329110582) (lf 120959836651660) (lf 120959836651660)) (node (lf 70926084186217) (lf 1098976173398417458) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3473761) (lf 9002857875967457067046) (lf 9597722763)) (node (lf 61026049810471) (lf 1008889885857513496) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 138552827412566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 1098987168514957382) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 7453367412465659838520) (lf 5570207763)) (node (lf 35737953443865) (lf 12080873500) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 1044940126038065160) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 6272640657369000624136) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 100067639058486) (lf 9002983996548232970314) (lf 14698127515)) (node (lf 1564847) (lf 138546787123240) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 127550328922132) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 6567788564747913576460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1044936275599491092) (lf 13221568645)) (node (lf 10847144912192706764806) (lf 1134986279256391696) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1843345) (lf 16107602032) (lf 1843345) (lf 1843345)) (node (lf 8255348851) (lf 1004423675531460664) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 7453313361573549899818) (lf 9887652997285959254020)) (node (lf 16107552912) (lf 8264961083723387158552) (lf 16107552912) (lf 16107552912)) (node (lf 123709622509721) (lf 9150566962934502342742) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775554793) (lf 1099000918181838922) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 972878681830260792) (lf 3691192343)) (node (lf 1531963) (lf 1134992876326354972) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 1004403881369075724) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007735) (lf 9002812823478508863496) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 102265520652346) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 837765192095219756) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 1004410480183771174) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227925) (lf 8560054939110678544396) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 990902974870536212) (lf 11208351879)) (node (lf 57727112241161) (lf 138548129792016) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 927843783054721082) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 909834883244310596) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 3187075) (lf 972870985248866346) (lf 9731956871)) (node (lf 134702591025331) (lf 8265069170114444247064) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 860264503768612872) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360920) (lf 1099000919121363032) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13745439023113) (lf 107214597963816) (lf 8560181066288524214332) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 990868890211549196) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 846751503984590856) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 138549404860480) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 102258876825644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 1098983323579875366) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 7969822179145682452492) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457327) (lf 972854492574449676) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 15772246155) (lf 1135020364117164076) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 83572078723204) (lf 3391835) (lf 7748461264554416341030) (lf 83572078723204)) (node (lf 4094009387) (lf 10200875032) (lf 4094009387) (lf 4094009387)) (node (lf 48934106587159) (lf 1008923970718318656) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 945864779774967878) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 972875383295377458) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1080949679992406044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 1004410478170505224) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 7305541231908302716936) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320454294) (lf 117660831105068) (lf 8560199085085080240196) (lf 972878685320454294)) (node (lf 138551150198964) (lf 927841584031383592) (lf 138551150198964) (lf 138551150198964)) (node (lf 958565) (lf 108864469516308) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 828739301008375820) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3277117) (lf 93465736462356) (lf 1089541)) (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 102266661503034) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723052) (lf 882806686598291512) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476885643) (lf 3162467) (lf 8117540261217354580006) (lf 11476885643)) (node (lf 11745452199) (lf 819754098428919832) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 138553095848026) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 972888576562495562) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 11511056563710617518104) (lf 1135006072613863452) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1843423) (lf 74774039224328) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 8117315064743311228936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 117660831875158) (lf 9003056054142271029322) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 15033172008) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 134153237331988) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 7969741114352389636108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 891816085010481172) (lf 1006706695)) (node (lf 127005338427527) (lf 1008885487811002384) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728595) (lf 1008919578309034062) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 122607895412792) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 3506545) (lf 7969840210036866383914) (lf 10537279629)) (node (lf 1378164161762451474) (lf 10201071640) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16711884953) (lf 9298167939321234718810) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 1044950569250971730) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 9003002001051137835064) (lf 5838921751)) (node (lf 103916399648939) (lf 123155772080156) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645)) (node (lf 974943) (lf 7969822176946659196936) (lf 974943) (lf 974943))) (node (node (lf 103914386186381) (lf 981886984287633466) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 102266661453868) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465828) (lf 1004413778718703654) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 6936777489418304241676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 120953527566356) (lf 13356032135)) (node (lf 57728185999369) (lf 8855446040869469945872) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443449555) (lf 119859250413626) (lf 16443449555) (lf 16443449555)) (node (lf 13724936103172250681444) (lf 1004418178778546244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 3416479) (lf 1098971775352274986) (lf 13892706443)) (node (lf 134152768102578) (lf 9150548914451132366872) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029609626) (lf 122604673466376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302006923448) (lf 120953527591004) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31337759285257) (lf 1597480) (lf 8560199080687033729084) (lf 31337759285257)) (node (lf 35738222026797) (lf 360488) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 105012756578316) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 891787500258377736) (lf 1827007) (lf 1827007))) (node (node (lf 86441664369572614215221262) (lf 14362632278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 1080966172666970156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 882810541734133802) (lf 16846250187) (lf 16846250187)) (node (lf 3227941) (lf 9002839847275296391180) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 9003001976861882023948) (lf 1335429)) (node (lf 4362346521) (lf 1135024762163740739) (lf 4362346521) (lf 4362346521)) (node (lf 1810635) (lf 1135026961187029036) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 1004413779524010034) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 3178845) (lf 828753598149492774) (lf 1006739467)) (node (lf 59926403964941) (lf 1080947480969150488) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 117661569302606) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 990900782491205702) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 89620398538776) (lf 9003056040948131495986) (lf 1187981)) (node (lf 9076653868811560468630) (lf 10469343260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 909801897895477256) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558125) (lf 630578721870413832) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 123158389325868) (lf 1044942872938086468) (lf 1269787)) (node (lf 138551150149788) (lf 1135007169977434152) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443547845) (lf 111057050353684) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 909804095509004300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 97863783038996) (lf 4630585349)) (node (lf 160535408869380) (lf 83572547584016) (lf 160535408869380) (lf 160535408869380)) (node (lf 16040714443) (lf 117659824472128) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 909828286174543928) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 3211625) (lf 990883184735125542) (lf 1155085)) (node (lf 16040452263) (lf 981883685014552600) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 136355548954736) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 1004423676739420234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 945853788618670227) (lf 1135014318682636312) (lf 8117477220718175928376) (lf 945853788618670227)) (node (lf 136901614297241) (lf 102265050841116) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 76972189450252) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975676) (lf 6789167505832317108232) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 107214598045750) (lf 8560280160873489334360) (lf 15944730714125)) (node (lf 565315) (lf 1008919572671741992) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 860285396503117862) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 9002758782482003574796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 990895278289027092) (lf 4764852231)) (node (lf 1035923583015338118) (lf 9664200720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512453668972421186) (lf 12214337590) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 1004418178241675324) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 3277173) (lf 8560172049193664806954) (lf 3154255887)) (node (lf 102816619585683) (lf 1134990677303099416) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 122606687084582) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 122609640243282) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429659287) (lf 1008895937198424092) (lf 7305793462074738245692) (lf 14429659287)) (node (lf 138001394393259) (lf 7896134290838605381660) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 909804096918732812) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 9002839845076273135624) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 117659824472108) (lf 15369543813) (lf 15369543813)) (node (lf 136355549880550) (lf 1004421475300212774) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522841) (lf 8117369110137863028748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 134148204101652) (lf 22541666230281)) (node (lf 10994736881380318609451) (lf 85772107743256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14832836805) (lf 8265069188806141919290) (lf 14832836805) (lf 14832836805)) (node (lf 1675407239156768868) (lf 990899676537126980) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 8560118010396182773810) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 9150566928849641881624) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 860280996443275272) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 127556167499880) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 136350381572136) (lf 8560235109484052758588) (lf 48932092846089)) (node (lf 68723570860077) (lf 131948911886376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 7969939270536971042824) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 15033720928) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 123151745286188) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 909832139498405930) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 7969840193544191967244) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7305793435686459179020) (lf 90117)) (node (lf 1826971) (lf 963883583041880142) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 14362001452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 1004423674591936554) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9740061028098951421958) (lf 3539287) (lf 765703203366191142) (lf 9740061028098951421958)) (node (lf 129204361715851) (lf 8855139800492854706200) (lf 129204361715851) (lf 129204361715851)) (node (lf 120960776290500) (lf 14630469696) (lf 120960776290500) (lf 120960776290500)) (node (lf 16980582645) (lf 107764958199876) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224996691971784716) (lf 89619861700624) (lf 8560136024794692288562) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 85764860084252) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861148) (lf 828737104602660872) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 134148204101727) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007063) (lf 102265520603180) (lf 9002983988851651575868) (lf 119309428007063)) (node (lf 68723570745373) (lf 12080119848) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 97862910623764) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 990866692060708872) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3522871) (lf 846767993437601812) (lf 1597575)) (node (lf 10805813401) (lf 1080987066810892384) (lf 10805813401) (lf 10805813401)) (node (lf 1613965) (lf 819754099905314862) (lf 1613965) (lf 1613965)) (node (lf 8855513644349823500462) (lf 1044957721042681906) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 3375457) (lf 8117414160427787976742) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 83567179038744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311441748167) (lf 119861129461846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 108864469827654) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 107212584779800) (lf 846777892263657528) (lf 1543675923)) (node (lf 31339772715033) (lf 1134992876326191132) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 1004421473286946824) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 1044909887320129544) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 11678277678) (lf 8117540281008563880010) (lf 10537361555)) (node (lf 516143) (lf 123151745286184) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 122610042732564) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 76973061865484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 909828284765110292) (lf 4630683653)) (node (lf 56628540153895) (lf 8264843985735028801552) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695889) (lf 14362771542) (lf 1695889) (lf 1695889)) (node (lf 2105585) (lf 972878680957845560) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 9002812842170206535722) (lf 9887580933094851559428)) (node (lf 1966254) (lf 819738699360550936) (lf 1966254) (lf 1966254)) (node (lf 15101272279) (lf 8855446074954330406990) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 122609103372362) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243008891726479364) (lf 107214464581660) (lf 9002956965054864048184) (lf 1243008891726479364)) (node (lf 1116994424628740248) (lf 963856087936139292) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12986944728738600517664) (lf 1004396184787566604) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 6789203534629336137736) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 1116999922186387510) (lf 1098999263142969436) (lf 51129505521677)) (node (lf 1630403) (lf 1135026961187029032) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1004406082137194534) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 7453250294686092181516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 1044942872669356052) (lf 10134560903)) (node (lf 7046766631) (lf 119856431841296) (lf 7046766631) (lf 7046766631)) (node (lf 16309215443) (lf 136351656640566) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 891820484734795844) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 3449251) (lf 7969903260431649685546) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 131951596797976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 122610042732607) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1044957723592818776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 10939105320) (lf 7453376421863937851452) (lf 14429905047)) (node (lf 138001260044443) (lf 9298122869240100470812) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 972854491702034444) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 7969840191345168711688) (lf 2056415) (lf 2056415))) (node (node (lf 990895282853224588) (lf 131952334995520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027664488512300269574) (lf 12214255660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 105014501408806) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 7305739392490930634764) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 8560235083095773691916) (lf 155655)) (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 15772278987) (lf 16912449580) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 122606955888682) (lf 7449960527) (lf 7449960527))) (node (node (lf 684626317392527492) (lf 3293529) (lf 7231952430489609371686) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 98966247374872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134155184308420) (lf 16912449600) (lf 134155184308420) (lf 134155184308420)) (node (lf 16980549861) (lf 1099000917779185732) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956873) (lf 13087408144) (lf 9002893911361545863218) (lf 9731956873)) (node (lf 100617327796375) (lf 927827290380107804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 1004406080123928584) (lf 1810651) (lf 1810651)) (node (lf 16846315707) (lf 6272523563778688778248) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428007049) (lf 113260637044780) (lf 1044938474891575356) (lf 119309428007049)) (node (lf 139100906021021) (lf 138550545711144) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 122608163454996) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 747674506507747340) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3473723) (lf 828755793682972692) (lf 1335443)) (node (lf 15100813465) (lf 1135030259721961539) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 100067638247478) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 1098983324385181746) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3490145) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 61026049777679) (lf 1080947480969183256) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 123159932829786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 963877532842246168) (lf 7748515317645549535288) (lf 3422773267)) (node (lf 66524816023593) (lf 963869286773473308) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 1044909887320743944) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 6789149491433807593480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 102266662314042) (lf 8560280153176907939914) (lf 12550627475)) (node (lf 70922862567481) (lf 13825065000) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577798375) (lf 127558314950676) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 6789149493632830849036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 101162317971476) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 98965710536720) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1974417) (lf 16644472952) (lf 1974417) (lf 1974417)) (node (lf 7852679251) (lf 1044936275599810616) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997286160605188) (lf 3375473) (lf 7969822195638356869162) (lf 9887652997286160605188)) (node (lf 1966224) (lf 9150404799263056248856) (lf 1966224) (lf 1966224)) (node (lf 136903762043033) (lf 9298140915524447191126) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554777) (lf 1004421478253002834) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 9002983986652628320312) (lf 5838675991)) (node (lf 67623924949019) (lf 113260167282716) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101272225) (lf 1004406080392364044) (lf 15101272225) (lf 15101272225)) (node (lf 1007727) (lf 6936804508817045258248) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 13087752250) (lf 51131384569869) (lf 51131384569869)) (node (lf 178127595151426) (lf 95661806960684) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196222757368004648) (lf 1004411579695415334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277077) (lf 765688909715030028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 1098989367538040852) (lf 13355835527)) (node (lf 3825541129) (lf 8265069165716397735952) (lf 3825541129) (lf 3825541129)) (node (lf 8929206034056095482002) (lf 981886979388473402) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1004413780731969604) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 3219847) (lf 990885383758381098) (lf 11745239183)) (node (lf 134702859460787) (lf 9298086838244058185752) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675210) (lf 630578720997998600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 1044956072647655516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945346069) (lf 102265520603176) (lf 7748542341442337062972) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 12079956008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1004423672578670604) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 9002857859474782650376) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 138546787147840) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 12482723884) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1098969576328912934) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 8117396131735627300876) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 9002983962463372509196) (lf 1106053)) (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 1008923970718318636) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1004410480989077554) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572548509830) (lf 3440987) (lf 7969822193439333613606) (lf 83572548509830)) (node (lf 3020251149) (lf 927825091356852248) (lf 3020251149) (lf 3020251149)) (node (lf 65426915254343) (lf 1135030259721961536) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1004418178912763974) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1080953530431176720) (lf 9002983983354093436978) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1134992876326158364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 891787499385962504) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 7969624018563054534664) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878684850667656) (lf 119857706909740) (lf 8560262135479863541828) (lf 972878684850667656)) (node (lf 1135011022429913244) (lf 1008906378532012072) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 827461) (lf 108858027065364) (lf 827461) (lf 827461)) (node (lf 17248952545) (lf 846753699786293260) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1098971775351734292) (lf 872488965)) (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 12483723322) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 882806688410271800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624369291) (lf 3195235) (lf 8560262118987189125158) (lf 13624369291)) (node (lf 11745452175) (lf 98966247571480) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769431) (lf 131956428636256) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1004421477716131914) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1080953530968047640) (lf 882806689282687032) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 100066027552796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827035) (lf 122604674187272) (lf 1827035) (lf 1827035)) (node (lf 141304224522429) (lf 8560036922513145774088) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 138550545711171) (lf 8117540285406610391122) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 16107044904) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 134155384815636) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8117315066942334484492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 909830483788398612) (lf 2617319431)) (node (lf 127005875298439) (lf 1116971880478507024) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 981902378591273046) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 1099000916973879352) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246853) (lf 3539313) (lf 8560136020396645777450) (lf 10537246853)) (node (lf 1378164162030886930) (lf 981868287690801176) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 136904298930329) (lf 9298276029010826690656) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 1044957723190165586) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 1044936275868319800) (lf 10268893331)) (node (lf 103916399648923) (lf 131951865233436) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 891817738975625228) (lf 942181) (lf 942181)) (node (lf 909375) (lf 8117396129536604045320) (lf 909375) (lf 909375))) (node (node (lf 121506572230797) (lf 1008908582051905594) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 12080119852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465828) (lf 945860936248999974) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424537) (lf 7231925394598193938444) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 1098999263142838292) (lf 7305658333200028598407)) (node (lf 1400875) (lf 702645107438092312) (lf 1400875) (lf 1400875)) (node (lf 14832787653) (lf 123157785346106) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768882) (lf 972885278027612228) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11745222791) (lf 3506557) (lf 7231952437086679138354) (lf 11745222791)) (node (lf 134153036538034) (lf 9298122867041077215256) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956382669815962) (lf 860278797419986952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 122610311331932) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 48929945329673) (lf 113260637044776) (lf 9002920938456868274236) (lf 48929945329673)) (node (lf 35738222026781) (lf 113254932512808) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 76973062479884) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 8117477194329896861704) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 14362894422) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 524332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155)) (node (lf 3260709) (lf 7305757406889440149516) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 1044912086612508684) (lf 1597573)) (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 1663117) (lf 1080987063388209196) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 1004418177570586674) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 3244381) (lf 9002839861568947552294) (lf 2885787659)) (node (lf 4094009357) (lf 1116976278524985368) (lf 4094009357) (lf 4094009357)) (node (lf 103367511432038939215151174) (lf 119860592590926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 990900776048754758) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715081) (lf 89620398571544) (lf 1098976173398786098) (lf 10805715081)) (node (lf 1515577) (lf 963856087935975452) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1004413776705437704) (lf 15101304989) (lf 15101304989)) (node (lf 70926889492573) (lf 9002641686692668473352) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3959660571) (lf 131952334995500) (lf 9003056050843736145988) (lf 3959660571)) (node (lf 1564735) (lf 12482723880) (lf 1564735) (lf 1564735)) (node (lf 134155989721284) (lf 122609103093780) (lf 134155989721284) (lf 134155989721284)) (node (lf 3219847) (lf 945832893064839180) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1098976173398310932) (lf 1409392645)) (node (lf 160535408902148) (lf 8264825971336519286800) (lf 160535408902148) (lf 160535408902148)) (node (lf 13893165199) (lf 123157382692928) (lf 13893165199) (lf 13893165199)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511))) (node (node (lf 15944059559947) (lf 3260777) (lf 1044926380263669798) (lf 15944059559947)) (node (lf 16040452239) (lf 1008905282778824728) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956297302) (lf 138554572243056) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 1044946177043005514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 89620666974236) (lf 909828287046959160) (lf 10182728842672787832836)) (node (lf 136901614280857) (lf 8264979100320919928860) (lf 136901614280857) (lf 136901614280857)) (node (lf 70925010313305) (lf 122604941901836) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445872513900345000124) (lf 6936741458422261956616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069845) (lf 13087719478) (lf 990910672525819992) (lf 51129237069845)) (node (lf 581699) (lf 1135020364117164072) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1004400584578973734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 6789167508031340363788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617434119) (lf 3162443) (lf 1044938474622779412) (lf 2617434119)) (node (lf 1035927981061849222) (lf 963849490866372624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 1008906378532094006) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 1004421476776607804) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 3309941) (lf 882798992701292586) (lf 5301739535)) (node (lf 133603213631667) (lf 113259898847256) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 105014501302310) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238745) (lf 1099000918718709842) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 7748515319844572790844) (lf 12282159251)) (node (lf 138001394393243) (lf 8265069172313467502620) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 1004413776973873164) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 7231970428395444469768) (lf 2105583) (lf 2105583))) (node (node (lf 846764701413228684) (lf 1335360) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 123157382692908) (lf 1630279) (lf 1630279)) (node (lf 136355549880548) (lf 990896932522786854) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391773) (lf 8560090967907697573900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 6789167522324991524902) (lf 79790579942186610048679940)) (node (lf 10994736874783114616842) (lf 7600761203478323494936) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16443482329) (lf 9298086856935755857978) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028083) (lf 1004423676336767044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 3473791) (lf 828760195219259442) (lf 1187857)) (node (lf 30239992635415) (lf 9298140881439586730008) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 1004396184519131144) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 127550597431391) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054252200188107210772) (lf 138549404860456) (lf 945859283089244220) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 136347495268392) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 105014500835348) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 8117540244724680163336) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 15033983072) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 131948912050220) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 909820589593149482) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 8117414146134136815628) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 7748515293456293724172) (lf 155653)) (node (lf 1237135) (lf 1008919577168183374) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 15033172012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1044940128319766570) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098951421956) (lf 3178841) (lf 801732000385220646) (lf 9740061028098951421956)) (node (lf 129205167022219) (lf 9150287705672744402968) (lf 129205167022219) (lf 129205167022219)) (node (lf 134155184308434) (lf 15033172032) (lf 134155184308434) (lf 134155184308434)) (node (lf 139104933028021) (lf 107759388057668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971784712) (lf 837759150552727568) (lf 9002857882564526833714) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 98966515810332) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 1004403881100640264) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 134155384815724) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 10939269164) (lf 8560280145480326545468) (lf 101715631349897)) (node (lf 11658900736126696652828) (lf 1474600) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7047258181) (lf 122607492284436) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 1044909887589253128) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1044926379994693652) (lf 1204363)) (node (lf 10805813393) (lf 1080987068958376032) (lf 10805813393) (lf 10805813393)) (node (lf 1810573) (lf 1135002771931004974) (lf 1810573) (lf 1810573)) (node (lf 1974385) (lf 105015306715186) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 3408225) (lf 8560136018197622521894) (lf 5033385995)) (node (lf 1433647) (lf 10200907800) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 123159664394326) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 108858899685446) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 13087473688) (lf 9002857885863061717048) (lf 1812111379)) (node (lf 66524279136297) (lf 837768497206870044) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 990896930509520904) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 74774038609928) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 13087653934) (lf 8560262138778398425162) (lf 10537361547)) (node (lf 1564859) (lf 131948912050216) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 120952655151124) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 1098955282677137420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3195205) (lf 945857082320945172) (lf 565253)) (node (lf 10847144912193109426215) (lf 79167790317584) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16174932113) (lf 14631207002) (lf 16174932113) (lf 16174932113)) (node (lf 1990771) (lf 1004421476508172344) (lf 1990771) (lf 1990771))) (node (node (lf 9887652990688889487364) (lf 3260781) (lf 6936804527508742930474) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 100065759117336) (lf 16107552912) (lf 16107552912)) (node (lf 16711885015) (lf 9150593980134220103758) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 1098989372571549770) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243008891927830532) (lf 819744752848519196) (lf 8117540271112959230008) (lf 1243008891927830532)) (node (lf 136351858475160) (lf 1008892084880932892) (lf 136351858475160) (lf 136351858475160)) (node (lf 106390194929471084095537184) (lf 860285394758287372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 6936777487219280986120) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 1135007172595253302) (lf 1099005860212736104) (lf 33537050976269)) (node (lf 1663171) (lf 1135030259721961512) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 882810541465698342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 7969759128750899150860) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 1098986069003108372) (lf 11208302727)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 138550679928886) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 1004411581708681284) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 3506553) (lf 8560199070791429079082) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 136349643374616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 122610311200831) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956054201) (lf 118754504335448) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7896026202252887867526) (lf 12080930856) (lf 7748524327043827548220) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 8265123215508996046876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1004421473555382284) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 8117414143935113560072) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 136350381572160) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1008906378532012076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 91266713640998) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 7453313345080875483148) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 8117540246923703418892) (lf 155659)) (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 963883575726948396) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 1099000916034355242) (lf 7449960495) (lf 7449960495))) (node (node (lf 684626317392527492) (lf 3342681) (lf 7305739406784581795878) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 819738698689347608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1008919572671742016) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 909835989198389318) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187983) (lf 927848735286345744) (lf 9002920932959310135346) (lf 1187983)) (node (lf 135801968418983) (lf 981870486713860124) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 882810539452432392) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 6789032397843495747592) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278472) (lf 113262784528428) (lf 9003056046445689634876) (lf 828750302635278472)) (node (lf 139100905971869) (lf 100059853537320) (lf 139100905971869) (lf 139100905971869)) (node (lf 893029) (lf 107758515421204) (lf 893029) (lf 893029)) (node (lf 17249050849) (lf 765688905285664780) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3506491) (lf 846770192460890132) (lf 1597587)) (node (lf 1008894837687255184) (lf 1135030264486920288) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 61028197556295) (lf 12215287862) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 1098976173398679602) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 3514795) (lf 9002920926362240368678) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 1116976278525018136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 131956025983066) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 981891931351760920) (lf 7969876246530466807864) (lf 5570453523)) (node (lf 66524816023577) (lf 981883685282988060) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 1044957718224109576) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 6936723444023752441864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 12080930880) (lf 9003002010946742485066) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 14362001448) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 7248535572) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 7231871351402665394188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107761535877253) (lf 3342661) (lf 1098979471933243412) (lf 107761535877253)) (node (lf 100617059360903) (lf 79169132527632) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079569) (lf 16912908412) (lf 16175079569) (lf 16175079569)) (node (lf 7852679219) (lf 1044957721445335096) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940491) (lf 3457393) (lf 828755797172748330) (lf 9731940491)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 9298167937122211463254) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 990907373118521426) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175955) (lf 89620667170844) (lf 8560280143281303289912) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 117658213859356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 882810539720867852) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007711) (lf 7231952413996934955016) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125514752004) (lf 1135002771930857516) (lf 178125514752004) (lf 178125514752004)) (node (lf 136905372803303) (lf 909832139229970470) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 9002776796880513089548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 990910671452045332) (lf 11208417415)) (node (lf 7046897705) (lf 8265105194513416765456) (lf 7046897705) (lf 7046897705)) (node (lf 14832836819) (lf 1008908577555349562) (lf 14832836819) (lf 14832836819)) (node (lf 68727597867123) (lf 945863686705791044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 3375485) (lf 1044928579286925354) (lf 13892722831)) (node (lf 134702859493557) (lf 8043744270026546003992) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812229816) (lf 1044957723861254236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143619751945) (lf 10939269160) (lf 7969903270327254335548) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 100059182366760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1044940126306500620) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 7969876220142187741192) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 13825761358) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 927843783054671916) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8560280119092047478796) (lf 1138821)) (node (lf 6509830173) (lf 1117010366271782998) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1080981565829988396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572548509828) (lf 3490139) (lf 8117396146029278461990) (lf 83572548509828)) (node (lf 7315234859) (lf 963853888912687128) (lf 7315234859) (lf 7315234859)) (node (lf 48934106488855) (lf 1135039055815114816) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147507) (lf 972886377539240006) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 9003001997752602951730) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 98966515843100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1004411577682149384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8117197971152999383048) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 119859854393388) (lf 972885278900027460) (lf 7969822190145161576584)) (node (lf 138551150198940) (lf 1080963973643681832) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443580645) (lf 122608834625556) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281824) (lf 882782497342128140) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 828760191729549332) (lf 1409359877)) (node (lf 160535408902184) (lf 5756068777307456864272) (lf 160535408902184) (lf 160535408902184)) (node (lf 12322920488879339913230) (lf 1135009372759359546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 1004410481391730744) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624500363) (lf 3309923) (lf 972868786225610790) (lf 13624500363)) (node (lf 16040452267) (lf 12080840728) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 136354475212896) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393833) (lf 990902981514461258) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 1116982327987077144) (lf 8560181064089500958776) (lf 14161240211)) (node (lf 101717107974297) (lf 8043600157037493141532) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 1098953083654496264) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 747672312182259720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8043618171440365453450) (lf 138551552802940) (lf 990907373990936658) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 16643981352) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 8560036924712169029644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 945859281344233492) (lf 4764803079)) (node (lf 819750800901554310) (lf 12080775184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618214931) (lf 1008923976355545174) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 1004410481660166204) (lf 8255332403) (lf 8255332403))) (node (node (lf 702640716170477700) (lf 3178869) (lf 846770195682263082) (lf 702640716170477700)) (node (lf 102816619602099) (lf 1008889885857677336) (lf 102816619602099) (lf 102816619602099)) (node (lf 1117015867454570648) (lf 122604673818632) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141303956283625) (lf 115461539594322) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 981874339434151964) (lf 9003056044246666379320) (lf 10268893319)) (node (lf 138001394393267) (lf 136349911810076) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 8560117987306438590472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 1080966176089964602) (lf 121508719730843) (lf 121508719730843)) (node (lf 1876165) (lf 1474604) (lf 1876165) (lf 1876165)) (node (lf 131957033582820) (lf 1004418176765280294) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473689) (lf 7748434228663000907788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3277139) (lf 127550597431316) (lf 1122313)) (node (lf 32438747504683) (lf 810733705034432536) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443482323) (lf 136351925076026) (lf 16443482323) (lf 16443482323)) (node (lf 1675405039932162148) (lf 1004421477313478724) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892706439) (lf 3359103) (lf 7748461271151486107698) (lf 13892706439)) (node (lf 134153036562613) (lf 8265123213309972791320) (lf 134153036562613) (lf 134153036562613)) (node (lf 1810525) (lf 747672311309844488) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1098999263142862940) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 123156241842216) (lf 7969939299124273365052) (lf 48932092846101)) (node (lf 68723839311931) (lf 119852807585832) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 122604942622732) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 909801898767892488) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 14631067738) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 113254932676652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1004411579963850794) (lf 15772246187) (lf 15772246187)) (node (lf 3309861) (lf 7453331359479384997900) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 9003056020057410568204) (lf 1138823)) (node (lf 4362346513) (lf 1008926174237950042) (lf 4362346513) (lf 4362346513)) (node (lf 14832722117) (lf 1117015860944044076) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 1004421476105519154) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 3277149) (lf 7231970444888118886438) (lf 5033271307)) (node (lf 7315365933) (lf 1134990677302902808) (lf 7315365933) (lf 7315365933)) (node (lf 103366625961301253300994070) (lf 123159127523406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 107212584615960) (lf 7231970454783723536440) (lf 1187977)) (node (lf 35737953558569) (lf 981870486713892892) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 945830694914506760) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 828737101985120264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 136350381572140) (lf 1098986069003436100) (lf 6107144219)) (node (lf 532543) (lf 1080966172666970152) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 115455096930324) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 972854491231715340) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3506497) (lf 846777889042399252) (lf 106501)) (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 136351522422848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 945857083193573432) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957888523) (lf 3309929) (lf 9003056034351061729318) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 1080962876816883736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054346977304) (lf 138555109113976) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66528305946681) (lf 1044957722653294666) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 107212853018652) (lf 9002920936257845018680) (lf 10182728842672787832836)) (node (lf 101717040857240) (lf 8855274910680699322396) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800609) (lf 860278797688422412) (lf 53332555800609) (lf 53332555800609)) (node (lf 1153060609606779068) (lf 7453250292487068925960) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237069837) (lf 981884785264377910) (lf 1044953868054364248) (lf 51129237069837)) (node (lf 614467) (lf 1080981565829988392) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 860288695038050342) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 6936741460621285212172) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 103361341259796) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 1008885487811166224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 1116992771199598646) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 1004423675799896124) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 3342709) (lf 7453376411968333201450) (lf 3154239499)) (node (lf 6863008549520194945170) (lf 117657945423896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398212635) (lf 107764958093380) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641238713) (lf 990910671653404760) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 7969876248729490063420) (lf 14429642899)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 945860934504169484) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105567) (lf 7305757404690416893960) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084556) (lf 1597504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687948871) (lf 131953475846188) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 9002812825677532119052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 6936741474914936373286) (lf 9739988966106397196292)) (node (lf 10994736881380184383498) (lf 7895909108658213191704) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16443449541) (lf 8855419042361449857082) (lf 16443449541) (lf 16443449541)) (node (lf 16712114419) (lf 1044942878508122180) (lf 16712114419) (lf 16712114419))) (node (node (lf 9346855575561) (lf 3506559) (lf 9002839868166017318962) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9150593950447406153752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 860285394489851912) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 127558314983528) (lf 8255332411) (lf 8255332411))) (node (node (lf 84628054252200188107210760) (lf 138551552344104) (lf 8117540273311982485564) (lf 84628054252200188107210760)) (node (lf 35738221912093) (lf 138546786959400) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 91265840758804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 8560262102494514708488) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 16107724912) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 136347495432236) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 1004413778987139114) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309863) (lf 8560136003903971360780) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 882782500026875916) (lf 548869)) (node (lf 1564823) (lf 1008919579315667022) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 16107044908) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 1044957720505810986) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122371432583) (lf 3211609) (lf 9002812839971183280166) (lf 84122371432583)) (node (lf 837765199679471754) (lf 9297861658262689251352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134154915823812) (lf 16107044928) (lf 134154915823812) (lf 134154915823812)) (node (lf 16712114405) (lf 122608700719172) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224996691971768328) (lf 89619861864464) (lf 7748515314347014651954) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 85766202261532) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 846751500964691976) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 630578715964833800) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394313) (lf 1335340) (lf 990895279363031100) (lf 119307817394313)) (node (lf 103916399665309) (lf 117659824472104) (lf 103916399665309) (lf 103916399665309)) (node (lf 860261) (lf 101161445556244) (lf 860261) (lf 860261)) (node (lf 8657838145) (lf 9003056017858387312648) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3359035) (lf 91266713174036) (lf 1335435)) (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 14832672909) (lf 123156980039726) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946281) (lf 122607492759602) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3440993) (lf 846767996659007526) (lf 5033517067)) (node (lf 25841409253391) (lf 927825091356885016) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 136353804124246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 122608834936902) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 7305793459875714990136) (lf 3422724115)) (node (lf 66524279136281) (lf 98966516006940) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1004423672310235144) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 1098953083653881864) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 972888577434910794) (lf 12550643867)) (node (lf 1564855) (lf 136347495432232) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 122610311200788) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 990893079265738772) (lf 9463472261)) (node (lf 10847144907794660253702) (lf 9664004112) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1974497) (lf 15033860192) (lf 1974497) (lf 1974497)) (node (lf 7986913395) (lf 990893079265796152) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 7231952432688632627242) (lf 9887652997286160605194)) (node (lf 16107552912) (lf 8043600154838469885976) (lf 16107552912) (lf 16107552912)) (node (lf 14564384921) (lf 8265123247394833252438) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 1098989367538212938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 878301993364799516) (lf 8560262128882793775160) (lf 1237015)) (node (lf 136351858458776) (lf 1080949679992602652) (lf 136351858458776) (lf 136351858458776)) (node (lf 12987084341976450695200) (lf 1004400582834143244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 801715507710803976) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 1135039055815114792) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 882796792805621798) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178773) (lf 8117333081340843999244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1098987168514752532) (lf 13355786375)) (node (lf 57728185999399) (lf 136349106503696) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 12482773050) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 909834889686761540) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 3539321) (lf 909820590465564714) (lf 9731956875)) (node (lf 103916265447603) (lf 138548666662936) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 127558314950719) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 122610042896472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1253401) (lf 100066497314856) (lf 8117459208518689669180) (lf 1253401)) (node (lf 9224227824150620029098) (lf 9150566931048665137180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 990896930777956364) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 8560136001704948105224) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 136352529055808) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 1080963973643681836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 122606687453222) (lf 7449960523) (lf 7449960523)) (node (lf 3473695) (lf 7748461250260765179916) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 8560262104693537964044) (lf 548883)) (node (lf 2214830105) (lf 981902379597906006) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 1008919572671741996) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 1004403883919212594) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174032212100) (lf 3359067) (lf 7453313359374526644262) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 83567179005976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 1135020364117164096) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 1004413780866187334) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520417976457) (lf 1008895936393117712) (lf 945853785531105330) (lf 88520417976457)) (node (lf 135801968418967) (lf 1008892084880736284) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 882780300131205128) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 6936606350433440595976) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490711134344) (lf 117658683621420) (lf 1098981670956924988) (lf 972865490711134344)) (node (lf 103916332548252) (lf 12214255656) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564549) (lf 122608700391444) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 801717702841499660) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 909820588183601172) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 1116992775226589238) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 3539297) (lf 945847188461338662) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 95667712540696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 136354072559706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1008895936929988632) (lf 8117450199120411656248) (lf 12013723795)) (node (lf 66524279021593) (lf 1008905283047260188) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 105012488142856) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 7969741112153366380552) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 1597620) (lf 1044946171472969802) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 14630469672) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 14966161428) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 7748380185467472363532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3162439) (lf 882808885621522452) (lf 1105927)) (node (lf 127005875364007) (lf 9664036880) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429406352) (lf 963883582035247182) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986896979) (lf 101162318291000) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246859) (lf 3482023) (lf 7231970447087142141994) (lf 10537246859)) (node (lf 1378133375436873746) (lf 8043618169236979400728) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 15101272217) (lf 9150593986731289870426) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 1004423677276291154) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838659603) (lf 13087506460) (lf 990893080339775544) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 119857237147676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 882782499154460684) (lf 843877) (lf 843877)) (node (lf 1007679) (lf 7453313342881852227592) (lf 1007679) (lf 1007679))) (node (node (lf 85837127663781805736280076) (lf 963877535123947578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 100067638165548) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 909818390569893926) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 6789203536828359393292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 118754504278036) (lf 13355901063)) (node (lf 7046766601) (lf 8265123208911926280208) (lf 7046766601) (lf 7046766601)) (node (lf 14564352197) (lf 1135009369000771642) (lf 14564352197) (lf 14564352197)) (node (lf 68727597867109) (lf 945863680263340100) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 3391869) (lf 9003056036550084984874) (lf 11745222795)) (node (lf 103366442524850) (lf 8265105198911463276568) (lf 103366442524850) (lf 103366442524850)) (node (lf 9224371956933029675162) (lf 74773166194696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9187586568371679461560) (lf 120959097733212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48930482233365) (lf 1335336) (lf 8117477222917199183932) (lf 48930482233365)) (node (lf 1548349) (lf 4295327784) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1044957718492545036) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 7969885227341442498568) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 13826023502) (lf 778255) (lf 778255)) (node (lf 1035945575865442498) (lf 1008908577555300396) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 860285396771553322) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 828739304498331660) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 990868891083964428) (lf 1204357)) (node (lf 2214797329) (lf 1117010368419266646) (lf 2214797329) (lf 2214797329)) (node (lf 1663173) (lf 1008926169741606956) (lf 1663173) (lf 1663173)) (node (lf 16175194287) (lf 909832140035276850) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3539291) (lf 8560118003799113007142) (lf 1138699)) (node (lf 33538124898317) (lf 1008889885857480728) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426781003847) (lf 1135043453861691456) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1004421477447696454) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 878287699444989976) (lf 1044932977333436466) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 85766202294300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 909832137216704520) (lf 1843421) (lf 1843421)) (node (lf 68727732084845) (lf 8559919828922833928200) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320454280) (lf 123156241842220) (lf 8560280149878373056580) (lf 972878685320454280)) (node (lf 1135011022429913244) (lf 1116992771199516712) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 111063492804628) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 891789696731086860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73733) (lf 3408193) (lf 882803388063301652) (lf 73733)) (node (lf 1315106069726691332) (lf 684626312492679184) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 13893198023) (lf 1474624) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 8560280133385698639910) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 963869286505037848) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882073) (lf 138553498501216) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122665) (lf 990902975072010314) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 7969903268128231079992) (lf 14161436819)) (node (lf 136901614297269) (lf 837755296893321244) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827023) (lf 1099000913752653832) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 9002758780282980319240) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 100066497396790) (lf 1098993765584830546) (lf 1286173)) (node (lf 1597507) (lf 16912449576) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 747674511205515276) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 972880879511109652) (lf 2617368583)) (node (lf 1035927981531652258) (lf 100065222246416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757748243) (lf 1008926175378800730) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3228021) (lf 7453367404769078444074) (lf 1171471)) (node (lf 100617462112403) (lf 1116976278525181976) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 14965792788) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 115455969452114) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282175639) (lf 981891931620196380) (lf 1098979471933669432) (lf 12282175639)) (node (lf 103916399583387) (lf 138548935098396) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 828737105475076104) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 1116994973108994106) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613957) (lf 113261777895468) (lf 1613957) (lf 1613957)) (node (lf 136355080093924) (lf 972882534013272102) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490073) (lf 7969795157547918180364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3293523) (lf 1099005860212703252) (lf 13745036271623)) (node (lf 58827831877675) (lf 702645109048705048) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443400389) (lf 138550948364346) (lf 16443400389) (lf 16443400389)) (node (lf 1675407238955417700) (lf 990899682979577924) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892968591) (lf 3383707) (lf 8117396152626348228658) (lf 13892968591)) (node (lf 1499191) (lf 8855419023669752184856) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1004393985495842824) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707))) (node (node (lf 48930482233353) (lf 131952334995496) (lf 8117513251714218213436) (lf 48930482233353)) (node (lf 33539064438813) (lf 123151745122344) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1098955282677751820) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 14631329882) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 117653516058668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764498567338) (lf 909820588183773226) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326245) (lf 7748479264659274694668) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1098955282677858316) (lf 1204359)) (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 13624713357) (lf 1135030259721961516) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 990896933328093234) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885804043) (lf 3342685) (lf 7305757421183091310630) (lf 2885804043)) (node (lf 7315234829) (lf 98966247407640) (lf 7315234829) (lf 7315234829)) (node (lf 103367511432038939215151126) (lf 136353267253326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 1044943972181205062) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 878301993096364056) (lf 7969840217733447778360) (lf 1319057)) (node (lf 35737953558553) (lf 1008892084880769052) (lf 35737953558553) (lf 35737953558553)) (node (lf 2072797) (lf 1004418174752014344) (lf 2072797) (lf 2072797)) (node (lf 68727329366077) (lf 846751500763037704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644171) (lf 136352529055788) (lf 990900776921169990) (lf 3959644171)) (node (lf 516155) (lf 524328) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 122609640030228) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 990868890009632780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 882806686598234132) (lf 4630618117)) (node (lf 30239724216359) (lf 702640711002193936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843407) (lf 138550545711168) (lf 1843407) (lf 1843407)) (node (lf 17248952553) (lf 1004418177973239864) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957921293) (lf 3342697) (lf 1098969576329019430) (lf 24740957921293)) (node (lf 16174669969) (lf 1116991673835913240) (lf 16174669969) (lf 16174669969)) (node (lf 12691900407449987498008) (lf 8265105228598277226574) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 70926621024345) (lf 111063493083210) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1243008891927830546) (lf 89620667007004) (lf 8117513249515194957880) (lf 1243008891927830546)) (node (lf 136351858475188) (lf 9297996768450533867548) (lf 136351858475188) (lf 136351858475188)) (node (lf 70925010313249) (lf 1004393985764278284) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054572732) (lf 8560054936911655288840) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888187405) (lf 1008906383028650038) (lf 1098997064119713880) (lf 18143888187405)) (node (lf 680003) (lf 1008926169741606952) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 1004403883113906214) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326221) (lf 7231889365801174908940) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 891820483057057812) (lf 4765048839)) (node (lf 3825541159) (lf 1116971880478670864) (lf 3825541159) (lf 3825541159)) (node (lf 12470512453668770955282) (lf 1135007169977516086) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 1044938474622804028) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3252619) (lf 891806191956049962) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 119856968712216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 122608834625599) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 1004423677678944344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 8560172059089269456956) (lf 12282159239)) (node (lf 138001260109995) (lf 8265105201110486532124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 7453331357280361742344) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853224602) (lf 113260637044800) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 47834057990151) (lf 138550545711148) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 1044940128051331110) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 6936804511016068513804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3473751) (lf 7453250308979743342630) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 8043483061248158040088) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482309) (lf 13825065024) (lf 16443482309) (lf 16443482309)) (node (lf 16980549875) (lf 1044942872669577284) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143082815497) (lf 3539327) (lf 7231970451485188653106) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 9298167903037351002136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067610) (lf 1004400582565707784) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255135803) (lf 1099005860212703327) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 12080930860) (lf 8560262131081817030716) (lf 101715094462601)) (node (lf 68723839311917) (lf 100067638165544) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 122606686879764) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 972852293551194120) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 16644595832) (lf 1269903) (lf 1269903)) (node (lf 58829979607051) (lf 138546787123244) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314407980) (lf 1004418177033715754) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326247) (lf 846753703007846412) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a42965c821110322b4440481f91c6207a964c06904194b1e33a92311096236a962c12707a14b0e3e688da87ef01c42dc83f6a58308cc383870105c903ce07980ef005d4afe2b6802304b14af61d386a502ae0c5295dc5290f0e1512562d2bb158a2a4418f8b8e958b0ca456252bb95a231641918b9e81cf06c4073820c98bb088462e52b98452063295bc70706cd15262948548a56b16bc2eb4f238c2618442be4b8d874e055c1884ac3914e238647188e0951b2b0c5c68a8f06422a325c6c32d064e2e32561c32f064a0cac5614f219ece3c5c0e28f229e0f4ad479081c903963c1a790cf21038a3c5295acf1f1e1e071c7b252b3857218e41614ad78eb21d7c39b43d18772010c0a0928307a12b2e56b8acaa5630f1c1e0848698bb14a43c3854524aa472a5d3c56d0046096a1b4c3a506d12e5e0f981fd03192016419880495af2b5c194831f172d2b5e5d3832318b92b2e5658a9b063a2b5a957d2a3044607f40ef52ad8036008c04552aba54a4a9a954c01f01154a9e032825aa54b16dc2d98772a547088c0c652a18e0e0da2926c78b24992b16562831d15a14a7e2d180550b96020445e87b191421ec28f7c22f0b5e095a405c63323de202a94ec0d9055d0dae1d2836aa53717d405a828ca533014c12552978b0a172a30dc61f0c3615f2260c48f09814a5604d827c987b12dc25a8cb4887310e420a4c2f9e7240ac0b990ca95632ac461e8c2b065a30ba61ec31f064e30f2558cabf15620c8455952938ebe1d5c378529182b212aa947c03f07a54a360f981fd031d4a2e053827c87a7162c1e9484b9142212a944c1f303fa0652943c12900824814942d1fd02811f3645087cc8c7f18fc31c8772a50721343e7c8330f9d4a062b4856b0e25473e2dc91cea4ff18241d180d905590ece3bc839d04420dfc1d9527d8ef60ec293dc5290f06151a93cc5890e3e180293bc58d0bca026c93ad23904f649ce8f587eca4e30b4440a87c6a4df496c3c48772a4db0f0c29b853507ed49ae36886e30ee549a60b98140a4cf029c13d481591d220520cbc5910b1a46720c9c19303ea065a932c13708d50bf61d082fc879f00e41e7807d0f471e8c4225253873a494a931c039079d498618091cea4bf23dc405525d914a1f6e47887daa4b71c0c380857c84b308bc12c51cf845e473a92cc5950dba174a28ac7050a2a1cf292bc5290442494c2a39255907a22ae45688aaa4a708841da52518dfe06841a6524f874a1c3c926c6110ee5492e298851b0a99492629983a50e221dca91ec6830e75078e334813705c107860f081f303c548ae2ae923d0c0148a60938142a43b161c11c52158b4e017c1f351f780fe1eae3f787a391d61eaa3ccc113011d15fe3cc91470b2e1654896914b008a1e8c902857f0f32451c8a485950b2e44b402287a3242e447c924921d1fd2159c2b285611c82391414a921523ee48ac865909305160d5c13082b31ea2011c0879229022208348e9808aa42f0a7411d47a38fea1e8c4258799228e165c90b52498f32451c2cb912d008a15fc11c524782ce02023ccc3d50f3147de2b38561052a48548fb90ca8de71c1c3b946ef8de61d6437752458f161cda43dc8c30fe11f4643d88f70fa1490e1378236a4831c74300523f909e210a3ccc7990b7a166a1e5c3b9079548f646088e9116148ee38e8676a457159c2b08295245548e601e829f047548de2f185fca46b0354919c1b7028548c61dc83d2a45f179414c85fca45b088c0c8522b851a432a914c06300c2004c087922786ae0832912c8471187237c461522381f6488631282c4821f075c08780d48f3348842cc912d008a15fc3cc823a9003088c1c747998f3216648968045229215fc2b38561052a432c14582b12126098c11c47998b3244b402283b90afe0f3c8a49215012e00742cc912d008a15fc2b3855f1086212c3cc87a310021fd411b82632126096415882a523ce432a910c7f50f46212c2cc9217a25a011490b479f8f3e236433b521d853e00f48a5921d2409487e42183d2a43b0ee42bf87f50f46212c1e9521b8d5e058c18a5219823a023a90bc3b90afe0f4a42dc85b11d2210a90ac295053e432c0568fe8a427071c064521190b623a43f6520f807e0a4c906c593046d482e2c7804307a54826333871105c5481e0948142a40b164411d52038d5e058c2555201877e192c094845ea3ff050c8fec7f30f9723243e547e383e2224447887e28dc3216c47487b48d931b2436a87728d9f1f5c45688e4812b1c142774093812a004c04946038d9e1b843b945ff8c0615442ff51fb8bc618028fcc0ad23ef0ac414551e3902a23a446a47418a6e188421e473f8e7e1d5c3a04007800e000c8f151f58c9a0b423ffc157066a06323d3c7a70ffd215e4508856a3e70ac416251f18eaa18cc47a91ef91ee232a8f6c8e910b5213e3cc884ea3d723a440051e98006479e2f2827a90eb1e7c43a48b98b460f923cdc79b1171479632682d290a31e6c42851e38bc610128f0c85f11be21ca3fdc7fb11d6205a8efc863100547763bb8632a3b723ac3fd51d98c821752431c7a310c51fe647487f8a3af22a43e1c8cf0f8547560ae8161005d057e0af815b005d474e0aa8153005d474606c8104a39f01c412d51cd904e23dc47651cb873a0eca1e6c3b90799472601b8041007a3c1a8e3c2210761) (ReplayFast.packedGroup 6 0x4e8e2309202a74303149cfc7bf10994e762e5939b8f3621123ebc7d707694e667b2826121454e5e2288482a72b114424353939066067437b81f10922138a9c8cf6904c2429a9c7c7db039d4e360ab8190a71722444525389a60a494a9c3d1cb039e1f7c41e538581b6040a9c1d34524614d760cd935ca703068c0d2802ea6bb0dec9ae47e78f861f9a9bfc1a303bd4df642d9230a6f71d643af873ca6f31efc46353778d4e1dca9bac60f0865198e3318772a6e7183c15653718b964dbe3cd87eea6db20f44558548a6d71c3c1b5536988c213bc3af84aa8a0f1c14283873ca6cf1e5c3f6823aa6330e0498c53658ece0af29b1c4fd0ef2151a9b0c38126714d7e0cd935d8df20d3a9adc77b26b3472c9abc72726ab236441b535384ea0d3a9a8c86d116d4d3e45a887d09414d36110927ca69708841b7927ca5e74bcc31852d78a924b5c0be534981a60772997c785265d4d1e11c93458fee21329a1d1d70a914d0692f87c0a67f08140c647d78fae05f299ec15f062d4cee0728434a673084c27e927ca66f1c44279533582ae0c5297fc60725fd4cce06c9331a3964c14081532fa6124cb697a8630a657068437f834ea6533f1414f90e8a64f19fc39b532583ee08140c7532382ae0c5a990c06504b14b6696c8546a63f16bc12c531d8316024a98dd30523954c663bd91caa62f06a427853158b720fd2989c1a707214c462c6829f24724c3e43d8600a61b088c0ee5301a60210ca985c1b30e2213c231ac767095918be31a87450c5d4c2610993078f0a472a982c7c510794c0e3c391caa6030fe4214527d8f0e49f297fc0db08654bf63e18104a5f71e0c30392f30c654be62ca85d6a5ef233431952f5907e234a979d2ed0a911f5e3eb883ca5e3499c04752ef8a8e4bb645588d0a5d7219c3e052e9823a024a973c4cf0a994b9630782aea5c716bc95347dd8f861f72970c87510914b7e37b84e2a5bb036c3d252db8c4a0b2a96cc727257b2364452527da4fa472a955c0d103b94a761d8927d907a22ac2a35277900a1faa934c079017e041a933c06100c60832931c7a10fd1495e0f888b6a49b007404552418b1e4b1a91ec0cf005d48ee06d8104a45320bc457521f904e0d32902c1370cd20b8a8fcc58f243d10e61e28438a3a308bc95543cf87720f3a8e3c03524d12b2e2c4923a951b162492048ff873a495a073c53301cd23f6381924c91f70e8c94e48f9951a2b2a47bc39d24f90f4e1dc83d291e30a7c93b48ef8772498a475c5eb24cd22e61dd88b891d30104902410f808e043a471c0432451237e0238798919f1e2491e48ad846247e21dac39d07690ab61d182ac914308748e845478a52151a1f0c3bb07c10f9e1dd83e685ff0e8417f42af87460aba202c3bd080922561ce91c687630e741d843af873a0eba1d6c39d0759210602183cc88bb0efc22e43e387760f8a1f2c3bb07c90fa61dd83e888b30efc22c445b877e116a270c52b09c110ce29784328fcb21043f2483f908220fa417c841105d208e42088228fb321043ec41f1915a07c23efc8ad0fbd21b6456886c906722b444a47c5915a1f123ebc8ad0fad004641980108fef20cc3fb47bf90661efa3d9c8330f65206e419881a8f4322843d0488b9142222a3dec8a10f7921de4508876919b233c466486b919e21aa408c8cf10212026467880890fb238c43e48d991e223ba448c8f1112120a64788828916723dc45947a591ee1e92447c8f7111d219e47b8866904f23dc413481d91ee2072464c8c911b12276464889c911323244444831919220c2412c8c91049226e46f889a90bf237c42f47b991be1ee2443c8eb110d22c647488b08f2f23a43cb486f91d221ba3aac8fb0ea923d647f8754916f23f43aa48b591f21d52459c8f50ea91576459855c916322c42ae47eb916e15723f4c8b50ab907c63f481f08fcf1f9c0f847e58fd607c23f0c7e503e11e963f081f080231e9400847a18f4200423cec79d00211e5e3cb8010a42f162490b434d873e0d321a7c39f069d138e29584e2893714b424d449f8a5a127a24ec52d0939128629684a0886314bc21844358a5e10d2201c3bd0805101e1de840688030ef4200445f877e117a2a2c5290a89150629485408a8714a42a152bb84424aea95bc3a5256d02562998094a54f08bc95352918a6a4a42950c3a5254149862dc9260a4a71e1c929528b8bd64a2a932c66924c9482e1dc920aa473163491c524b844e492a904c233241149461cf9250a42b0eec90a42bd87520af221ec53708790a1e1188286851708c4145428984620a22275c53309d510561e2841486270e9c1894317874e0c5a18cc3a706310db61d2836c86cf0e941b34365874a0d9212dc22f04b5095e117825684bb08bc12e428d84620a3216ec23305b90b8611982e088d70f1c2354255845e09521fac3c307e912be29a84ae895b14d425644ab8a6a12aa188c3a706210c561d3831485cb08cc17242df84660b7a171c23305c50a3e118828e87e70f0c1f943ef87860fba1f8c3c307e1129e29a84a6895314d4254454d8a621532279c53309e513be29984ee89db14cc27644f18a6613c21fbc3c307ed4a6e19c92bc974f08c494d457b8af62e9a901c5352405078e11981e2a4370e9c90d52d7914e1f4e47187d2a5ab010c91852d382864b469419230a59f04a41e852cd8ad6)) (q (ReplayFast.packedGroup 6 0x36466a98d91038e3a62a1bc4b9198d375e2c18dd6a79f21d442a53718b0e4dc490e51ef896a333a6f4c7ab046d378e29780e503e1376e09394369baf1934a284dd3874e0ea42dc807104b937361d383a923dd37162b4801d04b9370638a86769b7b163411d887b23f535ee04e93cf0191037606e8d7a992f164c64b4db98fea36d6425942a9a7b05e40404cf3813a1fd43de80c899b7161c64bc045184b4e0c11d4be98b460f825c3c4a307eb019c1fa49eb814e17ac2034765813a032206ed45313d61fb440a87f3119201043fa87cd0286050461280dd0eca37a206ec0dd04262e1ca2586770cea0e043bd832d1b820ec46de883905ce207c6dc93e905a11d960209453170e1d946ed89eb0fea1f340a081430fda205406e8be91bae05d46de82ed05d237046dc837305a6195c23a8dd297d31d9423d8dda93d7336c0208c2504751d963b28de913d6336c47449eb8eca37a4a25859128a601043fa87f30f9a23245f44765a8a601045c3876519e6325c3fa87cd028605040e4817113d5325e6798041184a2e1c11d8239288e09ac4f5cdc105da36f23b2c04107521d946e2859313d61fd411d8c971b6a0a4c16081111a7927ae2c98041109648c23b2c4f5170e1d941d282010d121a3423e84771bae374c2778dcd036e27aa6e6d4530082050c3e387c90f9621bc44d87f31bc6373426c850108b612cc6574de3883e34f491c8de297d3050c33b871517d15156089808ca8a31ae433a4ddf823a023206ec0dd19b7325c6da82951bc5325ea228dde81bb0374612c58d1bc52fa60db83a513d707241ca8dc081bb35ec020823b0fea51446f48be90f9a2e1c0209453028605041078cdb074a0e6c1d383a90d121a3464b89eb18de317c61293e90336052441081f101c203743d04be9a8a237a46bd804104761fd43e69453074a05040a1945528ae37041bd81c917d2376aa2bcb8705da0bac6de8db902ea195c6eb84711ba55156a288de91af6010411d87f510961f343f6886f28a6050ca2a823b0fea212c23f92311b8951566bd94530082376c27d923108be371423b8dd2a8a335ec020823b0fe623243fa87cd28a60e9ca25945117c1512e326944b1b71514e09481271ba6513c6dc54518cea01040a09451064e36f2a28c041074e19d40a086b302ce0d12a27c3a5074e513609b866905c9512e1d283a70c8a192c17281371ba55126a1f80c4a88f0a746f15445874a0ea4a1d54438cbe0b7a9bcd3790191510604d80c8a87f1ee43f84b25964e2c941ba8b30a87b1ae4625543b815a0a1aa1cc041286f05048fe921ca86b168c02a83e6a8670104a18c14123fa08e2a17c6eb08fa1bc2a16c5a3252d50ae02283cca84f195c096845ca84705d40a0542195762ae427b8ac0985b508c61652cb919219d294fc23b185319d4611c8c90fe52e1e1d383a9170e308c1d28c29179e09d46da8287015a377e6f1829f1a792e1e5c383a9023a0b025c3cb87074e509c19e81f9840e07e40c74b87874e509c19e81670636508435984b10dce062c2658d7b1bbe33cc020858704de4a7c5c3869d02a24fe496584a0a853134437642c98c820b22a13cdbd2846508410381f909a20642a12d1d727f5508ea11831d06462acaa11ca8b063e2e0aa10c3a718960cfc6de8321064a2e0aa0fc33b032150761d383a900ca09529f9c4b727e50e7e1cf86f91165506e10e9330a8330114a0bc3cb268a08da331c6670cc51c9e37c8726a82b19fc345861a97d3148459b8c310d1a2fa29bac0e526e9504e0ac818e97d331bc1c18be8a82307ac082540f806e09ac2c8940d81021eac11c540b80a600e404087a3079950260d9871109dd501e3c486830dd94af63bc92bca80b0224043802ea60b4c141da540383360d3637c834ca8031ab418c53ff8ef213dc2a353fd8f0e4fea9c2c21f27094fee10f8548a7f31a740a882fea7ef0e0c13a935ea7eb13f40e753f382961a5c24f53f18fee1faa9f7c66b05e50b5e0af802f05ae0c529f6cf5702e6412a9f5c4b1097212cc2538adca7af0c9c9eb53e9864e052434c82fea7cf4f9c8a986bd23894f9e35c86c322ad4f9657093e3987a329260cc1c903963e7258ecb1d183213e45914b1d89ee13f458e53e182c612ba96bc21b25ad2a1e27b8a86a7bf086c0be53dda7b6329c25c8adca7b712cc25a8ae4a7b31a5c36253d782924f42098c135026208329eac04901214f4e23084a6a7a31dfc10d84b925ad31f637c86f718f94f3e27d8406a73b069c1c381daa6070e940d3820ca54306a420684f096032c0427b8af890530d3c414883690134e74918480784424c0a37fc6ff0342209c1a742a384ea0dc415188071012497c41d82ad0e8a472a2edc1a7254117662ec855f0bb54d8e9b191d702054f360a8869d03e2208417e53cb90ea117a9e4c7e702054f1e02380d4a78b118425553bda77a06b416e53c380a609229dec1e3277a0b7a9e0c5f305194efe10a9362a77b199c27753bb834607729dcc14b03e14ede0b184aca76b056425652bd8a8a4af439253b387ae01329d8c46b09114b663bc92d8a7574eac230875f09dd4ebe1e383c509d94eb60d381dea47b14840fe815502a64c349a4923ca757118427684ab081e47529d4c8a30a8d4e9e0d6820ca5d74bac08253a5898e12b23eec1050fba0732406d251105220322aec79b0ab9) (ReplayFast.packedGroup 6 0x18942ea487790ee206274cc45d00160f9a746c35105193a0e38284ea9cfb07148ff823a9cef0a2c736c56904b1399e04e80c49cc323c48774e258312060c1064e1f86a20b8a708c09d1c21385e2d1805507c938462f184049c13179414c92949bf30c0412d4df18b4a4f0a6f7c5a30b95378e18082e09ba721e46e6c7cf0281371694292389b2f1abc9f04d91808a08ea694c78107621fee47386c4848b34a43f682390aa6153c16887fb048934a63fc88151a5135ee10993869ae304b432b845e9adb378c45b4d6782e602026aec37517a5239e41f88e69aaf23244624d4d85a6206c3f54d458f020ed26a0c09f00ae0042697c4d908bd34a6122855705a134963cb87c69a1b05c41e84d018ff2091a2fec5e50bf9337691892250bf9115e296845c80f7014c0b8807a873701fc12f82611a010a3e32085d084bb1aec33a40dd802e007c6ef407f9a52161c1cd8cdd006e097403f921d0fea212c4778d4d1b9a39da03fc25d19ba0e6c03f8d290b0e115c686945901ba38446f7945b241d03761cd84571a1a516412e8cdd006e01d4694858701ba374ca27921d0fda1fd4427884b11de3984a42947d1d0639b46f883bb0b460f9c3d085e5051d343612e8cdd006e0e6c69485871cce23bc42687f72439115e12e8cdd006e0e6c03f8d290b0e027422b8e251c22516c674c29f046d115e1de825d19ba00dc03a839b1a52161c06e8dd3289e48743f687f5109e212c4778e61290a3a0c73685a307ce1e5c2f1828f88ae22c212eccdd006e0e6c03f8d290b0e108c20b842104ba38946a28e171c3e0a7c2f1809d046e1fb43fa87f123da1ef44618d2484bb0e6c21084170846337401b8d2901ba374c1d283a70752513c90e87ed0fea47b43de8d2f05ca0484012801f04ba15a41478d0d1a820a7c67483bd013a1e8406480551b2133a61cd8423082e1084a278cdd006e34a406e921d0fda47b41d283a71a5e0b9401283a9003e09742b4828f1a1a350414f87f50f7a37e475a8ce91b2d34be66e8037073634a406e921d0fe2230c3f691ed289e108420b8423074a0e9c1d4856b0c8a15c432f825d003a0a3c6868d41053e34bc6fc8eb51d8a354e2f28a8c9a833b5475f8eef1c1202742f58cfc9a5f0a7c3f888c30fea1ef43f691ed19ba00dc694858701ba374c1de85e3013a101c30088b1019213ec2d18e989a1b35c46ae8d571ace35042f180a719f9337606e946319b933f626c840699d3071ca204cdd80fe51a406e439b80fe34a406e826f283a518c67e40fd90f617f203fc0fd084633741cd80fd1a1a34a42c380dd1ba6105c2108ce9046e01fc3f687f50fe2354c7468e9923da1ef44618d2e9a4b101c68bc0c919f313ec8fd4ce981ba507466e839b1a1a34a42c3826f19d2345c11d407f81ba507466e839b1a1a34a42c3823700fe345c674407f873634346948587046e1fbc3cd87f50f62168c02a85c90c4a33e403f4d178fe2230c3fa87bd0fda47b407e8421082e0e6c6868d290b0e349468b8d2fa3f6178c6bd4cf981f60ea41634cdd87363434694858701ba374c1d48ea30b465074697826f00aa488c11b439b81ba37141cd8cdd05260a7c7044cdd81ba37146a082951ae10e6e21180fd81ba33e407e839b1ada03746e2829328b90e6e67c80fd01ba37141cd8d290b0e39f4477439b9a9a0a4c6f840fd99f23434694858701ba374c1cd8ebb00ea09bc11b87ed0fea1fbc42787b110961e6c4778cdd1cc23534a4283bb0b4651b4a3e83e700fe172c10b814b0f2e03f4095812d0fca220c9f94ebb9a1a34a42c3823b1a1a34a42c387f5109648c4a2f80dc99f3343406e8cf91d76517c73bcd2901ba374c73085a319ba02e42c3839b04de015411b87ed0fea213c8f687b107ce0f94a36807f042e052c06d841b084a3a0c7338e772792178c26e80a5080d3aee67c8d0d1a52161c11d8d290b0e4e0a67cc0dd283a34346e680dd1b8a34a42c392311cfa33e414a8d2e9cfb21343fb8d0d1a523816137921c9b9b03746e28df1052a3a0a686c0dd283a00dc01e80451a1a108c6744d6da83a33a2694c0dd283a373477c8dcd01ba34a414a8e049a5337346948ebb1ada39f44778847118652241d485fd0c4a0b0a6b6c4231ad93aee6e6858d1df135b66e68d6d1df138166e28e049adb37346b68d29006e163414f948929163aec04e92390fda1fd43f891ed0f7a212c46184070192180427d8eeb084248c473e548b9b9a52246b6829f0b1a34a401b94591c0a48e4405c09b0fda1fd43f891eb0f7a230c13d80c50bfa18043048777101623eaa44c5e50bc63814a2c8ebaa90f168c2e454859a1a015473054838d660d12a3ac5e328e9520636d85d0a8ff135432586b30ce951f604d809d1be25164733547b807248c43d1807ea8f3059c1e85477909e210c91854758c4a17f26e2c3a5074e0ea443fc2891b8a0a1a435c86b10fd1b3e367817aa8e71a243755471824e0502a37c4d1067951b602a8080a8d715c43485469a83a33f2911c7f50fde1ec4911536fa6de171aa33c04528c9518e1d283a70752518c12a5465a70608e2a31c01f05ca15ac12b546181360312a2fd41d1a195176a0e8cf8a8b71fd442588eea4471e6c03f92230b9151661d283a90bea02d4147545798462b2a2aec55d0b95514e9b785c8a89717944584dcd9b9a0372a23c5eb0809))) (q (q (ReplayFast.packedGroup 6 0x498e42483cc9c9b03ec160441d883a36aa6a9c2991aa52ae62b8846a883b3bf47268d6f00762fdc703809b0a6a14cc1e28ab91da6499471181270532498c740841d1dda071c06487bb8f761f2c09e5263877239346b7803b0a6a14cc1e28ab91da64994711812716c24a3a726c5350a660f1455c8ed324ca388c0938efd083e3a042c583d095732ae420d8d6e95732ae46d54bf78a6614dc5a1c0b50bea105255fc65f05c52ae677e8ab9157e2bd620b8e80957f00ec09483bf25064a3a55cc1c708323bb2213cab9084e3b8c23c846d08f636aca4b8e80892f126424b842f085a495a420c01d01a9109e2588ab914fa14d429b8841078211fc2398427083a36ac7808abf1da635bc77e8ebd16860efc22a848f007602742f185891d420fbc1f8859d009e498a420c4b114fa1d743b48e8110823c0455f86e90b1e2bd42598937079621244648675168714d429984530c9a3b4c9328e2295eb3a044208f010b1e12c429885350a6624c46d5848707a249945fb48419d022ae453e84751b563b4c2478ea11082210c55c8af508323af257ac5370a6a04a4740804307722bd46b7809d0f2e013c1f84af5884a2ae2576c0df01c61e5a55fc5310a662bd453e875d0ed23b8c3748aec95733bb42988533157229fc0fd820303be2d0c7768ab9157e0bb45664b439b563c0477685310a662ae453f81b7157e07ec10181df16860b9c71181270c9a01042c8813b0f8e1f3440a88db05a219d417b948296873bb455c8acd8a6214cca104ab9959a2ae4595c7630eba1cda580c4d915bd2bee29a853329092bc629a85330a6e0fbc1f88569003a1052577c351071d2bb62598af8959b2b3455f4aeba58619da566c7630eba1cf41768736950b07ec101853315f213e4542838d03bd2afe55f87630eba1cdc77685310eba1da455f86eb1e02393429a8aed147a2b3457e4a3d8a6214cc53f81fb040614dc27b8b0115d61dfc0ee81df017203441b78a3d15b2087c06d933095db14c4299875d0ed22afc3758f011c9a14d457c8acd8d7a2b1e26a8ee2957f3bb4298853315722afc3468a7f94fe2b1c57a84fd15f52b1e27c84fb15fd2afe55c8e4d1dda07ec10181df04121da4299838d05d60c5455f8ac715a60c843448af8957f14c42998abf15aa2b24190868915f92afe27b8ad9159a0c843448b0095733bb453e85310a662aec55c84f715821a0c55f84b31dc611f42388dab291e3a0253ec5310a6a14cc5958aed15de2bc477684f909ee29f45798b430d1a2ada5a1c7630eba14d439d838d156d2bc65a18e8115e211b423d8dab292f3b4c78081291637163c1e84af196863a0429a8b2b163639343ae87691dc61bc457886bd1e0211d46d5948f9da6374e02181291b9b21045b0cdcd10992d0e5958b1b1c9a1d7429a876908fe11e478086eb1dc61af45784b2b963608240fd8b2b16863a046d58191008611b423d8ed31e02192c0948dd308b92d0e10481fb08f20642536cb63019217e45b04a5b807e14d4312844b28b60a84536934d168602fc52d537381ca4dca536c5310a6a2d7c05f8a6c965714c429a85331dda2cac663949716be13ec666948f18a9525e29a85330a622cac6638a131b563bb410181b7261a108c20d8efd1d023af4021858b246213644268ed30f9e499409e8bf7824e388a595cdab1dda080c595930d036e14c429b80d1089e108c20d86251dfa3a0475e80430b1648c42f18843109a211c8f687cf118604f42fd800d09ee101a595ceed17ee2caca47c7630eba1a3439b4c53a90a1222595c5350a66314c27c8b2a97ef2d7429a853317ed4bb610a8c13981a151a5fbcccb09f22d8a58dcc1317ee1894a478efd25da3bb458d842308363a0475e858b0bc601141e98843109a211c8f687cf118617ec27b84fd080e003409e8daa96373bb477e82031ade4c3414f8b1b038e36aa58dc53516352d7629a853309ee13f45ae52ed883210842128ebd1d0235bc01f8c91853e516a609d2ed17ee1894298853514da3bf46098419084210942908ebd1d0235bc5af803f017e516a609d48f25da14c429a8a6d1dfa14cc6638a131dda304c05c842308363a0475e84d91da649947118c911b56010c09383d325074a0c09e4c918a6e14c429a8cbf01b614cc663831b0ec61d7410884fb020633343e1873d10760dbc1d68c90982714c429a8203182635bc98680bf16bd525625e888710894bb62258bf6982b4bdc1da4c0da5da18ca5fbc31b0a6214d429b9495182a304c60687830c0e18cc469883f24a62fdaa4acefd053e35bca49c119059552463c283aea91f14d456e52f7a5ee20ea9aad3550e494f8e35985310a6a12e49f1548d808a4b1aa45c4b718a951960219464a91314d429981210252049c6b08d470cd211aaa42c3c724c951f617b82d0a8d301142c29464a8c735541fb8d3ea8bf019c1f8545d8e2206cc1b553598ef61bdc9ac545b8bc651662c58cdca62b195437c82d2950f01c498a4a7f94fe2a1c54054518f1e1bc2379c78b0de5513e2c2844f0c4a0f2c9f0d39b0b914e1e2c19450a52b0d24146528580be091a911c5af1bf1483e33a86b30bad43be158825899fb027467e4ef9853e23a2777c2931e813bae2ad845e9dab16b41f94e7d853639f2762c7cb0f753afe2b8828c9d770d445d34eb5a3fe48e2462ca8d118a23243258aca9d47) (ReplayFast.packedGroup 6 0x53c6ca83f7290635fc678805301fe09a43cb9297010209240a686b50d761adc3ec817a829f36cc6d38d8f0b0600fc918884323da027405c81fb0406077425883fb080e17a42f3855b08060ef429a8533085e070c6518583007e48c442183df029e1e5a0e1c4510911053e0a78583007e48c4424889d1192335c29a85270a66367c1e392651b0a04ac0e186970ce9070e24f888310fa1f9445a81c30a7e14021fdd35f0b0600fc91888491192210c42783bd19ae14d4293853309b2136c6cf83c724ca361432693310d6a1adc45885e707f622dc4408b590936127c02e83e496b314c429a8537197e13e45ac535f8a6a14dc2d285a31afe0fdc6ca53318c9a19d298acdb3000e1d742988769262a368c37486b926624d0e5aa84f919694cc62998caea62b160c2378d9f0c964cc46ca85a326294cc629a853707de167498ac8632553178c6d74e999d321aec35c8e449d333ba43618e5281ff00fc0e180ff01851f663ec88f48aab156c2aa8e9888ab11548f7c3df0f2d381e2c28e069e03036c10f8efda6860412431c3bd19fa218c3f44eed8a6a14dc2d285a31dc737241fb8e648a7b019418082b104a914ee13185ca885b14c429a85270a6614dc64f8cb5195e329c217842d0a7a14ec26e84db092a124c92b4ed39a4609bc02a85a30b0a14c429b944f1d7b03eca3d4ea18a6a14dc6ec83f71d2d3a0603280909c4714d429b8ded07ee3aaa703c26f0b9536ae08e844e9b1714d46534d6f8a6a14dc2d285a31a2f37741fb8e9c918302e40fd82031b4e366c0ee88c11b5d30962c3803d04752bae26c8d709183027400385810bc623046cf84771b1e00fc9188843109a211c8f687bf11862baa460c5e3000e136467e886510c247b44028875118235c46c28d171b020a7c2c091fb0e2a1c846c583511849345e0038581053238248fd83490e2a1c846c58c2585d60e4a575c407053e027468b400795d6001c6b7829f1df92bae5758e810b26001c6b7803f184934b62c98d9099cf005c95447c9838e0a4ca204011808e5152003c7c91a5a3b8c23d8eed08e23b4c20d8ebd09b2106c75e8aeb1d021f246968ee31b56010c1e6884310de47b40038e07029611c476981290772339c29885270a66117c2ad864f1c462bb420380a5002212844418cab04361f92008c7c91a5a3b8c2388ed315d63a046d5804308f63bb41e6884310de04a422f83b9109a381c71183df0022194c2a9855b000e339c29380a51dfa231642388c310922274462850109fe083c38d8496918b086c46284969c471f246968ee308e23b4c5758e811b56010c1e6884310de04a422f855b23da10047114e079c0e388e20d8ebc9c0f2bac74087c91a5a3b8c6d5847b1dda11c4769812909b2116c5b08efc9a5b34b42128eec9a5b14cc27a84b115d6120c29a87c90cba11ac00f80071b5605cc696804702ce5152575c4230f9211dc769847d1dc6001c6d581731a5a520c750848f08fe3bb429a81fb040635bc0ee81c7169923163c187790bf5225e02f85a707c9224e3258aeb240d1f263e4889308463a023e4cf0111263a046b78897118a47bc3e484171d791f263e484211dd91f2604e94831d420eec02483c1000e059c29a853309b23b4c9328e231b56049c01d81c702861f1c3e487970f72013c06180fb011523166b781fb040614cc23c846f1dda3b4c6d581dd038e231475e8af589b22d3a462c46f1da611e47768bf71c0e3bf414c85e51189225e44b8ebd11262bd244bcd6f1a5a224c74081fb040614cc98a8eed112e11bc7698dab03ba13649984897912e001a98ac8931d02001c23c88979dc605cc6d54893808a3c042c7923110922324449864b112e19d26a0c4b1090d225e7808893112e36aa563c2992881225e2988535000e059c359864b0b1e48c4421886f0252117425b8ac691274f2c780858f246221244648843102a21340038ce70a6a149c2998ed3078e49947118dab105f19343e7858f0772238c09386770cea083c0ce931505a60b4427d84e306f605244498897103e20bc3f293e91a824d7a9e5cf010b1e48c442488c9109a1f3c42188150772001c67385350a664f2c76983c724ca388c326948f1dda36ac47181270cea083c0dd82d1198e13f433b4cc78a6214d429385330a6e331c660815127e62bb4a1bc87d0fc147be003875d0a6214d43b485331dc61ba4a1b91ef199150de29885350a6650daa47cf010a6a14cc1e392651c46193442488c90b1e001c298846d1dc619d4a1bc4b7286d4f2e780858f2462210c437864b08be04a46d5485b90b60f4a003c0071b552d862f1887310ea217c424840700060f4a003c0071d02523c77e80071d0214d429983c724ca388c6d58043024e2d841e952c380ce49b253ec58b0795109e0298796883b1f3c09e4007a5863c040038ed30c96107475e842708f229f47768dab10c2136409493ca94fb001c769841d1d7a3bf42f184791dda33f42118d6e884f001c769842714fa08240fd8ee3031e123ca418ea087bb178c26c8400800f3bf49618f010b120f0420e8ebd0bc60ef42138a7d041214d40fd853324ca388c6d5864d024e11cc2378eed031e2b2ca4188d511b63a848f688b10f9a0f740038140a90714d429b945ea8431e7c4245331838e2d3a961c42714fa082429a81fb0a6e11dc23e8ed31dc6063c247945f1d41)) (q (ReplayFast.packedGroup 6 0x1f3c66983f724da520c02792a915fa36ec57d82e9273604a422f845d07a2050c3cb819d029612840b68c5101be50da669d3510086153c12e85a30b4a20642e08e232462210c40a831b0b42155c2ce8dcb15f24a9c9548afd1c2a197c17482e1003e096a57ec0432462210c43788151d42049c1e882d102d20bfc410847111024e6c250845c95f30bdc1808e15024e0b422e0d35100861702542c5350a6e337c1fb8cd88b83153c2ab92c7246217049a34a3d984608e240cc5a30b4a20647118a3d19b63bb251ec5bd0a7a334c2d185a51032388c35c84b1252e1da42de875d0dd209742ce933126be11cc2998af90a622bf46b78a8514794d7e10481fb031e0cd4a4192a71b954cc666985a30b4a206471186b90a9e155c33a88db0f9a4e6c094939e99a709742d185a50b3a4d440b98cd32552395ea418dcb00ca37e266dc6b90a9e155ca464cd38b46169440c8e230d72153c2ab867511aa20542ce81732552520c6e58e15254e049ca3e48198b4616942a785570b3a14d4299881927360f1c93284770cba4d7c776846b0086048400f923107a249b442181731b96345470a88151cad206612e85a30b4a153c2ab859d0b7a334c99893cb0a7a059c6678c4b025201040b992a92906372c95382f7060238541688cdb10321f340a181b7281b1a0c1cc53cba81a16942d192a90a9e16f401b826f04721fd43e687b10102002c9e5540d84ba168c2d285570b3a16f4a418dcb254e01946fc82f71c2a04b416888190f9a4f2e29e939f80820502998ccd304ba168c2d2854f0aae167417482ed26be01040948cdb02821f1c3e588150fe608e413792a92906372c70a8e57a8fa4a9a66dc04102ce05cc95494830092372c72b80651cfa022c0888d5a99a709742d185a50a9e155c29885350a6e3bb49af812900860f449188843109a21bc3e7845d028612d425b933105da1a243468cd319b60e0c72b83f71b854cc62988c4684bb16f412e853c9a1b38541fb8dba84bb08240fd825d0322168c2d28ea1248605d43b485bd0eba1bc43618ae484bb16942d1924326622bec12e92a926a200d49cd81291a194e6e29a85371baa0fdc74953518b7a14f212ec75d0a6214d43b485bd04ba4d449c1c6eb09a94d462d1935f00821694921854f08fa3bb49c180410a9e362e136823898a314c429b8c5108f613e46b7425da6622bec2d194831d264d7c02081290b4a490c2a7816702821f2c3e6884911b60974711847d1b1509762a7855704b94cc62d285a30b3a08243b4831526be4cc46e59351006a4a9c68a53518b4a168c9988dcb04121da418a859d254e4d7c2d185a524864cc470a8127255234360b885a30b4a153c2ab8d0d02823bb43e6847d11b6097471153318b3a4c5629a853707dd4aa629a85371a2a0fdc67b52978cd6168c2d2875d0ed216f4374943d1d41490e29a85371c6e0fdc6df4d8ba4623bb26adc5350a6e518a3d4c7f90f51350e131826f19ed335e029940c999f14c429a8ccf29162aea667c4b309722ada29ec53d1b5d1ad618082de8a7b038c69d8cd70d6a14f46d98ccf000e4d7c2c383bd0fd2212c6a183cb1b1d350e07184231a7514f629e86b58bc6179435a8d9a8a7b001c0718d3b0a7a367c23b8d8f0232161c1e5884d0fee350c6c080450472098c6bf82b10581350e14a8d908a7b038c69d80070a7a108c6c7453d8a7a335e20d8d9a8a7b10942c3935f077e011491888431162195c6c291ed0a66369c26c8407014e36045d7826d04c609bc6c48d7f0a7a33c2667c5350a66192c3268cc99b3e52146c24b599a862fdc6ad4a6d8bc622c252dc5812895230676184d91db122d69cd92968ce31c7433848838c9609723f3c64b0ce9038e6d780e3000e1f9c20b8d8e8fcf00f42c387dda4621f6642686fb8fee48e235acbf71b011a5614f82931c1517a69cd92308bcf48c49cf80c88a7f08443ee449b891e38da22ac5a500a609a412344058b0e490a1fdc587046d05362c2923081ff08843c383b524aa4aea071c0ff1b36038c0a68d8f007e001c2c2923110860ef49af84f51b5e178c28f8521080a361457d8d9f007e001c2c29231108647b404e8daf0bc6101c26f935f109a1efc70883bd19ae0fec22a803f000e1614918884323da3844217884d0f7e213c04e85350a4e0f9c52d805500ba29b410887e70209101645886570c9a367c23a8db287f70a7c06241c38a6214d40c584d4829b001c3ae876908fe36cc23c8da30dd21ae42398d8b091e367a071c0ff01c610846c740e39b3600fc0038585246221143cd884323da212c6ca80ff029a14dc29a83f71afe02741de935f19ae149c95487e9080a1bec13185cb0b921df430388450f36210c3fc85cb0d2a22dc436843501c60394123414f817e303a0a6cd95000e08243ae85310a6a07ec3b48533029a368c0a78d8f2906063c23f8db30dd21ae46678cc9096a2be20a7c007013a161401f9231108647b49548406829b14dc29a8d9507ee35fc9af8cd70a4e520c67884791b1e053423d8db2829b160c0298269006602749188843108a1fe48f6879b0492091c20384030b96172434c80e50c1217a435b9351086903fe05c80070a6a07ec10185270a6e23046d38d9b19ae07746d983bd013a160c98a8d8f007e48c4421884d108a1fe48f687b30f7e1e6c24584b126be0fec20385e70bd2) (q (ReplayFast.packedGroup 6 0x11c473887c900ba09741dd80df26a204a40208cc7046e1fb440c8df314b6354420d8e6b014e1e5c02780551a22011c0898c912861296e1a1847d01be09741dd805d0f92161c9a8804108e239c466382370fea1f340948a5b0285206602084711ce2331c11b87f50f9a1fb45fb8e6b0bc622c432b8e13008211c4738812919a639540a181c91031334e1758b6a998f04a414f8295053a35446f98e55015a0ac445682870bba0d241a88e130cae353252dc1c7103311ec73d47c986864d443e4847d04da38d413786df1a22062c43147c9868609b43e4834300ba09bc40c84231a21206623e88191c691f262c3804108e211f47388e551aa204a473e43438b7a14f43e4826d14b616142de8cc70dbe14f4094834305da51e41a343438b7a14f40218585246221343fb87cf14b604a41a18d91028611ec6698d4b038e3972669ce7d053a35d2663c5bd06863524071803b0b0a48c442687f724723942628c2b106a24c842b4828894db0a4c4754a5b8686161423885bd1ac2038c01d9231109a1fdc5368e3f18a216f452d80e298a31b7c2c2847104de347c0c588631cb20a6c6c84a6d8b7a038c01d8585246221343fb826d14b700ec11c43438b0a4d440219231109a1fdc6c5834326a2010c2c29231109a1fdc02e847107ee38fc40c8d1e8f931614a32442d808e1f221a1c5bd085a14f40218585246221343fb87cf108621bc02e83f7068523161748a9a90c70bb41a343438a7a04a41a18167273d0d0e40c86df08f6349c20d8d1b15d633fc18082e906852066023818b0f930194a2a442d885a09b402e826f1a0a125e02380650f3110b62c285bd28ca14f20ddc2b1050d01762de853d1bce06ec6ea825d085a372402285852462210c02e8dd9092e377423d8ded0c961f246e883bb01be29b23e4c25d0776037c5fb8db714b6379a24bc25d085a372402285852462211c461884d0f9e210c43791ed037637546638cd90a4e1f246e884d908b6117c2ad8653080e10040528de7118a04f40e084970c521c6c2fd46bf85d61a42260c4d91dd633f2216c1bb1baa01746ec80df08fa11e46f68ddd0b06192c2118d3f082e37446f385e310c506ee02e8dd9037611bc6e441bb80ba376412e83bb0b0a01149188849119221343e78843102a14d429983c724ca36ec2288cc719b2149c23684711bba37b432681ba80bb16f402e8dc9085a038c2118d3e80bb16f429e80450b0a0f2412e84b119b20eec06f85310a6a149c29b923110862134424884f10de1f3c464888918a2377466388191baa123c22e845b193232941f3865715da01746dd84c1090e05d46df82e91885130609e84c10d7e067410a87a52751206629a8533078e499423a8818998f14d42998129024e3754a428dba98a3011412e8585246221343e78843109e037c298853503f6080c29984f518a2328c65283e709f2002c0278055169a04f467b81dd01a60344648c1670119314627a825d0b0a0f2425885310a6a14cc2478dd5078e49946dd848b024e0f4457ec4b5187a2be63448c4691d3009400b80d49107000491848199b76375c6f647c997ee36dc20b8dc90b0a010c918841b109a34fc3df87c8885b12c43ae85310a6a07ec10187690a6616f440c8ddd085a374420f8d3f03ba071c5a68b51169e12cc27b934316ae1a0c374481984ba12c43ae85350ed216f423f86e91032329c239848f1ba910b612e8cd90a6a07ec1018ddd085a37b444184771a7e07746ea81c7091e2d32216c4b10eba1da42de866b0d721ba42164883883e374429a853308fe377423b8dd5091e1364651485791d249cc47548199bda1ae46ec45cb90ae1fd20ddc8e3258e0f4433b82d10376070441784fd198d09762de825d0a79170629a85371dc5097612e88830b823a8212ec129024e20649cd866904b917062e092a904de00dc2c382390fde1e6ca18816701be14c429a85cb0d66135254dc301067d220e2e092a902e609bc2de81fb041212c40c784b10eba14c429a8769152e2a542598a9b0dd21a2454545c1823a520c6e580650b8215a429885330a6e113c312808f1d4e00540188047009210546ad8e6519223a3a40cc5350a660484094846b2735170696185bd15f239942e08d5b083e3a3c40c853c8b834b0c57c8e650b82097472b924304da161c57d939b0b7a038c01e82390fea1fcc3e688c9150a3a8423e88831c452be62e0825d1cae490c13694689033170412e8afb2736395c921804104da161c11c87f50f9a2a1475092c3103211f43258e22950b04a4a11481984da161c02082390fda2bec9cd83bf01be22c42f18ea68b834b0c6e5806504121da416685c1062a096a35bc81511620b4c2ee92948b834b0c6e592a726424d442c382a51b9601941588df50b82237c6ad45c180820a4c04d823b0fda47ac40a827b0ab62be22acc46b090d097629a85371a19037e2d185a50b3a16f412e88191d42037c77693151b96168495485590a7916860c580491d0115662d185a50ab2388c40c8ea101be3bb454285a10b3e153c2ab8527006a0fdc3f687f50fe621bc3e688c90b8211bc9cd45c1825211740a0845f0cea19dc0a586b70dee4d3a2acc0df1dda168c2d2881908fa3a821fbc26f0471037e9a880430b46169440c8ea104ba0c6c54285a10a9e155c2ac859d0a6a149c29b85c11c4648c4421884d10de) (ReplayFast.packedGroup 6 0x15042a484f503ce4c02a18c133269d508e109838111ed22464488836a83f1484986541d882e108427840c7807a031ca1f8236a80b1b9c2ec5403a6be13c2908d211080d4fd61a882f0a7d7010411b524b8986492a9f0c46128114f6e40f8d2ea7ab148421453cd86a20e529e5c06d04b52e5654c8ba5063e2e5270fc2eb1c3d4c660559318a76f144439b53a983660db29d3c07104b14c560369314a737014ca3d53978762239c363535f836606a41cb534f86a60b8a9a4c50b08c212029a3c015003a0242999c77f043612e42a4484180262102998c35118a14c660e880d4a62b0c1c12d52a184424a8296ac46f1b2d4b261ab828ca587086496152c7899e492a961c4b92541225695d925511294a863c3936d112946fe35d91be819704c423540c78196000c063529782521e5a94ac0671da91e8e3d188ee95872b0c2a4462b915223343154d259a4a050a947c12f05c149f603383f2a4db2f1c1bf8ba4a4d34f849185265828600340645243824e47d291ec01d051547e61dc91f89d6b00f475a4dc5807a37128ffc52d279947be1089268887317b421c46718b1219c203dc26500f5376e0208ddaa3cf08549fa51d183ea48f2877c21d26653bb6a0e91d0946b04cc51a4eeb82224f1a674c03d19d13b8e02082389da7161496a46f3874a1bca750c03f246139f62c591fa9cb71344a0f4e578a424d226dbc2991b6d39561be9308880b00dc2024df184d237c2711c37b2805380628992a09beb084c98c4de187724a3a44ac7871129377e02e8de09ba30e441cc81a706d936fe2c288ee9b6f026c8f34d918b1e48c26b7c6af276d356e2ca86db256935362d485ab0ee5352e2d790ee9a1b143c6864d2f8d320bf2686c4611a1706a42774cf78446063a66fc06f07e1336e0fe81f503b93366035820c8863036c2184cd5866e095a405c5e51015334e2d28246998f4a9412d8155259128d610182011257198c17140ed8a6e03b41064929925224ac2be4a278426087410c8a34912712cc4494a15942a12d45134ca78c3215f247fc78711fd10d606d860708693156312844e98a302b41464c398eb61d8439b4afd8f121ba2073c22901ce501429993a695eb1c1c16a838906d207f41884a5b8d121bba462c215039d224e3bf93d8901b010444943f79d922fdc70643438a6214cc6558b4f09fa32c202cc1fb04060d0c02c8477101a0fdc6b28ecb08fe07742de80e31dbe071c299841715ea3aca1fbc05908ee0fdc462847f1d9d23162de825d00b2123c29e812908fe16f429e834300b220341fb805d1ad62314032804914b600ec6e28ef2918b082429a81fb031e349c0b98adc87ef097440683f7091e13d429a81fb040623140ee8b4c918b123c29885350a66328c27c8ca487ef13d4406805908ee0d0c02e81fb040616f46b080e3038e0774462806507ee059c9ea43f7901a16f402c84771ac2038c0e3803b028a1f2c3f983f6918b08240fd818f1a3e05cc53c480d884601623f1c1291a5d01662de80590a791e66247942682df14c429b8119089d02ee17482e080b3016402e80bb00ca05bc1a18585008648c4422879b01be082429881fb0a6e0474049844f011e064431280170b8a138435988c507a21d3e09481271c351556271874f0f49138629a853307bf1974235405980ba02ec29a853302ce016432e846b002e3a0202cc167017605bc1a1825d0b0a010c91888450f36210c437884f23d6017406f83df1d9604a43cc84e107c20f9c22d845d0aaa181c00480590cae38742168d651cfa396c6288e01052609ec13e880d055d1e660b380df0b8a1724359832f1c8a10b44318d651cfa396a270c34307be3b2c0948167090602ec0b7834304ba16140219231108647b402e83bb085a359420c8eb31dce384404e91ee87bf059c05d816f04ba16140219231109a1fdc02e83df091e10b46b083f7a4723b621efc5310a6a329429a84b9194e1a2462140bb82de0d0c2c28043246221343fb87cf01760f7c27a848309c20fdc69144e18a66197429a846b024214c40ba81731a0a050c0e48afd1a160bb462143df81760d0c1ef84751dbe05cc69343df81760d0c0fd8209031e09740b78585008648c4422879b108621bc42785310a6a13840b98d1f091e04a41ef8ca489c30d0c769825c87bf086c1ed80df0a4e1da49f58173096a171468f8cd507c2117430387830c9e194c45993a881770d0c0fd8209031e09742de816f0b0a010c918884d0f661f3c421805d0eba14c429a87690a6614dc56e8adf15b62b843cc8c390176048409481271d96386c9ed865f0de21a246f140bb87be0eec293813d15da1e5c10a819d07fa13846718d231d9601f424c80bb279113862938495091e33843f184e0987314cc29a865d08d604841e847998a6a14cc27a84f9090604f432e812108d505be1a1825d041214c429a81fb0a6639d49a8816f1a22063c0b98add15be2b8424793db1ce21a0c23a8ae709ee39ea0b7d3510a6a14cc0b78e710cba11ac00b805d00ca30e462a87991aa131560208121198d30e602e806514b7059c6ef416fa6a20d0c73a825d0a6214d4228848f0252161c0208a5b1cfa3954669817502de38d41768c55090613d493e8c3899a704a40208cc79b8a3a1a52dc3431aa210949cb48198cbe1a423e4c04123fe08e21a1c34308fa3a1c1a1847d0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x496aaa3c157068d551602c8006a65b1e1499683aeaa87164c0a2c129286504fe0a28005027d4bb63c192ecaa8304a40939106a90316a4a404ac986520c74564553f8f061de464a5535978a13ec58754f1806a48c2406c591101901ee01a807a947f085c51f4d2f864e34ba28cc22b0a314cee307933aa94b00e46c84e05806e3812674c58d19d1119e3848466a8f31a9ca52544b8d5e512a9d3c5b9274d38063868e008bb70e2c2ed480b8532202a9c9c52b27254eae9d793aaa137188430a82c298c753c4a3c4c59aa6a318c192832b18b1424e28f868d091532b68a382632125318e631831d191128566598cad09f22d4a508c263213524d684a8263229924a64948a15126924a6494892f096e2842494c4b9096624a25f8cfbd17e154f62d485970ba93efe14f82951f7d3ef614e8fbca1db43b480d4fbd853e0a547de46238b52188aa9dcffd0526434aa9cc4f9190554560329514aa6f07f4277489b9136211aa91c59328cd4ca60e38143001a030a125c05f04953cc699495229e433c1c1378f2d1e42546c0e282612049316e798826f04c242da2d9c5b304ad18b631694ec95ab316c1918ad4a4ef17ac93b88eaa5df1e0c9778630aa6b2e7c5da8321171d54ce5cf8bb5065a2a42a72d4e529d953fea7f8f0aaa632fcc47f8c04aa5f2e7c47f8bb0aa5b0a6c7e551f78b0e01548fb552b96de2a241968b7aaa5354a4135825f1e6954a67ab82612131549e7f78293219953fe14f94feaa4b3df41318f2e9e170a7c78554ff84c253faa91d0e905264042636cc6d217609847c24c6d84de098c79a4b3b967631b2859c261216518b697a862caa432e7c5b8837d16114c1ea729306aa3f08545a054e5a5ea5392a23c0a7288d54767fc829321a13cc679882631f01546e1308fb4aa333c5c1498f289e2f3c241318f16aa2f2124a15551385ea0c0417950978b0e4712799d0972a2609b412f8f32aa27544c7aa509784d609bc1309096a333161c2c68593233154562d98258aa27098c79555118b4a543e1319370aa1b01541e754fd84c253f279fc64d0ced3ca679f82631e51542e32586769e5b542c7b382631e59542e130826f2149150e10a8542aa133d441309092a9df0dcca774c138f06304aa83cbb5176212cc5d65505868a0b9c92e5503973e4a845d85501976a2ec425c8a90a10309bc13090809e170a5478554ff852a3e9a876c29321d93bbe7778f18a9fb014c8fb5329852a4ca2a7dc58d23ef00dc8fb8238a2c3436c1489160a9f30a448c054f780864902987c29f261d53d62c68238a68b00e46df93451c0931b66368b44a9e70a5479c54c7852a431aa5cc7610eb61a34a5c4a819502531aa78c78318194bde3c292f7261131b6636837717f153be0cd8d7aa9b3084ca6c54cf853e454a367c3270d9d531ea6794c6a72f0a7c7fe4bf19ffe0a4c86a4b3d8d2e4e5a590cbf116420dc459e49e78442086457049239246279a4fac4f913e953b63c283b4a8c7164ca0c4923a8c60cb4491536da6da494a979c78325e549561108bef8f0e152492a880696772fbc59d8371163d18b63c2862ca9d71a1437554e98d0a1bb2a73c7850c5a4bd49834bf186fa0dcc5f84bef86fa0dcc5f754e58f0a18c2a71cb51097229e2a70cc0509722a92540d4cf0432084c540535d88ca1352914d3bf24524d724f3c9e7126d52b6a5284c729592b0e3bf84b31586224aa6fc1fd040a02dc8e954dd83524c329ecc05f0491239e47393d8899313240c852e784564b9a51fc219041e28fa635c6f718d5536e1108548a9b31a641909396a89f017ca2754d7808e02326f4cde9010115662858558a9ab481424153278ec21d6c993546392460c8448f534f807a3e724f3c9e7063e270a3b7c76f0eda1d9c18c820d269e1dbc3b6812f28c52ce61ba8b38a9a7197c17053978f024e5a074c0e900e5534623284aaa99f088410a821b14ed53366268c4709ee3112a65d485090953266b793dca98316c41f753e58abe53029eed3dd27c9529ea5594a6a98f2b541078b44a98b27fc4fd84b313e5530e2598c80a983158431154a18d1630e2055c58b28f502a605580a90419489e3b7876d1372528491354bf8bde0a2aa5ec0b1041926e62f782888f4f1e9c46e44678a1e119a491c923064e26e2a5dc989130e15f29edc5a90ba91b3e0a486990d9d1f869ed87e0a973147c39b54b781a252d629081e0a96708bc1198312a96300dc8fb8404994f187465354af8cd6121aa52c4c7294952b6a55857c88cf119c6854463898a118c0b0c4ab094e05841f954ab878e0f0c253491d923624742be54a9933a267c2be4999932e26642be54a7a3aa12b2a52c4632521528e28884f0a74b05649d248c582b2131c9e24543918a150aa50c0af051523de1bf832d11ed4b0e19692c2a93f2f4c1968a9ea93b04a43e4549b87022c7a367c6cf0d8952661a88288a92f1dfc2a4548f85aa486a92ec1630631231692e88c4a91b07cc27740ed844a03b2a45c4fd07022252315c21b0c5551f60fe83189a5f0524697529d8f0e4a72250c697094151e63c185488a33133c28c854ca8cb1a6419386c68c571e0c3158548a8c704cc10647178e2e22caa2ac46109a9513e2d383e8a897058c18b5441808a08e2680cd010fd950f601b803d1e314b9e28b92e6a86f0e2c39e52858b4e4a12980c8ab10da) (ReplayFast.packedGroup 6 0x49ec9c584e29d431fd44258ea08baf15ac2b185d69f9714d49bb4fbf8cc60b920d6c1ad08d213b277bc2b704b139b61a982e483cf164c7504107856239b445641018202079c08347e5874205243f24ef383fa0da276fc77b033a13ec6bd443581b64bac21a482986e64c240cd88289d9f095c12a856924793ae614380af29793a7611f80d90c1223ec9a081049cf71a143774e5d8d4a1bc2724c12d2b4d38861488fca9c07164c2c391309bbb00f411d943f0181174e2b485610ba536ae11895649b4f35bc9d3944a9ad71a9418a4d4b9f7e436c14990069a4f098c6ed4d1787523396161844b058128ee2c680fd19d11e8618f8aaa83771b6c97c40ab8432087451d40a58bca1802050c5350a6e342a02ec0a500ba108c73d405d80ba349c2c980a10f4101762c98045014202ac02e94168157029429885372bcd02966b5803d014202ac02e86410a6e029469385311b5502ae0558e7b0376105c75c41bb8376163477941bb9ad600f405082370fea1fc43de88c3013a14c429b80c501f6113ca3a8ef2815735ac01e80a10b26505a052cd6b007a02840528ef70b2202ac75c81bb046e1fd44258417246239ea0ddc1bb082e39ea405d3a111dd06ee130826f007a02845fb8e030b223bcc4058d2c8157029477b85911ad600f405080ab00ba09846ee85af037639ec3d0c8ef0f3b21343fb8d2c8377165c8ec40ab813a0ef4055803d014214c429b82370fda1fd43cb87bd2bca038c06280fb2465029605280ab8a6a14dc02980551a2d02966b581bb1d722fdc701809b014a39ec23b8ecf077e02aa0ddcd6b077a0274055c0ab2bca369a055c03d014214c429b87a10f3a1fd43dc8405018a03ec9198006814b00f4050859328320174130826b1c91028672e8edf1d3a3ae47108d27238e39ec2c98045077206ec672852701723bcc4778843109a1ecc6a595e9010202ac10b8da72bca05a43cb80a501424f22af4ce211a4e06ec130826b2a8a39266ee8e4924b316bc32092589a97013c02995451a96377274ecbf71dbd388629b8e211d3a14d4a2f4e2183763884aa2800704c6037c8e38e7b0b2650ac42188450ff21e6c94285c9054a1894162c11d0589388629885371c4235acaf3c1132467190422751c7884639720ddc1bb1dbf380c14a8ef2837706ec72ecd6b1c430a7c77941bb9dee369caf28e5d17ee3ae41de95e70b2202b4af48e211dbe205435b82d30b3a57ac1a481bb1bb93b7e05680410b221f1c3f682391dbe48cc4568ddc9dbf164402087ed04721f1caf480ad2bca08243b485690ac248cc6ee82b12642095c6938315238e09bc76f80070dce4ad2919c0412bca098469392331dd557a6056804117ee3ae41de95e70b222bec1a88ecf051a0a1c2ee856905623774af588b10f8e1fb49038239036e0984af455eb8a6a14dc2d383ef1d3928f62c88a3d2a1557a67758d269cbb397414e8ef2abcb04a409395e480bb001c136826f04c63924693954500ba3bdcaf3929f0d72325c76f85a11cf5579e326864b2bcb388457d8eceabc7192c22f4d019a0208daaf0c4fd042a4af2aefc6a3094d5776343867d0af957661d4861f0ee5342e2d683ee94d706c4aec44f188c213b20a7c14f14d5104e384857d082613c232ec65b0cba342aaedc1b30e220da28f0d1e12b6557660d6802eabaf0cec0c955d586761bb29abc61527b50ec69ab83b0a66f06cc99b47098e121c342be55d38b1e3a82ae8c58f25c1573e2d586a70af9573615893a6ab8314bc29595c0911b1fdc44655cb88da3bc29bec03f26fa56caae4c00d01812266adc88992b75571e3c786a30dd15716adf88f08b97172c5f455c397d2213c8fc55c190a6213c42f88430806000c91855b38a5e14acad955bf854a0b12970d23125c256f6325852b0a5a1162addc52b0a521c7427f55b98a5e14ac2f1840097d314bc2968be8ab6f222425e55b584da3b8aad9c09d080556c602183cd2b5f4b84ad555ad838e1402ad5c52b0a5a04a422d4899a3da2262ad4c05507c5569e32b82d0ab4b178c20355a38996021294ec22125391f860928123024e1f82ad0c3a70d4a1dcaacdc0712b35567e1c6873eab3b173c2e6857cab3716e41f95273a4e608eaaccc6ab09594f061ac93c0ab2f15a42b085d6ab2b198c16f529f8b224a7aac9cb0900f229e2330c6650cc21dcaac8c6a70ee6199425751cda39a0d3a32cc65b0cb21dca473c21d0f02239c1da558f84220e0c05f81ceab1b1c1c1b6558b843a56261bf91caa5cb1344a034e4581ca4b92720ce451c8208329b6c78726d9561e41e88ab27f556163c2936d84424db2ac1c6a10d3e15f2982c21d2609560619d85d8aaff0ce4991557d8d461314374557b89ea23faabcc21d00f24c1698281048943052c25b84a0aaef1e0c9fd55758f121cdaab9c32d24a5021635184ac810702140008082aae3034c0f0556f97e60cac604556d87de5304ab5c5b50ee555a694681dcaacf1e44269854caacb08bc15e5563974e0af29b2d36506315586223955f88920b2a1efc48b07be120aaaec06b07e1556e10e91caaab34c14081555782ae06328fec041047247f409d555597aa554e61b837f18994c6e1e384829abb181c9834989a636041a4c3c987131200ba5e8cbd11aba2f7aaa8c067011d553e34186eaaa9b1a3439f554b8d062bf2aa4c5cf0b9a)) (q (ReplayFast.packedGroup 6 0x13ce48f88b689c727ec25c89fe896f277425b8a1709c6254c27a84b10a3e286c1c085170a16284c4918a0e896f12c425b44e38962146ca6284b789c626c20e6c4f3039a441c0e68517096214844ad84b70966257a271c689256112de1e083c712861a2424341cd8a2e07344108dc5096620740ce84b709ea147c5168775126e270c2aa803f079a21343e786f709624ac4286866b0e4a23cc0a088330252138a49bc4b30aee15942b9856d07062662410c1cd09e613d425885171426147c2858a1b141e2084491c77f07820f1c2438a1b0dee19ac39288f3123f22ac9d34821870626420e6c517039914361e183c720a2123c82a41cd89e613d425883c5078e07344108a13141e4cdc28689cf14361be4711877906f6209c47692b10cd61c92410c1cd1b8a20844e183c1078e248c247891f2009248e1e083c32006247e64b837d13b9208641081c507820f0c491848f123e417a491c1c507820f1c830891f8536325a410c3c3078e208404e8555007e0f3442191ed10de101cad2855b22f6123c22f812920a115561e083c3078e155240ec50b143d15568ad848f22b107362798dc509ea073440e8a13140e277448f8441144a084cafb89a7074606743c291cb0aaa03642218910903b13cc27a89dd124620749a649239b8a13cc4ee84f5096212d4a62934d07820f1c49b892293870f0c1e38ff3091e3fda2aac52b07860f1c41e883503e215542489164926f1a0c24341cd89e6371427a851f039a27742588937143626d61c08787042a151c45292b111b219ac8874937896a4d34491c381146624e44da81cf8d120cec17a41cd833a0edc1e083c3142628b437b89dd073a084c1c0882112461f7c4199393039a073c271842f007604a48ac8aed1086079a491c83d1be9247e2bb85650ae615b4aa0482187860f141e39163091e45aa40ec37d132113ce25883c3078e365ca5584a92bfa40dc34981471246247c17e881d106a270c279895f13ba508c28f8a3289e712c4afe83c3078e12a41e294ab03fa1d7c2798a21206e24dc3498147123e0bf441088ab1a8a14745144d458436148c9ff8a3293870f0c1e38d97096257f481b89231a8a12e44e18521122d270e25883c3078e12a4a558693028e247c17e881d106a08544e14d458a2e12c4a55869307860f1c6cb95fd206e12a44918147123e0bf440e8835126214844ad820f138735144ee491f89620f0c1e390372bfa365c48f89c30972145c4e0554186fa2662887c6f70ef61c92883c52112a540e61ce89dc8aab223c296848f092a155281bc3c3078e57fa6e2cdc509624ac27e7c0bf1af537164d782ed05d60f041e38fcf1fa640dc879954102ea37148844fcfa20e01147e78f8f192e0a7c81c4fcf8252164c91883d1109a05d43fb8fcf247243ea883c3c1078e441c7ea8c97053e443ab06c2bf011d582e1018772ac130a7c7f45209a4121262a20c593288152be08882caa7e31a9418953678ff24f62956c1a706c9482608e92aca3fb04a48fe4f79889617527b7c03d013a4d9a779c58d0bc64fc411d4987857e4afa3ebd20909d500b6014802d0046006c4c3457b823a126207ec0370b1a03f411b431185aa0c4c188875f1de512662b2856d093215ec3eb91d91ede42cc4b84f6f84de25c23ebc9710fae549224cc971295e12643eb826d1ef91f5e2b2856d23b112661e18f6f078e365c4f98f79093226bc7a88335066e277449289ff04321e043eb54af87860f1c6cb89f3135e0f04b04960b066a0cdc4ee892513fe08643c08697076a20e447094af0d89582eb0489710aca15b413791d9228d582613589708f471e8c04055778ebe1d5c37654e98f1253a2606c7832aee181c60653d98b4e4f624e3c9c71b2e286ab03c21f02055816184825aa5af052c25a92d6aa3709bca8d47278bf21c9ab01cc6d18b61c84796531b87824c6ab00c9471b2e254a979c60725e5255e4ab84fb09fa287a4abc95b09ee255aaffc159095157f635194aaabf722a43e193848a131424af955678456559a28cc78d0a3157e628995f2abef18841e183c501ee10f2afac1fd03ea077a30ac3c3078a185421e55f383524eba9a0d38526824dca3a0c0f70e8157c611181deabdf2afc9028133012957b619c938c960754ac58153f5a7ea0bd2af5c2232605523e19b948eabd3311c25c8ab4a6bf4d7c1ad928087eb16d435783f4abcf0dd43935291898e4a4296cc4fd042a4b62aa7c7892a9d57960598414ab4f16d435183f4a757142c9d5557f8972052419393deaacb1e243784b0395122ddc5b78b0316f62df425c948aa8d71584a3554d18d465342a5ec7670eb61bc2a4bc67b0d0215f28dfd1bf23791f463ac84aa81df0ea407780b3041912760a584b502fa1f4424e54758ad21052a1fc6a50631506635184aa90ef21dc169416b8b0a1694934412382d6048c9cf52d380864b4aa0bc1590d46132c25553a7842a13e42a34c2ba47e50aa192c325185521ae10f9496893f1a5c25b814b0c0e036c219886b093d4e860ab93caa5a34b4409f538b96e2293c03c8aa4a4bb1abc92e48b5916a36fa69ec17928d9099602982651a794dde21b8cdea61310dcacd52f9816a17d41454855ab6e2152975c26119d149ee32085d8a47b007400a9218a46710dc1f951c78d4a55fa4c4c21d06fa02fc4c450db85aa4a6a803c21509f2) (q (ReplayFast.packedGroup 6 0x8fc1e143c78c2a269a1e1c615134e151401481cd07860f1c5038e45101e1f4c40f93f91426505c35184af1262051c10c817c89c7182c4ee81cd0036008c07d808f093200a42b284e28c1700a40e680750932134430546158a8a07349b6460b8c16112c4fe460b8c1624922b6c0290ada0cdc4d7460b921601e44b8459f89c600a22b6c9fd13ba15b42cf80290c2a109c95f95f707860f1c6cb8971124a27cc0a5860a8c2b051c102861512e22494305c2190c1601e4485460b8a8a07340be87d50f8627bc91d890a8b3f00a4352878f0ada182c2cf801b0046024401486db057e4afc79989708cdb1334488460da9e63d5a305c56d039a48222b6c029039a008c00d91c713fa15b424c8987011d167e32086ea8af71a94972456d89a200a22b2c90b043a07343c385490ae622a44f787c32bee22844d245458aca151401481cd0046006c492808f09a212622b2c56512e226ec18e89dc8acb151418d80290aca15b4352857b0f22249422684d30baa1bc22bdc9dd00521a942a2831b039a15942b6892513f64a6c8e38221257e26bc16a89cb057e17542bb8bef06ea28022a2c54513b915de3c494ea8ae7036c77e45558c823cca2a2c32912e114267858eee89c713344fd44dfa3ae2282250c7070712147c46744278d4a0c5a1fec0390f450f160e6857a87831d7c39d41e583ca47321dbc373239500a601489af0d1a0f041e382468557112426a42478a3e1222028c32f189500a61e083c7005201442678517090505ee3bc95872b15014650089fb048e25c44ff817b00a208844ee4051805201444f995f90ef207341e083c713ee13dc2a288a711c2224c33582aa848f253c27189fb039a13f440e417b86562772028c4c7206d00b60ff95f0805300b44fd84490052253c0e680230036023424c84c31402111c12383c1078e142428d8051091205ec1db8217087e24321dbc43f124d091e3bb8775145d05ee284805107860f141db817b03fe091c302843d13dd091e2848051048e242c06c89a52bee27ba123c509076e40e41fe824713fe1a5c4f9417b8cd6089c0ef817b06de20dc46c8723087e282c2fc898c87ff0e1c9d643fd8a5a14ac50743b78dee27da123c50900a2089c459883502f6066492b843f124e052c501417b83be27741b791ca80a314bc49289ff13fa27cc48589f702961dd434b860701b6085c37b9039116e495c440886d27e6137c2194029805a27ec0db80290036014422480d480a30f041e28517085100b6500802d039a13f43bc82150a8a22bc41f8df513b900b601683c1078e0144155891680a300b41e083c700a20aac4af405180a21f4c453933280a3280401683c107860f1c0288d97048e0aac0bd419f87fa1e5a0bdc21b0ef207341db83c1078e1fec4a9814b27be05ec01a848909ea151445388a310fa238443384a127e6067c36286c70b460154094866f240e1f1c427886f11621e5c45c95e307fe2bb43058432848f00b4197893d07820f1c155405180a20cbc193896880a3086c3bc81cd07820f1c24484f50a8a229c47080512afe14844a3405184361de429481cd076e0f041e3881f00a2067c21381490d3234bca3293e902f61b14093858304d216940298035240e12243e384f50ff22054458854519a6091c451860d073d109e1e083c7128e0aae2908488833f193c33686c480a3207c0e6821b00a205ec0a489ba80a3073410d87790a520f041e38035091213d42a288a3115e014409281430f8e20540cf89f7034226ec123c6991a5e4794362419f876e0f141e393370a1e252c4a3819f084e4fa2028c88f09ea00d40e683c5078e4b7c4fb93370a1e252c3fd8947073e1b1c69787e527d20aac2cf812700a209a412381430f9a1ff2016c02d146624e4335857311ca1554197897c8ae722ac99945558efe07341e183c70d8a224c34c89c6805b19ac2b9802d0aee27744108941039a0f141e38381291613f42aa832d0dea1bdc275892c90430f141e3895f070213f42aa86f50dee13ac51047fb87860f1c34b86992c0115de33585770ef214e40e683c3078a0f1c27e8957122e257c9d784eb043607f43af84af12a61a5c4ee88f7065a1fea3a9c60f1ad915de4ee81cd078a0f1c110837f25764af445288af0dea1bdc46c883f09d61d4c496402d839a13d4016857713b915ce33585210ae515de1bf8c5c8ae757cc2b984f71042288449689dd06fe4b0a2b9c779039a15cc2a095f30ef2229445788d9107e15dc10d89dd0ea70dfc47b910f144115deaf9892d0dee1d4c39245738ef207342bb85650ae615b448e899f04361514457883f2ae62772410d5f309ee265240ecc5d13b91d4e1bf89dc8aab0734af092bd0436245a0e6c1cd09624c6a286c3811dbd073621281cc89e7088c0ed84b783fa0642248c77b2609073625b850d096a124428b852d091a073416694c5124a4a6c28f85210a1626ec500894f13ee0e840a88779033a0854220844b274e27bc279890a8a1b145c4fd44918a2e27f424889fa89c70e044ee44918a2e12dc0e682cd0f0612d4296848d298a249494d851f0a42142c4dd8a01129e27dc1d0869d277e085437b88a309c6124445944f3a5ba228a248c6050ea61d2c29684f509620f0c1e2819d200e12443d280d7087a147c50689b513b9138e3c1860709e512de25b84b1206e57f428b84e31249) (ReplayFast.packedGroup 6 0x13ec50e48a1846223cc4db88b9055208bc450802d047e25b248fc8b9055224561188bf091731ca4154823304620dfc1c188b9255a2532394c2a9046608c44f4872906e20df44ec92ad12c11ca63948915055200b4118897b123e08fc4e288f313b209d4493c8671e7604445f8491f855208bc11888a08e5300b41528e4c8c1708cc9f78728889b00b415282c085531134305802d054a26144d089631306265c3bd8375100e20d492f891d05820aa4722891e8553497c01682a912434dcc48fc44513150aa6119822f005a08fc4c0925d131e265c29485790ace15d42b782a9073e1a4c34b831329520cdc4bf48e1846608bc8e583af100e086418d897511c224ba226c02d054a247422682c0854f00b41d18233045e08fc153898124ba471c4c7891b0a5a4ee248ec02d12270a94161460b934208cc1188365034e24fc30583811309182e01689130c16246611f8962922723cc4c0460b845e08cc118907d06ca069c1b386f503660d244c28963132624fc18e84fb04263b7c3059359007a16449398e08921f0a5483e4901805a08bc1188bf1214e435408882751ed209844b548f3846608bc118836706ca1d7ca3e48a1a0fa0a54853489384ea2672433c22f0462098483e4573888225ca15fc02d04620de413a8f3a81170a94910402daac200b44f0808b2ac2268c433802d140a0084117801911260afc320890f12ea036c10e85730172040c3e1808f10763ccc18d83ac8ae72284ab0802d045e268c44982bf12ea15cc01082310032023ca7f48a1aac200b411789a311260afc4ba8641004200640478c6c912715cc04595611346219c0168a05046608bc51186070596047408c89751126086449788a1265a0c6c470c31d171a26fa450c02d2ac225d4117823129fd224eab089a310ce00b450286070ae6022c117823129fe4c1a2b9d561005a265a045c02d2ac2268c1b788a113a627841b88996805b15e42b385750ade52ec0168119023a23841178231134600b44b78119023a0afc2b3856f0baa224c1499080805b00b448c8900805b00b404585730b7a190492a802d1346219c48389df181a278a2b9c02d11e6022e045802d046608bc2b9878729b622bc41f9253063625049f8893c8ae7022c4d1836f114208cc45c89ad0d0a0bca045c02d1346219c1178231123a244c48c891f120e277c4f2821f0efe21ac45487c3130a15cc0459384923f244c48c802d04421e1c2a488af107e494c1958941189524664d1836f114224c44b64913923a00b4119822f122625b44bc92a125860c6c1908919171a259a48ec5670ade0a3a489c02d11e708bc4938f3306364a844ed4297845e08c414b48a78a3e553214bc8932a32022e14b9080805b24044d18233004208bc118801925b624e43c38937005a229c04589130c2e0af43208205123e3cca453c9a306de22842588021045e08c400c88f3114e185c15e960d040a33da016c90112724b6c4a0891d2af600b248ec9a3120224e449b878725b6008411780190116247479986411227268c43389131412252c499402d93460dbc45088a706de08bc1188617057a00b4479491daac224a449c89a312020dbc45085790ace15d42b78345128e24841b8891c928f268c4808939126e1e1c96d84b110ce12d44f88947122628244a5c0db10f9251e32089438d12571a494c5790466159c2ba822f0ade49744a18335066e24a24a1c233045e49742bc85670aea15bc5c693f1125125061b7823306360bba49ec965063a26a249cd2db134624041b788a113c623cc45c822f0462268c30b82bd03ee07fc29281de926f0dbc450893192d60dc44b1492d82b2568a480c90113b5249e0108019011d249634186ee92030b2c403883d0f8a08844d1822f0462185c32082bd01ae249c4808105124a25ba480c021003224044818925011e2382493c22f0462268c30b82bd01ae1e1c05c941b1211249603a85790ace15d4117856f046231b4a7f94ba92471a34acf491f867a50fc1a34917ab1a0e3a488c0db2609243630394e48e87278c3c38a3113aa266c118839512ba2fc427e874292174264131915291ef086419483c291e70dbc45088e5130a25341bb89c891cb239449f8373130523961b8837d1291238611885088e57036c39548cf8d120cf245cc98513d20de44e448a79336278c1b889d4914308cc118836506ce07fc3b08daa912708bc447d51b1e2d22067d582611e1921f6194957890cf03dc3108daa90670a7c9ac482188820b1a3bbc60704424c1a3a1c0b929dd1c9e3bb8726893342a41308f6a836706cc24c472b8f024c12394c72b0e861ca226fc4df27f920762518a868ffb08843fdc60707851f9626280848fab0ac416147a3957a17e456046d78d961b5c3b94775996e2d4427d8caa87eb0fd4991453b8b4a161c29d466f808619ba391c7670eb61ba2363c6a10b751b1602181290cdf4a0c918466d91fe30da30ac049011d182e3bd9355075d167e27e88fe8adb006c385870f2b3915964fa89f88a8b0e641b244e3842a084c1088a5c893308cc118871106d90f1e2309416878b289c1d643c38f0a305200dc9dd0c2a167c00d8625078a0b2a0e6c11d059500a68a482952195008e8cc9432803727f427189710c16008c2b68029039a006c4ee83c3011e126430a866c8787111415f844d078618544e043c3878e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c37549098a0a130c2a681f52789241e01a8d668b6316c4ab5401b8036525a482c01b2bb9104e00d84128e13006c38449038036573a480c01b14d523ee00d938091e7006caa448ed8036560a472c01b2679238600d959c9173006ca6f48a18036329a073c01b01cd224e00d941485af006c16b461b8036186a433c01b23a120ce00d8f22905f006c937482d8036496a0afc01b02bd20ae00d91d28ccb006c8ea402f803600ba2bec01b0af9139633284e508d519c66a98d570ce10afe02082be900f0a9467247df84c641223d2c295053e3e9a1e7c58b079d1e3684182931f6d0aa601682a505520b023a2d0811e5100ae00c857900560bb417d47438d120bc2394cfab04c63fb2393c2012c1518c626281648c571c149db460f8b0e362a305c59529010a8e15a82a2852f1a7c14b4575808a48322b9c4c529a1159e3c394da8ab304cc736451d8e0a528a28ac5872b6902ae11080aa8a0f1e1ca9f4463815a4f02079c01b054a00b4079444d8a5620ba1d6c03b26510bee2ac848a854717bc91342978ad6118a0d9c26f29610666303862a82970e848ff414784de47da013c58b0bf50066118802d0546006413a81b3123a2fc405c8119088e110448489f9268227b200cc91d054606cc00c8199005a0e8c119822f0a4a052c013937b0a560684154890301b2087c14b80b9075a262c307938527921f040a3925f104e0c6447d925105f626021d6c44112390aa6225891c85470aa4151851c85530664151823104664adc4c181b317e2111c4e980b9120a00b44e4878721dd0a8e00c80d1036608cc1188199256e0a8a0d9c1b30af2159c2ba856f29750a5e00c819903cb14940f041b3836600b413a844d003208c40688fbd055106ce01681b30c12113400c82330462066495b80d108923ef44e984430f06273431888cb24be0a449b941b3889a04640d98977089611320d9c44d0ace15bc08e844b1336175414b414b83321e2c00c85151325009e2238996803306cc22481e50296009c00c893f01aa24520f2c2330462066495b814b11ca25320a5c1b30892052c119823103324adc01380191206241406a81e4829715cc07d82330462066495b8027003203540a582a397e2260a0a5c5070c1615cc0d982a3033a14ac016821101b208cc1188199256e0e8c0a587a503e21c9c41a8813105a2604aad83ad24a21d1417c88fa829708cc1178743130249744c7814b0e511d0e0a487298a32246a151c0fb004e006406a82a28a0f182c07d81b3004e006406a81990e520a8c28389928547084401680d9046202fc7de82a28e5306641198231256e141c4e84727805a03641d18233045e1e940f888351026556c1d687450f020c6c15693f11126275a283c78d0a0d182e07d82330462066495b89c9004e006406a81e5130915ce2b9837306ee26122b9c2330462066495b88e513911116352954a854f1a0c1a341b3888a06cc119823103324adc4728984836711144cb893f042a08cc1188199256e260c0cd81b3089a0a9c4c2802d100e20d492f8e450886262a153c02d0ae608cc117925d131e26144b1880704be098c41e82a7133a12cc59e45739232260228ed5bf005911160d98231004e00642228295126208cc1188199256e2402222c2330462066495b802d04ea25241be89c8857f193494f41b3836608cc1188199256e00b41528985132e0b0416188e50f0e238441a925f124106ce119823103324adc01682bf13a6272447281b3100e20d492f93730886273215fc44506ee0afc01682a5058614744b68975100e20d492f93730ae514761188926888b0afc4ac802d122608cc1188199256e00b44a688e5100e20d492f93730e4d0afe1188027003203547de8915055308c4a9641e584620ddc5f841b38032009c06a82330462066495b88e517e1066601682a5058211240f281b303321ca4154802d0a3a182c13a82bf0889182e4a484fd13a514764a684fd13c10afe39481e5033222e415f82a8888b07940cc88b90e520aa411890d50bf21d0c51142bf805a1dec470883524be209c9b98441139a4fdc4a841e5846222e401682a903ca0aa4016819913921ca43bd88b904622fc405c80d121de24120d9c19911721ca415482bf139206cc2fc89d5088e4d344e941b383320afc4e481b311721ca48c3851d0a26274c4e8822126b10afe0d988b9055200b411881e584ea435401682a5058208c415480d11f7906ce0cc88b90e520aa40168027046200640d9894d129209d40f28fbd01aa044415f88671275079637c877b2bce07949ad41b3833222e439482a9005a11144e48275033606ca222c729055200b46fa883524be209c9fb8445052a0aa401687291bea20d441b882727ee236445c87290332182c4d54445833222e4016823126e6273486a81990e520aa40138231003217e47de89d5088a0352393c44512a106ce9fb882d1056209c3ef881111da563c393890713c611149b989de833322e439482a9046608c40d9836511e6069c4508199137a251410984fb10663b7a0ccc933046608c41b281a703661ca40cc8449047f24bc27e8928833308cc1188365034e0aa448f80b9126600b445087290ef606641b386f5117208bc6bd8937127608fc4874937a6b60884224895892670aa4119823106ca069c45c8027003224c606a8bf0925f255427b89589253) (ReplayFast.packedGroup 6 0x520c57887e101be14c429a85331a4625c44bb816d19562b0c65140218e9e01042c3805904c6037c2de876d0ed216ec4c88ecb1c3a159490e87c9077e195c01087ed036e22c407185dd12dd264606f87e1a7c625da2b2c74f0412080c09c80410b0e098c29885331d963a5c90e87c9077e017c3f685650f2e025c01746c5a6a2003c02c84f50d8a26442418afb117e39d49f187e0917f098ca9146c5a6a2161c007805904c6037c298853508e21b7c26a8167031622fc1e5940b108a347c3cd86c50b92071c312816f19d922fe2988535001e1b7c26a818b02ce11c49a880410b0e016413180df1ce23444094805301021ebc3d987cb117e04f42e481c70c4a05bc6a84993a68632ba4c8c0df12ed263e27b8b0c931b010c96847e19a4e384a1a1c48f2429038e29885330eea0d0c27c84f716ad003e3f0800f01c6235e0508d948fd3164479f47e1801e13d416087e10fd216446c7848907962bec46b864d1b09262e7358bf71be5235e2c894208fd3003c6d947e1801e36cc007871d1b5d0b066d783bb0eba1d8c27a87370a661634160846f1b6635fc6cf871d0b4e192c6588d9f09b2366c5fb841f0fc23602160c75d0ec613d439b8db30e3a0b046d147e18d2a179491545fb882e25c2160c5310a6a080c29985fb1996333427c898316c60b0457945fb8a62080c2998cb7196212d427c8ae716ae0b06211941e84ef12cc654400f801e09062c685911e09003e02080e30a6a14cc29b800f1bda3c1413b8241053e0a546bc83f71c1a0ef42f180ad0bf61fd4a7a82611a6e4a5402381111d560b2c16085a72c1a1fa400f864508d517ee57d8e2f024e1f344258141028648c40db8e8b1dd611bc69b81731dd1090657d8e2f024e010464b823b1d161fd43e68241028509de27a85310a6a121476d86e709aa04a40b3818b1a6e0984a194241838e08d62118d78801f038c27a85310a6a003c22881290c96121424486e709aa059c943939f0f8e1f3443788db0fc6117c5658ec3083e1a52007c0410eba1d8c27a8737001e37546f38afb1b76049c3268acb11aa236c46e88150f9a1fdc1698143242e0d240db83951b85003e02080e309ea14c429a8533001e122c24482350dce135413085d702ce062c2358d110383048458d400f80821d743b184f50e6e038c3f0826104ee1c740078acb0cf2156c322864d0d664c44acb85d90c4a17ec46387f70476485c14a81c11ac22bec6a341c18382396470d93311bfd070629a853315f611ac67f801f02221852007c71d04c20c6c27a88d511b6237446b87cd0fee230c91c8241001e156c2fd86250bb21b9c2428afb1a8e52bc67f400f81420f540e0800f2912107c24e85e3116217ec2ce8ea2893b14d4299898e8383010429a85330a6e050c9cf81b70382059c24e898b131a169c45885dd0bc610544c7ce19290a3aba4c6cd551dd634524c5c097268e1e5c02f8d148483010446e87f704760a5446d87cd11aa205438e8261024e19349218143273e090c12081c1093a1e5c04b898a893b14c429a83bb14321274515498b8a6614dc45886b70bba178c20a8dfc84ef028402083a31d4e049c32683bb00be169c4c3929f0cea235440a88b10f2e0b4c13b80970d6e382a4c3c6b324f51f8602082390fe61fc446488c30fc21c7476c83a308de049c3268ee7286625969f186748fc319dc33c855b0c9a1acc1d185fb0c4a1762071c0071bbe161c07182630a7a01042118234874714d42998e27290a3b6211ac4f509122beca3382391d163a1c70987f30e3a19343cf414b853a08d43f987f11192230c33b855b24f1038e003858712ca001c27a81fb0406098c0a58d7901c6071c0ee8b088297001c131831b029614f40209489047250cc3f9816711920e8c57d846f1a8e375c6b243a389ea14c429a848528fe35820a5c00704c6037c27a85310a6a07ec101852701c6071c01e81dd0f9208e40058127024a1fb43fa87f30ff21f343de88c919a6092409f83ad0746036410b814b0fc22d7c5ae867892cb001c2c384f504c6261c6a880e3038e12243e48afb12c9261ea34800692bb25745ab4985a8de0cfa4c1c4b5195126067208d2302e2368a4bfc17302ea34124bec23d1a8525ee45581f1092a15224bcd4851c7d25de020950e92eb386c2478e14918322a43e196068d2b25d44608bf70d29230614f88c092eb35d46b0829509b22d624b9cd890a7a1b9c6d149719d661364765496f8cfe15f24b6c20903f61b6c36e819092d700740474969839239624b3c05300aa09724b2c1271c25258e57d8e1292c3147c3418ad692bf0c5c18c833505c5257659c8b4092b7407c14990f092b31a143c487050e6d255e64c84b515b525562c7871d28420f4a353c6a702ba12a24a9cb2f09f6315a156c2ad0e964d4a4a8c0bf26c5253eaa38318929b1344377494b844612dc986494989f622424a3c46109512516415818e9273144c0d48938928301bc66c493f817e506a49ec22501a2148449dc8fb03b924e611292aa926f088c5cb81da926722bc41f9572926308f495285af2a8924be07a802e92530cd49c6492786fa4d32490c51f0e7d247e29985110d922b5c3b9491d89ee2eba448c19d25be2244a11491b80ce1852353c4a71ade1a9c17049198002002c0a0445f8252117a2b7c56f0b5e16b4039802e922b0d6c1c9490f8ece)) (q (ReplayFast.packedGroup 6 0x32c2120c0dd00220b4423e8f051b5e192c2c8880d2a16071c46a8d7510de107c3f18ec281bb0044168847d0586090406e42c388460b4206ec01105a211f41ea800f01ba059c26882c31ca636cc094943304be4ad46f642c385a20f54007871d1b5e04a416194331a92097c95a8d3e858700f4325801105a211bc094928702821f1c437869508bd08fe8f6886f09810376008853105a214d426a86b30a6613d410181fb03ba08fc23e83d7001e1db410582090ed2024c06e8e8101f60c5c24a85a105e20bd4172834906a20af41d686750bba238416143ad91aa1f9c3e387b500220b4423e8db3075a35e233ac01105a211f405091eb0cea35e47068e091e0919d61df864b0e3a22c475385a71bcd168629885330629125616883d50ad63de218ac95309fa13dc59642d18b42003c27a868f09122bec3b884950cea010c1688e531c1e19344aa8e5085a319d40218209001e1da457d831525c61b147178ded05f20f3409385350a66210c42688150f9e0b440a0864502ce037423546c58412003c3b48afb062a4b8c1dd85350a66163c905884911921b146dd805f0fc20484235856b0c8a158c90747e18d8a482c42687cf1086010c3cb8143012e06dc0e38eeb1a8d1b169058843102a049c3f046758412003c3b48afb062a4b8c6c48db31b0a35fc2c782f90796193429a85331086212440a88c923ea19d409086b30bae11aa24ac7710412003c27a868f09122bec0fd818d0d8a12546d98d850c9a25546d7449595f6003c40b8e531c1e163c24a481795f614c429a8533102e0484093846b19fe38bc32281710b1e482c9688849036e23246e08a7e902f238c40b87c710860504905893182e234da471ccff1c5e05c458d4817902a205c3f0c64d0fc2490a40bcd3702e237323f0c58f24162c6c424832725951dc6104800f0ed213d4347848915f60c5471a8d8f1d16384c093864d0ee21f84688817102821f3446d8acb1d0d1f86093800f1c6a16849718dc90b4e017c17c91f5102e476c12f82488d1f1a3c02287718082363a362c6c5008600e467846c59b1e00d4688468f8d1e363c00884711ce204a40078e350db614c429a84d502ce4e7c6ad87cb1b921fcc12f94f51d0d1a3e36285930796519c42687cf00221b6c2ca8471001e082429885350ed2135495a85d702ce0c5c3478753a73e04843a782eb05c1029614a80a48d8b004436d85310a6a13540088471001e059c6ad83cd109a1f3c3fb8593047217ec347cd8904be35fa2fdd39f027e04a44b445a1814239942c98045246221343fb85a11dc636522d0c00f0022028471b84f5041214d43b4853304be09ac6e58d151ab64b8c629831480231da4007875d0a6a14c4101820b041207ec0088e4103224f743768689280e14cca664343891e0d0c9e7942688a72b7c57084f715cd0046008800f041207ec0c8845302ea05e49748cf088a700440fd85310ed2003c29a820903224f74a03875d0dda1a2456640118022028474b8dd91dce368c020825f00be0eec00785350a661634a7a87ed0fea1fe43e693d905f23874a428ecb02521f240a08797036e071c02c80971dd63592008c5af0022476202cc20b041207ec10189808023165427a85970915003e2298011001e13d402c80070d1e003c298853307aa4ad436e94cd09ea2caa02cc20903f600442fd818f001e08f427a875d0a6214d43b485bd00b21ba424293dd0b422bec7748d231c3a1fa46118e048bf7114c008800f047a13d43b1875d0a6207ec29985fb2a8a1cdca6645fb8bf61a3e92c848a8bf74b8c1eb83d51d0257b495a45a1841214c429a81fb031e4f74774871d1dcd124e69b871d1a65114e27a87630eba124c176873708a515962d785d488a7004424984f505da122c0fd820308a5149e65b898315cd124e007823d0926551434786892569124e00884f50a6a14cca6582f280432ae420a4011801e13d429a85330a6e008424985a100ca062c9a380dd002212242358571082a10a2249c00f0042124c21184f50ec61d740fd820303ba1cdc0714493801e06ec003802109ea124c2c285271a6e159424a848915f633fa2b2c1bb0a79149e0dd849da68a001a24ac3cb1092232442687cf0c9a238c33b81b70e2a038a249c1bb000e003c11e825d1a220154003826f006e037c2988535243a4dc43fa86b30f62491c26a41bb8c825012010c23d0ee21d8c3ae893103765512007c021000e003c0b6c6dd24f5008600786c526a20c6c299802105d205b4622816708ee11f427a85310a6a07ec10185fb27ba1a0c229c0e3083b108c0ee416d801e1b1423e805904c608240fd841d02da520c0c78a90883b14cc5d7416d801e0c6c9a886c50042197c1ea82330eda16f43b485bb0afa1774166847708fa01042c3805904c6037c27a853103f6080c29385370bf605b420e8ce11d26017c2498495082e127426d84dd08460e8c6b0869503ba071c0638a3b1a022d445a5821f0c521d4a20ec4d9077e003c18d93510d8a008432f83d504661db42de87690b7615f42ee84770082161c02c826301be05b424784531d1e22c420f87ed0d2a08da0b6c5351759008623b847d0082016429885350a661d3c0108d271c3a386c0b689751c2a328c652921509f2107442c416d841207ec299948315e2063c5808e18804311dc23e83d507ae016406f866b0042) (q (ReplayFast.packedGroup 6 0x1e6402f82c28123001c06f95450d6625da03bc09d0136262a02cc00f00ba016404880771a21024602c81e680ef11fc02c80771a4617ec69b40778ce2016602c809100ee09ac007805d08f2548c6c78e8b02e2028202cc76900ee0c6c3ae80910dda08240fd81950a6214d49ee8058814301dc1358591281e002c4b380552866235c0034059812201dc135803706363ba42c882390fea1f3402c8da31232503a048c00f00ba11fc03b826b2a4602440088e748123003c02e847500ee09ac01b847f2a4639c40488d8f0f5e1f2c542409184ca34f42e0407788be19dc03b8091093a0ee401b800f00ba0284105805508da0f3464b8843109a0a7c3e78daf0d1e3b6405e929681230c9c048845f0cee01dc69d948905a2164c298853507a2059c26a42d1806e1acc373800701be168203bc45f00ee0b446c740778cee0c9c22f807705a2354203bc07705a23a1a03bc00f00ba11e491c87f50f7a1f342c6829f006e003c02e846d1ce20efc09486951cd63dbc733807702811a56007841900b91a3e9038ed88cef117c338c00f00ba079c23c8d1083cf0c9c67681e7109a1fdc91c8d3288bf117c6918037001e01743388593084a48c46b287d91dcd19c6007867100b919d63f7879b290d19c62108e748bf71644007805d08e633c468f80410c9604a42fd845d091e345495480a1000e037c35c897d26e117ee094864b10f221bc3e788d512ca05022d0c26f26e1125629a85331991117e104875d03f61da424a845f0dd21a240c784e189262ad224ac091048216f4007805d0a6a117c24a86410a42147c2d088ff09c23124594860725d9168600785310a6a14cc6528cab16a232dc24788911909138619d849b990212d456844958a6214d429b8c41193a0cec4ab44938a6214d462184b5188d117e10485310a6a07ec0c793dc875b310c62384b31895090605082c11cca082c6aa816f8c8205ba105cc97053e3a9a048c1fb041236240c68d05001e0174105853504060eb4720824112fe11d40488add1c7e028424d43ad801e017423d83ac883b00dc1308cd68123001caa280911c090fde2c792c4875b394c007805d0a6214d4120846d09aa38fc6c484790d66192ca7b8e348483082c104875d0a6214d40fd82030ed21bb4120405982f20162193c00f084a0172168c00f08f20172161ce1324463722160c00f0842017211ac29f28c502463d5809081c7003c23f805c81bb003c02e847b08fe39d2048c03700a609840404051804a0a32008c00f08f60172007c23502ce03740488afb00221da4007875d0dd6038c00382f10b0e014462586bb1d3211bca338e8a81bb08d4008853d01c6001c06f954504ce0374193804126e1037606e847d01c600440039545046a14f40b882c11da621343fb85148583099c68885871dc6520c3f693671cc903760718011000e5514133853d046a05d400785350a6e01641608e7501ba3b4c17c88430ff24f64a2f8e968583004400787690412551411e831708ee003c008875d0ed21bc429e823501c605d427a81fb040614cc211841703ba35944b881c716ce0c9c59a40e38022001c00784f5058238d42c280e309165514131946681c708d40b385310a6a004429e8007001e0b0471a8ed3108a1e6c26a8011001e1d743b486b30dd6551400782c11c6a004400380df1c0e098c682942d01c50b0611a81670022003c3ae85310a6a1da4160823502ce0044007820b04121d74298853503f6080c3b486f104834f747204235802214f400787690412004411a9545047a0c5c00382630b0e3b8ca1987f502421f34270874f0bf6197c3a942358022001c2c384f5046a090413682c31bb61224a3389628587004429e4241802214f400880070b0e003c11a8e35079621343e7804509ea51c42448afb1c1d08d6008800f0a7a08d472984231a9209043e587f31df2394211ac0110a7a001c2c3826d0a2a376ca1987f50fe604a43e688c9027e071c11a86bb0cf21c741d142c188fa4e0a120c00f0a6a14cc0e3803b027a51c409489791c1d038ea418e3681bb13d42418afb1c390246008800f09ea1d7429885350ed21bac26a84848023024400780e300220904699401181ba003c00882d108fa024407183ad05820b0c20e83f7082e366a20ec0dd0c96004429882d10a6a07ec104800f0122063426a86b31a362fdc20f8cfb0ce233b21fbc00f02e2105c71d43ad9ca624c46d942c181c6024400882d108fa003c24982410e3a394c0b88db2848336bc0b88e5081c70044168847d0eba1d8c27a873703f608240078091031a14c41018533083a29fa06ec1fb04120044168800f01220634237847d09ea1d8c3ae8d9f1c7e347c0b880dd0e6e2b9a06ec01105a211bc23e8edb0e3a3b62048c01105a20f5c1ea809108de11f4050800f01c638dc7558d951d26372c02080dd04be28f2071c01105a20f5c1ea809105820eb406e80e304810eb6020800f0ed2082418b801105a211bc23e8e3f1db6375476c859104be1c7411c814b0fda1fd43f987f11cb21fe43e688c911864f6433b86790fd2029432283271c3637fc9cf835102420b92160c01105a20f5c1ea809108fa0b02048c065256a134404840e385860044168847d0eba1d8c27a873701c63b241fb841f0bca4c446bc40e3901a06dc07142c380220b4423e875d0ec613d439b853309b2) (ReplayFast.packedGroup 6 0x1af48bf49ad8d761b0c8c149ab8446076a4d4c4cf0321269e05f8b40934b449489086b9223d268e2dd882c934316dcb02497f92fe3ff24cfc17902e241ba4cec7890e7126460ff81f703bd241e3af87570dd507660ec8991168107661bf837d16ad074e0ec81d301bd1ece0b994f10cde213400587b3120d266ea9c8b4093332d4c1be8c86932f169484f4995889a15f24c8c3831915262e2c29268930706140bf80a8930306040c380de92ff1aec800411591f6037a084c1150212037a4bec5870b1a406a4bcc225034e07724bbc1ff040a04e24bac789105a1cda4b9c689281925c6ab3844e92df20ac916496d94ae299c1908a5892d32f3c5e983211895259e9e682f092cb254c3fa4963abd2312a4acd3b50e9d255638484ea92a700ec3e687bd24c9250689f81c71fcd24ce2c88ee2926316342c89078925747b443795a5001a116a47ec6650951238e3258c2891af222425d40dd853e0372448c29f0bc628ea43dc5e3242120be25a8a90902f0974170480d83ba0e52250c01f003a12844ac81b489d313a43f348099012402414990de90130a5414f8fc08c7318e49ed47e78be210522ffc7210bfd0d8e1b1828c83cf25840f347e388424ba408e86410fc6113a09fc09d038e00ec0648ec5027d1f8e22395670bb11f1e38480ca8adb0e942b68124828704a40e3803b047e1f1c0a147e1813a03723ecd205261652123ccc29d0ee70a6c80847719202103c05b476d8216037a3b4c38f04ce0e623b1c11d0c291d7620784ec8ea7105c45c474f9812300c2598c048de713f427b8b4e8daf06bc0d5802e81eb165c9ab8049082e110c21e80f5011d1b261b892548d8b07dc99f4695874e055c06f468f92664cca2bdc3390af519de11282408ce308a407580de8cdb240ca534663866a4a8a330c4610a165022264c22b02b2132232cc0f3057918fe15892f88c0701b403480de8bf704dc3348de28baf19040e645c18b264b122d8c0b101bd16865bf8c4b06422e0a003c0071281158e00385b08a7b001c36b4537800e5652077c00701dd14d600395ea8a67001c3014531800e3892270c0071d7112760038fbe892b001caec4493800e5642236c007125502a600380a888bf001c330444d800e19621e8c0072ad90f3600392f08747001cad04327800e331a168c0071a990b0e003863e84cf001c379425d800e198a120c007260504c60038130841b001c933420b800e23f2104c0072549080e0038eec83f7001c93541e7800e20ba0e1c0070d9105be003924e824b001c3b940df800e0832065c0070cc2032a048c38d0d1a0bd202ec00712820fca02cc1250372050a008c5ad170d003e32f8e1e800f001c02c8091064e14c429a84d5001e0174236816701be00446b08dd31a75037e06f927b0a79037e0088593192e4b3c14f8ed8812307ec104819103cd0166003809100b2037c6d140598386016206fc0110086001c048805900ea14c429981c319c605bc7748d911086213442488151192080c7658afb01be3874326844d248653dc9eb8caa840700441e4939482df05bc0088059001e017423a8ecb259e067e0b392e882df164c00840df8022003c02e847515f63ba41fb8e1c800f024402c800f0a6207ec10181e7000e0c6c0c5833b12e6311c61b8327112a35941b781c503b62ca2003c1e70eba1da4a1481e702ce1acc008800f00ba11d44b680072a8a037c2c2853d00864b3c71f82671011024602c92e904ba1da4258875d001e0174120820b091e0b0c23a816f05a21bb418d86b3033e19b404842d18022003c02e84750a6214d42998c3d0bae11ac09083d10b16163c782416f8022003c02e82c308ea05bc29885351a7636cc24a803f0c9a490435984b30d7a4f746238d890c825602161c2c324f61a244b684e0858700441e48d4084bb0c9c29e80110482082c24782c3000e3b4c42488c904ba0044769884d0fee48e4782801104823b4c42488c90416123c6eb83a28587001c161954484bb003c02e8d6108ea2bec6bc8dd71a8d0906120800704ba0b0e45f801085831f646f0420b8a6214d465285350a62082c9ee81fb041212c40c8831b001e14d447f8c8084cb019498f420b8a6a079c0cf8c4283cf4ba402c419f841207ec72d401185820c9c6a880111d16003c02e85310a6e16440cf844f083218947358e8724720a7c43d9236833f047402c4195a8923092071c1c50536377206ed239017b00f4a2440a18ad6158c2ea40918eba14c43b48cb52baa311a03bc5a711610046008809101ba08240fd84b1032100460488167001e017423a80e31ce2363c0948041273e1f2c3f980bd01c601640088e750122363c0b3800f00ba11d47388129273e1f1c437804100ee354420d8e6b077e14d429b92951cca123c3cc845b1c260ba462780a1033d024607185310a6a004473a93dd01c606546c786dd0121065606e85310a6a4f7434484b101c6003c02e84751ce201643ae85350ed214dc6678c4b0de24a54732848f09262ada03bc00f00ba11d40718e7100b214d429b80dd1b1e01dc0ca80910d124a5436e8e651c6a123c0ba8ab6832b037429a853127ba01de007805d08ea038c7388d8f025200ec23d8077077e08240fd8167032205043e387cb10de1fcc3cb80a1017b001caa282632439028602780dd001e017423a80e31ce2016429b92951cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c5b645618ad215842ea432395422f841918aa294130bd450482f09a5f17cc9e08d2f0519358601e80411f29336666c8aa286db1d84a5c836c97231d7c3ab86e895cb2a4c5c8831f1741257e1c08c66890311ac240493f95ca54ca3aec77b122115b63c7856c8ce30df449f466782ae257a02cc03b00b102962c680a481eb03d43f140bb8cbe02ea0d8c1b10eb90ea61d486708cc7055c33143618cce0d822b9c15d0ae501fe11e807e9aaf16dc092480b8072202a6aac37d1f9d28ee14f8a3a9aa70ef493b4d51844655a216bd4b305ad353600a924c865f0cbca954d49a8ba521250bc2a9142d351e178944d090d1566178855905e925ae00a896a9a8b30ec55d83291711350e1948ab491cb52cc4724d4188be12aa69fd523225d04ce09980de9a7b30f45d8929d173d34ee5848bb707022e7a69bc78f0dd530366068ad893bb277454e4a1f943e32121d8c77b076134ce345883293ff27fc1794d2f86be0bca691c665095531de1b98c76942f20cc50b44e589ca122a68fcb29186e0e04626432198122fcc1908be29a37527c625476dab3616b4a2583ee8237046c3b649d793ae0492658ccb117b509669d082290c0619c412c4d158f161cf2669ccd317f13446602936d17e53416178838905c919de1cc8677072133fe2588d6f15492a86194831d154133ee1958c4a99e304740c74ced9a2e070a512c7071449338e9b68c1c99c31a94a394cd9a6da2aa266bc7610e79334ea4d8c1e999f549413790b2999b302c1c08b189997325c7ad4cc9999209b41358f66999344841378f4a985330a4136825f2149331e78f826120452a965528c05096a300a658cbd317be522c58a430b85d60c2c6b549598962256248bc91707312ab68a3826f1ea1065601e8194865f0cbc5fe832915590cbe195832f15451b5e47d86d6995f53846044b6d96de2a2418f8b6c994f09ac12f8f2e98df2fcc92a8c0484135284637407f80fe0822637d3271065317e5ed936d17a5315e5f992a11809314e1de8ef2965725e41c84ae596562b441958ae48eeb1dd43798b5709f232c2627d57d098a11dca0c4c3d976e2ec427e8b0898534224131912098473d941379184964f2c9c1bf8b3086c30d8409982e4982b547414d82911f8930365d4832318bd2fde7a98bf184de45322f4c5850bd217125f7d36f24392eb61708dd097272a5c5d1831f1725277e1cc839505aa277a4fac9f50729124e24995990af92e6e022898a971b2e346254b99a116098c8984b8d865e0cac5594b878c2e545200dc01900361ce25bfc6832ae92d9e14e829521a52cd659a8f4096c7431414a912296bf0bb419e4b59808a16945ac4b5d852a0a7c7e44b5984c6262a5a7c295053a3cea5a4c1d9034e288a59fc15f10560d1259ecbf1053638823ccc7991ff11b5e36b8394879f01541e74b398166240420a4b37aa0a0d1a59ac2911ed12cbe2c9826127352cb6a7c90e896570cbc1948c8893fb0e641ca82e713f92c6e8668291224528a65f8837786ee28a459b837916912c3652b826b0a112c062f981248ee71dcc8c04afb9e1a0a7c7ab4af385363fba578c29d053e3f7a576c29f22652bae5cf925517612b365cf936d17612b2e6238c5d186d2b0e5cf8bb10d922e6a55bc78f0dd21dac55b4ac197622a4425a8bac957b2f1492a8ba8956f1e3c37495c7156d2ae61d28351038607ec1784ab78ebe0f42535d25d2b3635ba52ed3dd13b61686acd925c864b1684625832b0649295ea93829f052a3eea519d609229128c62639412945f3cb414e8c6c945b0ddc59244e589ca121a515c24d005d28a61b8837f167d0dde1be838306ee31ba511ca2319160de46334a258f161ce2511c37f06e231da510c44d04ba0bca50fccb518c253645a84a1d81624b2250dc4c70d62275622689d4943300941434a178bee15f21b6c39906da0e52509c2d10ba9283e058828c941b0a041ca4a0b82e2550a504c2d507291f1e3e38124940f0b9c09c4a058ece1d6c3764a018e0a0e524dac5ad2b3121de1d281250e1705bc38542078ed6081c256481b8ebe280222ec45d21fa44f48a89143024e2bac32b887688bb26d4094864b08ba21e4437881b11aa479487d8acb21ed26d68a090f5227e049c3268acb23c64792270c9b509c11d0e47686e886db0b9c1b6430b86161d0a501c9f107290a262f98288940317dc35449ffa89a12224fec711275127ee2d285a3211927de5cb836c82cb00740b2428986b20a224fac9390e2506662fc819893e7180c12a4109821202a40da49f1844a07724f7c75f06aa0c62399c72f0e6527a6354812493cb0e54a5c838e93c71a9419b857693c31e241d149df866a4cd24eec31f1731276e25894c893b3082412d46a783c61a9a385c70b0af9275e7e586ab0af925b652c896d254229924eac45f0911243e00d890e8e1f1c3c2be49bf851a15a44df499f933e3c940ba8f7e93a74f9c8df47338e6604924e8c51f0851273e7f486b91fd927362b183f28d531ab4354857c93970a9401683a904fe0d5c41580de93930a344e3c57105c927164828722938717c409249c185da0e624dfc5710d6126f636686d9024905960128164937704941b6825d0d6126de1ab838e936b0d5c06f449b893632124d8c6d30dca04924d7c4412b3526b61d4882b0ce12696346935d09111af64d289ad231a) (ReplayFast.packedGroup 6 0x120420686328c730b54189440d8c7210323b6c0292716325c7b6463986522fca319cb7716f22dcc10d92fa89032aa45558aa70f06181c319930111a1103664b912c833300a407f840d0b2e2a9465786390d461a24a7486ed0f1e15842ea85af0b5a566454a95df03fa07d40cc847305ea4fd4406440d8c8200a407f927b154a0b2c20685af0eda2332206c689059633940758a0528960af43448a052aee0bd455c8d46834315c420c840d090106669fa8c5080532f1c07f8a5b005206840cc8c2f29263cc20cccbc10b2e16f45e38029034203fc63e8aad14663cc43b982310ac228745f082cb06de10842218a9303324fc416a8a0283332e545c989dd03322b9263ecca72a112f065e08c2f03422ab47984bc1834200a45568bc09887110cacd4bf1a8960fbc66f85b5062d2c2e9798b0a978f0684556893f14652f0616580fb17823dfc85a8b2f23292f0614f858d1e2653f47d84aad823200a416549af8c422f02014c0ff0052190452d43b1955a09b41d84029935e30bc0d0893f00512cb6596829d052a43425e0c0f7057926be0d08641199e24fc566467394ca02fc5a845b78a42122a0d0cbc127ba2f045e381a1188619cc6d382b10b6d19ce0d08bc1178e310c5de85b7961a54020d0c423034111d63ba8bf6834331f423a81a1135e35ba23acc7d0b6e11845798bc1178e540407f8c2f0d1a11d447c860d0ce6114c5f84c7d978e2f04621cf332a0130be1588ce48ce719cc14a8c2e978f19040d04bc181fe1a246ca81a0977b0ac47674a9d803a06d430141a1a926068454e8bc10faa2ef4a944bc1961a06825dec25f04d60a7c78443f7a09244c48aa83f721f12a76a498a9c95e710942454af195e22bcc6e44a9d8342295c3ea8a9d2a512e765d389d085cb04cc1724a9d853e220254ac2cb152a339254cc26b1f092a5608682bc91af212435c88d691a7147c245482fa79612b233cc26f1ead19ce4cf93ec8c5b165c68643b38bf232da166c6790aa619ca0d0d50101fe296c07f862d176206842de882f059a2a5435194e9153a33fc4698de7151d0b3607f862d1762068456086a329d22edc2fc899e83432a6425a8bbd0d4653a45e38b95174a49b4a4793a324360ecc5ce8c7d17820b3441a81a1243d18b607f8a5b01fe16f45d88ac117661a8ca748bb70c5a2e7a4e7c9cf1fe12ad60568a55856a52fa4b1d02104c23c72466d1cf27960212316d2531076233467f40ff81fe2f522bfc64128a115ce60284f511fe2fca07fcb8501fe258c5458dd8876309ac7be439ba8a20b2a07fcb8d073615cc27a83b1176203fc5cf43b18afe3d44a848aad0b5e2ad42ea8079089629521cdcb850ae613d41cd86ef0b7a2ad46218c470d46086c376878f0f1230dcaa98c49189a17e4316874b07612eb625a8a608e77147c1cc439b8ae60e6c7998c4308ea16da2b9c573151615cc4b18dd9170916de90191cf094e12a42db93ca8ae72f545c68dd50ae61cec5568b848e7751443518c428ae737545c68573155a2b322b9cb851baa4a4c39d8f3318861a8cab2867d0ae60b2c67287d52aa60adc664867702c62eb26eacb8d0e760e6e32086d50b2a17542d78b850736377c1688dd5053e0a5414e8261110241ec23190889bab3754306829f08c63c326f6c6a528a1379e41f83b29bbf1654686c5d50b5e54a267fc5f90c5d1cee39d8cff170a34346ecc57f155a4ad4a844d0d8e76258a67fca8b0e772e3467f914b1ea24514377857f2aee1cecaba91490e3a3434225878f05524e2c376829511da432c2fa9403299934362bf85d50b5e54245e38bc52b0a2ea267fcb8d2aee55d46868cff14aa2ad462680791bb133fe56086a319fe1bb2686d5772aea2e3439d844b17aa310c6268c490bf2453ca668d0d073137667ac8dd79ea61c747ab4dcb8b5a175268dcb8924aa2e0a549ca9d15322a5c5498a8f0bf2088430394e68e77346c39d8bd512c6372a68dc73b1a36312c6ec86411bae1af26eccc4b12c617644e1917f1baf0a744e9473b8e762e345ea82cb0f1e1bb43518c431b9537567a5829d1ead33fe3c782ca8e77112c39d8a8b1ba91cee08c873b17a91db667f84430ed91cee5c695770e76554c6e44dd58bb2258c4e191469ba704cc1714dcd8c820b2a6e5d11f053a45226e4cfdf053e448a6cac6410ddd113636c844d1b29371614d901a9b87403c14f91bc86ef0ddc6e0d397231536ee64485c3190d36ce64b91969b5f322c64284f719051e666528ca909ee328a3b9c773053e1e624d1cc39134536ae13190be9b4716448e24b3d9f7a2cf26cfc3590721366e13191849b2b1c4c4de435386060d4c06f4d8fa336464486c885720c5362e27281249b1308cc47d4d8583ae074406f481b8ece206a2afc55f259904ce09781329b031e4472e4d7b835235ea6bfcd61120935ee28789f09af32dc460485c3180d35d612786c69adb2e0c9b68b889a87311c9b68c369887311c55a84b518852a7e5e98a9f06522daa4e1cc4b170a170c62445ed8bda270a2f8c5ed0be226c25c6cb851a8630da545cb8d15162e0c1968c4a9ad71cb45c84d67874627626b2c38306fa30fa6b0c5f30bde26f231ac3a30679124e31a8492999b01146b04c0d8e964d6a5f0c8ed29d12db66668bf28e771e2439d4aa383ee10f24f4c3a713d12a8680681c520d927764ee8c0c8647)) (q (ReplayFast.packedGroup 6 0x11fc114808701120344154893a864f2c7458740e7823a11f411480e70cfa1a2419c8d4108fe559c23b86d90dba33c41eb822902ce0aa44a281b107321dd419385451705039e22480e6864f308c88090591bb6461212cd17123161f847fe40e7823a33c422580e70f2a0bb400c9581066a0ba423e847f08ee166411481f928264a340c78dfd02aa0964a8383ad0eea316c9d0832704aa4a041588364875b112c3ca8019281213b427793770ebe1d846ef8255056228a43a742598896039cac0847d08fe11dc0b382591bfe46e41378f7a84b311f4946847f08ee096420b84ec84b333c43ba40e799e21664348947908fa11fc224844b0b32157c348857928d62064114833f0d520e9c0ab8259031e07fc07383ad0eea379a703c0d11aa137fe83691b3237204a4a1c4dfd8452012c066c0cd128937e665985c31969379e2ec89c3237133c6341822908fa1a3419f815719e1264e6f389929be72ebc27c8b089bcf12cc5a684f9194515169928229251a1a540c78153017605540fc82a918b625149d0832704aa4a0413f85448e2f189c38b4d65852a3f326abc50f03c12dd632c8ce496632dd45bb84f716f92c9e14a90ce88cb00942328d228d4f35bc35348179aca2c9a09cc2a9005e04e406a42dd85ba205a356d01504de3c5224ac6ad09290c5662d888f1e5a0c540e58b30964b316c4478f2d03962c92513ca2714ed32fe294852d0a5e32fa2d9c0b70109095e12b85b32502355a6efc1250b761c226cdd17f0b4a42821a1d17d220245dc8b38343214535d678f826f20b52b566cd90a295932b2456a4c1f84d609b47c04977857a25dc32c471fa2fa45d47fc916d0286415a040c7b10016020209cc8fb0271052e38f814a96231daca56461f8c3e35d23f0c29f0fc1286e3bd958889d302cc27449bb8eb2286a185c337061525ee1d289ba822f14a44bd4109822e0422250c51f0941247e3c4891e92b32564657414b8b12052a00dc7890035274e18d89d2961f307c60b84fb163d2c2e5878b0b162102de0fe8205016d2c565ef8b1509fa2f6a658ccb11bbe2c9a6f1ca550249377e6b28cb09bb3014409242bb85760b1a3b5c7590ed531de8a891450d72453225acb51169a12d453c461580ca1852619d43103b9094e4aa84ed04a62402354c6a9067d257e6f1856b1bf1257609a802e86ab0c141aa812485bb0e9416e491587260e9406f89150249253e0e381cb20b5230610a85488a8323042a04373986630dc1b98b288d531aa44a7437b92ba31dc4af834906f625726eacf8704c242f26e6c26f04c63cda497c1e3090503c6078892e87831d641e04dc99172063a4a7c94f067d02de05b86649b4f16946804d9582be0c6263bcc77191534f669e94ec93af1d644eb4d4984364bca6a3c1a909d9275e3af876713ad35061708153031d34f697a862e9a1b0bcc2448d4913fd304619d92e88ed71d7c3b3876b13ad2fb619a92e8881b10345b54b6d98222fd41ba8bec86c702c41b140518be60d7c028849c8aab03cc672402980522db42aa499ba4aa266a669cd3b1a792da65b48cd29927133c5494b6996d2324c1c18b4496d30dfc1be8b6892a3087c4a84673934e4d343394ae595ca2dc22aac029032612c42238555101933fe672863b057905ee5cf8bb71762291c0bd8b70887710ec02e4ce1962e4db458f4b6d84460aa45b645b1815e16c2653c0d3019e20aa5b6c8670319288e5118bf317d60dd460541d983b22db25f0c71d004d00a6223802883bf13141f8402980522f84352878f27e2190437581df084e056c55f82050f1e339431d82bd06be0e8a516ca2d17a12f860ef8c2d17c1243e487826697c319047998be106de2e24a814be18c8200a46538be0921f0aa43088613121d329e3418cfe97c3077c31286411e662f845c1cb8316d5077e32080290f1e338465341db83be10940ed4d059e022fd2653cac5194d269e4d38a5899ff1e3c4b086ea932f168c4cb4bff97fe4db460f4ab986be2ae2319c6a10c652cd65a78b3493ab13144ea93b0804f009c1e94b01a88a2c046284cfb807e5162014cca700521354a2588f8994f19047998b8915992e562908cda97172dac5ca8b8a98fb2f149b68ba897072e0c5c54c758e0e0e3a634c5bb10ed2fc61bc837f18d12f868908f4b223a422401c816a97070dfc5c14bc796de49545bb4027a44a009a5e0c47b05e92e561c18b0496c7531c899498f89fa263a39cc47b0e712c6e58d829d16c52e262588a929703341417a4b7ba26209bc7a6467f8cfe1a2c2be49b597622e7c5848baf09f223fa481c9b50afa240c6a04b7997122e2c5829229170120be6b7882e890312045c2436785520e9443b875f142e09741b34b73a0f6098479c4a9d803e2a72572ca47017e2c2255cc5f30e252aae5d985f9176d2a4e5498aab2abd2ab6a678fec9557111c5494aa7ab362fc2549c19300512816a838acc9407272c1c749dd857a3392466d1bb053e4032406d52115d51e0ea1293848edb04646e646c9849a3392319c75f0d3e285a310cc7519121b2465a448199f630da206ccfb17a506665bb936d16dd03fe310874101ee558a014c0ff0332296c2068199076200a45bb8a8916f61a3c5b7440d833203fc52d8029195d06660cc80290c8210342cb85d50b5e31f45b8440d83321db422181990eda046432080290b7a) (q (ReplayFast.packedGroup 6 0xea604e95a48743295c1368544832f164c0cb435d84de3c92141d3e527b508a660f8bf681d303a45a841af86423442074d255168102ce68f8bdb162a31745e940b1816204cc1ae89c880e702c41ae8ebf1ba5012e3b584ae8057047408c802b009614846a8404b805608a4059866302ae012c0268a3119ca0a9407583a9005a069447d824d00e603a2059c02b01662e5ca0f40b3805608a4518804b0a42110ca5a941f130a0bb405940739af6110ca5a807313a219da0c7c7590ebe1ce49bd410b8d06248205ac4c702b20642015c119005501cea3a83ee805700ac039820502164ae2039c11d00e600ac5494073823a08a40d7869509a2133c26384b1016a00ac0258167031e4ae414180730886337a039c1d90896176407d807318b204d2141c0b5114d063e11481af0d2a134426784b1016a00ac22585d9064a2034066912120923fb48a981c50542338205ac11d0056324c015818f2572112c02582290ffe2a4c2638ce5054a00b4226841909a21764141804d135a02d4207847b0d1a0e8462c847488f71224a4282f0889b2a4c21489d108f60e5402693f51171063e0158a9309a2131c02582292aae112c2ec8a930962059c8cc818e879f54c44cd8c0487431dd469f83210a8a14249a28d4a86cb097c8554283823a06ba0fcc961280d06be0158b96831f112c07d8325101a2dec79980cd150e3d54a86913480570474015418da30a3d9413490a282ab2584aa54153950e0af44d794c0826b03345664073a316457c7b383cf22d100ae11480732826012c026844b089204d4ac0802b128a055405a831b19ca30bc13f818d13a210a427a81d902a5063617688d30729054e796952e826b012c1148073009a063c0a98157026a00644a28155016a10a428584f513a211240fc94130636112c19f8ce50faa0a0c15a827f089a28b4272952f035e3cb20aac945031e05540a99325282637243b8841907bd04d61cc88d312e60cfa039c44b06361344267807319ca12c419a84c7101a03340c183a92b02012c2218135031a11ec34683a116d20f649b68bff1b6613f458b418d81660f642b941358886112c18d84d1099e01cc67284b1098e2034066818307520a94ac0804b05da02cc28f8419072a0d5c2a28c971b1d02ce2448429004304d40104073899e12c418d8d42804302cc2738020809701cc0688229009601cc08e818d032611e466d4259a29a41240e38fec83570d9449a40e79be62ec2039c11d00e50226a2f927d0d564a42039c11900962a4c224804b045212c426892b92aae01cc1198691089617645de8f331019021e1a889c7293101ce02592b9082e08a4aab84d107ae039c22580fb05e201cc00c89210d2217644e18bbd04b23ccc5c5407385e208a43628b9719ca280c48b404b80e60224025808703550e9e68b80de83570aa449e40738232012c07382290a420f5c22194b5283e35444bc8cdb2776105c26384d108de01cc1738d8905c62a6c2b583ef01d101cea5a941f0a42354426884c7096206ec0d281ff19b625e4ab084430636059c22580fb074e0aa40668ce5127a06ac152849900e61f541268545067e567c5ff855f0e3a41d48d7813f2035126603883ef298215a41468976874f0dbc18d950286c30aa401741af83f617620d5d01523821f848d540cd9bf24db46dd404b86c2339402580cd130a0e9c0c18229021a037c154844b09a21764237818b099e11e4258831b01ce0f541eb841703561cfc6588f2d1846094c3ba41ab87320e3c61c89cb035606bc5158a9486c3012c26784b110190336225804b2b020cd40c5818309a2133c263847901ce08a406684b10846112c40682f3021a345c67280df06c2126415c873f0f2a288403f86b10e4d1266b018f210e7e0f6459143a19e5a308c5de83a1254236eca9d8ffd129e2c5a1d0cdf92a763ff44a78b1e819b108c02584d1099e12c4066836f0896560419a831b101a0e849508dbb0a8a2fca1d0cdf9143d0c562e18cb2819b133c06680eb19c903360c182290896560419a818b0962345c5de80df06ae28741ca85dd0e2a2034447931118d9012e08c857904520474992928d0d2a504c0fc844b0932012c2de859727b617640fd86f517ba2f645e78bd30a5a1a741d0878523e2181c2218bd6809715e40668229023a063c992804b00324a3434a80e7089224842108691090a2ef40f18b252bb60c5224cc579019a08a408e932500964a3434a80e708960f642cb85651242108440b939909324e4438e8c4c8af30cec0668229023a063c992804b00324a3434a9413089656041ec84490d221d3c5de8cce87b32cf45de8a2e819b2e14114811d00960ceca098b710ee61124a83404b87b20cec114811d251a112cac085790cfa0db4354804b152a08bc06646a9823a0f6419d844b2b0215e433e8229031e0aa4348c3d70ea519f611482310cfa08a4992928d0d2a504c5de8ccf111e11243a7829f18d915e618d811d07b20cec2bc467d809602b44a245798452504c2248a048abf407473091c48a8b2d7487644ef847253d46d143d9845204740c78155264a4a3434a81f901ce112c19f8399071e1e2438389d907b2165c50943d999ca0a94016872315fa2a544e5828107b223b2276c399071e147c3839574875b1b5c06f436584be42da073c47d01ce04740c940e788fa11fc0738e0701ce) (ReplayFast.packedGroup 6 0x1df401b826907f61fb48f6858720f21e4c11a90648f27105c83584078bc6027445c8475080e108427d90728efb1df47d2829f20f11df681482690846548c832476d83c22c620a9ca87135e55740a9446588ca1d7c3b385f70ed51bb63c786ec831b1dd40c68b848eab33fc1654699abb6355c516437986f230fc5ef837118690de638a8bd106f20dfc61846098552329a1d2c1a7283e18240158223034e0e9402383cc8c470acc672460989a20aa409545c9a46e02749bc454d84da2e62270c2b50c4508060fe820109c1127e0158346883b00ac225841d151d115601e829328c110765d28ba31a922e821a5c02b258e1e4c165416582ca16c2164d293297a359a11ec9d7094d04ae4338cf68107299c53084b314c9015608e8f3d00aa435c164907f08962514872823d010604ac5c2423d85920d2c83f408381064394164823d20fd020e864902f00aa435c164907f01f60a2c0418f3c851701943b1405585160b2483f8055069709bc11e90e480ab0d2c86e80550b263af21a5c2c9188641fa169c26b1415020e137851502e2020a164c11d1e7a014c07d826129f6439a145c11d1e7908f6873823d053e04647e1423d8896325c4a290d6829301d45c441478b2200dc135823881071eac041412b9c0a1fbc3cd87ed102a1fe413780370b0e0c6c6fd8df7028e08f483f85a5083a4f0ca8884550b92052410b86990efa182406c927f101e204c408881f03e21d5417e812b0caa0d2c169423d828e38143f7879b0fea1ec43f68815109e09bc01b8587047a0bdc18083352182392487082c921ba2074871828b15210b266f794871c2e50d424f946c847b08f40a38e050fde1e6c3fa87b10fda213c13780370b0e473c86e8def290e385ca3692ff10d2207c9f48b8e828f38143fa87b10fda20541378587028e53f486e907f239e0bdc18090c11c920b24870881d21c50b26041828b82e640ba0d9c067011905a608e95508273097c77140a38146421c09c826104c63d242eb9118827306cc3fa884b027205a488d828b0b1a06cc3f888c30fda47b420b8421221a445404e91fb117213ecad241b383663f74674911a836706cc3b69118836706cc145944122150a2e2118fdd053e446a0d9c5870aea08dc885816988463f72038c0710a99028e051911902d2175c7a4416982d23f74a4980a30c8244620b4c0a305924462051cce50562430c4e188031e9209bc67282b121860a9420287ed23d625742c38e2d1c52446c2f2827b0012028c04f828b0366085c81d8169279125764018f4904de161c67282b121860a4c11b87ed23d626b488d480399ca0ac486182b7054a38ac032911b138e037c7ee8db7100648644258049027350ac88540df80ca08bc023842d022205fc0c289830272257406f49c785e2339415890c321fa09b44ed85bd056e38ac5b58291052644147ee842d02224c644c091130dde271a4edc0471fba0bc41498b6a8ceb161c13786750809271e3618c4a93870a5488d42c98592446c4d6880310961904a15894522150b26164911b006e03ec14f89c3018a1ed48f58ce5135b0a9415889ac9387027404d910d0c7e430a4d6cdb72185260e4c18d4c81eb246c07a463d889618f221dc1d7087636124d1c047263225ac08783cc9337010c01f8fa48adf02ac1da41a383fe068c2b749958e0e50da4bbcc3303c125860a98740928b165c2b244e989d2106c0ee49358bee19fa484c61b058d226e44d92309203241c39b48fb954e365a45cc03d19e608da0d5c93504da06aa453c02b0679225608e8a929033078434a8b188abf078ca0493bc848309042af481780560b2a3c8c79125cd1ffe03a8a928f4322a40f692fc8f2b12cc43547718efe1de4610473995da3f82393d3c11bc509f62f2827c8bcf00fc2f346c59f1a0a547d1463d97f600ac22587a117cd14763ad8cd6872f147498583968b43024c549454d8b5a48ca29bc6e30c7a1762282c50508c224242a6875f291914d609283050a6d08de01e8236851700dc6f440f3846220ac146828b01e614d224cca67017e2d521e7c18b25d1023e00b801f011d0eb61f584ac86ef1b1460d42ab82321d4c155844906360bcca8982d5296a248401583772a020dec7964377889612641bb802b16062ffc7968c6d0e4254c21b6d4e316a90aae2218449063600ac22582e70ea6297408c8ce5021a047c09a85a1009a0aac1c68389075a497439c836c875b3394152802d06de0c6c22583070faa566c12680df12020f3a155c02b075a49741559193199e548a1d6c2a5005a0c1c12683ac8b43110c015844914ba105c3b885a10e4d1e165d384288ee3112c224813501f6105c39392d5081d1d4e01583448e732e9c39343cf8056112c4ed84990a8a0f3a1b6cce505ce0db2393c02b089603ec26a93dd0daf04d4207436d86da07f49b246c5a5422fea10dc21b1576086461d46a990de116a34ec81b06311a5634a8c1915411a5682b8ff9038e45f2348c609260d19f6602889517e5086e10d82211565103e8de840f201d01ce181807301bd198e6718bfc8af340343f091a28ad7122c24484a30fb1157e6e9831889cf097455c812489cb1cdc56b89a2895f12bc4e844cf8b4a0922257c62b0fce1cda24ccd79019a2b0a23dc59b0e8511d62c6930f19d10db6225836d152911362cc86d91ac22652207c7e12349)))) (q (q (ReplayFast.packedGroup 6 0x180e68b86028197345c065405d9a2e0172255cd170955001e68b80068ac7345c2b1453d9a2e14f2299cd170a6514c668b8530893b345c24e446d9a2e11b2054cd170151117e68b845e87a3345c1e843cd9a2e0f32168cd1705a10b0e68b82c284bb345c12e41319a2e04c2106cd170419082e68b820a83f7345c0fd41259a2e049236ac393020d17be9e284612a6d15b668b82a9248a082c33f439b80ce237a1b8cbf118f60dc464742dba2fe3d8c8ae8d9b116909966288784839f2dbc94e8b768387073c8e3929b067200ac0e188bd07361b6c36a81931a2e023c171846d170e02820e1c1c306721a9401582651a6e0b2a132d1c70d4a00ac15492b30ad9070e94d82db1262471c19c82a90d0e13441cd85af038615f430d85ef26d60994944439b89a20ce4352802b0735070e68b85af0e1e070a2b6c56d059524c619c86a512620e9497289de9263073c2bd8390918f0e941c841cf918e073a48fc24f19c9231e94d82eb117b1a9419c802b0596134437647df8fbe416a448c171020d1ec668b87b08e171d7c385487b954a315a434cf1b04c23ee2416c5871b4d045668b82230229208626286a32789204e68b89a2902301240b4422b845626a2407cd170056061c1e644858842121207ec1c701f9041e083904f08461f7c82d8107209e3e4c40780f51e3d203e03a87df20b6041c827880f198e19044a2480f820e413c407842120b1203e083904f102641723efc107209e41742de87df1aea203c82c88111f26204e06f841720a520460838423209d203e0838421209d1f7e083904f0fbe4174211841708423e4c829905901be098c30a9022820f203c78f879100ca417464b829f052a3e4c083902c8f23408c3c888bf20b51e46811881120a2203c78f942b1086213c44b842b0fbe4ba4320927b0f22113a408c04520ba162c918884d0fee203c78f87df20ba554402392391f25203e40780751aea548a407c6410fbe0b2a2fec2950bf9202e2cb8dca8fbf417408c8f93053e047478f87df209e162c22580fb046a202c663809b0faa40b23efc7df02323e4c08e8f1f006603ec82e84170842414c82c85e31cce1ed43df91ed118e33f4546905508ee00da3efc1191f260a7c82e414f829e2d6a1becbd5186e0df459447cb888620823ddc7bb05360a7c8c747bba03e0a7480047b9898a577a3d7c48f15b91eb620b843c841f083c51f8a268277049c09d47ab83fe06a4065477d85a21bc22f5c7df20410a4614e829120610aae3be9160838b071482e8fa3039641c203ec03302e601f209ec5eb2516477c67e40c1838e3e0a03ec13d00fa002400587bb018104f63d787ad0f961ee4ae4813c8393112c2ec82aa838b1eac0e481c5202d1eae7ff81c7230d04fe09f91728f43564c5204077877601da3c9c30713e51df614e8b268e7b2b5c57e46cf85ce257a33ac82d0e7916e61758abe81030104499943301021fd206fc58d01bd08060ff820089c317bc27040f781ee2582028c75700a106ce02481b2875b1aac1d64505898614122dac2212a3d124e4ea848a84a713444dd41a1882e0682117c22f04a5081e103849289571c1448f40518ec20142254ca890056291223acaa71add101e3d093d0841f083c1088213146d0fce25584a90b6a0fca1fec4b114b50fee111893a858b0b143bf878119090b1665a8787191105ae268809281fb00ec918884d0f9e179c006813c809f0bc49fa944c806f41e4027906501fa3e9411a803720ee175c0b58f26806f41e4027906501fa3e9411a803704de098c7939029058a013c83283fd20f2162c07e8fa52462210c8f583fa81fb41e40279065006e03f42eb8f2702d6518c4079029059603ec59740fda0ee00dc07e94af1e4d0ff6027804520c905ae13088112051014e02980390b1636fc13485a5108605aca3d83fd116a1fe431482170d9e37c207ec04f268a4192027c41720d61084839907908463e94027893101bd013e02785d71e4e165c01b82610aca40a2027c5b9009e105c835404fa0f2013c67487ed23da0a7c83b8587080d013e0278f27023a03f206fc09d19d2037c43d40fd809e3c9c83b82630c2a40a206fc5e3053e22e427d8474809f41e42118fa520ee0a7c2c0826f080a1fb48f68792806f41e401b90330bca037c0278f270c4a0a5407e4037a0f2013c79386250c8241dc01b95cd20ce203c33a45b988463e9206fc813009e09bc793404f8bae41dc06f80652052098c03390670b46013c2c3862520f21df47d2803d14760a7c68085e50bc60a942dc477d81be019c83384230f55037e06f90670ec61eaa2dcd03325f241aa06fc44b01be3e94023955081bf037c31285b920ca105c835889120f116e606f85b91f4a011c02285d720ee18944c58b590b3a40a4b0693208b73037c11a907881bf175c83b8587089618946d8826d04c6246c826902920ca49842dc95cd1dee40cc06f877d20f11eae83285d720ee161c31288690f56521a434c5d720ee0f6c225826d04c641348148065170e2684049808f263a05fc2568db10c86362a409c64120ed20466728641054a0ac48199079059623c408c8fa4901f0a5461790329007019490c47b18a6607ec54947ab9b6a22f23bec5e51f4a266c14c8cdc81eb047407a43fb85620a946db9032806f40a43be80371f4a0fec211906487f709a4a314037a052) (ReplayFast.packedGroup 6 0x33a2025c4130ad20eb4238804a846b001c297852b0a5a14a42cc823508ae13d420b84ff1956327465289f90cba06a420988a103ba0fac55144ff846a336c11381dd0352001c295852d194611dc23e87d12495115e003847f046a06dc0388da50076105c7788eb7053e56cc3708764846b01c420b84210a06108420b8da51b5a3664ad9886110ea222444e8235020e001c2cc852b0a5a14a423b847d09fe36746d0871508ae116425d8d830c8a1acc35f4503800e11dc16081c71d9a3adc8f095aa89470a6c61244578a5635c4439885f082e56cc6cc42c18a5e14a45a5843f16a108d6295852903961c84281407180e234e20e0c52d0a5212f44449516825b195c096845680e335cc0388d4f0086001c296852907a6210c424886f111256ac6af84711ac612f400380711a9e010c1e9884310de56ac6af84711ac6059c0b992e919d501c600384771abe56ac439885f082e3564adc8d72800f08d40e08d73000e01c41608d5f08e635a444c84171ab10b0611a81c11a7201c4295920110e6217c11a81c11ae6001c20b95b91ab107062118006828f14b4294817310aa282a008c7f7028d001e2a581c1002200e45138071058216243ee8a2b10de128cade841b000e482c44f8ed7109a20743fb8de504c224ca2c4c1c1002200e48fc8070894701c474d889b1d490b060388a371b49070603882351a9e3a142a581c08023152c11a80710022353c74281c19cf2226420d8e68802328a42a580111de201142c4841b1d6d00465148071145e010c44d8d31008e004477284a312c9004603880431136284c0e08efb092e37942c783cf1c9e00447528a0510b21fdc09c40118a96004424441c1808e01c4021889b05520b04ae18ee51d4a019c04681670302061c05481c1005d28de44d8dac945f36b40388045113528a62a58045144d284e5148119046a284a514c54b046a28a4517489b8b1e226a514c039145128be08c8d4e9457282c91f920a800f01c42c79231109222742c495bb1d9a3adc74d80071db928a608c8a2780e2163c11a8d731ad2226e44d95ba93a300e40218cee92cb05a4752489f9dca368475880430b111f762968529294a05cca4a458990b656e22a5c23500e2109420c8d731a9e3564adc91ed1086482c69c43f192ca3be211ac23500e20fc401f85890fb908d61f880710a96227c20b84211d6e3664add82351df1227e2a58e6907e201c420c8e792b761bec44f454b80e20fc42978e1110c22274add8a271cf20fe405c852b0a522744290850b0a2e33445b28cc10882110c2a58c16944f10842978e1110c22274add852f1c2221943fb8ef91b492816297852d289d152e2fc80bf14e10fc61f88e85082e3b0404e83f11d0a01c4297852b0806218443a889d2b7a3b5c6d68a0508e63bc21f8c0710b1e00fc5138ee505824df477d8ec109463a941f895d11dad128e038852d0a5236444218849109e222450584bd033e34c21f8c52f0a5616b421b83ef0043118464d4007894610dc1f88cbf0042152c0034a27807e01c42c78a2725c23b5a513d5cb00e214ac29495d31092227428081c71b5928863fb829f0809287e2308cbe9427047467542c18a5a14a41604a058a5614a4ad6476b8ed64f4a46bd23f17d10b0646b8d90846b1fdc44f40fd84da09ac69540719e0603f41608e8900e23aa46158a0a80e328146bb82c11d1203f42c6823526fa09841378ec71bd601c477f4a0b8a5e14b4ad442c18582108c6bb42c194163bfc2cb82c101fa14bc70888650c8215943fb92eb1bd5282e14f80fd0a5e10143f691ed1c220b0620b8ec681fb34d408e8d3501fa3bfc07a8e89140a0b046bb40fd940a35dc07e8e890842105c77a8ec701be098c50540fd940a35dc2c680fd1dea10649be8ec681fb28146bb829f0b1a4ba40b380fd006d282e30a8dea940b28142118e88940b24ec20d8ec6927714bc29585e3080247b4421942a8df31be4635424d823a09340158ac480ab026c04e8054849b2814672824d044a04641548521276624ea502c11900560c6ca258a93089213542908cdb084d183e35d936f0c1d280e10e9558937f26fc39349f38c0e4cba4efc5251871180e30188b493b7112c2ec49d98bf24bba4ebc3f107de007c55f9400926b01fc49a49d5a6f616ec33a49cd85720b1a4ddc9bb0e7d271e14f86c489df487427749c3a0de0a7c7ce49bda1223eac810908f028642524ddcc750e6d030679280c11e3104f68159047208a3e4409e904293632c645f58c0710522fca4d7c5b1278115364d4872886cb2e642a68364935b097c13690ba9353097c1368fb48f57345c3d547939a2e1e4a0e4cd1703911df668b877c85cb345c17240ed9a2e03b20b2cd1702c910ee68b843a8b63345c2d842419a2e090211ecd1704790b2668b82c88e4f345c39345359a2e14d2039cd1700e50d4e68b83528163345c05844e79a2e139a226cd170899268e68b8d7e86ab345c1aa499b9a2e377a4c5cd171bb1095e68b82569207345c48144939a2e124a0e9cd1703a5014668b80509307345c6e949819a2e2a72099cd17026517c668b85f092c3345c6b0495f9a2e36122f6cd170bd9257668b8d668237345c08d47339a2e1cca084cd170211094e68b82528f8f345c3e349319a2e260245ecd17139922d668b89d88f0b345c4de470f9a2e26c20f3cd1703cd)) (q (ReplayFast.packedGroup 6 0x1e3c0258366824346643b0831b05524a0441787c708d608b40908379036e1f7c096887a828f1d844ee41398d9a25844d188ad0b7504b61558b2d166a05cc337411380961c2207eccc915d503b61378f1c80e3333c0bd405381a6033c6ca8483240a04dc1af86588097339430f833c8043257c1ca400b81a6033c0eb802f02621222003c4b106360bcc19e84d31a8500160e8843a8003000400585ad000e165411a85d4800300040028e95000e053c000804b0846398ca15884310de56ac6c9400b8002012c00580530002002c6c9800100163a7c0028e9501fa001c076814e801701c4010800b01fa044c7258ed105a636a2089c021268a03f2038c00501fa01d40058071076220747994071aa460086003802103de01c42388e6e80e300840f78e7f01fa09bc2c3800b1c6607a40b88144801701c401081ef1b1a0eb4737800b2b5501c607e800500e24d147704071800e01c46d495b108e23b42038c0fd075a1024076807081fb0014003812d01fa044c6908cef2856210c43795ab08e23472089c147009600140008e9502264c7207ec12d000a012c003852b01fa390c20d8e391b0e11c47278e3d16c256aa07ec12d027216140bc80fd1b723b8c6774179825a04e42c2800502f209b40cf88650fee3b8c6d0419f800a012c20d8eb12b723b920bcc001028e364c09c8001028e001c28a87ed10de56ac0a7c4711d21051e1cd804a827300040258e9f073634aa096c0010096001c010812d08fa398c08980bb07d2062c4328d8d1c661fdc28a8e7e825b0084003847d1a1d03b6ad78dbe8043001402584231ce500160a7812d028e001401080070a5a14a42c980ed1a5616540bc8d0302ea19042b283e119ea1acc09c888d097d05e6076814f025a001c0b68d2a829f04b400280210086001c2968529029a053c426884902ce05cc0ba87f71112340c25d86b310c634c41968d08829f001401080430a5a14a4a4a814c828f00040768d13025b00840cf81c081db0014010817303810086000804b0042014e2118e6280430a6402580210736343a010c29907d200140b9852d0a5256dc4304005809600140a7400b801621ca002c0050a5614b42948ca500a632aa002c52f0a5a03b4002852f0a5610fc010405388c20016000804b0a5614b42948d9d1b26104c02980bb02ce051c25e80050d522212029cd9d0a5a14a44e8812d1b52014c4c384ba825b33bc4e88d9d028e01c40bc8d868177019ca6b4071800e14ac2968dbf10861fe4437845b025a04846c180bb05ee0c0403843e18b2a16b42e841478a5a14a425e80538a5614b4442888910de212402984588017217c1f4400180160a6402580011ce60fa442e8851140a371c6c68147092e343a000c04b08360004427884307c2214c42f852f0a5657042a8840087c329f476040018096106c297852b0a5a282c50283e307c20024000854f2462210c8f684031a32125c6e744138232012a005c00b05320eb4737840988123ab449d8ed68813106c02543eb8db649ea1f4c04b08363a14adc8e68875b11c4003432d853a34b2005c04b0846002a0f7c47d000d002e0058d8d03de002c73995ab10f221c43e78851140a371c297852d075a39fc19685a302ce24641f443ad9ab6001a196ca051b8e012c2978e7f1c2e10b468741ef8016012c296852903de21c44288887140a0a646c68dc7028e343c25e80470226019464842998846012a0f7c00b2b5607a6025814f88463632038cdf11af9002e297852b0a5a01c422d8459000a002a038c52f0a5a21c443a885110920f841f1854f1105014e2a992308017002c2a9947707c5012e0f48419029e012c02981ef029e10fc297852d1931014e0a7843f0a5e14ac64d404b80e2012c01f852b0a520fac14c8053038e140444e926280a7053c25881e90096001c3358d93086e4c242048d7d1b5a33bc0298da90986342a14cc0710096001c19682991b5236b46f083ad10850a66038804b0a5614a414c4409829e07a421b84c328bd0fae6d2804b00e2001c2388ecd2b5621d44248de11de10eb64278a051ab635f2196c04b0b0a01c401f88d7246107a603881e92b6647b4421942b009507a60f4804b00e214ac2948eb71b320a660e38501113a545a0f4c517029f14ac294814f03d22d942978cc100e2110c53780bf182d053e2858299089607a4038852f0a5211040a7429980960f241d683eb03d201c4297852916b6330c1968299143e102464643eb87d614bc2948443181d1026297852903d22d6c3a69409105231e21f5c04b0792113c1d6c40908510cb60388dad038e3bc20f4c52103d2012c1e4852b0a5210a42048caa8583190c09241e9858214ac294852f198232fc02583c9000e19ac3a881e908320784a6e836f15d23234230848309621314662832d1a510b0629585290a5e33040d48cbf0a2613c20f7c5050eb207ba11ac4470a5214bc113c441193907be3ab85ee809714bc296852900963294076c43f1931012e11a8d8d00e2012c0768e79038e0b02076c5170a5614a42858caa809714ac294804b0a36143c655404b846a14bc294804b01da327421b842881db14bc29580ec809714bc295804b01db089c0ee81a9087e326a025c2351cc6336c03880070a5e14ac0f787470a5232ac64e89f90cba06a4a6e80ed15c22994642887d009616547428e7f0b96) (q (ReplayFast.packedGroup 6 0x1436f8423084a110420d844700a6077c037959b07de15aca00898480bb02ec00286df0dce108c21284410836111c02981df00d601bc00f878f066e55f41e894c109261c14985802113fd001602e868908461104acd830f0d06109420d844700a602ec0ef806b00de007c225839b0d66333c002884112be0f7c16d930b06f1001622580bb0736108c220959b061e014c1548ccf2332111c0ef806f07da268c42081b7000a0a445ea41df8736566c76a81df199e0c6c566415b93de0e440ad838e81771104acd8423089600a494a80bb28be132c1a040538882566c21184b100a600a494a834080a70e6c258805300bb1104186405380ba1104acd844708460aa418786cd0d0618ec3c28689063612c4acd842508460cf41a9805319c9017618d84b10882566c223842508460aa402e833b061e1a0c09583539a3e334c1cc8f2c86835144ad38028861f1b7494a802880bb1104acd878f05522adc2e685cf0c6e4a5476a8d0b00ba00a400f890303f61c34249430d8c822ada182ca5d06810b8e78c829d1e1d0b861768af285bf018421e42d9890a121a02ec1fd03ea110402e42bb8fe6156c3cf42ab85520e443858dd0854f11f423c91c2851b0104146423f847e1ed43b2428d92661fd43e687ed10de28f490084fb240d04ce155846d004a0a1c0994233815a4f1a0b7c6810cf6186c4f0415b8e021cbc1c5838d0e061d5c3b0846d004a0a3435a875503ee28d40ee92050e5a108c244413da44a029208dc02b05d20a9a07bc7731031025636e8346801f1cd43968b7f0cbe0bac04a928f001e50c439a892f01ee00ac1a0811a812b04f40f5830f060a003c32f82eb2862025408d80f6812b04f432f82eb03d60c3c182800f2862025408dc11b152502560b7873505d6003ca6a8351027a07ac18280950cd6168428c848114ae293c6018bf318121d3c473413d99ca08cc449409585d6003c32f87310e5a35bc2b186af03d608cca1887350d16224c2b688a100ba047c163402f96fe1352007c00f012a197c175943100fe047c0868abf074e0d4c18781eb02c600ac225860b0892553c26a400f82de0254258865f05d650c4398802f002e2afc007815b038604f428c848104a7295c688415ba5d200bc0b780f7009904f61aa85310c760aea04ac65f05d60b8400b802f05c201fe08f810d026500be34587310e5a197c119813d005e01fc1d1402f8466197c017807f90660b2a017c2eb01f20e3c39a816f01ee10a4398813d04661cb44f4841103d61abc182865f05d650c4238809502b62d0c03f82d90cb200bc1638447005213540c3820c827b03dc0b787350852197c17594310e621cb4a2182e10abe0d44012843903d614f409e8441059504f621480250872007c20a856912f6094c261834119ce113c12d802881ef0bac07b80f9071d04be8a291491fd2037c89b40f785d60b7c16c8683067e0bac0b782df05b203dc09b812f06a20d2439a80f90d0611f400f8a9319ce1464220841707e60b8c58c89690e9e04f48a281c71fd10b8e1928a5681ef0b7c1a88599046611f400b9561082e113c23280f70f950b7e2cc865f04660b8c484865f05d60b841a8859904660b7a171c65f05d60b841a88599046620cc16fc1eb082e206a0b7c2df0cbe0bac07c88e905c205bc1a882c70e621cb424a82330cfe224c20d85f682df0b7c398823305c607ac0b786130cfd0b8e07c82df11d208cc32f82eb05c20d4420d839e80ff1cc4396823300fe0c342f6867e85bf197c17580f911d20b8a168c59505a217520adc8a1081627a207cc0f908360d9c1c580f9174e197c1c682e3004a0b7c39a95ef12ee07dc21c81eb061a1d5207cc367071a0e2c398872d01f214d4165865f046634ca07cc65f06ce0e341c582df05c6056c00f802506da257c1d681eb062e0ae415d844101f10eb61b3838b0cbe0e34171802505be056c1b6895f050e08cc1cfc68b10350a1e159828686db0d9c1c5865f071a1cd41718017003e08cc1fd82df02b61a2c1b6830d0596339c549847d00510db632f823303d60c5c41989cc86cf1a2c165878b0a4626541b3954d28850d9e29182cb0f1626544c895f50cbe08cc9bd86750d060db44c18223068e0d9a1b6c2e906cf247c18b42ab856a26e2148cb2d166a0aac3d982910f210006000871686bf000492b432d800247c2169c001073d07c600081f08533000447a4235800222da0f7c001116507ae398872d024907a611185b101e507065b58bd3153e103418e81c3179d067e483895c82f313542d0414f89c619cc4938c8b14b24efc4a888a503d64e3a0a3c1d90896051c65b8a6516a2321460280bf0ef6506c06d8226828f0764225814709fa302c5348c8b017e1e1ca0d80db088232820a3c5b50eea07642258b57163229045a08a1b24aa20f425887c5028e053c0828075165205e4aeb87a082f302e425882a909320db42598b4d251a4ecc9d5414f8896290406d8138828f112c5209385027311045a5412daaaa04842da812d269a2d02096d555025a302c4938c8a825b4efc45288a90fb61f0c8f381eb025a040c527412d924e254452c4121996e29945a88c85180a1dec33881eb1aa9044e341865b0ec21b3436f844b0552108c09c8121040a26443f288e902260f7a090c42309061e3c22582a90836111c0a3842d025a044c090412d8ec2) (ReplayFast.packedGroup 6 0x21bc237914302c704a4260415f882e44f2076c4231fe202940e388b8814b3fc414f91568073029401c8421207d00e682580a502be00e482480ed1b7e288442640ed82c602940c68f1d023a00e4076836f014a13d42f1819b2082024c0cf8e110856566ca2f85eb0992315451d419f807e216a0cdc09d007e162c1e985e7108621348f687bf2b4a3844733819d085e14fa01cc641039a3c741e48038831b106482140eda07a0a8464b40a5814a3e440b180ed192e40fa076c0a51f22411c82580ed01be105c82140ed81da19040c640eda092066c076418d8b2e159407a896282c70a7c825408ba45e022c6db40a5814a058c211903f07d641240cf818d1e39067e24b819e814b108c81f8045208e412c01b871d1b22213442488470fee232446192170fd2029481e903520560d44a1d9441059a0ac4359927b0bd5058e211903f209604640b19463053a40f401c88131e39058e0b190490232108c81f942b1086213c0ed85950915076e32085d90aca175481085ad04c2410478e889725d210ac4b84163884640fc82581db03be170c211816283bf162c1e58847118617f45ac902b185e40820edc423207e076c002904b0b160f2c422879b109a1fdc08c853b2042077c14a91f32055077e20284971e39076e8258c09084640fc2c583cb108a1e6c29d9021052a30bc815419fa04222fc824419ba096108482384172086047430a85eb01bd00e60cd902b207e00e482583d3052a1e720cdcc2f204209840b1418da68a40fa0b1d523207d057e2128f9082b7231c1cc412d920a1d0a089c57103fa081433282e5050a0daa062cac91725024604885250d06567c5c64091863602445458525071a55c49bd80c505ae033c0f040c58026007436488e481230c6c0488ab08177066c13a82ac815323cc299409583e612da040ca1122a901c62c1826f010101be35c804112664dc43f9855711924e1a036c2e705b901a62d3824a80bb228c45488270f8650441a7401b8892006a029c0fb00aa031200dc44b00a6017408c909b09c2006c60a811d1526012e18d8d108037426c22584e1256601740298119021a047c2d487610eb61d9c08e802b24f602842b0953d05a22a4c59e801b00de2a94453816108c2058c120804a80bb014c08c844b00d20c6c93d86dd19ca54f484d82b5032e01740368d1100df52e4029802b154a4d242db804b864e012a036c11d0b7a03ec2848f311a9623bc42687bf00da05cc4e386c508aa40c2036c02b089601ae56d8ae115c61ff4568406980a6225202ec44b09c24acc086811f0ec200ac04a88a701421dbc18181fd1ba2277c48b40538896426c08c81bb0892014c14192b3089613842588605023a0a94034836f00ba01ac5868aea80d70dbc3b3802b178e54a40358323049a0c4c16a89e480d72dcc478888080d3112c3058b3d05ea2f5202ec11d0b7a112c02e8c6324aa2fec5868ba480bb00ac2258d4514ae066466c837711ee2fe2029d2b30056014c54081bb0896182c08c810d023e277c035876700d22e5402e83a680d7112c0504069972a0c5a02ec5590ced014e01581bb0896182c17a821a809718143b385bd0056112c22492b300962fec60d88ff269a0c6c31e8b210c722f72025cb191502304c5fc8aa925ee2cec1e1831f16d20c6c5f28af517b5002e5ea8c4d0bf23122003c83f05310016003800b0d12014c0028641000e1b7c3418447084a112c15480b90c761e14034804b0256051c096404b99ca0adc225804b262a017403540698f0a1b7c3668683089601a2035c687022501a618d82a900e20d4caaa80d3019e529c09582a9067a2b046ca815f02b63cb2005c0530846002a029c4970c76011c003844b00a6023c5ba40538f1e112c11980ad008e0aa4049808f10560e940f48b0112c21b2c4b74007884a108c002878f08960aa431d8007008e024c4b588df01aa20ac496806104460e9c3d58488800f108c003800b80a600a2003c641000a108c212841b088e18ec00586c70f1e112c15480070676166c272806b00d21c3cae380711582149c170960280d71e3c22582a90b36139418d86330dd212c40bd8d1118da0a543a24007800a108c212841b088e1904672863b00161b1c3c7844b0552166c272800700d618cc3aa8c69133607fc0fb839106f2076c0c6406b855209742be8069050214d2003c78f0552166c2728ce50d8e001c1c882ab050223b463440078f1e0aa42cd8ce500d6081415986330d3a001c374406b8f1e112c2cd86c70eaa01a4387848a80d30aa43af870b1601002e18d84230836111c320878f0b36339415886330dd212c400583371a85002e3c786410846166c20d8425088e112c31d8ce5056218cc3748125056e261419d800b098a3432005c2a900ba01b400588e90c6101764af88e9045a0e9c054835b140206d2029c6410c76190c0028423084a106c223844b00a6241c0cf8013003a007c06a93170925014e344805d00a60b2425884d1185a350a029c06515261a2400f82dd00d2019403686870d0612c4365853d08e2014c2b48251115a02ec985806b12be01ba035d2ad00d502ee22582571a8e2102029c2a910ee0e44029405d8d0e1a2434186a528a21344216805c80df4d7c1cb806b8eea08a45c2405d8d4a514425882a900a60e44672861f10ed014eaaa80fc800b0014262805d0176))))) (q (q (q (ReplayFast.packedGroup 6 0xa16176848885070a749cb40638172018a13ac80f25d107f60fe879284031a843be41a383fa068a0bac38b02e906e634181b8815f02bc14341ff89a2575a0f9c1f3040102c60ff80b084bb25cc27642578a72264a000c629000109464d6890a834706940d142418f12240211fc263105908f61b88b6c846b044440940b183e602c2116c03904da097c812421584da514c28a4207981a4c1a0e6c173152106ce1c1821509fa17e44ec874b25b105d62ed844b01f228920b8c50914ae05c40cd416b85c60a7c14d8f68828b033c4b74113a02e0a4c87540f7823a05aa078c0410071000e00180f709a24ba48e44003999a472407a80f1008200e401e84b1199a472400186b30dde3e8423b826d0b0e3e6c23f8f9f082e3e8c7cc84d92b4a21743cd8def10223e5a07bc041269d03c68e4811d01e203dc66691c9089e108408940f1828a33348e480f5006205d4154808f01e220443d687230c3218744824175823a47220a2c3cf239104fe4dd8398825b347c1cc80188227559c974410f855208b422740f7999a472407a810f0c2203dc15489c508964c72087d1c9199a1e3c07a844b00624ba40c283cd2432018448d892d1822090404782dd263a03dc95382a907aa04b40f38571021e11343aa410f8f1e0b643d5846b07321a6400c40f78896184c07a861512361b1a05dd25f104e02ea00ec6dd0bb1004e00e8013021e044498c820c811b2fec2258a4c811302245d8891d176d022603c845280c713d40e3876c8033018c0249219046a0224211808d012606141068477102211f4aff896b0c2a023c2cc847f03c21f8c20b81130032113c31d864313aa03dc3af86cd09d61dd412e40f798d2266c0da40898112023601592e88113018c408808d046a1f8c024801925d21d8c30a896b105606140308113089e189431d864307aa248416c8423084252d407b80cb040e17743ba8ad501123fea07bc23502261084211808d01ee0b641ea844f0c8618ec20b861510221f8c00c8461133604fc319823e827f018c40882350226113c31d86150fc6190c00c83d51336108420b930b011a0b642308423296a117c3b192e9030a24841068273141e15a409f8b79028e2b5209fcc1117da1ac2089c447039902361e7806380c604740b5811d012604740318615020e11e423e82350fc6059c02b841708460bd41258c4b04ea25fc12886bb027e4622031c11d046a1f8c03186ef082e108c23f84770e3e08d43f180630dde015c0838175009211fc0899567011a019423b81b314b6360467394d30686108c0f08145038e29d2089c2350fc6018c377847708fe166421181e1020e296c00c844f0c4a514447685dd0c2a30a411e81450112071c58240899476461a031c2350fc60124031806704ae047423b80890119018e2118049046a1f8c12b859908ee11fc089921900c60194614823d2a0e11241158092847b041c8c091750d2a1634a4e4113803223f400e80191b2e0fcc253823d03ea1d7c9bd946b02260bba11ac0492136105c11a4275a3163ff48b880df230909768be8ad52a0d096e04481b284af0bd435e86ef189509463dd8af10d763702125c3cf185109264718932828b175c7fe8fdf04da161c1248477020e3fdc0ba814484933ff47ef86c3096240043778c4b0cd60bd2120c33925d108fe59e874e8473370414e8dc4846b486403382de845b03c43d640b5816a1d3a114c193003213cc023896e835b06b43eb421b82ea50ca038c17300e10816436823483ef16d42718b44825f1ffc7a8812f00ca1d8c89687ff1ea207dc0238a33192d07de09787ff10063d42097c1f70ffe3d442eb8cad025d07de0fb87ff1ea2175c656912d0aea1fd4425804507a645220fbc7ff1ea2175c6568a330846548c896412f8842105c211812e83bf088c51841db82b2131c9b441bf99b64a8a0dcc7890c55067e59581e08337271c362829320610636225880a8293515c49940bd817a33a20a1cf1b04de4072091caa3089d03b633694a70da2174a052c5ab058501be2e0803680b7260412d40598f4a1e3202bc4210846016401c804100ae047430a80f50a9a3fbc4be8feb1fce0a3401a847d1fd2105c7f2805b0fda08e202dc4d90149016601c8057023a185407a8477006a016402d87f31192108c7f5871d059a11bc4e7405b8082485c2778729102630a202cc4231fdd015e01c805b08ee00d42c884730172047430a80f508de01bc14f8ef90fda1fd43f987ef0ff21f34464879b00b2254c0e381bf04b2391c84a81ab18ee45142d29387057e0b342e381230c92191c38c862706be0a6402b882305fa0922037d153121601bc8a4405b807200ec05c811d0c2a03d4076814308fe105c0a48941038e06e40df82590b1a0a7c1df81291c8e42540d591390b4a4fac2f1809d0fda28ec3cb88b10c52189c02b805b0ca6193c1af414988fa11fc08e81490125057e2c6829f1171052605c894b053e2c620a1c0ed023a185407a80350842105c01c8143007200ec05c81290c960a7c75a89bd038e09642d28c532271050e05c8941053e0fc2076c0392282108420b914f028644ea052d1ed12560f74246848f0856517c7f140818076071c11f4035806a3d64210803922a2057c8ab858d01ea047430a808101d900d60a4914b007200d4210915108463fc405281c7082e44f43b287b523da) (ReplayFast.packedGroup 6 0x76019801d0636110c224802b00d6135423788fb11f101ae00e831b112900ce035801d06361084211802b00da1bbc03e819f003a0c6c035806d0dde00ac08e8443084201f4019899f2526105c224868908ee30b42758aa71ade29fc8cf87af236901f618d94bd252639ec4f08c2c80db12c4019c0330842108c221806d03c20dbc224802b08962ecc20e9255152e2ee410c8d5c80db00cc22184490056112c5408b0b0066108421181c506de110c224844b1766107492a89f3177101ae2de801d063601ac22585d9023a1314549406b8066112c5d9862f11a222ac221844900562b0420e8567176100ce00e831b023a112c316801d023a2a64136801d8886112408e802b08960074359806b0bb201b41a28c6d06022974066803280db112c00e86b300d617642249153062a170c17e406b803a1acc224802b0896540409a80338896007435985d9023a00ac8a991bd068e11f40e4401d803a01ac2258bb3088611240158a9100662e7ca728607175500ce10c817708390076225806b176600cc00e84210846112408e802b00da16f400a8a81018234f4583406d823a108c07d8f19082e3dd404e943d084201b406080c280db1ef43fa84ee80d7108c20b811d089603ec0368c6d00d63e1478c8f75013a06543ea850880d7108c036807d023a31b400e841701f609bc8e291af0b22027403581b7185e15146ee406b80da09bc211811d18da110c224802b15023394158854500d501f6137901a80db108c08e844b128a01b478c82611f6d01b600e8033002a112c405894513b614dca02801b0842108c20b8449023a00ac07d807d1efe3e247ba8f711e6a50f42c883bd013a017c04280c11e4a12d40718d251ade05747b4812700da3d1a042c11d08423dfc21184490056021406084b480fb00cc00a844b128a108403e8261217100562cb844b0baa276c36889450a6e006c2108423082e112408e812303c200540d1c727152901f600d803313b607ec37a844b10161b44a0285bd088611240158a8100d601f40b18b41034631fc97984f909364f4c64141638896321a03ec02b08922a0400d85bd089634f44cc8cb3142a2d4c96c84ab197501ae22582d7180d00ce08e844b00d6454c4a2952901f6047421084172276108c7f7806b22a6112c7ab83d70b2e175400d8033229e1124015803902c6048c0e3812f02e629ca035c11d1eae108c7f780330842105c89d801d01f616f40358163052101ae08e8678803b1084211811d01f600747ab8fef229e00e40e382e322a601ac150847d00fa04ba035c01d05c6454c2118fef023a3d5c01980fb007210848a781c7082e44ec04e8338803b108c08e802b089600741a0806b1f46406c78c826f039901ae225801d0682108c08e91c90056112423e8421082e110c07d830f18da566c1a1806b1f0a03047ba8f710b0e02742d180e301863da43da87b716be30bc8f5879b1ade3d042e2849b14da279c348406b88861124015844b02e609bc035434386ba41d2187c44b003a0d04015844908fa2ed45608477061d0d0623e842108460474837901123763dfc8de81c704de11f40b691bd0846404407d8417234e027408e91c90673030c3de87f52439058e04e914f0072071c06187b523da21bc237816322810c7e14f8509185e3c5a18bc1070ee605cc0b5419f8d12067a189c19f07310c3e90188ce861b00ac0e48346860704d4556428f8b2e0a3a17fc58d04750b6e1b482da85fb00ac2258cb9190e1a3c57142db87260b6a172c08f079a25ac0da42b5856a262a171c5d705c30fac0b68a9284174dec10540818252020216fc4c708d50b761fc83db08610b6e516801885af30044868bf285a307647968b09175e2e7c5db8ae50a190a9e1b987071a3d098e16582418d0619042919245172212c4120831b2b3e55846a1425f83b2051c0909531029e23fc5a041378a42077498994b482230444119410f8da227e46598945082e16f42d68bb10346113c532810f0e8201e40128137184e365474e8c6083470c6c2218c850ff63272091c5ad034607744f8812283c7106c21e419799120e045aa418b996e1a3c645414d8be60d8a051c01700df0a7c6b24017802e028c3b14017832e46740a6901f006e005c7508ee2802f005c974818b22ae09b4037414d91be028e00b83cf25d2053403290bf00ce4684030801702ce24c421180a2829b00dc03290bf00ce46840308017203e4ba40b3818b1262455c12f80a3029a03d40e382d123fa098a051d15704be00dc0cb919d1dc6550c3f691b70ff24f6417b82f9014619a42ac81e284c711bc8db414d854e005e00b806f8bae471200bc2db006e01048ce82d704c609b40a690bf22ae213424b806525d21fdc80f921902ce128c00b806f231e1b3c05142db85ae012407a9219238a01946d542d785ae03d414882d700924ba40158185079a00dc0b382db203e03d48e284212386071c6ed8b0905b2028ca5a82e70cd250c216dc42305af548c8ce429185221bbc5da42d18b1a425a138c51f078109a6138826905fd0b263b0878b0a3a003c39b42c3a40a29aa0d8c47703610afe9748a92855b0d2c64242ab93de3742150c5bd14ae30bc128428d871e0a341cc429984de3dda14ac643137d076e0d481da8227044c14a829f1f8d0a469f389d3025d0a3656b8266850f2f245e683751795)) (q (ReplayFast.packedGroup 6 0x46166801111b900d601a8afb137a0b343d39298805f108421180150962110c224802b089655d4017846f0bb223ec47c830280ab00b400a84210846105c221844903e627c4144802b006655d4017848d08de23ec0258aef071e2ac41a4845d0071012e17893f51432021a019c967062500b667280150056112423e80330da61b9400d81bb063612c400e84210846047415280eb005a047c1eb804b130a015415880731b2a0c6413f8cdb06e604fc7968d6c80ab00ac08e84490846108400e8015003606ec23e8033023e012c4c284c507aa0a940168fbd02a60974189861f13be079a025c6d30dca11f418d833700960bcc15a8fbc809712c4262804b0a8a2b34137850880970594393401b88920054258801b00aa0dbc5e3401b802a12c4224804b002a12c42248d1100562f5402a811d065e0c8c12686a500363ccc2bb830b1411006e2258ce5021a047400d89450f620af437a835904e626c202ac015096210842118449023a078458c8f0700aa09ac6884055802a11f4211842103c2005425884490e7e02cc17a831b0331014e26b9535131e13e45894033823a0c3200ac2a9112a0c6c210842308920474225803300a63c5400a89451f660984a9740158066108408e842300a63c5400a806d00d6225418d84490056055402a81731f3d01565738a7915a2167c5704053802a00cc03586b307aa0f5c44a801d0842108c20b8449023a00ac029816d08ee1a24341805500e24c2c4aa81ad145a0e4c2ce8ff51ffa3f447fb83bd0bc6160432b855c80e311243ba4055867a223c117877480a70054019806d00d600742118449023a00ac16c805302aa01c4230877480a7108c44a82d900d6030c00a803300da0f5c20b8449089607ec368818d0dc602842b080531ade11842d988a704e6030438a870701ce014c230848d03f61bd41ea811d089617544a285bd0d660c6c2118443005621a416688db1116015425f807d09f22b4c567882915ed01f6015844b150629dc3fe8a7a80ab07ec37a85bd0636110c224844b00aa285403e8b410ffa2d2a03ec4f918e220a46414055889600ac2248a8107ae043a029c11d0896028437186d1128a0074211844900562b04434871d0a4e06e4085846b004a068a00ac053112a0474019806d00d60074210842308861124015844b19b624e402a801502aa01c435184ad2b36223c5558b3080e3149c560871d02850156211822500d61a2402a4053912a0474112842108464eec019806d1e2a07844bc8f9f02e6014c0b685b90d5a40546ed8fd880a7108408e84231e2a406400a8071202900ce2118033084207841b7889500a601b418d801d0892005403e8085053e073a03ec4210846112408e802b1582316c61781131549014e036801d089200ac029829f15490156341813680a701ac3518443052e047401983d507ae00742108423082e112407d8cdb127a24e4a0c84ad07da11dcacd818d0afa25d42ee829f0fc24c44598871d05323752019c06d00d60f5c44a84210846105c2218449023a00ac029816d0d9a1b6423b86890d0600cc02a8c4f0f72058469180b70ac606c46cf8a7f064e0a9c18b4055896a1dd40e581c726161b52019c06b00a61a0c3448477112a1b64366802b00da05b433583d7063600742108423082e110c224807d00aa126c25a839d0ef60e04a11859f106a20dc46c87250e921d2c019405581f6015203ec06b00a61a0c3448477112a1b64366802b00da05b41eb801d0842108c20b8443089203ec2938055989e1ee40b080b70ac6367c15387e122dd014e036806b112a112401580c300fa014c3718055017a149c0dc810d023e032c16c40bd912a112c0c683d50179015644a844b0ac2028403586e3031a1b4406181fb00da0f541eb8423082e1c5402a876b0b6635bc06088a680ab1c5408e844b0ac202844a2802b0892108424d84b515820e049cc82d9023e0434210841701964c2c4fa405380d6030c03e8895023a01b418d801d0842108c20b844900560b6422891c901ba033424d84b51582252462d8c2f0226015402987b523da56947b99069235601c48d640cd80d6055444a831b0892033206ec06b02aa01b444a831b089200ac29380cd99a6021644a806b07ae108421184170886047462d811f2b360212061c01b0e4501f644a806d00d60074224802b021a047c03e81fb0dc6030c25a81c705b2032c01b87050e3a149a061c3d5112a112c03e818d017b00741eb80fb017a03b2060c71309ce0d64179407d8892108400e806b00da00ac0aa8b9100fa1a8c2f78774817b025c06e40858fca16cc15881fc80fb12d429381c70e3a00da036c06b112a00742108423082e047422580fb010a05b44a28015018201b47bd91a3119a42c404e8261017901b608e84170846108400e889500d602140b6844b128a005406086b301f601f403640c19e2640347d8901304c2052c7fc825d1f3a0b9c0a4864d1fad021607d811d082e108c210801d00d6021444a831b0846105c224811d01f6103c0608f1304de35b2060c89506360074224829f18bd02163598689081e01b42bc871d059a23743fb807d1c0a3c4a03ec71d059a1bec46e406da3521f84809406b912a0c6c21184170892112c07d806b0bb21b5a035c89500d6112401593dd24061d4a035c11d08ee0c32019c2d303de31cc37b930b1955) (q (ReplayFast.packedGroup 6 0xc4049800702ae109c012406792d64f1a01fc007000a0092018c06511be112c30a80650c82189401386b3019a00fc2a28d4b1012168c90c80310bd100fe2258065056225ac73b4027804a001e32080070896011c04982a900ea25ac11a88df092e0e6c41580d5163608a403081d301862ad449881e30416112c00280b7169230a2003ca57000e015c39c400780ce19045568c2f13f618945cd854d000e00fc35985e8800f2bc4225896b2782295432181250d2630bc071871508822bc41b786410196111c225862500ea015c0788739058a02dc2a68251134e009c1ce83af0bc2177c00340e38196037622380d18896097a066c0932b4e1104a2884cb28bd032e52b8af1019a015c06540cd81262874a0f40cb94ae17d49ea40c38896023c0794067889625ac52b8af12782019c2208643117903064dd812c817b1344049c44b0125012e02582f4816f2ed45d58b9f0e56291a059cbf914a2244460740a185522cfc332882b02f1021e3c7942e810b0ac443f407f896227b456d8c9d0972255c03d8c9e80fb2eb451c407b835220849d581f51cad01ce52081db14c501c610983b680db002c52c402b927e00ac01282ca80d70e1c188405596aa2d345a884b30acd00d62208c7e80670764637402598b20c6c01286af127e4e942208aa6804b112c012803300da0b1401a807500aa0cac5d895071e0201a62208baa80ab24fc62c8157063600d403a806d058a112c012803300aa12c40c8822300d62624034405580da32d401a844b00ea0b1401280331e02110464f403580da112c012803318b224fc0ab831b254601ac01a80bf00d100d649f8c5902ae0c6c9518193127e01542588035196a327cafd856680db316449f8157063608aa035cb0906562d52012cc59127e055c18d822b191224fc62c82c5190a110418d8aa718fe00942588d6f298500962258a5901b6087c0ab831b0a923c0445480750f864a8c012810280d355bc5b840558882205a01ac32b101900ce523832b14cd00b60cb933916a900964d38bf2803f084410e8b408037161c5f740158b220922008c3d51621002e012800b002a112401584430036007c18d936d005a002c00d8025003e0c6c47f84f526da12c400a849f15ae2bf429b8010805b046c18286830015007e00d80250016005408e802b003e02445458c2d1526339435284b1296649541b782a702de267200fc11d004a006c5c4936c8023002c2218015002226ec39b822501a213a4214401b8886002c00a80110a3e007c00d87890d062dfc61c88a713761c0c3838ce5044a034413280eb085212bc15e830701dd007e005851f0886005400884490056351400f802d005e04642148a57006619845d3403388522d0c52b402fa7ba1354097402d995e344200fc02b089200540058d450a3e00443c4868316fe07e44dd87030e0e03441328a57003d009600a8c3680170054225800b004a0054224844b0886554c6238c3718921ddc6204025802a2f5200ec27f0e4d006e24f8015803a1a3400d8025023a072400e80150022234a012c01d023a00ac5498015127e112400e811d1526005422585d9096204d428f914c8037004400e802b09ea0474012802d1526005422489a509aa112c2ec84b107120dbc00d848928aa1294084802f026a0964074402f8056007408e8a93002a24fa016c01d09ea004408e81c9002a122a012c921003b112c00e8025089232ca00ec02500361124016844308922da40158a81005e0074983402f88923212012c02f0036015401281b309fa249c0b14025889600940198b46804b00ac2248a810896110c01285f9006900be00d802f00d22d5a017c44b005e3252034c01b00561124540805500d601a4573406b8896141c2a488af107e3954645406980aa006c0088449005612e42588c8b197a149c493868926921dd202acc0b00362c649df88af107e37d45f9403580aa00d458c837f0eee2d2a02ac1d90eee328201ac4fd0702081a019cb4117e606cc645402f8896301c0128cba805b0ecc602402586fe4d3427e8b52803f12c4688401b8232047400d8a93096209342248253044a04649ce8011174e4f5200dc2250022047422180d1296e24e429082ed03ba122c21481c90be2579200ac0150f121a1408f801b13c615dc4838271071a0e2400f88b50942180a00fc119297200442258b9d1529006e08f94b9021a1e2426285330e0a032c342801100361cbc244401d8c0e327200dcbc12a990056a5c870f066e1b4c34284c5002a0bcc03f92c0802b1c1419b878929721a14008844b0e660a142498025003e34bc54a825501d6047c0654011802a11f4016801b002a12c400e84210846105c224811d005600bc1b7801114ae05c4089806f0e3a00cc0488ae10962495453b84f908de3a0c569403395fe495456c402f805a006c00e842108460474015844b15e2078417a873f02d61e8c68f8890802300b400d801509620074210842308920474225836f00aa00444f8814d143a0ac401785611e662ecc2fc8abc802304742118055054a08c4016801b002a007421084170886112401580fb00661c5461c802f0eae4f04380813f004a11bc5c082f7154e23ec26a83d503ce1acc483859d0b5e00d4008806b059a23543fc829f1e2201a4784406b853e3c6a008c011006e01ac03d87a9253101ae85687e11f71) (ReplayFast.packedGroup 6 0x11042238ca1196e036c43e8ae700ca01ac01f936d11fe01d425884f51aa21dd2035c06b176d01965db84411942036c43e8ae7088e32dc0318005078e0194035c31b063a313463286a509a21a2437640659952036c43e8ae7043a0e741da803f11fe280c41e807509ea21b4a6e81ff16ae06f40f8811702a210c463283f925361f640d64063843a009465e83b5107a22ac43680650882111c6508cb700c64fec47f84b104ee13d40ac88c508c2251c3af82dd09d501960128447196e23fc2238063004a1dd403281df00ea11044888ca080cb111c65b8025197a09dc9b64063997a062c573401f843e085c00f8c8506962b4202cc4f527c236ba027d25326da20f4258807f10da4dd41fc93170852351c23b8b90809712c4021844b055201f403d8a62808b0c6c95780908087002c16540378d062702018cb3d00c50036018915f001a462c05c804a8063003405c918b084246140f0894f0062463439f871d16ad00c60068421230a105c8b88107006211dc8bc4031817208e4040400d9ffa106c006842322bd00368c59171008610940188107001a00dc8c58043084a00c48b8800d008a548a021c425020e4614869918b22e2397c02183d31086211c8f688c3288e27ac26e84db16ce47ac053858b0bc6516c73e827d11d6181c38d80e523ba0cb446888cb10da497c413933b055e0d34328807680970a0c64b40459e5a462c6178b66806f462c211915f008a106c8b8946328b63cb431287d4801b002c00682330056548c8f98c28801b002c11981b7008e05a4023942b109a1f3c42191ed008a162c1e7800d25a65694093812909ae440c8bc948505d21a9a018d18b22e2178c8c2800b0792463438e942b109a01143fb8be1006218948698107126647cc796824b091500360068097246900c609e83d2805b2ec45cf8c3d1a764d3200dc44b003500ae00b802b005a0702015c02b0962005c016844718bd00b600b8037088e00c40168447006e005c0188c1d17f21e042258075088202ca018c0930896005c01b803114a61894046816700960cac254404b8446005c01b8447016a4db2018c017006e013c1908037088e024c1118017016a00c403a932307ea01ac494804b09be49543c3836f1e02063c11e80ff050d012e10f8bfd0efe012c435404f888e00dc0498223002e02d410f803100ea198c9b681af0efe21ac1fa806b00973c044548bf50f8603fc08280d9179500fe10f9389247500de32080bd14b500c6049802b09a200ac00b84b1088e344404982a900ca339415b802b0302045400b8047126212c42238075006207841b7838d006d00b60168b76806f112c2208b71005a1dc492a8d05149900c60ea8bc0805b30741958bf88057024c154802b008e0512015c5211295009e0128acc804732240168cb4802f009c04984d101260304011803f0c821514013878f002a030c00380170062059c0658dc28047008c01b844b011e25ac0158007016e0c9417893f5139100de01580070c8200fc01b86bb07422ed201bc023007e028a015c0230c8225340494023804e1a24003826d1709006e13188c6802b030401f800701260054011801b0336270c0c08187054626bc29e802a8047001c011826d002a02dc01f844b006e066c178804b27ea1aec30b808f176a1e3c24e4023802a00fc32080179f420a7c83a4015816e030401f80310c82024c0b38059053e094400a8545002e0bac00d9117237a049c23e8022802f0bc402580b1056624c414840158062190402c829f04a20a4c02080b7000e18942c38071002e1aec30780150b4a42bc027908280e3001c28a87ef0f361fcc41287f50f9a1fb440a87f90b0e00c43208059053e0944060836f0126059c31282eb003602bc2d285c70d8201c4888847d2a464422057c29f04a2059c6ed908480b302dc01f80310c82001c0498167135202bc7da80590176006c7d8847d1f5a550c2388fae81773ee402786bb002a3eba057c641007e25f4003803113523b8c3f7879b008202dc060836f0126189406a85a50b8e183c36180bb05d6407c809806f0302061c0588351015e0e9a05dc1671dc61fb43fc88150fea1f343f988250fde1e6c31285a50b8e1b0403886c305e23f5c23e80ba81ab190401f897d000e00c44d48ee30fea1f3402080b70182024c0b3854501aa51c47ed40d585d602c41a8804f015e402c4988a85201d02ee77187ef0f361fcc41287f50f9a1fb440a87f902ce18942d285c70d8201c47eb8fd32a8611c47ea40718082049c09d82f9048a133c167833101c202ec41a807080370304175803f00621904003809302ce032c312822d003625f47c58f8f1f42169417c86c30666171c41288ba8037189414f803d204e006c83a40cb8082032c14f825101aa376c09390bb0436050417c855324e1035631290850036445a065c0410c4a26a44be9433024e3ea47ed801b8b4a1b0c00d40c386a220041a881328183024c01f80310c82001c0608049004e033426891990472189427980cb0ddd0306061803f0c762cf4060809300621904003802701aa02540a6853c81ab112caa89199047218944d580cb81960764342837c8197041c4cb8214818700fc32082390126001c3dd86bb05ea253462540c1807e190c31d80190062190422582a9084211040f080c10b3211dc12d89d503b1030617a80c0816f)))) (q (q (ReplayFast.packedGroup 6 0x205409392430c9a090c35b40019e5a00047b48055001a161c0318f0f24721fc446192371ebe105c66540639ed201542118cca80ab30bc5a7400199923da400685871e5a002c31285bf0b8647cc59a8f3b00c6339415282b900aa312c035800100ca354c0338f5f0772105c7ad40019ed218a431385871a0e07bc37a87851ed6267432480011366019a035c00b0f82040452540658ca2193c7a285fb1ec10156664800d04da3cb42c386251ed2189c31485bf0b863394152800b23e6018c7878f3b166a015419b91cf1eba0eec03280678bca22c43f587ed100a47a417f406580ce01947a240679e760ba40838f6b192e215c7ad841f1ebd019632686891ed50156152800b1ed218948f980631e1e3cec683805506023d1403280670caa19440f740679aa6106c7af406580161f0441a81012922297a02acf690bca341c8e78f5d077601543f691eb109e22c413d827911d6002404f86fd07ce0f9434d820508650156696805480c7571479d4059aa4601562118f5a809f01bc4ad40458f1618aa017c51f089600bc922873f0e0e0dbc2318641000a111c2118235008a2a4c2588023009e0094575896d16f6183403c8247268a51341fb404f846a2a4c025c4b106de31ba022c02f0e7e49143c5844b08460014380862b00460d1419f838d11d2234c16f8284805f339401780050d1a00d6011833e805f0b8c30b84230836111c002844b005a2a4c01484b1056e0ac401780cf01a603e4050895f008a0bbc6a1402f805a2a4c2588029005e1cb4383868d06e603f2017c78b055224d2016c44b0056019a011c447005e008c0e18024804700bc18d8023001616842588b9f14b232140168ad1012201e464587791e0200d2017c02f0046002c5cf8a59190a007c0258ad100f2013c644824119161de496b8c81088231fc780923b09621f0c2d0920314d622a419b920500b2151a025c023005e012c19a8c36809f101c999402f804632145a0802d009e1f0c4548055058a00ba02ac023277e15ec645404f80462d040058a59190a110463f9385017e2fca017cc8911824e9c25894c32746320a016c00b004607dc52c8b9f15a201e4016923b006900b60118ad1168232143e188a9277e4ccc6458c890c82278c61b40238016008c016831b005e01541078447176229945708079009e1f0c41d83b5058a0cdc6234055888e008c02a402f804600bc1a58055805a0cd4623402f805a0c6c011800b088e2ec45328ae100f2110464e80db122212441628241196d00b6011802d0d661e04012802f0096111c0058bb114ca02ac570856f00f221f441c81ed0fa605f425885a0805f00b43c08023001600bc2238b510882327406d8064809f48ec113402d8046013c01680230f1e15fc32086eb099a2be2016c02300161a94017802d009f111c65a402f888e2992016c02d00961104017404b82ae013a017c6a5004a1e043578023088e32740318b50805b1a9401286af088e00ba011c02d0046055c027804a805b00b49b684b1057e008e016936d0962008c02a864108890156016936d11fe13d4011800b055201540358071066a0824258878b04ce04943828257240611041614071805a4db447f84f5004614e49ee844100ed01ae3c581750c7601ac491834680d7049438084b102ae33dc04786670c2a125c0f081eb091501563c3802d26da008c38a853900161abc02a93dc80971e1c016936d096223fc01187150a72002c025806b0d5e0156041844100a901ae258804b09ea1e2c99a82c9024a1c1412b844108e9012e3208dec805b008c18d80250482190435294510aee243c258837324a9008e011802d02ae012c18d804f80564a8a025c02d02ae008c0058787044214e41da936d00f620f425888ab19ee01d4025808312221104035404b804600b40ab936d096233dc0058787007e23fc27b84f500f614e46b78073073653742208c9a805b002c3c3803f0a7200b401288ff26da13dc25893dd08824e8c64d8a6301122442016c78f0d4a00b418d8b8d0c8251ca016c00b0f0e00fc47f84f7005a2b7c5d78a6300f211044888c9a805b4db4258800b0f0e00fc47f84f7004614e4220804b005a01fc0388ac0805b002c154936d09621a9403e83370f0e00fc47f84f709ea00143c780230a7211040258e0100fe036c038887d08ce2384374804f120a2abc309824f0c3e492466f89d68047002c3c3803f26c214e40168a41004602043d08a790652244409c402380161e1c01f93610a72009401188ff26da12cc37984b127462d32040c00b0f0e00fc9b080810de62ca49a690db06f5020603d831b000a002c3c3803f26c214e4154808d01021a9494d8b2900fa0b54258837b24a9023618d94dd005613d49a58936810300b418e8b3280fb1e3c37886ed0b9e173431b870919d901ee002800b0f0e00fc29c88ff09ea01eca6e825e80f723fc29c82a90de6088c4338e5b299900fe01f8a6880e70564005842b089e1e1c258802500e6244403a8cf701b901ce47f84f5001629a42cf84f700e501de25886af14ba35bc23a9261068e2cdcaa6407181f60aa448888ff0b3e022403d87a080cb19c46024055843a00941da883d115600fc154851900d6036c4888065140601d402a80b902560794258838d1a8501ae64f8c9d0f2a3262032c02500c7036c338874f1a2100fe0318005176e) (ReplayFast.packedGroup 6 0x14c023831b07fa2a4c0108abd178a2ea40328bbb07561e0c14d8b7c808f19042238047003e042c1c68d6b009626d2023c447008e31f2029c715008e111c04b40478c82111c25883fd0676250c56040419b9a375201ec61719c900ee00283d8805f0a648d8400986de0022000c32f000100ae0e0800181020002014c635068d0016002923d1dd60014012d2e9001a00aa005cc8b196e1e1c0054005800a00a40128023068900a6012800d063600bc06e4025800a111c0128a93084600a467282b7056200ec2588425019e034c0168d1101462c6c03c895e807700bc01280dc80730d5c298402d801a00b430481be805b003495140098216347a003c0010012001c0214009992e0022009c447002600241e485730851004e000802d0085002600485d7000100260298001001244a401d8fe1008e004c701913102d200e48938041007a422c02f8807047d00f661790c719ca00e402082a524e623aa01dc053000244cc0098e03007a30bc863803b19c900f6004800100a644cc89485e30026380c8458365046e057c0398a3b0fda08443fc91ed19ca384415292850869002602980010012431c672913308363f840098e030077179404d82a524e90026029841b1fc2002431f8ebb06ca447420c912f03960152004c053000244cc0098e032262017420d8fe1007a00e491c87f50f7a00ec863863f25f2422c1b282a50b4a34040048419242644ba01dc41b1fc244cc01c92390fea1ef401d805680bb014c00080131c0644a402e8fe100c6431c03380f10475019e05380531fc2000489980131c061fb43f891ed00ce230c2128b19225e33e4ad2406780a60004009802b23d6244c4754063a1e6380c0888039036e00ac03b812705620d943e4405d80a6000489991290bc60ef487980131c0644c4718803d013a017486380630fda1fd43f891ed0f7a230c70883a90192399c91b860101b61bdc10881050c52189c21a87c103de168c32888b080c733a4617836480bb014c8998e0324721fb43f891eb1186022a02bc419225d0156029800122661c8401e80131c0644c411b80c70fea1fcc3f887bd1062230c06485ff013218a498283848027380c899873916c60a7402380ad0222447401c81b70056075c0098c2f00ee0d841b282b302625274895405380ae00067ab805d00d60b840298f3900d60b847aa806700023d3402a8f0d184a1fd43de806308fe3d4a035cf5900aa3c3401e806700023d3421084171bae36f47a7406780023d342118afa80c700ec01c405d80aa3c340008f4d0842105c7a980df1e9d015600084231e99014e6178f328077071c01d8ac680033d5c1e4805d0c1a30bc02e8afb0c1a0a740008463156a02b454980391e9a162c1dc80291e56014c17085331eb2482ca91884300aa174c7468f4280bb325c7a640539e66548c7a6404b8d061e249db40218962007c05a810b06de1a0c3c48acb1652311c27a84f90e6e1c14622401f803e339426880430c2e02a44f1810b071202d4258836f0372008464280c5010620f43e28ac301d22b848f78066804349540748c8300da02fc031401f8096042a00dc0f5010d00662c6923905764c42006c52100320784017834b0c82003200cc019003600d200cc64106960e3400f8019046a182467b401f8042190400f402183c20dbc18d822303ba069c1c8833b058a53746d783af106a209c41e87c500160bb40108cb5180a31cc655932b0c8209cc00c80531e6100860f0836f29ba4a8427b8221096201ac6a8844100ea48ec64d401f863602ac19d822307fe0064a6e8d5100ea288c1629531022609cc01082ad00da322c6338c83003e4ffc37c805c80430ebc94e883519561bfc6394019879e00649d980ab044600649dd94dd03ba0f3c0c184b1001a0ffc511833b058a0cd418d81df004236bc3cc83af1072207c0578d11159a18849b685450a121a5c630815104d102be11182a303d205342b485710d620b02010c22303ba0694511867d052a044a00cc0ab0306003411183ff004207440698555140e11a40558223066a060c00683ff0042035c05c84b114460cec162808d28360ab46d78540801b02ac11183ff14460cd418d800d26fe006425883cf159a09bc0004019801a161caf881a9020e57d40f081b702ce33dc023801902d2125c1ef95ff289a263484e8d2721fd02ae05582230722069c0ee860912be006c19f83910c8618ec672862306aa0adc15540ab83c2001401a4089815e02aa031c19d09f2150a01fc0890b6a02c410e80628017002c01f40118552004205dc00b05c902de00582d0816b002c13140b3855211ea058c00b03ed022e005808a81530aa405440af8016053a055c00b0241028e00581788143002c3aa408f8016023a04fc00b15c9025e005817a81270aa459c409185521d0a046c00b12d9022600584e28107002c1e2408180164e2a03fc2a9120901f600583cc80f30aa4332407780160b1a039c00b148901c60058a4680df002c527406b8016298a033c00b14c901960058a4880c7002c5214059800209bc00640538a8a1ae4027403180a62f0c4c78bbe804300bc01040019ed200047ad84171ebe016478780651eca018c0068581001605ac01e80df1e5a041c78380310b920ac49104065800210847ad400180b205ac031800128c50166031800100b1018e320804280ab)) (q (ReplayFast.packedGroup 5 0x234074862b017e223c15b805b1302268429885690e66024c214400f8006008c1a2800d0636000484980dc8017111c00182c500460d14006803f06362e7c04f807117620ed441e87c5270a01a2004c9cb072900060058c2f000600241a392e9000a2a2c52b80008013003c0068003067e002c184800919ca185c3b4400f99ca002400f80150016185c617838f0732003c012828c801f1c1c00789f6804b1cec00440158a4200b2003c075000d002e0058015003f005c5ea40158c82002c004836f088e2a4c2588f331a35004e052828e8017000c01a40098046000c192833f000a2bc45ea40038012000c00294b4800700ac2208641002a00240128013003e00a422380b500160014a7f959b000500ae00f8447001202d40058641002a00940098029185e3ccc17680410e3a148462d40038d6600143128545161a202417685a3009e000c2f4871d1a961084089402998da30bc014401f888e002405a800b004600542208bf317c6301418e807b003d00a600280218a1209bc2a2401f80de2fcc60080810eb9004e0048025016a0054320803d0f1e00140ad8021003e004c5864021985e367c0148f32803f0024012802b0027008c19e400980260dbc0048447004212c40748c6f028e0222009c009088e008400984b10066006e0028c2f1679004e00480150c82111c0098f330636008406e401381ee00260098009003e2a4a009c6410dde0c6c0aa80dc80130024320878f011e004c37495c70d3e0bea009c641007a006c20c8075001200543c780050c4a007c949801700260e8c1008203135a012c4d4401f8d06011a00dc01b002a190401e878f003e00dc02980472525014e1d18785040606aa01bd2e9001200142148641006e24b4047878f034202ca025c36519f6177403f4047888e0c6c0684037a47a4ba401e864108820334ad3945f156e1e1446287e68037190427a801b003f1a0c39e401b888e051a004c6410f1e105c210800900362e4437487370d3e1a841ea8091142e2834672401b801200dc00d4009803e190400a805900121a24085801f003619042108447082e00543c78b910dd2571c34f86a1008e0cec1ea8a170096333cb01852680970ac466a40478c82005400f800900b1007e00d8c11003e042c096401f8c8200f43b1801b25d2061410680610f1e30440bf8417136e011c00f86e8808f1a0c36689148037190401e878f124a1bbc94983a315264ba4047801b012a534c1cc82da805b0094016401f87aa18ca00dc6410516012400d91c714b609d423e869f0ab100565c28641088e011c0128c11002a0ff400f84471a762f1a00fc01f1249011e3208441088e) (q (ReplayFast.packedGroup 4 0x3ccc5de8b0d035d00260008a930962000c2238026800f005c011800100060c8400340018006008c1a2800d00160004672800f247a023c14581850ec6012403080a100fa00541768009139601140da400f8032000c0118345001a0004008801b001e007400982f302da02da009c011003a003c00c8005167a006c0018023068a00340058051002602da00ec51f2a9a0002007c011001e14443828d148023000c0118345001a00041768011008a0e544fe8025004600440018345251a002c388941c8027000c0094011803233940018023068a002c000801f07121904321842100522ef400e8281004a008435580108053000c0118345001a111c00287750225009631180388043000c0118345001a111c010877518b500860018023068a003422380050062541c466401f8006008c1a2800d0636111c4da864100460064002801f18da0214010401f800a0c7c14f826f111e02142a240198006008c1a2800d001600042238005002a0bb45b8800f0c86108420b86410e2a0e243158ad7003e47240d78959239e223c6368dbd003200ba00fc185009202ea00ac00b00021084aa6800f888e000c18d8023068a0034068400b8006008c1a2800d00020c6c223800519ca185c005800f09620f3c0c4804d088203740dd8643035e00ec1b782ed0712) (ReplayFast.packedGroup 0 0x10c3208001000e000454984b10046000c22380050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h74 h82 h84 h86 h88 h96 h100 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z6991,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R (R Z4588 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),Z6332,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z165 u36 36),Z3722,Z7304,(R Z165 u36 36)⟩,⟨Z1064,Z4917,Z1064,Z1064⟩,⟨(R u106 Z2183 106),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3982 u84 84),Z7584,(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,Z5056,Z1369,Z1369⟩,⟨(R (R Z2370 u38 38) u42 42),Z5982,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z600,(R Z4262 u86 86),(R Z7725 u118 118),Z600⟩,⟨Z1516,(R (R Z5223 u26 26) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6112 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z6878,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7056 u74 74),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),Z4704,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5417 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,Z7348,(R u1 Z207 1)⟩,⟨Z1096,(R Z4939 u86 86),Z1096,Z1096⟩,⟨Z2214,(R (R Z5767 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6592,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4074,Z7640,Z406⟩,⟨Z1401,(R Z5085 u86 86),Z1401,Z1401⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6011,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3197,(R Z6744 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4310 u86 86),(R Z7796 u118 118),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5260 u84 84) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6151 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R Z6898 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3620,(R Z7109 u74 74),(R u18 (R u1 Z43 1) 18)⟩,⟨Z925,(R (R Z4758 u36 36) u100 100),Z925,Z925⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6474,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z268,Z3810,Z7415,Z268⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4978 u26 26),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5828,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3089,(R Z6623 u118 118),Z3089,Z3089⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4128 u86 86),(R Z7676 u118 118),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1443 u96 96),(R (R (R Z5138 u36 36) u96 96) u100 100),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2475 u40 40),Z6042,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3229 u118 118),(R Z6791 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z684,Z4456,(R Z7849 u118 118),Z684⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2656,Z6250,Z2656,Z2656⟩,⟨Z3392,Z6937,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R Z7131 u74 74),(R u65 Z115 65)⟩,⟨(R u18 Z973 18),(R (R Z4862 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 Z2110 106),(R (R Z5613 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),Z6534,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7462,(R u15 Z317 15)⟩,⟨Z1285,(R (R Z5017 u36 36) u100 100),Z1285,Z1285⟩,⟨Z2317,Z5930,Z2317,Z2317⟩,⟨Z3114,Z6679,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z556 79),Z4186,(R Z7695 u118 118),(R u79 Z556 79)⟩,⟨Z1492,Z5180,Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6833,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4538 u96 96),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1786 u36 36),(R (R Z5341 u86 86) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2705 49),Z6284,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3460,Z6972,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7007 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R Z6342 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z178,Z3729,Z7332,Z178⟩,⟨(R Z1071 u86 86),(R (R Z4921 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3007 106),Z6567,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4010 u36 36) u100 100),(R Z7595 u118 118),(R u88 Z382 88)⟩,⟨Z1376,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1376,Z1376⟩,⟨Z2378,Z5987,Z2378,Z2378⟩,⟨(R u127 Z3162 127),Z6715,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z610,(R (R (R Z4276 u36 36) u86 86) u100 100),Z7729,Z610⟩,⟨Z1533,(R (R Z5231 u26 26) u84 84),Z1533,Z1533⟩,⟨(R u49 Z2546 49),(R Z6124 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6883 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7067 u74 74),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z4716,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5509 u26 26),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2870,Z6445,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7352,(R u65 Z221 65)⟩,⟨Z1142,(R Z4948 u86 86),Z1142,Z1142⟩,⟨Z2237,(R (R Z5778 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3057 127),Z6599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,Z7644,(R u1 Z415 1)⟩,⟨Z1411,(R (R (R Z5105 u26 26) u36 36) u100 100),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6018,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3202,Z6764,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),(R Z4370 u26 26),Z7811,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5267 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6159 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7115 u74 74),(R u65 Z65 65)⟩,⟨(R Z941 u17 17),(R Z4783 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5548 u26 26) u36 36) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2917 49),Z6480,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,Z7426,(R Z272 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4987,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2275,Z5855,Z2275,Z2275⟩,⟨Z3099,Z6628,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R Z7680 u118 118),(R u15 Z518 15)⟩,⟨Z1447,(R Z5147 u96 96),Z1447,Z1447⟩,⟨(R Z2479 u40 40),Z6056,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3237 63),Z6817,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4470 u96 96),Z690,Z690⟩,⟨Z1712,(R Z5315 u86 86),Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z6256,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3415,Z6943,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7148 u74 74),(R u65 Z126 65)⟩,⟨Z980,(R (R Z4867 u36 36) u100 100),Z980,Z980⟩,⟨(R u106 Z2116 106),(R Z5655 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z6539,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R Z7481 u118 118),(R u79 Z331 79)⟩,⟨Z1318,Z5032,Z1318,Z1318⟩,⟨Z2341,Z5954,Z2341,Z2341⟩,⟨Z3118,Z6688,Z3118,Z3118⟩⟩,⟨⟨Z567,(R Z4204 u84 84),Z7702,Z567⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6087,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),(R Z6837 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4550 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,(R (R Z5352 u86 86) u96 96),Z1791,Z1791⟩,⟨(R u49 Z2717 49),Z6290,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,Z6977,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3540,(R Z7029 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1907 102),(R Z5396 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3735,Z7337,(R (R Z191 u84 84) u100 100)⟩,⟨(R u18 Z1081 18),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2193,(R Z5739 u96 96),Z2193,Z2193⟩,⟨Z3013,Z6579,Z3013,Z3013⟩⟩,⟨⟨(R u88 Z391 88),Z4036,(R Z7625 u118 118),(R u88 Z391 88)⟩,⟨Z1388,(R Z5070 u84 84),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z5992,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3166 127),Z6722,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4292 u86 86),Z7745,(R Z614 u74 74)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5239 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6134 u74 74),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3296 127),(R Z6889 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R (R Z7080 u74 74) u118 118),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),(R (R Z5521 u26 26) u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6453,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7388,(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z4966 u26 26),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2242,(R (R Z5782 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3068,Z6611,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4108,Z7649,(R u65 Z447 65)⟩,⟨(R Z1415 u26 26),(R Z5114 u26 26),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z6775,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),(R Z4400 u26 26),Z7816,(R u79 Z659 79)⟩,⟨Z1629,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6166 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R Z7119 u74 74),(R u1 Z89 1)⟩,⟨Z962,(R Z4795 u86 86),Z962,Z962⟩,⟨Z2083,(R Z5562 u26 26),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z6488 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3831,Z7439,(R u102 Z288 102)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5002 u36 36) u96 96) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u106 Z2284 106),Z5865,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3106,Z6663,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4158,Z7684,(R u15 Z531 15)⟩,⟨Z1478,(R (R Z5153 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z6824,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5328 u26 26) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2694 u100 100),Z6264,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3432,Z6960,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R (R Z7168 u74 74) u118 118),(R u65 Z130 65)⟩,⟨Z990,Z4898,Z990,Z990⟩,⟨(R u106 Z2165 106),(R (R Z5667 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2986 u42 42),Z6548,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7488 u118 118),(R u79 Z341 79)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5045,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2345,(R Z5960 u74 74),Z2345,Z2345⟩,⟨Z3122,(R Z6695 u118 118),Z3122,Z3122⟩⟩,⟨⟨Z579,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7709,Z579⟩,⟨Z1502,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z6094 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),(R Z6854 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4566 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z5360 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6310,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3491,Z6981,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,Z7033,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4691,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2846 127),Z6420,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3742,(R Z7341 u118 118),(R u1 Z195 1)⟩,⟨Z1086,(R Z4934 u84 84),Z1086,Z1086⟩,⟨Z2204,(R (R Z5762 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6586,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4054 u84 84),Z7631,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1393,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u106 Z2386 106),Z5999,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3188,(R Z6729 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z618,(R Z4300 u86 86),(R Z7766 u118 118),Z618⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5246 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R Z6139 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z6893 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7105 u74 74) u118 118),(R u1 Z39 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z4741 u36 36) u100 100),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R u104 Z2006 104),(R (R Z5536 u26 26) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6463,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z3794,(R Z7393 u118 118),Z247⟩,⟨(R u88 Z1162 88),(R Z4974 u26 26),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2261,(R (R Z5786 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3085,Z6616,Z3085,Z3085⟩⟩,⟨⟨(R Z455 u74 74),Z4120,Z7663,(R Z455 u74 74)⟩,⟨Z1430,(R (R Z5128 u36 36) u100 100),Z1430,Z1430⟩,⟨Z2454,(R Z6031 u74 74),Z2454,Z2454⟩,⟨(R Z3225 u118 118),Z6781,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z676,(R Z4428 u96 96),Z7843,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6242,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,Z6931,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7124 u74 74),(R u1 Z101 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2104 u42 42),(R (R (R Z5598 u36 36) u96 96) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),Z6512,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,Z7450,(R u15 Z308 15)⟩,⟨Z1273,(R Z5011 u96 96),Z1273,Z1273⟩,⟨Z2300,Z5890,Z2300,Z2300⟩,⟨Z3110,(R Z6668 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z545 79),Z4174,Z7688,(R u79 Z545 79)⟩,⟨Z1482,Z5166,Z1482,Z1482⟩,⟨(R u49 Z2516 49),Z6071,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),Z6828,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨(R u106 Z1758 106),(R (R Z5334 u26 26) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6276,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3439,Z6967,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3706,(R (R Z7172 u74 74) u118 118),Z158⟩,⟨(R Z1045 u17 17),(R (R Z4911 u36 36) u100 100),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u106 Z2173 106),Z5683,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6555,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z349,Z3883,Z7575,Z349⟩,⟨Z1343,Z5049,Z1343,Z1343⟩,⟨Z2352,Z5970,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z6702 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,(R Z4246 u84 84),Z7720,Z585⟩,⟨Z1509,(R (R Z5205 u84 84) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),Z6869,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4574 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z5369 u86 86) u96 96),Z1871,Z1871⟩,⟨Z2768,Z6318,Z2768,Z2768⟩,⟨Z3498,Z6987,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z6992,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4628,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),Z6336,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z166 u36 36),Z3724,(R Z7305 u118 118),(R Z166 u36 36)⟩,⟨Z1065,Z4918,Z1065,Z1065⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u106 Z3003 106),(R Z6562 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3986 u86 86),Z7585,(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5057 u84 84) u86 86),Z1370,Z1370⟩,⟨(R Z2372 u38 38),Z5983,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3152 127),(R Z6711 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z601,(R Z4266 u86 86),Z7726,Z601⟩,⟨Z1520,(R (R (R Z5224 u26 26) u84 84) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z6119 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R Z6879 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7057 u74 74),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4710,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5418 u26 26),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2855,Z6440,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),Z3758,Z7349,(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),(R (R Z4941 u86 86) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2217,(R (R Z5774 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3050 127),(R Z6594 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4080 u96 96),(R Z7641 u118 118),(R u1 Z408 1)⟩,⟨Z1402,(R Z5087 u86 86),Z1402,Z1402⟩,⟨(R u106 Z2393 106),Z6012,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3199,(R Z6745 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4330 u36 36) u100 100),Z7808,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5264 u84 84) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6152 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R (R Z6899 u74 74) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7110 u74 74),(R u1 Z44 1)⟩,⟨Z926,Z4764,Z926,Z926⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5545 u26 26) u36 36) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6475,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3813,Z7422,(R Z269 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4980 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2269 106),Z5832,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3091,(R Z6624 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4136 u26 26),Z7677,(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1444 u84 84),(R Z5142 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2476 u40 40),Z6044,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),Z6806,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,Z4464,(R Z7851 u118 118),Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3395,Z6938,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R Z7134 u74 74),(R u65 Z116 65)⟩,⟨(R u18 Z974 18),(R (R Z4863 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 Z2112 106),(R (R Z5615 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),Z6535,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,Z7463,(R u15 Z318 15)⟩,⟨Z1286,(R (R Z5018 u36 36) u100 100),Z1286,Z1286⟩,⟨Z2318,Z5934,Z2318,Z2318⟩,⟨Z3115,Z6680,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4190 u84 84) u86 86),Z7697,(R u79 Z557 79)⟩,⟨Z1493,Z5182,Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6083,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z6834,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4542 u96 96),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1787 u36 36),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6286 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,Z6973,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7024,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),(R Z6344 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3730,Z7333,(R Z188 u84 84)⟩,⟨(R Z1072 u86 86),(R (R Z4923 u26 26) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u106 Z3008 106),Z6568,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4012 u36 36) u100 100),Z7596,(R u88 Z385 88)⟩,⟨Z1381,(R Z5065 u84 84),Z1381,Z1381⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5988,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3163 127),Z6716,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z611,(R Z4282 u86 86),(R Z7730 u118 118),Z611⟩,⟨Z1536,(R (R Z5234 u26 26) u84 84),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6128 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R Z6885 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7070 u74 74),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4719,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,(R (R Z5510 u26 26) u96 96),Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z6446,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,Z7359,(R u65 Z225 65)⟩,⟨Z1148,(R Z4949 u86 86),Z1148,Z1148⟩,⟨Z2238,(R (R Z5779 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4100,Z7646,(R u1 Z423 1)⟩,⟨Z1412,(R Z5109 u26 26),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6019,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,Z6767,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R Z4374 u26 26),Z7812,(R u79 Z656 79)⟩,⟨Z1619,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1619,Z1619⟩,⟨(R u113 Z2622 113),(R Z6160 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7116 u74 74) u118 118),(R u65 Z68 65)⟩,⟨(R Z943 u17 17),(R (R Z4785 u26 26) u86 86),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2920 49),Z6483,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3826,Z7429,(R Z273 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4989,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨Z3100,Z6656,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z519 15),Z4144,Z7681,(R u15 Z519 15)⟩,⟨Z1466,(R (R Z5149 u36 36) u100 100),Z1466,Z1466⟩,⟨(R u104 Z2498 104),Z6060,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3238 63),Z6818,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R (R Z4476 u36 36) u100 100),Z691,Z691⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5316 u86 86) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2671 u36 36),Z6260,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3417,(R Z6944 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7151 u74 74),(R u65 Z127 65)⟩,⟨(R u18 Z984 18),Z4879,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2135,(R Z5658 u96 96),Z2135,Z2135⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R Z7484 u118 118),(R u79 Z334 79)⟩,⟨Z1321,Z5035,Z1321,Z1321⟩,⟨Z2342,Z5955,Z2342,Z2342⟩,⟨Z3119,Z6690,Z3119,Z3119⟩⟩,⟨⟨Z569,(R Z4206 u84 84),Z7706,Z569⟩,⟨Z1497,(R (R (R Z5194 u26 26) u84 84) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6088,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6838,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4551 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6291,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,Z6978,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z7030,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4680,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,(R Z5404 u86 86),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6412,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3737,Z7338,(R (R Z192 u84 84) u100 100)⟩,⟨(R u18 Z1082 18),(R Z4929 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2197,(R Z5749 u96 96),Z2197,Z2197⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),Z4038,Z7626,(R u104 Z392 104)⟩,⟨Z1389,(R Z5072 u84 84),Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z5995,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3175,Z6726,Z3175,Z3175⟩⟩,⟨⟨(R Z615 u74 74),(R Z4294 u86 86),Z7760,(R Z615 u74 74)⟩,⟨(R Z1549 u96 96),(R Z5243 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6135 u74 74),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3298 127),(R Z6890 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7081 u74 74),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4732,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R (R (R Z5522 u26 26) u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6455,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7389,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R (R Z4968 u26 26) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2248,(R (R Z5783 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3071,Z6612,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),Z4110,(R Z7650 u118 118),(R u65 Z449 65)⟩,⟨(R Z1418 u26 26),(R (R Z5117 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3219,Z6776,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z660 79),(R Z4419 u26 26),Z7833,(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6168 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z6928,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7120 u74 74),(R u1 Z91 1)⟩,⟨Z963,(R Z4797 u86 86),Z963,Z963⟩,⟨Z2095,(R Z5572 u26 26),Z2095,Z2095⟩,⟨(R u49 Z2929 49),Z6492,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3832,Z7441,(R u102 Z291 102)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5007 u96 96),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2287,Z5871,Z2287,Z2287⟩,⟨Z3107,Z6664,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z539 79),Z4168,(R Z7685 u118 118),(R u79 Z539 79)⟩,⟨Z1479,(R (R Z5154 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6066,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3245 63),Z6825,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z706,Z4498,Z706,Z706⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5329 u26 26) u86 86) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2695 u84 84),Z6270,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3434,Z6961,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3701,(R Z7169 u74 74),Z139⟩,⟨Z1023,(R Z4904 u84 84),Z1023,Z1023⟩,⟨(R u106 Z2167 106),(R (R Z5668 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6551,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3878,Z7568,(R u79 Z343 79)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5046,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨Z3123,(R Z6696 u118 118),Z3123,Z3123⟩⟩,⟨⟨Z580,(R Z4222 u84 84),Z7711,Z580⟩,⟨Z1503,(R (R Z5200 u84 84) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6095 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),Z6859,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4568 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),Z6312,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3493,Z6983,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R Z7034 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4692,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5412 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),Z6428,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,Z7342,(R u1 Z200 1)⟩,⟨(R u18 Z1093 18),(R Z4935 u84 84),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2210,(R (R Z5763 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u63 Z3030 63),Z6587,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4058 u86 86),(R Z7632 u118 118),(R u104 Z397 104)⟩,⟨Z1394,(R Z5082 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2387 106),Z6000,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3191,Z6730,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u86 86),Z7767,(R u15 Z621 15)⟩,⟨Z1553,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1553,Z1553⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6140 u74 74),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3320,(R Z6895 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7106 u74 74),(R u1 Z40 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z4747,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨(R u104 Z2010 104),(R (R Z5538 u26 26) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6464,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z249,Z3797,(R Z7395 u118 118),Z249⟩,⟨(R u88 Z1165 88),(R Z4975 u26 26),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5787 u36 36) u100 100),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3086,Z6618,Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),(R Z4122 u84 84),(R Z7665 u118 118),(R Z480 u26 26)⟩,⟨Z1436,Z5134,Z1436,Z1436⟩,⟨Z2466,(R Z6032 u74 74),Z2466,Z2466⟩,⟨Z3226,Z6782,Z3226,Z3226⟩⟩,⟨⟨Z678,(R (R Z4432 u36 36) u100 100),(R Z7844 u118 118),Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6244,Z2645,Z2645⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,(R Z7125 u74 74),(R u1 Z102 1)⟩,⟨(R Z967 u84 84),(R Z4853 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2105 u42 42),(R Z5604 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),Z6516,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R Z7451 u118 118),(R u15 Z309 15)⟩,⟨Z1274,(R (R Z5013 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2303,Z5891,Z2303,Z2303⟩,⟨Z3111,Z6672,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),Z4176,Z7691,(R u79 Z550 79)⟩,⟨Z1483,Z5168,Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z6072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6829,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4514 u36 36) u96 96) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1765,(R (R Z5336 u26 26) u86 86),Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u100 100),Z6278,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3452,Z6968,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3716,Z7295,Z162⟩,⟨(R Z1046 u17 17),Z4913,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2174 106),Z5686,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2992,Z6556,Z2992,Z2992⟩⟩,⟨⟨Z353,Z3884,(R Z7576 u118 118),Z353⟩,⟨Z1355,Z5050,Z1355,Z1355⟩,⟨Z2358,Z5972,Z2358,Z2358⟩,⟨(R u63 Z3136 63),(R Z6703 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z588,(R Z4250 u84 84),(R Z7721 u118 118),Z588⟩,⟨Z1510,(R (R Z5206 u84 84) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2539 113),(R Z6106 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),Z6874,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4576 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R (R Z5370 u86 86) u96 96),Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6319,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z6995,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4634,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨(R Z167 u36 36),Z3725,(R Z7330 u118 118),(R Z167 u36 36)⟩,⟨Z1069,Z4919,Z1069,Z1069⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z3004,(R Z6563 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4002,Z7587,(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R (R Z5059 u26 26) u84 84),Z1371,Z1371⟩,⟨(R u106 Z2375 106),Z5984,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3153 127),(R Z6712 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z608,(R (R Z4270 u86 86) u96 96),Z7727,Z608⟩,⟨(R Z1526 u26 26),(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2544 49),(R Z6120 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R Z6881 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7065 u74 74),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4712,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5463 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2859,(R Z6442 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3759,Z7350,(R u1 Z212 1)⟩,⟨Z1129,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1129,Z1129⟩,⟨Z2219,(R (R Z5775 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u127 Z3051 127),(R Z6595 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4084 u36 36) u100 100),Z7642,(R u1 Z411 1)⟩,⟨Z1403,(R Z5103 u26 26),Z1403,Z1403⟩,⟨(R u102 Z2394 102),Z6014,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3200,(R (R Z6746 u74 74) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4332 u36 36) u100 100),Z7809,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5265 u84 84) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6155 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z6900 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3633,(R Z7112 u74 74),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z939 u17 17),(R (R Z4768 u84 84) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u104 Z2066 104),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2912,Z6476,Z2912,Z2912⟩⟩,⟨⟨(R Z270 u38 38),Z3814,Z7423,(R Z270 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4981 u36 36) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2271 106),Z5833,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3094,Z6626,Z3094,Z3094⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4138,Z7678,(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5144 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2477,Z6050,Z2477,Z2477⟩,⟨(R u63 Z3234 63),Z6807,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4466,(R Z7852 u118 118),Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6254,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3397,Z6941,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R Z7136 u74 74),(R u65 Z117 65)⟩,⟨Z978,(R (R Z4864 u36 36) u100 100),Z978,Z978⟩,⟨(R u106 Z2113 106),(R (R Z5616 u36 36) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),Z6536,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,Z7465,(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5019 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2327,Z5938,Z2327,Z2327⟩,⟨Z3116,(R Z6683 u118 118),Z3116,Z3116⟩⟩,⟨⟨Z562,(R (R Z4198 u26 26) u84 84),Z7699,Z562⟩,⟨Z1494,Z5183,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6084,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z6835,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4546 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R Z5348 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6287 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z6974,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7027,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4648,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),(R Z5391 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),Z6348,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3732,Z7334,(R Z189 u100 100)⟩,⟨(R Z1074 u86 86),(R Z4924 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,(R Z5728 u96 96),Z2189,Z2189⟩,⟨(R u106 Z3010 106),Z6570,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4020,Z7611,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,(R Z5068 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2380 106),Z5990,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),Z6719,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4284 u86 86),Z7731,(R Z612 u74 74)⟩,⟨Z1545,(R (R Z5236 u84 84) u96 96),Z1545,Z1545⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6131 u74 74),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3293 127),(R Z6886 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7071 u74 74),(R u65 Z32 65)⟩,⟨(R Z810 u96 96),Z4720,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1989,(R (R (R Z5511 u26 26) u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2881 u24 24),Z6447,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7376,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z4950 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R (R Z5780 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4104,Z7647,(R u1 Z426 1)⟩,⟨Z1413,(R Z5110 u26 26),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6020,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,Z6768,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4378 u26 26) u96 96),Z7814,(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3353,Z6922,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3641,(R Z7117 u74 74),(R (R Z87 u74 74) u82 82)⟩,⟨Z960,(R (R Z4788 u86 86) u96 96),Z960,Z960⟩,⟨(R u104 Z2076 104),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2921 49),Z6484,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3829,(R Z7432 u118 118),(R u102 Z277 102)⟩,⟨Z1235,Z4990,Z1235,Z1235⟩,⟨(R u106 Z2280 106),Z5859,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3101,Z6659,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z524 15),(R Z4146 u96 96),Z7682,(R u15 Z524 15)⟩,⟨Z1470,(R (R Z5151 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2503,Z6062,Z2503,Z2503⟩,⟨(R u63 Z3239 63),Z6819,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,Z4482,Z694,Z694⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5326 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2678,Z6262,Z2678,Z2678⟩,⟨Z3418,Z6945,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7163 u74 74),(R u65 Z128 65)⟩,⟨(R u18 Z985 18),Z4890,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u106 Z2163 106),(R Z5659 u96 96),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2966,Z6546,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R Z7486 u118 118),(R u79 Z335 79)⟩,⟨Z1327,Z5042,Z1327,Z1327⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨Z3120,Z6692,Z3120,Z3120⟩⟩,⟨⟨Z576,(R (R Z4210 u84 84) u96 96),Z7707,Z576⟩,⟨Z1499,(R (R Z5195 u84 84) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6090,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6843,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4558 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,(R Z5355 u86 86),Z1811,Z1811⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7031,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4686,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5405 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3739,Z7339,(R (R Z193 u84 84) u100 100)⟩,⟨(R u18 Z1083 18),(R Z4931 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2198,(R Z5751 u96 96),Z2198,Z2198⟩,⟨(R u63 Z3019 63),Z6583,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4046,Z7629,(R u88 Z393 88)⟩,⟨Z1390,(R (R Z5074 u26 26) u86 86),Z1390,Z1390⟩,⟨Z2384,Z5996,Z2384,Z2384⟩,⟨Z3177,Z6727,Z3177,Z3177⟩⟩,⟨⟨Z616,(R Z4296 u86 86),(R Z7761 u118 118),Z616⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5244 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),(R Z6136 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u96 96),(R Z6891 u74 74),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7095 u74 74),(R u1 Z37 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u26 26),Z4733,(R (R u18 (R Z886 u17 17) 18) u26 26),(R (R u18 (R Z886 u17 17) 18) u26 26)⟩,⟨(R Z2002 u40 40),(R Z5531 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6456,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7390 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z4969 u26 26) u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2249,(R (R Z5784 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3073,Z6614,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),Z4114,Z7657,(R u65 Z450 65)⟩,⟨Z1423,Z5122,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6027,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,(R Z6777 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z669,(R Z4420 u26 26),(R Z7838 u118 118),Z669⟩,⟨(R Z1631 u24 24),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z6929,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R Z7122 u74 74),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4816 u26 26) u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2096,(R Z5573 u26 26),Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6496,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R Z7442 u118 118),(R Z294 u86 86)⟩,⟨Z1262,(R Z5008 u96 96),Z1262,Z1262⟩,⟨(R Z2293 u100 100),Z5874,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3108,(R Z6666 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),Z4170,Z7686,(R u79 Z543 79)⟩,⟨Z1480,(R (R Z5155 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z6826,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,Z4502,Z707,Z707⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R (R Z5330 u26 26) u36 36) u86 86) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6272,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3436,Z6965,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7170 u74 74) u118 118),Z141⟩,⟨Z1025,(R Z4907 u26 26),Z1025,Z1025⟩,⟨(R u106 Z2168 106),(R (R Z5670 u36 36) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6552,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,Z7572,(R u79 Z344 79)⟩,⟨(R (R Z1340 u74 74) u82 82),Z5047,(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2348,Z5967,Z2348,Z2348⟩,⟨Z3124,Z6699,Z3124,Z3124⟩⟩,⟨⟨Z581,(R Z4238 u84 84),Z7718,Z581⟩,⟨Z1504,(R (R Z5203 u84 84) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6096 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z6861 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4570 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z5365 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6316,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3495,Z6984,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7035,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4694,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1955 102),(R Z5413 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z6432,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7343,(R u1 Z201 1)⟩,⟨(R u18 Z1094 18),(R Z4936 u84 84),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2211,(R (R Z5764 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4060 u86 86),Z7633,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1399,(R Z5083 u86 86),Z1399,Z1399⟩,⟨(R u102 Z2389 102),Z6007,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3194,(R Z6736 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4306 u86 86),(R Z7768 u118 118),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6147 u74 74),Z2594,Z2594⟩,⟨Z3321,(R Z6896 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3618,(R Z7107 u74 74),(R u18 (R u1 Z41 1) 18)⟩,⟨Z917,Z4750,Z917,Z917⟩,⟨Z2029,(R (R Z5540 u26 26) u96 96),Z2029,Z2029⟩,⟨(R u104 Z2902 104),Z6471,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z255,Z3799,Z7396,Z255⟩,⟨Z1181,(R Z4976 u26 26),Z1181,Z1181⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5788 u36 36) u100 100),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3087,Z6620,Z3087,Z3087⟩⟩,⟨⟨(R Z481 u42 42),(R Z4124 u84 84),Z7666,(R Z481 u42 42)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5135,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2467,Z6038,Z2467,Z2467⟩,⟨(R Z3227 u118 118),Z6785,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z680,Z4450,(R Z7846 u118 118),Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5300 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6246,Z2647,Z2647⟩,⟨Z3378,Z6935,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R (R Z7126 u74 74) u118 118),(R u1 Z103 1)⟩,⟨Z969,(R Z4855 u96 96),Z969,Z969⟩,⟨(R Z2107 u42 42),(R Z5606 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),Z6520,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3849,Z7453,(R u15 Z314 15)⟩,⟨Z1282,(R (R Z5015 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2304,Z5915,Z2304,Z2304⟩,⟨Z3112,Z6675,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4178,Z7692,(R u79 Z551 79)⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6078,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3251 127),Z6830,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1782,(R (R Z5337 u26 26) u86 86),Z1782,Z1782⟩,⟨Z2700,Z6280,Z2700,Z2700⟩,⟨Z3455,Z6970,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3719,Z7296,(R Z163 u36 36)⟩,⟨(R Z1048 u17 17),Z4915,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2176 106),Z5699,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2994 106),Z6558,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z354,Z3885,Z7577,Z354⟩,⟨Z1364,Z5052,Z1364,Z1364⟩,⟨Z2364,Z5978,Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R Z6704 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z590,(R Z4252 u84 84),Z7723,Z590⟩,⟨Z1514,(R (R Z5207 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2540 113),(R Z6107 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z6875,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4580 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R (R Z5371 u86 86) u96 96),Z1886,Z1886⟩,⟨(R Z2776 u38 38),Z6320,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3505,Z6989,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R Z6999 u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),Z4636,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6340,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z172,Z3726,Z7331,Z172⟩,⟨(R Z1070 u86 86),Z4920,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u106 Z3005 106),(R Z6564 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4006 u96 96),Z7591,(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R (R Z5062 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2377,Z5985,Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R Z6713 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z609,(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7728 u118 118),Z609⟩,⟨Z1532,(R (R Z5229 u26 26) u84 84),Z1532,Z1532⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6123 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3274 63),Z6882,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7066 u74 74) u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1968 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2860,(R Z6444 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R Z7351 u118 118),(R u1 Z213 1)⟩,⟨Z1141,(R Z4944 u86 86),Z1141,Z1141⟩,⟨Z2236,(R (R Z5777 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z6596 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,Z7643,(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5104 u26 26) u96 96),Z1404,Z1404⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3201,(R Z6747 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4356,(R Z7810 u118 118),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5266 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6156 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z6917,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7114 u74 74),(R u65 Z62 65)⟩,⟨(R Z940 u17 17),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z5547 u26 26) u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2914 49),Z6477,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3817,Z7424,(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4986,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2272 106),Z5853,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3096,Z6627,Z3096,Z3096⟩⟩,⟨⟨Z512,Z4140,Z7679,Z512⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5145 u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R Z2478 u40 40),Z6052,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),(R Z6816 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4468,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6255,Z2669,Z2669⟩,⟨Z3412,Z6942,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7144 u74 74),(R u65 Z118 65)⟩,⟨Z979,(R (R Z4866 u36 36) u100 100),Z979,Z979⟩,⟨(R u106 Z2115 106),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z6538,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R Z7466 u118 118),(R u79 Z328 79)⟩,⟨Z1315,(R (R Z5020 u36 36) u100 100),Z1315,Z1315⟩,⟨Z2339,Z5942,Z2339,Z2339⟩,⟨Z3117,(R Z6684 u118 118),Z3117,Z3117⟩⟩,⟨⟨Z565,(R Z4202 u84 84),Z7701,Z565⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6086,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6836,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4548 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R Z5349 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2712 49),(R Z6288 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3464,Z6976,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,Z7028,(R u1 Z16 1)⟩,⟨(R u15 Z759 15),Z4676,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z5393 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),Z6404,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3733,Z7335,(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,(R (R Z4926 u84 84) u96 96),Z1075,Z1075⟩,⟨Z2191,(R Z5731 u96 96),Z2191,Z2191⟩,⟨(R u106 Z3011 106),Z6572,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z390,Z4034,(R Z7621 u118 118),Z390⟩,⟨Z1383,(R Z5069 u84 84),Z1383,Z1383⟩,⟨(R u106 Z2381 106),Z5991,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),Z6720,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z613 u74 74),(R Z4290 u86 86),(R Z7732 u118 118),(R Z613 u74 74)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6132 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R Z6888 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7074 u74 74),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4724,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R Z5519 u26 26),Z1990,Z1990⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7386 u118 118),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z4956 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z5781 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4106,Z7648,(R u65 Z446 65)⟩,⟨Z1414,(R Z5111 u26 26),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,Z6774,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4384 u26 26) u36 36) u100 100),(R Z7815 u118 118),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7118 u74 74),Z88⟩,⟨Z961,(R (R (R Z4789 u36 36) u86 86) u100 100),Z961,Z961⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5560 u26 26),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2926 49),(R Z6487 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,Z7434,(R u102 Z282 102)⟩,⟨(R (R Z1256 u17 17) u26 26),Z4997,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u106 Z2281 106),Z5864,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3105,Z6660,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4152 u36 36) u100 100),(R Z7683 u118 118),(R u15 Z525 15)⟩,⟨Z1471,(R (R Z5152 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6063,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3240 63),Z6821,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5327 u26 26) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2684,Z6263,Z2684,Z2684⟩,⟨Z3420,Z6959,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R (R Z7165 u74 74) u118 118),(R u65 Z129 65)⟩,⟨(R u18 Z986 18),Z4894,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u106 Z2164 106),(R Z5662 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2976,Z6547,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7487,(R u79 Z340 79)⟩,⟨(R (R Z1335 u74 74) u82 82),Z5043,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2344,(R Z5959 u74 74),Z2344,Z2344⟩,⟨Z3121,(R Z6694 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z578,(R (R (R Z4214 u36 36) u84 84) u100 100),Z7708,Z578⟩,⟨Z1500,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6092,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z6851,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4560 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1812 u100 100),(R Z5359 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z6298,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3489,(R Z6980 u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7032 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4688,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2841 127),Z6418,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3741,Z7340,Z194⟩,⟨Z1084,(R Z4933 u84 84),Z1084,Z1084⟩,⟨Z2203,(R Z5752 u96 96),Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6584,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4052,(R Z7630 u118 118),(R u104 Z394 104)⟩,⟨Z1392,(R (R Z5077 u86 86) u96 96),Z1392,Z1392⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5998,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3182,Z6728,Z3182,Z3182⟩⟩,⟨⟨(R Z617 u74 74),(R Z4298 u86 86),Z7763,(R Z617 u74 74)⟩,⟨(R Z1551 u86 86),(R Z5245 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2570 113),(R Z6138 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z6892 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3615,(R Z7097 u74 74),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4740 u96 96),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u104 Z2004 104),(R (R (R (R Z5532 u26 26) u36 36) u96 96) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z6460,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z244,Z3774,Z7392,Z244⟩,⟨(R u88 Z1161 88),(R Z4973 u26 26),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2252,(R (R Z5785 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3082,Z6615,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),Z4116,Z7662,(R u65 Z452 65)⟩,⟨Z1424,(R Z5127 u96 96),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6028,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3224 u118 118),Z6778,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z671,(R Z4426 u96 96),(R Z7842 u118 118),Z671⟩,⟨Z1659,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,(R Z6930 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7123 u74 74),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R (R Z4828 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2099,(R Z5577 u26 26),Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3845,Z7445,Z300⟩,⟨Z1264,(R Z5010 u96 96),Z1264,Z1264⟩,⟨Z2295,(R Z5882 u74 74),Z2295,Z2295⟩,⟨Z3109,(R Z6667 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z544 79),Z4172,(R Z7687 u118 118),(R u79 Z544 79)⟩,⟨Z1481,(R (R Z5156 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6827 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,Z4506,Z711,Z711⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5332 u26 26) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6274,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3437,Z6966,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3704,(R Z7171 u74 74),Z146⟩,⟨Z1032,(R Z4910 u96 96),Z1032,Z1032⟩,⟨(R u106 Z2170 106),(R (R Z5671 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6554,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,Z7574,(R u79 Z346 79)⟩,⟨Z1341,Z5048,Z1341,Z1341⟩,⟨Z2351,Z5968,Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z583,(R Z4242 u84 84),Z7719,Z583⟩,⟨Z1508,(R (R Z5204 u84 84) u86 86),Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6099,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4572 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z5367 u86 86) u96 96),Z1817,Z1817⟩,⟨(R Z2750 u118 118),Z6317,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3496,Z6986,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7036 u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1957 102),(R Z5414 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z6434,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,Z7344,(R u1 Z206 1)⟩,⟨(R u18 Z1095 18),(R (R Z4938 u26 26) u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2212,(R (R Z5766 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6591,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4072,Z7638,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,(R Z5084 u86 86),Z1400,Z1400⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6008,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3195,(R Z6737 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z632 15),(R Z4308 u86 86),(R Z7792 u118 118),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6148 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z6897 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7108 u74 74),(R u1 Z42 1)⟩,⟨Z922,(R Z4757 u96 96),Z922,Z922⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5541 u26 26) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u88 Z2903 88),Z6472,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z261,Z3800,(R Z7397 u118 118),Z261⟩,⟨(R u88 Z1218 88),(R Z4977 u26 26),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2265 u42 42),Z5824,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3088,(R Z6622 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4126 u86 86),Z7674,(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5137,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2470,Z6040,Z2470,Z2470⟩,⟨(R Z3228 u118 118),Z6790,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z682,Z4454,(R Z7848 u118 118),Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,Z6248,Z2654,Z2654⟩,⟨Z3380,Z6936,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R Z7128 u74 74),(R u1 Z104 1)⟩,⟨(R u18 Z972 18),(R Z4857 u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2108 u42 42),(R Z5607 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6521,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7459 u118 118),(R u15 Z315 15)⟩,⟨Z1283,(R (R Z5016 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2313,Z5918,Z2313,Z2313⟩,⟨Z3113,Z6676,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),Z4184,Z7694,(R u79 Z555 79)⟩,⟨Z1491,Z5179,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6831,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4522 u96 96),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1783,(R (R Z5339 u26 26) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2701 49),Z6282,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3456,Z6971,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3721,Z7299,(R Z164 u36 36)⟩,⟨Z1063,Z4916,Z1063,Z1063⟩,⟨(R u106 Z2179 106),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2997 106),Z6559,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z364,Z3886,Z7578,Z364⟩,⟨Z1366,Z5053,Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u42 42),Z5980,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z6707,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,(R (R Z4258 u26 26) u86 86),Z7724,Z599⟩,⟨Z1515,(R (R Z5222 u26 26) u84 84),Z1515,Z1515⟩,⟨Z2541,(R Z6108 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z6876 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4584 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1891,(R (R Z5372 u86 86) u96 96),Z1891,Z1891⟩,⟨(R Z2777 u38 38),Z6328,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3506,(R Z6990 u118 118),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
