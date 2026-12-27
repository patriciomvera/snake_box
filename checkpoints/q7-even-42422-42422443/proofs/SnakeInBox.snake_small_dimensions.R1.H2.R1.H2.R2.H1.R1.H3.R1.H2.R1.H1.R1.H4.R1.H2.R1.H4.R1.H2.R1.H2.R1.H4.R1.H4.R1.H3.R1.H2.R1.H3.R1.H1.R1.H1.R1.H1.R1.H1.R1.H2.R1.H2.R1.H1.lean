import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138548935098396) (lf 90117) (lf 90117)) (node (lf 125356406513796) (lf 122609640030276) (lf 125356406513796) (lf 125356406513796)) (node (lf 135804116164807) (lf 11006345252) (lf 135804116164807) (lf 135804116164807)) (lf 136905775325369)) (node (node (lf 2885787659) (lf 117661166649416) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849682) (lf 747672309497905160) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709890863261) (lf 93463052255274) (lf 123709890863261) (lf 123709890863261)) (lf 8658034785)) (node (node (lf 10805715081) (lf 117661435084876) (lf 10805715081) (lf 10805715081)) (node (lf 67624059232299) (lf 7305649320498383061004) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911047) (lf 129754720993336) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 12550627467) (lf 9932890132) (lf 12550627467) (lf 12550627467)) (node (lf 14497161352) (lf 6567806583544469602324) (lf 14497161352) (lf 14497161352)) (node (lf 16175194287) (lf 129755928952906) (lf 16175194287) (lf 16175194287)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 9298077833243826683932) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 14966997074) (lf 3825508361) (lf 3825508361)) (node (lf 8120967257) (lf 120957285662756) (lf 8120967257) (lf 8120967257)) (lf 16846315739)) (node (node (lf 15944059559941) (lf 136353267253326) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638464533) (lf 101164197019656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 1062942977796407338) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 1946329107) (lf 136353804124246) (lf 1946329107) (lf 1946329107)) (node (lf 1423205656064114740) (lf 8707664920497642422284) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7449976939) (lf 108858631045180) (lf 7449976939) (lf 7449976939)) (lf 3244349)) (node (node (lf 121506572230805) (lf 122606687125542) (lf 121506572230805) (lf 121506572230805)) (node (lf 1679437) (lf 972858889278554132) (lf 1679437) (lf 1679437)) (node (lf 140753663541484) (lf 15838642284) (lf 140753663541484) (lf 140753663541484)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 123156980039726) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422538) (lf 122610311397468) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733439131) (lf 828753595465138214) (lf 121510733439131) (lf 121510733439131)) (lf 68726792364093)) (node (node (lf 7526974222789667537028) (lf 138555109113976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167217803412) (lf 74773770567688) (lf 101167217803412) (lf 101167217803412)) (node (lf 942181) (lf 111062620389426) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 712727) (lf 1004392885984198664) (lf 712727) (lf 712727)) (node (lf 12027736550504854519879) (lf 945832893065232396) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1941613) (lf 13288128580) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 778263) (lf 122606955954218) (lf 778263) (lf 778263)) (node (lf 120960038027404) (lf 120956211920916) (lf 120960038027404) (lf 120960038027404)) (lf 112434676557187077582389300) (lf 3359103))) (node (node (node (lf 4899020807) (lf 112162400469046) (lf 4899020807) (lf 4899020807)) (node (lf 1974447) (lf 6124985639985762959368) (lf 1974447) (lf 1974447)) (node (lf 51133398229021) (lf 1062940778772856870) (lf 51133398229021) (lf 51133398229021)) (lf 115457138689183988937637950)) (node (node (lf 13892722831) (lf 117659824472116) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685179542) (lf 8117540244724680163336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7047258149) (lf 945857082320977976) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 5973155849) (lf 122604942229516) (lf 5973155849) (lf 5973155849)) (node (lf 48933166964805) (lf 76973599424524) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590605) (lf 1062964968028782660) (lf 139104127590605) (lf 139104127590605)) (lf 3277145)) (node (node (lf 6509830173) (lf 122608834625596) (lf 6509830173) (lf 6509830173)) (node (lf 1522279352254488594) (lf 93469494558756) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 16577880247) (lf 136349106503696)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 14966227012) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061571270) (lf 90166933291044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315055288)) (node (node (lf 9597722763) (lf 136352864600136) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 8707610875103090622472) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008927827197264028) (lf 11409063978) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 17249050849)) (node (node (lf 5570207763) (lf 136353133035596) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 738667311682322444) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 8707854095871248138296) (lf 15503777959) (lf 15503777959)) (lf 3506485)) (node (node (lf 1286173) (lf 1004393987374891044) (lf 1286173) (lf 1286173)) (node (lf 12175256455500821782538) (lf 765693307493105684) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040714415) (lf 1062960570519355466) (lf 16040714415) (lf 16040714415)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064718856) (lf 14967079004) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 136904298930391) (lf 8117540260117842952228) (lf 136904298930391) (lf 136904298930391)) (lf 16846119099)) (node (node (lf 9887797105876965343236) (lf 1966192) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299813) (lf 9127297032) (lf 64325524299813) (lf 64325524299813)) (node (lf 12986944728738600517664) (lf 101167015591986) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178765)) (node (node (lf 99516339626131) (lf 138553095848026) (lf 99516339626131) (lf 99516339626131)) (node (lf 516151) (lf 7748461250260765179916) (lf 516151) (lf 516151)) (node (lf 7449960491) (lf 852028) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 121506840682637) (lf 1004421475300212774) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625469003) (lf 81371645575188) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332403) (lf 118755041280088) (lf 8255332403) (lf 8255332403)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 102266661453876) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 6567671468958578475016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 91264028999718) (lf 138003407855771) (lf 138003407855771)) (lf 141304224653533)) (node (node (lf 918820095555379332) (lf 100067638165556) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957927) (lf 7969885227341442498568) (lf 101717107957927) (lf 101717107957927)) (node (lf 1594336947366314084) (lf 11946229810) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3424537)) (node (node (lf 14429642899) (lf 74773166522376) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 76973599129612) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824881924623630630988) (lf 108859436351556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490127)) (node (node (lf 1319063) (lf 1004411580500721714) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339913230) (lf 8117540251321749930004) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13724936103172250566708) (lf 3506559))) (node (node (node (lf 598025) (lf 123157516910646) (lf 598025) (lf 598025)) (node (lf 32439284441139) (lf 8117233999950018412552) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 120957419880486) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 13892706439) (lf 138550545711156) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 990866691792273416) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 1062950674377441336) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 10330573028833030750216) (lf 1004411577950584844) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 48933166964745) (lf 7305649324896429572116) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598604) (lf 120953259130948) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3318163)) (node (node (lf 10805813393) (lf 1826876) (lf 10805813393) (lf 10805813393)) (node (lf 133055269986450) (lf 801730900605157412) (lf 133055269986450) (lf 133055269986450)) (lf 9150697582724241866934) (lf 9297969740255699828752)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 126455515504774) (lf 1004421477447696454) (lf 126455515504774) (lf 126455515504774)) (node (lf 9076798001593970114710) (lf 11006410788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 11476787339) (lf 117661435084876) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 7969759126551875895304) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232406172) (lf 93466273546282) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 2105593)) (node (node (lf 12013707411) (lf 9298167931624653324364) (lf 12013707411) (lf 12013707411)) (node (lf 137451504287914) (lf 91268860657676) (lf 137451504287914) (lf 137451504287914)) (node (lf 8121032807) (lf 1062950674914705464) (lf 8121032807) (lf 8121032807)) (lf 3506487)) (node (node (lf 33537050976269) (lf 122606552907812) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416455883) (lf 7453286327881157722132) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186217) (lf 14496366680) (lf 70926084186217) (lf 70926084186217)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 9298140883638609985564) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966160039946) (lf 15838576735) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 136354476007638) (lf 990882084955062308) (lf 136354476007638) (lf 136354476007638)) (lf 68727732019293)) (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740197) (lf 1062924286098374664) (lf 101716973740197) (lf 101716973740197)) (node (lf 141302345474265) (lf 97863514685490) (lf 141302345474265) (lf 141302345474265)) (lf 3326221)) (node (node (lf 98966516703378) (lf 138555109113976) (lf 98966516703378) (lf 98966516703378)) (node (lf 17181376672) (lf 828739305035202572) (lf 17181376672) (lf 17181376672)) (node (lf 16846266603) (lf 115456506216508) (lf 16846266603) (lf 16846266603)) (lf 3260741)) (node (node (lf 990879889489084556) (lf 122606955495466) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 51132458639373) (lf 990873288056537108) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 1062970466124005468) (lf 16846315731) (lf 16846315731)) (lf 3539321))) (node (node (node (lf 13355835527) (lf 1474612) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 7453115184498247565320) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 972868784883204134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606910172)) (node (node (lf 3154255887) (lf 8265042163909842763828) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 7969903241739952013320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 972875383026942002) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 963870385950048390) (lf 14966390792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 120955675049996) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 1062960569982206020) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3293523)) (node (node (lf 1269903) (lf 122607492825138) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 6567788577942053109796) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147447) (lf 85771570872336))) (node (node (node (lf 900799099506311300) (lf 112162668904506) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619602099) (lf 738665109706276872) (lf 102816619602099) (lf 102816619602099)) (node (lf 12839492372788972978204) (lf 972868785957175334) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 2023663)) (node (node (lf 1224988445433233416) (lf 112163608428616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416639157) (lf 74774576168968) (lf 12416639157) (lf 12416639157)) (node (lf 15839568036) (lf 101162049634360) (lf 15839568036) (lf 15839568036)) (lf 3244331)) (node (node (lf 6107144219) (lf 1004421473555382284) (lf 6107144219) (lf 6107144219)) (node (lf 57729259970569) (lf 738671709728833556) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 129750157590596) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 15100813457) (lf 129757338239036) (lf 15100813457) (lf 15100813457)) (node (lf 48934106587207) (lf 101166076067876) (lf 48934106587207) (lf 48934106587207)) (lf 70926621122665) (lf 8265069165716397735952)))) (node (node (node (node (lf 872488965) (lf 7600977378459460927516) (lf 872488965) (lf 872488965)) (node (lf 7046750245) (lf 14966931530) (lf 7046750245) (lf 7046750245)) (node (lf 66526426882121) (lf 90167738662948) (lf 66526426882121) (lf 66526426882121)) (lf 16980599027)) (node (node (lf 13624500363) (lf 138552156323916) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 97865662087176) (lf 64324987412517) (lf 64324987412517)) (node (lf 778327) (lf 129753781469226) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 12013756563) (lf 8855419053356566134862) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 6789203536828359393292) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161865) (lf 118753161936956) (lf 7584161865) (lf 7584161865)) (lf 3440955)) (node (node (lf 85837127537679366701088780) (lf 122606553301028) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981897982156300426) (lf 828743699323617300) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657395039200723048) (lf 129757136912476) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545))) (node (node (node (lf 738671712145571973) (lf 109962840309806) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 102266259726474) (lf 1004423677276291154) (lf 102266259726474) (lf 102266259726474)) (node (lf 1794139) (lf 93469628776486) (lf 1794139) (lf 1794139)) (lf 70926889492573)) (node (node (lf 112709673787525) (lf 136354475212896) (lf 112709673787525) (lf 112709673787525)) (node (lf 101167217918116) (lf 9127362568) (lf 101167217918116) (lf 101167217918116)) (node (lf 1153045214564941984) (lf 11945934898) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 1237015) (lf 9298167939321234718810) (lf 1237015) (lf 1237015)) (node (lf 1459221259681832964) (lf 76973599064076) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16040943787) (lf 118755041148988) (lf 16040943787) (lf 16040943787)) (lf 3424585)) (node (node (lf 778273) (lf 14966669354) (lf 778273) (lf 778273)) (node (lf 121509793849485) (lf 8117477200926966628372) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867123) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 8117197971152999383048) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817037) (lf 11140628518) (lf 53332555817037) (lf 53332555817037)) (lf 1056879)) (node (node (lf 5301985295) (lf 7896125296833490157620) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 120955406614536) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876069) (lf 1062947375842918450) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 5972959253) (lf 1004384090159480844) (lf 5972959253) (lf 5972959253)) (node (lf 1035941177416278150) (lf 972854492306014220) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104127639757) (lf 852036) (lf 139104127639757) (lf 139104127639757)) (lf 3473751)) (node (node (lf 1826959) (lf 14966784056) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 8117315080136474017828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130791) (lf 109960827043856))) (node (node (node (lf 109960827576452) (lf 138550948364346) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816619585683) (lf 738665112659066888) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766861) (lf 1062940779310055462) (lf 139103053766861) (lf 139103053766861)) (lf 8658067577)) (node (node (lf 9731956877) (lf 136352864600136) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475188) (lf 81373255860236) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274567) (lf 115461069619256) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 12550643867) (lf 1004392886789505044) (lf 12550643867) (lf 12550643867)) (node (lf 14497161414) (lf 747678906567671828) (lf 14497161414) (lf 14497161414)) (node (lf 110620845065368920025317422) (lf 108859436630086) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162467)) (node (node (lf 12080947332) (lf 122609103093828) (lf 12080947332) (lf 12080947332)) (node (lf 119311441748119) (lf 8707691955289546227748) (lf 119311441748119) (lf 119311441748119)) (lf 66528305946681) (lf 1277980))))) (node (node (node (node (node (lf 155653) (lf 95667980976156) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 122610042732612) (lf 1368103) (lf 1368103)) (node (lf 118211661586583) (lf 945846087204700196) (lf 118211661586583) (lf 118211661586583)) (lf 141303956054201)) (node (node (lf 5033271307) (lf 119860189937736) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376486105234) (lf 91268592222216) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139103322218653) (lf 11408998442) (lf 139103322218653) (lf 139103322218653)) (lf 8657969249)) (node (node (lf 720655664502898824) (lf 119860458373196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550665754) (lf 7453223273088327909388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 12348981304) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 14698111115) (lf 14966489108) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 765693305077186580) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 13556940874) (lf 16040943823) (lf 16040943823)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (node (lf 7046897701) (lf 14496292952) (lf 7046897701) (lf 7046897701)) (node (lf 8120901705) (lf 11006705700) (lf 8120901705) (lf 8120901705)) (lf 16846315707)) (node (node (lf 42333143965709) (lf 1753174) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 7969822176946659196936) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 93466273841194) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 1946329093) (lf 123159932829786) (lf 1946329093) (lf 1946329093)) (node (lf 11658900734477227950108) (lf 828739301277106188) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315742795) (lf 972888576092618812) (lf 7315742795) (lf 7315742795)) (lf 3277117)) (node (node (lf 121506572230797) (lf 1004411579695415334) (lf 121506572230797) (lf 121506572230797)) (node (lf 51132458688581) (lf 990873288056471572) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 1062964968565866578) (lf 1990771) (lf 1990771)) (lf 3309941))) (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 101166210285606) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658288700)) (node (node (lf 918813498284261508) (lf 98967723868206) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 1062924286098440200) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 115460666966066) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 5838659603) (lf 1004393985495842824) (lf 5838659603) (lf 5838659603)) (node (lf 12027736550504451858438) (lf 990868890010025996) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129722712141) (lf 972886377069330500) (lf 62129722712141) (lf 62129722712141)) (lf 3359055)) (node (node (lf 778255) (lf 1004403883919212594) (lf 778255) (lf 778255)) (node (lf 129756131049612) (lf 9932963860) (lf 129756131049612) (lf 129756131049612)) (lf 13724936103172250681396) (lf 3383707))) (node (node (node (lf 139273) (lf 113261912113206) (lf 139273) (lf 139273)) (node (lf 1974417) (lf 6567707497755597504520) (lf 1974417) (lf 1974417)) (node (lf 68725718605853) (lf 91267250290726) (lf 68725718605853) (lf 68725718605853)) (lf 2105595)) (node (node (lf 11745222795) (lf 119858847760436) (lf 11745222795) (lf 11745222795)) (node (lf 1107986125593821334) (lf 972852293282758664) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852630117) (lf 972878680487854136) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 10330428900450144256008) (lf 76970377863180) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 57729259987013) (lf 6125057704176870785044) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 990910671452045380) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178845)) (node (node (lf 270353) (lf 122609103093820) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 801730897652367396) (lf 133605092909203) (lf 133605092909203)) (lf 16577781975) (lf 138548129792016)))) (node (node (node (node (lf 1138821) (lf 8264952078723155656732) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 1004413780866187334) (lf 127005338427527) (lf 127005338427527)) (node (lf 8191327264458147414166) (lf 1062939679261163556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708208312)) (node (node (lf 10403029131) (lf 138551887888456) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 747672312719130632) (lf 31339638579237) (lf 31339638579237)) (node (lf 1135030266232520860) (lf 972870983906525226) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105597)) (node (node (lf 5570453523) (lf 138552156323916) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 8707601870102859120652) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108016365720617126) (lf 990893080876646456) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359031)) (node (node (lf 18143888187405) (lf 1004400584444756004) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328513094859710474) (lf 6789203541226405904404) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8855513644349823500462) (lf 118761349382226) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342701))) (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (node (lf 1333122668064702472) (lf 852063) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 136903762043081) (lf 972867686445547556) (lf 136903762043081) (lf 136903762043081)) (lf 9298289549712696230074)) (node (node (lf 9887797112474236461066) (lf 2031736) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325524299797) (lf 972852292208787464) (lf 64325524299797) (lf 64325524299797)) (node (lf 106390194929471084095537184) (lf 828760195756130354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244301)) (node (node (lf 99516339626117) (lf 136354475212896) (lf 99516339626117) (lf 99516339626117)) (node (lf 516143) (lf 7969822179145682452492) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 15838576700) (lf 8255266891) (lf 8255266891)) (lf 3178821)) (node (node (lf 121506572181645) (lf 1004423674323501094) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688525) (lf 909808493555908628) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 1062968267100749912) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 6789032397843495747592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 891803990382575654) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609606910172)) (node (node (lf 1171471) (lf 7527172400960118521908) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 891787499989942280) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 129754318340146) (lf 1892581) (lf 1892581)) (lf 3473689)) (node (node (lf 12282159239) (lf 122604673794056) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 111060070252556) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 13556596804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 1319055) (lf 11946156082) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 972858890352525332) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 131953610063926) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289668611578937106450) (lf 666607518621007880) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 68725718491165) (lf 11140923430) (lf 68725718491165) (lf 68725718491165)) (lf 2056439)) (node (node (lf 13892968591) (lf 112162400469046) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 8707854069482969071624) (lf 8120639543) (lf 8120639543)) (node (lf 7852564517) (lf 101162854875192) (lf 7852564517) (lf 7852564517)) (lf 3375401)) (node (node (lf 10330573028833030733832) (lf 9396019212) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 57729259986953) (lf 7453223277486374420500) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366860) (lf 1062970465587003460) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375457)) (node (node (lf 1319069) (lf 122609640030268) (lf 1319069) (lf 1319069)) (node (lf 133055538421906) (lf 801730901410463780) (lf 133055538421906) (lf 133055538421906)) (lf 2039929) (lf 7527172381168909221904)))) (node (node (node (node (lf 1204363) (lf 109961632350236) (lf 1204363) (lf 1204363)) (node (lf 126456052375686) (lf 1004423676470984774) (lf 126456052375686) (lf 126456052375686)) (node (lf 1777753) (lf 972867685371641892) (lf 1777753) (lf 1777753)) (lf 8389615707)) (node (node (lf 13624270987) (lf 123158993305676) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 765686710423339016) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826911) (lf 118758665027626) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 14161191059) (lf 9150666036628746534988) (lf 14161191059) (lf 14161191059)) (node (lf 137451504287898) (lf 7969741114352389636108) (lf 137451504287898) (lf 137451504287898)) (node (lf 7047274569) (lf 108856349327420) (lf 7047274569) (lf 7047274569)) (lf 3522871)) (node (node (lf 51129237020685) (lf 1004411579561197604) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813212455051) (lf 97866467393556) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 129756868477016) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 9298167905236374257692) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965346314) (lf 15839518828) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 136354006221000) (lf 1062939679261524004) (lf 136354006221000) (lf 136354006221000)) (lf 70926889558125)) (node (node (lf 112709673787531) (lf 123159932829786) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 74774575808520) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709890961569) (lf 1062947375842558002) (lf 123709890961569) (lf 123709890961569)) (lf 3375377)) (node (node (lf 98966046916740) (lf 9150593984532266614870) (lf 98966046916740) (lf 98966046916740)) (node (lf 1459221259950293061) (lf 76970377838604) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15906726091) (lf 990910671452045372) (lf 15906726091) (lf 15906726091)) (lf 3293509)) (node (node (lf 990878240020267148) (lf 122606955561002) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928551661581) (lf 81370840334356) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 129750157590632) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 76974940848136) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 91266444918822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105000063196)) (node (node (lf 5301739535) (lf 8855337974269622157364) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669463) (lf 8707773004689676255240) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990887) (lf 8707836078174203740210) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 1543675913) (lf 1004421473286946824) (lf 1543675913) (lf 1543675913)) (node (lf 127008023044231) (lf 9396092940) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314358860) (lf 14093533252) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3342675)) (node (node (lf 1826971) (lf 122607895085112) (lf 1826971) (lf 1826971)) (node (lf 999912930287337614) (lf 747687702123823140) (lf 999912930287337614) (lf 999912930287337614)) (lf 7986798647) (lf 8264843985735028801552))) (node (node (node (lf 900799099506311300) (lf 1523770) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 90169080578056) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709890977997) (lf 990883184466690086) (lf 123709890977997) (lf 123709890977997)) (lf 2023647)) (node (node (lf 1224996691971784716) (lf 8855355999663247949896) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136901614297269) (lf 1062924286635638792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 108863999754296) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 6107389979) (lf 122604942589964) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745161) (lf 738671710534139924) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 118760544075846) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 1843361) (lf 7785144380) (lf 1843361) (lf 1843361)) (node (lf 103367511432038939215052822) (lf 7748461263454904713252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 70926621122617) (lf 119856431841296)))) (node (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 3825524745) (lf 1004418179181199434) (lf 3825524745) (lf 3825524745)) (node (lf 5973401673) (lf 111061680865316) (lf 5973401673) (lf 5973401673)) (lf 16980599019)) (node (node (lf 7453250302387237781643) (lf 1687630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 7969795155348894924808) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 11409457194) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 14161240211) (lf 8855446074954330406990) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 801717703512834060) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121032777) (lf 6979878972) (lf 8121032777) (lf 8121032777)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 1004400584578973734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053955576194228362) (lf 101165002326036) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1657395039200706664) (lf 14764900444) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313))) (node (node (node (lf 1105927) (lf 112161863598126) (lf 1105927) (lf 1105927)) (node (lf 128655344124075) (lf 122609640308818) (lf 128655344124075) (lf 128655344124075)) (node (lf 51133398278219) (lf 801731997163995174) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109)) (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (node (lf 101167217918100) (lf 945830694041976840) (lf 101167217918100) (lf 101167217918100)) (node (lf 1153045214564909216) (lf 97863514751026) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 188435) (lf 122606552866852) (lf 188435) (lf 188435)) (node (lf 1459221259950268420) (lf 891789696731480076) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16846250187) (lf 129749620686908) (lf 16846250187) (lf 16846250187)) (lf 3162443)) (node (node (lf 221207) (lf 1004418177033715754) (lf 221207) (lf 221207)) (node (lf 130305886871693) (lf 909808495569223700) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867109) (lf 3416479))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 630578721601978376) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 972868784883269670) (lf 68725987057755) (lf 68725987057755)) (lf 1056863)) (node (node (lf 9731956875) (lf 8265060178308352278580) (lf 9731956875) (lf 9731956875)) (node (lf 828762948696850582) (lf 9127657480) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7315726437) (lf 97864320352306) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 3825377289) (lf 1004392886252634124) (lf 3825377289) (lf 3825377289)) (node (lf 1035945575462789254) (lf 972854493111320588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 15838576708) (lf 139104396091621) (lf 139104396091621)) (lf 3490135)) (node (node (lf 999887088542466190) (lf 1004421476508172344) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 63227757748243) (lf 8707610890496253411364) (lf 63227757748243) (lf 63227757748243)) (lf 16712130775) (lf 112159850332176))) (node (node (node (lf 1138699) (lf 112163608428616) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 8707601867903835865096) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733389981) (lf 97867943788586) (lf 121510733389981) (lf 121510733389981)) (lf 8658067569)) (node (node (lf 9731956873) (lf 8265105225299742343240) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 6125057699778824273932) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 118759604551736) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 14698127515) (lf 1004400583371014164) (lf 14698127515) (lf 14698127515)) (node (lf 13490503816) (lf 91269397528596) (lf 13490503816) (lf 13490503816)) (node (lf 16175194347) (lf 118760812511306) (lf 16175194347) (lf 16175194347)) (lf 3260771)) (node (node (lf 15302295717) (lf 557119) (lf 15302295717) (lf 15302295717)) (node (lf 135804250415303) (lf 828752499174735908) (lf 135804250415303) (lf 135804250415303)) (lf 66527500640313) (lf 119857237147676))))) (node (node (node (node (node (lf 155659) (lf 7379508363183486566428) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 122610311200836) (lf 3691372583) (lf 3691372583)) (node (lf 135804116164759) (lf 972867685371576356) (lf 135804116164759) (lf 135804116164759)) (lf 140754200477912)) (node (node (lf 2885804043) (lf 123158724870216) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620322962) (lf 7969741112153366380552) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103053652125) (lf 1062942977796046890) (lf 139103053652125) (lf 139103053652125)) (lf 17249050873)) (node (node (lf 1204243) (lf 123158993305676) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 90169349013516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 8707809059874974351416) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 14698373275) (lf 1004423673115541524) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 7453250299084138692628) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 972888577971781706) (lf 16040943791) (lf 16040943791)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 14967046232) (lf 7046733833) (lf 7046733833)) (node (lf 12691900407449987498056) (lf 129753378816036) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16846250203)) (node (node (lf 9887580933094851559428) (lf 1785946) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 74771354583048) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843297) (lf 1062942978333311018) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 3557007381) (lf 131956025983066) (lf 3557007381) (lf 3557007381)) (node (lf 1423205656064065564) (lf 828739301813977100) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 7315742763) (lf 14496235580) (lf 7315742763) (lf 7315742763)) (lf 3309885)) (node (node (lf 88521223348365) (lf 1004413778718703654) (lf 88521223348365) (lf 88521223348365)) (node (lf 59928551710789) (lf 81370840268820) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 8707854113463434182744) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 136351119769646) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 6051162634893771505672) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733373595) (lf 7969822193439333613606) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672121417788)) (node (node (lf 918820095555379338) (lf 112161863598126) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 74774575874056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 118759201898546) (lf 942183) (lf 942183)) (lf 3326229)) (node (node (lf 5838921751) (lf 1004400582565707784) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511622) (lf 76972793823244) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68726792478797) (lf 108858631045188) (lf 68726792478797) (lf 68726792478797)) (lf 3440975)) (node (node (lf 86441664369572614215221262) (lf 122607492366386) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129757137707148) (lf 129752305074196) (lf 129757137707148) (lf 129757137707148)) (lf 13724918087124272316468) (lf 3408255))) (node (node (node (lf 4899086345) (lf 1490998) (lf 4899086345) (lf 4899086345)) (node (lf 16107552912) (lf 666607515668217864) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057741) (lf 111061815083046) (lf 68725987057741) (lf 68725987057741)) (lf 2105591)) (node (node (lf 13892706443) (lf 123157382692916) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 8707836055084459556872) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 990893079265771576) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 10330573015638220111880) (lf 76972189843468) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 40136939708425) (lf 738671706776043540) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 118754235842628) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3244381)) (node (node (lf 794657) (lf 516156) (lf 794657) (lf 794657)) (node (lf 133055538446547) (lf 97867541135396) (lf 133055538446547) (lf 133055538446547)) (lf 16577781943) (lf 7379508356586416799760)))) (node (node (node (node (lf 1204357) (lf 8855247889082935050268) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 13288333382) (lf 100067236438150) (lf 100067236438150)) (node (lf 9076798002144061571222) (lf 90167738597412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410315055288)) (node (node (lf 11476770955) (lf 113263388508236) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 765686708007419912) (lf 31339638579221) (lf 31339638579221)) (node (lf 9298167940976811278492) (lf 93465468239914) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249018097)) (node (node (lf 10134659219) (lf 8265123241897275113548) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 6789149493632830849036) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642343) (lf 1062950674377801784) (lf 66528037642343) (lf 66528037642343)) (lf 3424567)) (node (node (lf 33537319477269) (lf 828752495617966116) (lf 33537319477269) (lf 33537319477269)) (node (lf 12175328519691929477130) (lf 801722101559345172) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1974385) (lf 14093811794) (lf 1974385) (lf 1974385)) (lf 3211631))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1826920) (lf 1400875) (lf 1400875)) (node (lf 136904298930377) (lf 8707836070477622345764) (lf 136904298930377) (lf 136904298930377)) (lf 2072701)) (node (node (lf 9887797112474035109892) (lf 2064508) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987297813) (lf 990866690986704904) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 11945869362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260685)) (node (node (lf 810733704834072708) (lf 138553498501216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515681) (lf 828739304229896204) (lf 1515681) (lf 1515681)) (node (lf 7181262891) (lf 950332) (lf 7181262891) (lf 7181262891)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 122606687518758) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 59928551710733) (lf 9932668948) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 1062970465587101788) (lf 16577880275) (lf 16577880275)) (lf 3473785))) (node (node (node (lf 13355786375) (lf 112162266251316) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 630578718649188360) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 11140562982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140754468946156)) (node (node (lf 1140973579) (lf 7600959377255090946100) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669491) (lf 891787500795248648) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 11946328114) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 14429642887) (lf 122604673859592) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 115458116829196) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429734148749317144652) (lf 972888576092618820) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3227987)) (node (node (lf 1826977) (lf 14966734898) (lf 1826977) (lf 1826977)) (node (lf 113813078204559) (lf 972858891157831700) (lf 113813078204559) (lf 113813078204559)) (lf 8121147507) (lf 7379400270195359711248))) (node (node (node (lf 110510650499205) (lf 136351656640566) (lf 110510650499205) (lf 110510650499205)) (node (lf 11289920813158069854226) (lf 8707529810309797806088) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12839492374438441861196) (lf 129753513033766) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 2056431)) (node (node (lf 7600842263877932630150) (lf 136351656640566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 466997) (lf 990866692597579784) (lf 466997) (lf 466997)) (node (lf 6778560549) (lf 12348588088) (lf 6778560549) (lf 6778560549)) (lf 3457321)) (node (node (lf 1269787) (lf 14966423564) (lf 1269787) (lf 1269787)) (node (lf 57730333745221) (lf 90169885884436) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 129749620686916) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 15100813469) (lf 129749620351036) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970954113170) (lf 828752495416639524) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 66528440393833) (lf 112159850332176)))) (node (node (node (node (lf 80273610948740) (lf 8265042150715703230492) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825524773) (lf 122608835002438) (lf 3825524773) (lf 3825524773)) (node (lf 66526963769431) (lf 990882084149559332) (lf 66526963769431) (lf 66526963769431)) (lf 8389615675)) (node (node (lf 11476885643) (lf 131955086458956) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 8707628889501600137224) (lf 64325524299827) (lf 64325524299827)) (node (lf 794719) (lf 120957688315946) (lf 794719) (lf 794719)) (lf 2105585)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (node (lf 137451504222362) (lf 747674510937079820) (lf 137451504222362) (lf 137451504222362)) (node (lf 66528037642313) (lf 111055641018428) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 51131384569877) (lf 11006631972) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410282221707) (lf 7969795161945964691476) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657386792662171752) (lf 14496464984) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 98967723868206) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 950367) (lf 102816082649227) (lf 102816082649227)) (node (lf 1117015867454570696) (lf 90167738957860) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 70926889558109)) (node (node (lf 112710479093899) (lf 138553095848026) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 891787497708224520) (lf 99517816152213) (lf 99517816152213)) (node (lf 1013431976714764448) (lf 97864319991858) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440913)) (node (node (lf 810733704834072708) (lf 8855446081551400173658) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1459208065542299652) (lf 9395732492) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906726059) (lf 118754235842620) (lf 15906726059) (lf 15906726059)) (lf 3342661)) (node (node (lf 990879889489035404) (lf 1004413778987139114) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59929625468941) (lf 1062930883168206868) (lf 59929625468941) (lf 59929625468941)) (lf 16309182643) (lf 3219847))) (node (node (node (lf 13355901063) (lf 119858847760436) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 7748263089678137262088) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 91267250225190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140754468831452)) (node (node (lf 5301723147) (lf 7600977391653600460852) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 115457848393736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 972875383832248370) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 5972877333) (lf 1062972116733624328) (lf 5972877333) (lf 5972877333)) (node (lf 1035945575865450695) (lf 129751768203276) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104396091627) (lf 14496235588) (lf 139104396091627) (lf 139104396091627)) (lf 3359063)) (node (node (lf 1237135) (lf 1004411580903374904) (lf 1237135) (lf 1237135)) (node (lf 1071978770998050958) (lf 91270471270436) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986667575) (lf 98965710602256))) (node (node (node (lf 109960357789828) (lf 123157785346106) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816485367955) (lf 7969732104954111623176) (lf 102816485367955) (lf 102816485367955)) (node (lf 139103322218715) (lf 1062940778773151782) (lf 139103322218715) (lf 139103322218715)) (lf 1958111)) (node (node (lf 1224996691971784712) (lf 9150503904843137646664) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622839) (lf 6051198665889813790732) (lf 16711622839) (lf 16711622839)) (node (lf 7449944167) (lf 8707755016679445807160) (lf 7449944167) (lf 7449944167)) (lf 3326251)) (node (node (lf 10537361555) (lf 1062972117002059788) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535098123517960) (lf 6567788569145960087572) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584210991) (lf 13288407110) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 1351717) (lf 14966227004) (lf 1351717) (lf 1351717)) (node (lf 119311441748167) (lf 7969822192339821985828) (lf 119311441748167) (lf 119311441748167)) (lf 66528306077785) (lf 8265123208911926280208)))) (node (node (node (node (lf 2483101701) (lf 8043699236229295472668) (lf 2483101701) (lf 2483101701)) (node (lf 7046897703) (lf 122609103437898) (lf 7046897703) (lf 7046897703)) (node (lf 8120901719) (lf 8707773020082839044132) (lf 8120901719) (lf 8120901719)) (lf 16980599003)) (node (node (lf 1155085) (lf 123159127523406) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 8707664918298619166728) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843423) (lf 945849388021465130) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 801717704049704972) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751488355205487820872) (lf 129749620391996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 1004403883113906214) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173263995018) (lf 828743703081713684) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175194349) (lf 15838576744) (lf 16175194349) (lf 16175194349)) (lf 3178869))) (node (node (node (lf 1006706695) (lf 113261375242286) (lf 1006706695) (lf 1006706695)) (node (lf 128654538793098) (lf 1004423677678944344) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510733439179) (lf 97867675353126) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366077)) (node (node (lf 112710479093893) (lf 136355548954736) (lf 112710479093893) (lf 112710479093893)) (node (lf 828761849185206420) (lf 972852292208853000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 843877) (lf 1062947375842623538) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 188423) (lf 1004379691844468744) (lf 188423) (lf 188423)) (node (lf 1630279) (lf 909804095509397516) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 7785480252) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 221199) (lf 1004421475568648234) (lf 221199) (lf 221199)) (node (lf 130306960629901) (lf 8707773011286746021908) (lf 130306960629901) (lf 130306960629901)) (lf 68727597867061) (lf 3506557))) (node (node (node (lf 1140924423) (lf 138550545711156) (lf 1140924423) (lf 1140924423)) (node (lf 1071952929991475342) (lf 8707493781512778776584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332555816989) (lf 990883183661187110) (lf 53332555816989) (lf 53332555816989)) (lf 909407)) (node (node (lf 9731956871) (lf 8855355988668131672116) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685277862) (lf 129751499767816) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7852597349) (lf 101159633649720) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 5972860937) (lf 1004400582834143244) (lf 5972860937) (lf 5972860937)) (node (lf 1035945575865442438) (lf 990868890815528972) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507057823949) (lf 950340) (lf 132507057823949) (lf 132507057823949)) (lf 3539287)) (node (node (lf 270365) (lf 122607895478328) (lf 270365) (lf 270365)) (node (lf 1522279352254513235) (lf 747687705881919524) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16712130743) (lf 1179664))) (node (node (node (lf 1006739467) (lf 113263120072776) (lf 1006739467) (lf 1006739467)) (node (lf 837769598330101906) (lf 738665113464373256) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103053766813) (lf 101166478721066) (lf 139103053766813) (lf 139103053766813)) (lf 8658067553)) (node (node (lf 9731940489) (lf 9150548940839411433544) (lf 9731940489) (lf 9731940489)) (node (lf 33539064487979) (lf 6789140486433576091660) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927719) (lf 120958627840056) (lf 7449927719) (lf 7449927719)) (lf 3506479)) (node (node (lf 12550627475) (lf 122605479100436) (lf 12550627475) (lf 12550627475)) (node (lf 118760746303624) (lf 7969741118750436147220) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194343) (lf 120959835799626) (lf 16175194343) (lf 16175194343)) (lf 3309923)) (node (node (lf 15302172804) (lf 778308) (lf 15302172804) (lf 15302172804)) (node (lf 119311441649815) (lf 90164517371940) (lf 119311441649815) (lf 119311441649815)) (lf 113643749955258445145505848) (lf 123155772080156))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7600869292068403839004) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 129757338239044) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116066455) (lf 990882084149493796) (lf 135804116066455) (lf 135804116066455)) (lf 140754200477880)) (node (node (lf 5033517067) (lf 131954818023496) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 8117315064743311228936) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520908) (lf 909820588183814186) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249050865)) (node (node (lf 3422724115) (lf 131955086458956) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 7969732107153134878732) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 972878681561825336) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 8043618171440365453450) (lf 122605479559188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063703115) (lf 93468420816916) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040911055) (lf 111058459885642) (lf 16040911055) (lf 16040911055)) (lf 3260781))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (node (lf 7046897673) (lf 14764728412) (lf 7046897673) (lf 7046897673)) (node (lf 123709622509769) (lf 11006804004) (lf 123709622509769) (lf 123709622509769)) (lf 16846250171)) (node (node (lf 81000833945388945089052676) (lf 1835104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 891787497708158984) (lf 33538661720085) (lf 33538661720085)) (node (lf 12987084341976450695256) (lf 828760191998033970) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3326211)) (node (node (lf 10182836931262867980292) (lf 136354072559706) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 101164465455116) (lf 516155) (lf 516155)) (node (lf 7449960523) (lf 14764703804) (lf 7449960523) (lf 7449960523)) (lf 3350935)) (node (node (lf 121506840682645) (lf 14966636582) (lf 121506840682645) (lf 121506840682645)) (node (lf 42336231399437) (lf 1062930883168141332) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 990910673062690904) (lf 7852679219) (lf 7852679219)) (lf 3375481))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 6124949611188743929864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410684874907) (lf 8707691956389057855526) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180253)) (node (node (lf 918820095354028164) (lf 7527091336166825705524) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 108860778528776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 120958225186866) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 12282159251) (lf 1004403881100640264) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 1062926485121695756) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 1062958370958917700) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 1319067) (lf 122607492431922) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339945998) (lf 9933062164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13724936101522781798452) (lf 3441023))) (node (node (node (lf 4899086345) (lf 117659958689846) (lf 4899086345) (lf 4899086345)) (node (lf 1466419) (lf 81372987424776) (lf 1466419) (lf 1466419)) (node (lf 53332555702301) (lf 118758396592166) (lf 53332555702301) (lf 53332555702301)) (lf 2105583)) (node (node (lf 11745222791) (lf 131953475846196) (lf 11745222791) (lf 11745222791)) (node (lf 466999) (lf 972852294088065032) (lf 466999) (lf 466999)) (node (lf 7315693605) (lf 101162049568824) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 10330573028833030750228) (lf 122604942295052) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 57730333745223) (lf 738671707312914452) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399416012) (lf 118755041148996) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3277149)) (node (node (lf 6509830161) (lf 778300) (lf 6509830161) (lf 6509830161)) (node (lf 119861130453138) (lf 7969795170742057713700) (lf 119861130453138) (lf 119861130453138)) (lf 16577650871) (lf 98965710602256)))) (node (node (node (node (lf 1138823) (lf 7379517370382741323804) (lf 1138823) (lf 1138823)) (node (lf 126456052433063) (lf 14966898758) (lf 126456052433063) (lf 126456052433063)) (node (lf 9076798002144061472918) (lf 909817289648930852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200232120)) (node (node (lf 13624254603) (lf 1671244) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 93467615510536) (lf 64325255864371) (lf 64325255864371)) (node (lf 1135028616763637916) (lf 1062942977796112426) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249018081)) (node (node (lf 10403094675) (lf 9298140910026889052236) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 747674508521160716) (lf 102816283967642) (lf 102816283967642)) (node (lf 7584161895) (lf 101162855235640) (lf 7584161895) (lf 7584161895)) (lf 3473719)) (node (node (lf 33537319477261) (lf 122606552842276) (lf 33537319477261) (lf 33537319477261)) (node (lf 12175328519692063694858) (lf 801722102096216084) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856946281) (lf 120960775323736) (lf 62129856946281) (lf 62129856946281)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 8265123215508996046876) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965370923) (lf 15838576703) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 123159866687688) (lf 972867687250853924) (lf 123159866687688) (lf 123159866687688)) (lf 68727732084845)) (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93089501971846011145191444) (lf 74773770502152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12987084341976450662432) (lf 990889780730888242) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293453)) (node (node (lf 85771907383428) (lf 136355548954736) (lf 85771907383428) (lf 85771907383428)) (node (lf 2105529) (lf 8707691942095406694412) (lf 2105529) (lf 2105529)) (node (lf 16040960235) (lf 115455700910140) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 990879889489084564) (lf 1004403883382341674) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59929625468997) (lf 972858889278619668) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 120954064535644) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 11208351879) (lf 113261777895476) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 630578719186059272) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 945847186716327974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 140754468946140)) (node (node (lf 1140973575) (lf 109963242962996) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 111059801817096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 8707809056576439468082) (lf 1990885) (lf 1990885)) (lf 3522841)) (node (node (lf 14429905047) (lf 9127583752) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 118756651761676) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408012) (lf 111057654333508) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277139)) (node (node (lf 1269911) (lf 1004418177570586674) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 8707854076080038838292) (lf 131405532684431) (lf 131405532684431)) (lf 8121147479) (lf 7526974222785304559632))) (node (node (node (lf 79174032212100) (lf 109963645616186) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920815357093109778) (lf 6567779555349635563528) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12839366271999406604316) (lf 11141021734) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 2056415)) (node (node (lf 1187857) (lf 9150566947541339553850) (lf 1187857) (lf 1187857)) (node (lf 991289) (lf 1062924286098735112) (lf 991289) (lf 991289)) (node (lf 15906676901) (lf 972878680487919672) (lf 15906676901) (lf 15906676901)) (lf 3162411)) (node (node (lf 3959660571) (lf 1004418175020449804) (lf 3959660571) (lf 3959660571)) (node (lf 48933166948361) (lf 7969732111551181389844) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 7785480260) (lf 7584211051) (lf 7584211051)) (lf 3440993)) (node (node (lf 1319057) (lf 129749620613180) (lf 1319057) (lf 1319057)) (node (lf 1761367) (lf 828752495953510436) (lf 1761367) (lf 1761367)) (lf 66528440393785) (lf 8043708236831480463376)))) (node (node (node (node (lf 1089541) (lf 9298059818845317169180) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 13556768842) (lf 2617548809) (lf 2617548809)) (node (lf 6510288983) (lf 1062939679261229092) (lf 6510288983) (lf 6510288983)) (lf 8255135803)) (node (node (lf 13624369291) (lf 136353133035596) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 801715505026449416) (lf 29140480991253) (lf 29140480991253)) (node (lf 778331) (lf 11409358890) (lf 778331) (lf 778331)) (lf 2105569)) (node (node (lf 14161207443) (lf 8265123242996786741326) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 765688907030675468) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121098345) (lf 557116) (lf 8121098345) (lf 8121098345)) (lf 3391803)) (node (node (lf 51131384569869) (lf 14966620196) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398221003) (lf 801722104512135188) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657395039200723052) (lf 14764802140) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1826932) (lf 129205167055019) (lf 129205167055019)) (node (lf 136354476007624) (lf 1062939679798427684) (lf 136354476007624) (lf 136354476007624)) (lf 70926889558077)) (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973625493) (lf 909801896486141960) (lf 101716973625493) (lf 101716973625493)) (node (lf 9445746397716005191840) (lf 909824986230325298) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457297)) (node (node (lf 98966516703364) (lf 9150593986731289870426) (lf 98966516703364) (lf 98966516703364)) (node (lf 11953940561512800755716) (lf 1062926485121630220) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040943819) (lf 1062968266563715132) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 270351) (lf 11409285162) (lf 270351) (lf 270351)) (node (lf 130306960629963) (lf 111060607123476) (lf 130306960629963) (lf 130306960629963)) (lf 1126035163082014898) (lf 3375485))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (node (lf 16040452239) (lf 7969624018563054534664) (lf 16040452239) (lf 16040452239)) (node (lf 1810525) (lf 909818389160558630) (lf 1810525) (lf 1810525)) (lf 1056887)) (node (node (lf 5301723143) (lf 112162266251316) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 118756383326216) (lf 135801968418983) (lf 135801968418983)) (node (lf 133056612319460) (lf 8707854092572713254962) (lf 133056612319460) (lf 133056612319460)) (lf 3522845)) (node (node (lf 2214764553) (lf 122604674252808) (lf 2214764553) (lf 2214764553)) (node (lf 963883583378350214) (lf 9396191244) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132507057873101) (lf 14764703812) (lf 132507057873101) (lf 132507057873101)) (lf 3424599)) (node (node (lf 1826967) (lf 1004413779926663224) (lf 1826967) (lf 1826967)) (node (lf 1071978770998018190) (lf 7969741127546529169444) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130803) (lf 102264245534736))) (node (node (node (lf 109960827576454) (lf 136351925076026) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213615283) (lf 8117306057544056471560) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709890977949) (lf 91267250585638) (lf 123709890977949) (lf 123709890977949)) (lf 1153058960071049438)) (node (node (lf 1224996691971768328) (lf 119860189937736) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622837) (lf 666609715228344332) (lf 16711622837) (lf 16711622837)) (node (lf 7986815079) (lf 111063023042616) (lf 7986815079) (lf 7986815079)) (lf 3359023)) (node (node (lf 10537361547) (lf 122604942688268) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125705) (lf 747678906030800916) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449731119) (lf 972886378143219782) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 1315106070263537668) (lf 122608834625604) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 135804250415315) (lf 828752498369429540) (lf 135804250415315) (lf 135804250415315)) (lf 66528306077753) (lf 109961632350236)))) (node (node (node (node (lf 4630585349) (lf 8265060165114212745244) (lf 4630585349) (lf 4630585349)) (node (lf 7046750217) (lf 14093639762) (lf 7046750217) (lf 7046750217)) (node (lf 6510288969) (lf 118758262374436) (lf 6510288969) (lf 6510288969)) (lf 16980598971)) (node (node (lf 15944059559947) (lf 131955220676686) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524332597) (lf 801715508247674888) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827035) (lf 972870985785737258) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (node (lf 1423171021246464028) (lf 97865930522636) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1925227) (lf 13288128572) (lf 1925227) (lf 1925227)) (lf 3178813)) (node (node (lf 86322065875085) (lf 122606687060006) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212746) (lf 9932603412) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17248952557) (lf 950376) (lf 17248952557) (lf 17248952557)) (lf 3228021))) (node (node (node (lf 2617319431) (lf 1425454) (lf 2617319431) (lf 2617319431)) (node (lf 128655344099466) (lf 122610042962008) (lf 128655344099466) (lf 128655344099466)) (node (lf 138003542139091) (lf 8707664934791293583398) (lf 138003542139091) (lf 138003542139091)) (lf 68727329235005)) (node (node (lf 702640716170477700) (lf 138554572243056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 99517749035156) (lf 990866690986770440) (lf 99517749035156) (lf 99517749035156)) (node (lf 876645) (lf 8707755013380910923826) (lf 876645) (lf 876645)) (lf 3227925)) (node (node (lf 450583) (lf 1004384089891045384) (lf 450583) (lf 450583)) (node (lf 47834058006599) (lf 9395798028) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 129750157590588) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 188431) (lf 1004423674591936554) (lf 188431) (lf 188431)) (node (lf 129757137707210) (lf 118757188632596) (lf 129757137707210) (lf 129757137707210)) (lf 13724936103172250681444) (lf 3539325))) (node (node (node (lf 1140924423) (lf 109963377180726) (lf 1140924423) (lf 1140924423)) (node (lf 1433745) (lf 6051198663690790535176) (lf 1433745) (lf 1433745)) (node (lf 68725718605901) (lf 91266444984358) (lf 68725718605901) (lf 68725718605901)) (lf 909375)) (node (node (lf 11745239183) (lf 113261777895476) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277846) (lf 9127755784) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7047258181) (lf 12348522552) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 5973155861) (lf 1004403881369075724) (lf 5973155861) (lf 5973155861)) (node (lf 1646665) (lf 1062926485121990668) (lf 1646665) (lf 1646665)) (node (lf 139104396091597) (lf 115455700910148) (lf 139104396091597) (lf 139104396091597)) (lf 3211609)) (node (node (lf 2214830097) (lf 14965833788) (lf 2214830097) (lf 2214830097)) (node (lf 1522279351986053138) (lf 7453250307880231714852) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16577880279) (lf 123154966773776))) (node (node (node (lf 1812045835) (lf 1638472) (lf 1812045835) (lf 1812045835)) (node (lf 1089973376620331187) (lf 747672308961034248) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 139103322218701) (lf 828755796904312874) (lf 139103322218701) (lf 139103322218701)) (lf 8658034801)) (node (node (lf 10805715085) (lf 9150593976835685220424) (lf 10805715085) (lf 10805715085)) (node (lf 67624059232307) (lf 738667309266403340) (lf 67624059232307) (lf 67624059232307)) (node (lf 6912794663) (lf 12348883000) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 14698111123) (lf 122605479165972) (lf 14698111123) (lf 14698111123)) (node (lf 118760746303624) (lf 747678908983590932) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194319) (lf 13556842570) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 125356406513796) (lf 1826884) (lf 125356406513796) (lf 125356406513796)) (node (lf 135804250415255) (lf 891802890870947876) (lf 135804250415255) (lf 135804250415255)) (lf 113643749955257345633878072) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p26410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e36c81c4800f1a9c00346a58d4a001a350c6a1000d1a7e34f80068d331a6400346d383c21254256876d0f761b4c0b7819b0f721854321876b0f861c5414d83029dcb138c7094303864e0c0a182c32706090fce24c83f28793126c1e444ab892a12aa253c495094d12a624a84a89c9f14247274e7183ce39c2744c52d1d1139662da8e589dc7139c70b4173864e05ca6e8c0371ba10f6625183d8889b127c22643d389460f4a1e8c4a307a10f5e25183d688231284208440f8942103a206c4a10819102625084088817128420544b7893a12da22ac49f08a9114624f8450889f127c2274453893e114a25ac49d096912e624e84b89dc313bc7164df3894237ca76fc02f1d5a04b276ec10704da39a40934edb82ce3b663b786c98f561b2276bcdc106f9394e2848e529dab00a419c4ed3824e39fc19c475b8eea1d6a386c7ab0e193b460bc81ac9d9f1714766c3391d971ccc3d14ec9849e024411e4ec78d861e8a762c0570a120d72761c61f0c320a12073c0e701c600525bec61d08fa193a589c16f03352ab60f0877703361b5e39486d694d3187c18844af892a12ba532cb7d18a20644589457d8afa15ec26b4a4d8ede1ea63d587a8948729345328195032e290a532ca6903222962526ca65149a064c5564ec180963afe017806e9d7b093411d4ebb8b6a04741f44eb98a7e135a75bc031009601ba37ac7270de93ad653f8a610322291a759c11307d53ac67528ea89d5f00bc0978ead802201ba755c4a1093a10c211ac285002a08d40c083149d53012c1094ea7893e12841f24ea58a0e140c33b4ea382260fa2750c61f06253a7e34583309d3b13bc0fe4e9b805e01d26ebc2e1029601d237bcdd70ded3a66068824a9d2f187c18a4e9582f206c2749c53f013208fa747c0810a4a02947478d77810208ca6a1cd771aca0dac6a14d7786e20d946bb48fb884623ea47fc41d082e106c47f4e9186e2137c19c4e8f9ba61aa2746c03702593a2e0128e869d13021c1194e8789ca0cea377c3b309ca1494040802504661bbc19d47338ed21cca361c7690d853a1601a81f89d0700d41004e818762064c6fd8e291cff1cd4362c7270d8939f61d783b114b939ee26884d30c5537062848dc09cf319b4335820905c6075412e43d5893a03841ea4e778d2e07cc1984e758d2e12e2739c68b0ca139c624a8683095939be271863d0aa139b627385250102385c1188e6b9ba61b82734c6ff0d79399e71f86850ced399625184a106b912ee34b84ba9cc7021c1184de18b4e041c2e38de104dd1bfe3d986fe9cc30adc0ffc03703fd12ee24e81f30975397e07081029833305c2718c189cb7396c6ad8e5d89d2368272dc4e309ca357272cc11d07d90b1619482c49caf007c19b4e5580a203ac1ae4e5380ae394612a82109c9f0b246e04e4d9aaa0ecc5a74e4b811e0e62724c17b02ee0e62723c4a10ad600540ba81da9c8b1f0c37b4e438f761b4a30bc5d10c2d39066eb87429c7f186c30c84d6819314dc2c540c5818a002c0644e3d811e0e6a71cce3d1ab638e46a54e3d9c7a0e9c1d28b549c7b36041d98b4a9c77187423e86509c730eb41d28b3e9c6f15d42cc4e358aea08141254ddf894603ac6ef4e33811e0e72718ce311ab60ec45aa4e31875e0ed459f4e2f96a236641d98d568ee71dd43b94e2d806a07f230bc329040a15d412581bf058d05ce30b8173060538ae24f86290ced06d62da811d050106ce0d981c7036938662648e190aa138a614d8107024d389e27f80450685389607e806e9c47062421c862d091d183e30f86768c17183c332860a8c971a1c3254e218f0a1b8a70fc7550f861b1a70ec63b076a154270dc69b0e5538663c187b30ef1385e01181f69c2b00b407e80c29c270aa40fb4e118a4a1532707c63d097d3836018806e9c1702fc0cf81a503b5382619b85511c0f1cbc3c2c7a50f093816266823c9c070aa46ffc63d0b8d1bbe6ff86ee8d471a8c3d085c69c03179c0a782de8e771cec6ffc7b30e5537f6007800b00e537ee2748029067537e62d98629050537de08481269beb13ac15681f69be7179c0a7840c8d831e3c3604df183260ed40574def8282173c0b485fd0f5f1b343ba87ae8aa70ca409f85d1058e04de2fe870b0f861e9a098c137001a04c203cc08d017d01de03c800900ed153e24e84ba897f154c25f854e9bdb37940964deb8a7e02641cd4de9800637726f3c08d049a08f26f2c10f021a076a6f1c4070bd1378637f87b30f39377e2c483d48cab128c2c483d88ca7194c33186549bbb169c1364ddb89460f526e5cdcb0ddd376633085990f82375e3e187908e6f1ecc39d469b8d361cda6eac5250a462f7a6e9c7b30ddd1e062928523190d1d3e351874e8d3b1a743c047038d461c0a6e8c2b703f1373e2a88dcd8e76372e3d987829b931c04378c7a50de1371e0f2849500c612b46e2c0f71b871dc435bc7970d6d15ae0a4814d0029159e2b584cd0acd051e0a581470029370602b82128f6f1c543e187b69b7f0acc6dec111050136ee0e481cf036136de0bb817b07390a266db828919520a546814289853e0a246664db7995a337c1478d2c97d7072c0e881b095930d8c1b8836d15912f8e6db8beb17c630341458cb497d70a7c144829d17d536e6331817906252f8e14782a317c536de6548bf10522337a6dac0330269) (q (ReplayFast.packedGroup 6 0x38ca7f1c04d06b53f86043852d07193f7e2fa85c48d9b1b340b34fdd823a16d41424fdb8f0a152a7e9cfd301513f6631e88c09d0713bc7414fd7810202b27eac2fd1aef14946bb4fd38d561b8a7e8c1ab1b690d0e1b584f900820d0a7e7c5ab02160f7a7e6c11302653f2e3c786e49f93169c2e24fc7809608323bdc3270c2a1dea7a0c5b31e81191630a86449f8b2e6c68182ad17e13f0e05d81e903611d562e7814103ca059c36387551f830fcc19e837a9f7f061431484509f7b036c06e80149ea71a247a94fbb82de185418147a583e61e927dcc5e505c512de0f684b69f6f07c42a74fb583ce12ba7d9c5d5028a0b1a7d8c4ed06711efe18d87be9f57051c00a827305bd3e561758faa92670bac09f85d1058d247e20e891e91ff1e9c0b7831b0c2a3e5247dc8ff11f624ca47ec8b90846221245ac41f11f920063fd88b508ba20023fdc45b08d21fea74cc5171d313ebe0a784109e4707947914fad83ca05a247ec417084223f2433c13f0282219a7d5c13f1f493ea60ba81ac9f4f046c08b81da9063151c460446588ca119c22c883091f3107c47c4fa58d0207942108f229f4705e40ed4f5b81d215fc7ad4fa182f20c527b5c23d0b063daa7cfc58901d60f5a7cececb0b7d3e6e15a81fe9f3302347cbc53504793e5638a83049f2705e47504f9183a23b2418a4dc381a6077c79b8dc301e53d2e34181e71e950b160a285d5038a1c441624f8f83ce125407a86b30d6e1a9c3b88155095d3e3601680be9f073e0c0bf827c9f0706d47c1827e9f1706ec1824f8982d23e1e36687109f0b19ac2f085e71d4611427c1c5b308a13e063358df905bd3dfe01780709efb044413e48ef829e103a389c7130cc11d5e0bc81ae8db31b640b447458eae1d123a1c74301e9184e30a861311dd1efe0b786150f7e067236cc6c90db138a601f84fb1c513dee01980be8da711a43694f79804a0cdc0548f778d621cd2379c6a50de51a7634e872c9eeb06cc5f581b11eea040a797c1ed1e5d3dd6017806b1e913dce6f281329ee300bc71780149edf00bc7b6ce2f00dd3dae29f8dda9eab1a1c2af8f549ed30d2c1e94f67805e04ca7b2c17b08ee06c27b1caa918023d861128d289ebf07e40fd800b1c093d7601884ef04013d6e1a583d69eb3186c11f4f5795b629cc10c8a829eab194433685a09ea711fc25c4f5183da12047974f4f83c6018c07a4f4d9e3e0ce27a5c57301a61e6a775c6891dd516be2d785e8827b02dc723413b827a04ec13687030d413cc60b78f309c6b15d471a86f70b2d3d260ba817700293cc618d8f309e8f05ec0d84f4582f23a5a0b5c4af1db205aa7a1c6b10f15177e2ef8676878f15dc1e34f418b5e19da124c57704913cfe0f58e948ee71dcc2574f3d804a02b279dc62706293ce6338825c9e6f11a433e84ac9e6b1dc43ca86b70ed6391406885751c6e1eac10f80f49e6719b418a4f318c2a0c12797c69309713cb629a823a9e571c9c3bf47578eae0fca794c06501e93c9e77685969e4b079c032841f1e4712bc76c81689e431a2423f8eee8d6b1b2435a4f1f8dd21cd278ecdc3095d3c6e0a382e09e3303641e44f178c52115278ac14507e53be62b98ef89e2700cc06047bf8c8a1b5c3df4f1180960842787c14102d13c3627781fa9e1705ec2294f0983a2040a783c22515b93c161c88dde9e0707b424084b88cb3061431484528b370d1c1e945958b3619642ca4f0188ee12e277fc5810b413bae2418eea9dfb377c1324efb8062080277cc0d3078d3bde35b80f49deb023c0634ef38ae60cfc1e44ef18d321caa777c1f109713bb674884ae9dd707b425c4ee99c5e01d2773ce2f00e53a662b985989d231dcc3cc47438e861aca745c57704951aee07a86bb0b313a063a787309ceb0e9c6084e639ce2370c07a4e318e661b7237ac6f50dbd38be023804903b538a635286dc9b8b37147384e1d838a1dfa3cdc0f30b2e1aee35d879a9c2715fc1eb4e0b805a02fc701c00f00dd37d62748ece9be315fc2d04def868e103a3e5c03103f11c7638e87768f9304742da8282826b002400881348f8f00cc705461785d2185a3e2c41d1bdd1f0e0108df08aa70bac2a947c189d6380a3ddc4e31c391ee67188e2e8f6b0ecc74547b3803e3a423d5c32b1d311e9624e8e748f2f00a474047758a5a398a3b4c0271be91d262758e128e5300a4714424986560922256c49509590b1e19482c684970cac12542478656091a1e3c49b078d1b6e39486da8e3b1ca438e47138e521c4a367c7290d9d1aee39486ba838b1dd40e247278eea1d2235cc7750d711b363ba86cc800f1c9c00346e98e4e1ba2358c7270d611c1e39387068d4b1da435246af8ed21aba3a8c7690ea11e563cb87948e8f1e5c3a346fb8f2e1bea376c7970dd91d5e3d587568e731eac39c47a18f761ee238bc7bb0e2d1dee3e1877a8d4f1f0c35347558f861d523a1c7c30e851c563e187148e171f0c385478f8f1e1e823b3c78f0ecd1d863c787608e471e3c39147658f4a1d9239ec7a50e791c863d287208d571e9435545798f6a15e23afc7b50ebd1de63d987788d331ecc34c474b8f661d2a330c7cb0cc11e363e286608eff1f24330477d8f8e19823bdc7c10cc115e63c6857889931dec26447798ef2132236fc77f09911b763be84c8838b1b740e246db8dbe071236cc6db0389) (ReplayFast.packedGroup 6 0x7340e9849f20c5029e4c18a29145a41ac4ff84df004a0ec405382af143628742d2833b0e561de425084a309f613e44d28ec514150abe51684df055e0ec401290010e760cea053d06b014e2882157d06b1441029e0538a1882871284251895c814f28dc2638a29124e27fc1d88025145a137c19d872b0e9610ec1f083dd0286041439b808307121cc43b3878f0e6a1ac404e82af014e11bc2df863f044a252a237c5f70bd6104c24e84a1086a0f0424e849f0eaa2432053c0830826027424e849f00b600bc05385f707823e9448640a78b7e171431a8287025a0624053846f0a4f034c0f38f1d01e90abe2638a2913fe0ec40128a2d09be0cec395874b08760f840828dcf0e621e3c04e81cd03a60abc01785270b8a0a1c49845278bee1d6c4cb42af945227fc1d88025145a137c19d872b0e96373c21d8523093e0abc293837111ed149e4a2895514262502157ca29124e27fc26383b1004a28b426f833b0e561d2c21d83dd07c2050c0418dcf0e621e3c39a86b1082619a424e8673093e0d7c2938ecf0b7e18fc31a877f0c0e0b9449182af03ca1b34384477f893a127c49b846905da3c8c2f8c063014d149e2098a2d0be217dc2f684c708760f840828dcf013a1d6c49d85268eb707340e9875b03623a323adc2b5056e270a295c4a1094613ec27c89a11d8a27da293c527092614ac3bf875b08760f741f081431f8124c60d8812c924f28a451686690ce6181449889f91412280c2fa8927087641ac5004927893e249a498c6730cd218145148a2d13ba24c42fa8a249353128425189a91d8a284282fc4fb09f241da4eeca2d147e0db401284df12de1cac50e869b0ce619a430289310bf6277483c905f09a6133c83d833d20fa26b4730899906f242041128956a10300bc83fc04b00e941f620e8e26a0f712842519027142941e651f849d0942127c51d843b1246105448e50778942128c4d68ec51429417e250849f20bd24c63378669093a127c493892b08b6193c498507582220a0a7cdc49d09420d7c21a4a1389de3e6a4d5c4a1094613ec27c89ab1d8a284a839c5350ac5406e7488596930b26140cb897c9c2f138470b4dcf8876406a526c4ed1b9d247e1db90588efb1ea43be47c5949a17f23a6c421123d1cf617787c4871b0e94291874d0e9e1cf4398838d00023a1a838c4cd047d41be0268e648d471a8c3984ffd89963ff2836c3a706753c7e19d8f1f1b9d41a626a83ec9253127424f882d125211744965061893e128c82ac0990a7e0e7a763c62d091525ce00780be81af127424f848681ab035406b869892e3128424f8e5892df0ec419d4969822204ca4afcec70b8d092606c824892bb0ddc82a475f8ebe1cb24acce910b3124f64ac893d12e225cc4b484df0cd219cc4bb86050bea2574143896f1d9e00ac4ad895f12c125be250849f0b4616944b7905f82260fb24afc96909be418482f895e92bb216c4b082a920d1256649e897112e625a426f86690ce6256401483390e6a1cc4374878f12ee18142fa905f12be257442d82ab12c125767ef895d05621da44ad493d927a25ca835c4a1093e4192834c1ff12b5419e33486730c0e3aaa831c1ad091124f64b484df20be257c831893ca0cb044c1f3506392c241844ad802b12ee0ce439a86e90e91418614382b7056225644bb895d005240862d3810706721cac39a87310dfe1b14810493da0c224f41128f0d12b541867ae895b00563d744ad896112d2137c250849f20c225641538eab0bd625dc76785a50b4e25bc72c895ca0c325844b484df093a12840178e9d12b610c42f5897702660aa4089896f0b4a3b3a82fc223044e256c49e905d80623a7282dc5eb1d5507fe27781fea0b3127c25190578a660e5a4b4c4a109460d7c1b88363127a25a482ac04d06ad12de3448483096d209622d8824a0a718a40c283149bd313a43ce87a30dfe1ccc6f48338a013139480445a98b52185413750518d1a1832307c6870c1d3c260e38f08a09f0bec11f500181060eac800504d8cda11323a8c7510e09412e34686051fcf19c42d044eb89d60aa47f381f6a0930aac0c88df6a08f10ec48150458a6a1592821c24d1f2d4106299839aa07f1344108503d8a7e0e7281bcbc3206e299a81dc48702f6124281cc713058d40de1128b6ca06b0a645c95033855637fc0c887a30d8637da818c2c9042540be30f864ca05b0ecc19b502b8cd619943265029812e026418a4faf8bce3eba813c35506ba01341c04dcf805607da1c5c0830a460eb46e7838aa04b008c00e8a4ea047004c06350218f1e407e13787290636171a80ec7a90da9406e08585ab07c140661d285230aa13f96002826e8e0f0ee47f246df84de1c1c36f50178dfe1c7a80ac43d20160faa021c0850086001a809c033022604ba808c6990d79403e00680130185403600780c2a017003400980c0a0130cec703854ca00f14942a8831b1d1137fe2d28dfea00b133c26a85689fdb0eec7f650038a4a1eea800c43b07193886710854c9fff135412046f58a5a1bd47444ffd89a215a27fdc00903f93fe626584d10ac93fde08882849feb14cc71e4ff3810202a27f8c53f013209023b9c5250ef11c463b987109fbf137414d8fde9fdf126c06c81c49fbf169c7ef4fed8a6638ca7f5c00f01813fa602680749fcf1b9c35780ac868313e41a04fe5887a))) (q (q (ReplayFast.packedGroup 6 0x7ac19846398c7228724c2c3631da924f60848107139d1dd63b48e6b0ee9249e25088a2923f0dec21747098c9a122a31ac49d09421c22295c4a30942269c7628a0e8a3f00c40fe45138dfe1de4137851f209d13ce01680fd00e512f625e84f909f641dc27983c70c6a0aa449344f389f213ec83b891f097a0a1c27982ad053618d4289852b001207e2295ce652062268a289c4a1094624f225ec52b09f213ec83b8985005212f2262c02906721cac37f8107126609b225ec4bd098a144a4c2c4f909f612f426283c70c6a00ac83b85138a261444767495591ca105c4704937835604c248fc4fb09f2247c49b83c7044618d249ec9c91d8a266a49bd06709f213ec4d4815f123d24c63038430924f278425084a31d8a267a48fc4a109462754762899c922f0acc4b44773856604443aac033026518d625084a30c691bbe046823c8daf0e8c823469d927a259a330c04b005a3892318c69b1c4d184e0f38dc48927136c3b943c793060e0e0e68dd10cd20cc206bc03703f9029e05380d70706249c1e3446f8026002c09743c7a0b20e8451683c70d621cd44a089fe878f127c2518533073e01ec82c83a1123e28a44f4819701590e0e4c180d7132e27fc51680a714660e0c23783c7092641844e084db004a0db401b85f5126e3b3a249ca2d1466136c01283b3014e0e0c1e3836d066e1cbc3c287350d621cac6e9846f0826115c33484930ce6127c040852512aa35dc0548e091fae15343bc8605064e0bec309816f0636077c2c7859109ee066c36b866088df0f1c83584db20c2168c318802507660db419b872b1ba628842d285ab13a2270408882b51aee0bec14143c7a0d641841e386310d3a11bc4dd469da0c2169423789c08c6341ac50085a514110f1e4ff906108de26f482d83c688df0ecc01284db0eaa149404083b3004a11ba1e3c4db13821ed4398878f0b7e18f44d84383945a136c8308383078e26fc4d9906b13761ed4398878f0c7216943184639a0c22702318c63b0b7d173634e8336878f28b483583c7141228b483583c70c62136c2e685a3147616ac37789d105f6044415a82828c63417c51645cd8a4a17321e3c52509b60f1c4c289ab147216942e6ce310f690f1e29284db140214ac1e38a04870728b426d9061126241ac1c189b3140214ac5028a090a4a0f1e1da863b0b4a38621c1c5eb20c20e0c7cd83c7138217dc6e889ae878f2624520852501020ecc01284db093a124c24f84a31c12255419b86390c62173439587350e5e374c35887851aee08c47eb8ff30a9a0c9c231846901a2163c48b8f2b078d26261d9802520d617ac4c28a391f3616944aa4931a0c228b449885f5137a280c51e8985a006381c3da4931947e290451690611261255629284db066e1cac39787790f0a14342a64931876a136c50489c1004a0db419b85250e6a38243588fd70ff706243fd44eb806e07e206bc9551466260c4c280a709d6035a3c4c7350d623fca06bc49f09460e64009800b145a035c1d989fe81af008c06b86e70d5e3f5c0c4898913d1035e292802309c202740e681d31dc60a1c3c485510c5a035c49847898f121abc7eb8189025913ae4c28525004628b427083a109d606247eb86a90d621abc6e9878b0dce35dc2a88ee3063227a2275c98509d627a23fdc49d093e118c3fd88b289d70e840408023145a26242758a3693131494270849d093e065c4c485511d8e28a24c4c7830f16374c3748d77062e3b8a4c2c0a720c226e24aec2870261255605390590742008c51684e112ba1cd43aa895492bb127c05384a30a660e7c009807b001641641d0891f004628b435886e9015a385c1438189025a26124aac49f014e128c299839f002601ec0059059123e28b44bf8a0512aa1abc3738e17050e04ca4aac3a1004602b40cb89de928701ec3bf8083010226d2366c33b1eee02b2237c49d093e2572053c0a7130611bc5198a19075a148c0418943145a136c4aa86cd146e3b944f446cd8d9a265a4aac49d093e1b9c37186af12a9251e0178ead0265143e287877892770dc472b46cd930611bc4a18a2d1466136c8358037128e1b344c48731143628743c78dd10b4a275c2fb893a9313029c4c1846f1466148c04189470766250c51684db093a127c366895d8e6a1cbc35889558f0a02b42a881891d8d251e516866f0cd219cc5048dd113a6181c2fb864d1fb2277a4a1c02513f2009451983ad0a4628b426d906b0a56280450485a51c3218f44ef494189be1d5249dc5c5126f0a1c0fc4927802e009474e899088df260c237875b132d1dfe29a823e8eb700dc74e446fa0d611ba3aac33702870dc41b1836d141e25440a18a2488df008c51684e108de28745048083074e1b3439a86b1015203bc10c8225135a3b044ab446f804628b4270846f0eaa1b3439a86e91c2e0aa414c89c48eab28b4270846f13f2280429589c7021616ac14c8e170dc21bfc3bc826f0a3e14b417d89b31d7a08644d0470986be10ba366d06d143118d627d84f913123b144c9446f88de284c4cb446f804628b4270811108de18d41598219044a26844d28943074e020c017906d025a1cd40c486b1015918d633481cd066111be088809d03b2074c237809b0446089431a8947005e012c00a4635856619bc0e982c9062a3df2237c669039a09347cb800f041a0b2419842af893a) (ReplayFast.packedGroup 6 0x8545415103a2063fba883cced15420dc467f4c45988a341c10f8aa2a20742cc88151059e4210da881c59d0a5e159407f84cb22023b847ab510184aa083c1788e9e9227146c28c89129eaf3d5c880821f044a2f52880cc23042e31aa842d085151d43fe5548d2906e2345a064c3cb019143f60148df4a1f716942e050dd8b6a43724acc68312b143e621088968ceb19d487bcfa707cd400633a900091fb19b4333864e91f323e447e50f5881e22d2879c4a71d221652123c2c70df6091a793c6831e4d43c605d84851e123f0a877c6670ce2181a490c417124142b653490ad1d4140ce0e481d502053cc633a89f71bca0afa4fbd03305091c764fb871d1e6143a620990e8a1db0e9c67b47b78f6e3cc2875c34708213c2e23b8f0a8e1f0d3c20846fb8df61c3a874d08f1169439e1538bc6a1cb33fc2fa8d02a1c733ec870cd950bee364286fd03300291f1634085cf082a1f1286ec11d07d542f613890bd06254046808854e868b01141a24071805a01c27f5c0091fd5436e45a8cfa9d9f05e47678312a06719d408a9032a1b333341488c26a1af300465682991a5943561fa837aa1a714041ae50d1868e10c2867c0e107a5016606e8058a19b2b5c6aa83711b21432e47788b49957132c8654ca7852632aa5cccceb17320a6c65348fb976e2f141d28bac916b22d447d46d79af635546c586d71b1d432e266858a921b11ac231890ca19314dc1cd50c7811602240ed50c58012002c07650c380a20d62860c539047942fe04a81daa17b073c16f50bb8012003c06350b98066031c009812e8f6f1edc32250b78a7208ea85ac03500f142ce33686670c9a0ef43275027a04e0de2858d053091142be26984d50b15405e80b832282970b7c16e814b042137161888dc5062542b60c0823ca06b40d445350ab885a3eda854c52f0ac5429e280837aa14b14e437750a38cea06840958fbd03b542862978564a13f09dc1894ed99db2059284ec4811ddd426e33a8de5025d106620c887ea13322ac211887ea12f00cc09750958346031a849c2ab185d2f9e14d8be68833228c20c88aaa123107c453508f8ad6103a367c40f0d9e102270fc3e908a935ce6c88d5506c635ca1e4ce1f1f590cfe0f2813f1db5051606c8145067e17541e4508d99fe33cc1b18ceca11711f4785508981461fda843c013002203b276dcedb0951421664b83711911420e0a782e2a0fb07cc7a9507b8ff241e609288509f2b018c7ca4aad85ee181a256caad095941de17a8606a0db26cc6138b6d05362f927cdcb530bee2d5a779ca5316a60dc459f47458d06419a389c3290baa1c4c7d943c98e8a0f22607ce1f02d11d760f28c0e8eb304fc1758f9b015d1d1e2de8d3c8b2719fc2c946cf82920faa1f9c13f067e17541f987590eba1d1c3678ef3036e05a2833c13f1e45418e229844d02fe0fa2388c6810e21417e2e783f28e230794388505b8d0612ba253c683094d350e38682c68e2324cc21087109593350c564504f80560cea824cde502a1411e2e882eb0bf9303e3418c0f095d40d621088aaa06704640ed4d0b81c2342a7cdc7af02d1342e045808f134a3e6c1e944ff8c8218f4685434589fe0d12818c18502fa0faa812c14f05c1406620f8fb49fb73f6c3714137826e3eca808c1c9081d154e2118552a0033e9c1f54fef8cda199c3264fd9855a17fa369c67d0da53f060298212983b1f241714c17982e2c2c1d38c1c9f77015c1084f2b80a63caa564cae315922af2566cacd15e20d8c5624f9b80aa0ff41ad4f8d884222da7bec23d1eef002c00780749eeb174409f8e1c9ecb012c02482e29e6f1a040f28421095d25ce00489729e5f381c7434f2b859e084a78fcedb095d3c7642888ad0b7a22aa780c013017d1f163e284ae815f17442fe40ab815e00040554ecf856606b2763ce311bf538f61dc8e3c8efb1df42fe45938b2617f43d48792981f1dc43ca859284b7096c2c54b039606303c1d68afe96070ecc1d28b029d7b02340614e9ba022049a746c31910e139ae0f481ac9ccb05047914e25809a0d62704c5a7020e09ba6ffc127000a02b26f0c1071bb9373e007823c9b8b025411e4ac7899e132c164903100220a12162c499058905ae0f2816a948313947044a3f805241b251ec2ab1bfd28e627190328da70c643694a33853637822ffc4ed0bfd287607e8f8c94370094836498589be2612509c021209125be012896e9423139480c4a0b86563fba47cc42111f127a627689e8940b00ac8124a0386363eea500c1ed1e0127e60f68f6493ef078479b49e980560cda49dc4df12752786040852504612776274836f0671275e21e839c93a707a47ba49c7809a0ddc74d48ef8bce23ba4e1c4771e5d16de0bd8450896b07b425a457d8ce219b42db857c937f01541ab49bd8a6e0e7a4ddc47b07d526e62808358936b01440ed49af83d203740ed49ab936a26ac4d7836b1ab126ae4d58ab8936b26d44d58ab4936b26bc6a049b393660a5c1568ccc936740d45e349af86e20d946ba49ab95b60d8c56349a9856606ba4d3cf410505269625180e103b5268e2848e3e9343034c2b983c8933f07cc25a499d812e11141ce45ff80563c7a255c08d047d066e342860482e705bc18b868103c21174255876f0ed61db43d487151c8617fc0b9829b0335266e0f480bb1cbd264603187dc9313)) (q (ReplayFast.packedGroup 6 0xe2624d8497071145560268378a29b125c24a914ca2a70ce474083dd892e12642d283dca2a30134279514f811e00528a5c497093216948a58e86a29b18ec236514b9d020f728a4c089011e376a1c3c49b092e148c1c34341893612641a0438981060e228a3c03100e91d8e39b8762a28b1a4c6f8514383562a1a8a0c5ab04d942de31e84e30a953fc685b8ff11bb544fe23a87a4a27b177433b473d83c6018c39e513b8846411a81ec09920792f3e02b8bcea273176c3034ddd80c61f925e7c50906b109fe7a0827e977b2f3c5da83a3177916b62d885ad0ced16f648588d70b7a24223f5c0630fd51d462d3810b1bba1d441ef46279c66189c29f8314a26f04a409580e69d17036474549db93b6076a89ac5d90bae135a899c535095544c634882f71311417e2ed8def868e37bc0ea83d69ddb050420e905e9c6f3bb471b4aad8d162ab27dac6831f6944be1a38f9ea25b1a1c5be51218d0e16823b2c40300aa0d6a207c5db081d11c66fd876508e1446627487290b4e257a88bc12b017a06ca881c533073d440628286768e8f39ec33b45158a2a1d1a79ccf3905c51bde2ba85970dee092a855c4cb09a2158a039c04d00e5428e29d8396a123146c2a9508b8cda198c2d04c1d829e23bc6f98e351839416e347854ea04b40ec7358490a02714642ca4a3d99da0db467f4a3989c628f229cc0211471096e29c825aa00313b48904fbb8356404a78cc5771e31277600f89dc9e631a3c8554ed98c3a422a767c5e7204938d62848fba9c3f0cac71a413b827e04ea4acc95920b535d667f8c4304322fc26a0cd01164e0ecc6764c518a92381c19947898f120cda495c1e51db1091e12391289243003400880748e9b1d34490892a848f3fbc2ce824697af424443f4af5914e105c4514a8990ca081441f4a8787723bd24fbd0352051091e1238fee9007200c6a083671ab1200e1b683611ae9091e544880313ee3c8433882470336097c5b5905d11f240a24fbc803048e14bc544866d0cce19c485084cf09de097c0f782f119563ddc07e80fb1f2e2a1c5be8ecf073a40044fb909b081a0afc095856a950f199c7db8a89189e2a1a401c2471512199c7db806d04be07bc17b82f116d63a7407e80fb11fa387c1d08485189e40d41438c5115ea17fc5b78b0710062f5a70fca89048e199c7db806b00da097c0f782f101fa03ec88088fd06f20f2c1a38e9d0cda42842678e1f1d9e27dc79882bf02a2428a70fd0a1099e3a74297866d220642b486f81811c3d440e4fb8f31222d4406297858b0a020de2814cc1f18ce08646c84c519a6a314410c8c0498eb3a4c1e042479512091c814866d0cce193c24181f104be2dac63a82f705e203ec627887f125e34a46358b531786200e0c88802a14f217c1028838a137161c7f190ce97fb31345fe8c00a053091c17b8436989f00bc84d4bfd843234a25b9c501079638925b5c04b22392d2e23687658eca1cba408c3a31695200e408820510052bd660187f8848f2a2407d825f05ee0bc40f78c7508261504172866d0cce15b43278457048e120c253c8a7094e22a2318c6e70d5e0292123c66d0cce193c544806d1d3a0ddc035852f048e0f4c1db8565099e18c484d82be8c6319b486f902913ed091e33686670c9e2a240368e9d00d644741bb835f0c5a0a1c2b68671195642bc850909b07423c841db8479057e10c480090df13ee0fbc208818102720c541168bfd048e300c7a68c4f15ea2da45b88b7316d62d8c26e86311435313e0148191066a2c0457d86318c621caa601caff03222d9a123c8111006091c4154bfd97fa2ecc2748333189e1cc488c8c029a5f06445d64c4f80560ce4398878f18a634bc10c8c4e97fb34f462a821918192ece6248bfd0432346a5bccd6f0432318a5b3cb6716f208645d9501b9822317662c82191ab12bfe5878aff04322d1260acc5d182a08646b44d7989d200a476685c898eb03f4544ca8918e716747f74bd983e2397a253c6832036129a53bca7717b2089410b8c729867140c107425b8a06096a5edce6d15212a266bc8fee94f729ec63a8c33042e2bba53dcbdb14f608645444bdb844a2f6a6bccd790cce3edc3388d79033607bc88090a6848f174410282469db7079476d50a79af2429c88186712066040c72f80dd1372103c45a8ad71b22087c6334d799af244a2892d0ef086d441665590a09af30bdc0f7910304be429c2978e5f195644142b24ae986e20d946bc492f8a3614644974a878cda199c32782bf224a122253bca8714ee0864574512b9612085c58a512983de3a7a523ca470432296a618cb09043e2bea5eccc31043e2f62853d10304be07bc72f90a6a203140c0f791009e9b2934276802b1e99449e2748c3497b72f6c10f8c32a24b414c4fb512393d21cd43748a4ca243139426f8c32a23f138427384ed1ad944762818210a23730941d28c1a9ca3140c72850a78a5e429c2c551158b4a37d2811c00d2045387e88a8e1f091144663c78c538b4a171a53fcc53155e29c410c8a7e98a7314c604821f17a5314e10b822518a5445e09782bea22b122422a8113023a0afa889c66d0c99443e56b8c1f042e319a884d109221d44468888227043631aa888ccff043e310a884d111221229ca888c21b04422f52887cc4317e2085c550510d99fe310c10f8aa0a217160c71990cea213) (ReplayFast.packedGroup 6 0x417a913c0230e9125be274896ea24f13b489352258bae066a7bac3291ee912b60f084aca217442c8be471389321c4a3aec5730eb90b1619482c4a4470f1423d839ea44313942a4521f81c2376a7a3c1eb1e8d166628b859898632f945f8828d16d9291e239839e85bb30c45238a4485b70b7416d86651d8d058e0f1806302c5303662a8c0d042e2aca90ec2f1131147d6335866523ea0c4a6f4c5a71bd2171290dc313061e14f43774f138356023c78952198ce2199c30252178bb2142a90acd8d0b563332909cb351a4e064c5cf521188aa113c30e849086cb0d94552836b1a350d961b28363155d483e78481aca41b13a419c520b8bba482634286069d8f072419845bb8b7616e476352078cd6193a78fc671082126a60f58179135138c60f28f1e930b137c4c284f91c61481625081db07fe19da901c69513112c4e18d8b12a403071c18a410b8b56042a6e4c1d30ced042e085826f85fa09bc6e48e88a3ff1a8c19951fd82f20c3a8fdc29d14992f3615482a7179947e625d848a95a3148c1d2854c957b2af456883a515c91aee33f80d30ae6145c35d51f785a2084a895c141082e3c8a618d12b186147d60e38330a3e707ac74f51f185ee39da8f7c67f23db145c39e51eb8ae63c9a8f4c31b0c89479e0518612a3cb073c0e481ae8cab03ac32a49a9862a0c3c33189a91311465e2749196a3c705d409481ae8b6316c41f24c1783d606ba581cb03182d302e6818c27053a34b25d3cba718160ab469f51e1883e212a8efc6490c8e19da8eec3b71bb51ede18d87b6a3b7025c1cf51d98a0a176c7f151d78a5e14c433b50f9884204fc1758fac972b2f345b7829917293c566ca8bbf1af6307c3ba8c92896b06ac25a4c0fa1f2224a2eac4170baa05046078f14a38b420c08e8df2a23f05248e24c19a23e400460c51d5985617dc61751d38d2214528e8c0e3012e076a8e7c5db0bce0be28e6c68b205d472e11e82390a7a0c4a8e4c0990785471e7748b529d9b3b342e351c58bb610327fac3bb1fe9470e5b8829317d1470601483369fcb02246ed4bf797ee17d45fd4eed85fa3f941194415883a05046078eec87931054177814107923bb28dfc57f21a527a66768e271c3627a27dbc68f08523eda71bc5190d06107c71b51bd80d246ee03187d8a107179c84151b9887a43728dbc34722f946d61d98cb8a11342243ec51b38a76110c1ce51b1813214fc11e51af8b5a0faa8d6c44321450f863a583e0a07f10f41f54dcb8aa2372c7444ff182de0c6c0ce4fd5847203947f84de79faa0a446e986e11dc5177e25085de9a173d04142458784a608421eac1f1011e0f5433385871a163eda0dbc1e9035d03de126903f1bcd03c607881b701ed2686194813f0db51d0e0698743134146ae21684baa2570894895509f8c46427a739c61f1ce546a6348919183de0cc28c0c6912301373e107820d09a2373a8aec691131142fe34891909c7705ec76c847d1c7606bc0d8909b87764572848c4850ca53e2e11c8091217d23567c582c68c4b0bc4767451585ea177430644af883e12ba1f9c3f30a2a12ec34b909d04be235477581ed093a098c07e8625119701b403591a28c4b03f473585670866189471c887b112a20ec44c88970cf6218410290908c4b39246db85830a7618948be43f38a2a12ec34b909d11aa104c77584291e6244c449091a905ca098c07e80fb0f9639ac0bc827d07e639246db84d10b063f8c8be43f38ace38e41f9909b1bb50fce02d906d118e0fcc46551a98d2e262228ac6970a2a26228a0d1a916ad3a3617682ef10b51d1e86e8fae8a2b12ec17a87471dd60bc434b909d04be23540f6849d04c603f428a474780d6013421991411f5e43747b245159cd605e40e78fa90a2a1d1c8a0806d23451d1e1718e510e8e3c4228ac17702f2159c14184d5002a36dc0368e390a2a2264746884c8a2b225443d8899112e145442648d583da127446a8e7701f60bc42bb42298a2e08a28a0c5dd0bce10ca73ac10b2281306e73a8c1aa35335741d98da09dd335641d98d9c91bb19c45b582e091b314cc1ce48d589763ba4035842703da1a5c25c81a1093a03ec82443f391aa23641f988dc9dd312740f6802f0d2e12e40d08ee8a09341240ed50ed964e43b467651038782440c1e24e5d89ca3972893c4df224d469e1d98c248c63008c31881f6906320c445e51a58bba0b7a8d1cf490359468601081910159467e399835f067115de6f28f66828b15dc0a2519d8a4a15428cdd05d020546660408698a2bf003c8af519794363b2c62951958212464e2d283e083071a542d0417f830605fa8a7c02d229d464617a8988a31f0bc473b518b830a3c5c75d918aa31b06148c5c629062546260e481aca30f161c1a883d6a30b06840974def8cce19946f7417f82fe00528c1c1e91cbd3c5e0c28f16a3030bdc198462587f619da310c6210c4a135a8bfc61d0c9d45f607083d6a2a713a48a9517b8ce20f2c20851798936125c48a517786be10da8bac3f5087a275c26a83e4a2e7093471a5171806a02fa8b7c02507121cec19b516d8b3a19da8b5c2b512d10e3e24d8497010e14b41c751698d123eda7f4c0311fd1459e34685a0a2cb176c3025163802204ba8b0c031009a0ddc03a515f801601ba8aec08f0066030a8adc3bb011e030a8acc43d07ea0f928abc4270975)))) (q (q (q (ReplayFast.packedGroup 6 0x193a3d7c4210d02411c3d790f892b702540ed49578bba41da4a9c1eb1da12546443887b0a8e222a4a5c2ad1e9925162ed842b0c19250e2f3814f183a471400a8fbd0302076a053c0a7136925060538f6c927f029c91f47bb814e1eea49ec0a722d909fe053827e926f029c8e84931814e475a493c0a7235d243e05391de914b029c824481d814e3dca3e3c0a71f151e2e0538d0a8aef029c2bb4709814e43da34ec0a7134d19de05390c68b5b029c2d64673814e3b9a337c0a7227919a605389ae8c1f029c3074639814e3d0231ac0a71f4518c60538fa68c13029c7b845f1814e3dba295c0a71c5d12f605387c68947029c75244a1814e3ac2232c0a71ccd10760538dec87e3029c6f243c7814e19da0edc0a703b50806053819f1bd9075e6ef8f6a839b029c4da83588287119440e40a7839a18d40538a2513fe080475585eb028628848358971146e075c4c14143946e3aac2f589ff0402169487e8df5078e00ac4cb40a7814e249c1f88a21014e249c4ff8361040241ac4b88a37139a260c2d3841d21f9029e50780a7145a14ac0a1906f099625b410c8e2d132d029e516852b13fe137c1b68143004a029c19c87310f1e087410c84a120de132c4ec89971df60ac451b8fdf13991286516852b0432264c516852b13fe0db426f8025067208744ea87310f1e029c20982010cd219cc3028a150bea3f7c42d82b11391127e0c88630893b00b407e843b9c06030a157cee300463f4a0ecc0d31cc5075e45290fc83a7169476641438286265c4a8822514590736512893f0cd219cc3024143893a12840e6814308621d344a982271459050e0a186690ce6181a0e6c1430cd2127425086731262050c0ec81d70cd2127425081cd03a619cc304874d13b5050e4ff82af078e28b4337866909461934100843b1452127424f848b090e06241d08e8502860ac4487833489470abc25e438380c61f9a157c383078e3b8421d8a2913fe1a7449e81cd03a606b427784a3093e1e2c516849d055e122c1d0894103f61cac39a82b11d421b1448789430d32281c4a58957128a064439444bd839a0e0c0e981ad087628a43378669093a127c3844201840212f44cc89f5054e24dc4e8898702220a1c21d8a291fa2029c4bb44bd897a24dc4e28201131e0ab44be8111050e10ec51480a71fa2258225ec201126e0a1c21d8a2905520aac4c589790222029c7e8895a853b18f45204201926e12f4100897113a1080625e893713a217c425e8201078e008414e8a2d147627044ab8a09021202045038ef10f650a7614387ca84030a1c3e5866f03a617c418a84bd145a0a744bb8957006a080410f89ac8be325ec25e8a2d078e259c11682870c7225dc2f887cb12ad17c60c88021010628241d387b30e6a1ac42f8497b93ea12f61e382ab097a25844b3c2871d0912f624f84a10706259c72c83c7055627ac08485a5145a137425e8287004225ec4d8808112fe1de436e872b0d4a281c4a58f5d13be1ed44f8497f887628a424f84a30a4a14b44f8878b13c525ee1e382ab13be0f1c155906113c6020c0108a2d09ba0a1c51f897b0f96252a4bdca070e56127c250838312ce39641e382ab13d6042434c4967926e2714155897a929b004c11f429d8ce619a4303829d094207640eb849d039a074c3a6843113b524de143894d05260a4421d8a29078e260c053893712b525364a6829b13e92536143897d087628a4053893712c10a7614e8287145a0f1c15287cb044e255a14ec29d13320a7c4c7429d85460a744fa493f893a12843a6493d927a00a400f893e927b25fc00d894c825b00bc0964929a0d20e7a492c2b305920be219ac029024e39fc19a491587e2389a22dc85510ae116c42e48278b4e48e2412c5c7098e39ba3fdc29b223110ee334866f08ae193c21d89290876127424f87fb104a209a487c4a1093e04141f3893c914b168c2d285a71d4e273a328c00b002604ca21dc49f087619443f9c8ad08b62292328c49d114d10ee22b81cd03a606bc835890f036202747e1866f0cd219442a083bb0abe259c24f84a31432288421d8915124a3d2c3f94967921e074c22b81cd036219bc3348651077606bc835849d093e2864510843b1245243e4b3888e920b243c4824e31828238c240ec45d1042116c40e490f9216116c481445d88ba11a4487500d89aa133c2b2496792ce28641d189fe92cf41644b34a07807e01042954975801240324b3c49f0946392c4ba8a07076a259a4bac3af076225d2792c3eb0c32193a23ac4751ddd3b1e33e8f2485bf0bc48fa90bd05be198c76351a58d223b1c8d2516d8b3e45b2922c5572487157426b524185ee44a291fc02d1ed948f671a88eea477169c271863d0a4a171c3ce8dd30dfe3bb21efc10907bd3b36276802b1d9948e627483af0c761a8c7435237a0a60a126e6d19d1b9a3f8291ac6971e0526d602a89b4a4673bac21852318d162df2880c0e9002939ae05b8e6aa0af38d46ef8bce9cc7079c7314ac78c3a19323e1cfbf1c7a3c5a100c2b1158e08023ddc50122011e2e1db90568d5b1f0c31d86ad0d621e3c3c585c7098e1eea917c3ad0766315a134c72b0e6a374c3748d7704d23b8a916c391243d48ae10c8d9ca453041c2d386dea447488c1e14b0d961a086459651dd81c24772257c1e5095d38de0f28e36a2df0e9c8b7505f8856) (ReplayFast.packedGroup 6 0x24c2917c02b24cd2c3e9178b0ea4f71a144f54b519a4e2d440c88bc0a4f31b3c3a65277874e2d4a93ad18d207949ce2ef843098cb316458883a718c949c6123890ea4df38d41bc526da19249ae8d983c691db0bbc17388ec9fff0c1c7ff82849307134426684d5130549a62188e0123723eba928c53d24a208fa933c023004e2bda932c66b0cc618125dfcbbf169e064469247afa4be225c44987af10c1498e28b88aa8d5f06443574df5878637d41e241d99142076445c4a47948e0f12930c4cf0ac535566aa9123183d23d63728723063d23ce47a851711e53ab60068eaca4bf225428b8896a4bb49741538291172d497665882971749496e154912292f7003c4bd449f854e127a718c4171c6148ee14a923a9bc714146f14cd584c633524b3c02912cd1176233845c92c31a2c4b044758d1211d28d2c2f523493ec60158fb09e270ee478950bb8b6642ea92cc55b0aaa135a74cc67f1d31495e6ef8e34a4ab03b40ed4e4d9c9a364a523ca4707853f164e28fc4a0b341641e14d7d9afa2d441d38d56a1eb13440078210a06316d481887c89a6f104c87a4d2384ea0c3a68ccd231a6e0e9468c52538ca62b1c244525186120afa157c3ad055d493e563818695a72b4c52883a514b92b4e1d983a715a549363188926a4972b646ab83711b2d177e2ef83c6a2d700dc8b54ffb841e3fec10652498b0230ca923c097073148fe02982109de305ec778523d840a211a09ec14d0279486e31a823e915f21a41028840910322bc44052119c6a0dea8efc61d078d22be8ef841b115d47fe4338166a3ef04a40958014a3eb18f456f4ef19b9205e477851df883e220268fcd2b166a0ecc68b4985930a347a440c885082e22028ebc5cf11213f6e7ed81f6858f081416386fb1d153ee64df8fb8a3a3420c71a8fae9d571eec7554fb99c6a3ee41aa51af8b4237c44de516da47a420a89ecb53044a294a893c1f1020544660d881b3005e3d22889c17f089d43e61848f2ca1ef3d4421850cb839e026c0a350c7812e27c285ecf49114942ee185811905093b462ad85550b3e27aa2e6c2bf1da20a1228ec4df0b9a147275ccf091cbe3ae2701c3f1025d27c629589f099e328ec21845e38bc6380a620cc4117de08646784c1b98362c12586cb0d15f9425689391fea0ff16045b550778916440a837cd9d06e2356a835c68722261682834d1bf22913f9e3328fe69c0b00240078e0503f9261668b8c831a522e7c6968985195941861f890969baf41fc6eb49858a4a261282cc39f088a0f12628c4e50c76314282ac5a7184d0bce1798a068f8f08e46c587c6a09f347455883711a753fee2658ffa861b053c2f3830d03b541268418bcf11dd3f4e615822714e93f460a38634861b0c346e44fc38c720afa4fac5b3057127164fa89c51f4f0a8c5e347d383c61f4a6edc5331bb53e8e1e2847320a93e2e21088e49ee717841714f71812a08fa7b7c67f0bf93db60ad8bc49ebb33b42fb8d5c9e9744d43024e81973633e46818ced1bf63a044be4f419262158a09ec0b102793bc6498862a9dcf457c7cb4ed587fe0de2766c677018d362e0078d8a9d73029c1ae4eb18726376a5accb590bee2d6a4abc69112ad3aae053835a9d4f014c1064ea58bc20f1a512c1f903f600245124e678826432a72cc4a304252f9e1e384a30bc2084a5cac2d1078d188e298862309ad177e2ef85e309ad261e5ca898717ce30ba717c437227210ba701c34d0a1537fe01a8ebc87c70f8c21846df89f21b7a6fac43d20a937b631883e896572cac2fa8b2c9bcb3e7c82a4de18f760d622f0c5e50bc2135a6e5c53b078d24ae49584ae9b7f13342554d8b802605426bdc7a508610b160b882c49ae718e46df4d3987fe0542685c6010c060f1a673c6ef19c713347164cd5848e42a2520ca4119aa34f42fc8d3499ab17dc2fd8d3892bf257c0934aa78776487c55349eba26a181a1b2c36513d6344a654cf9b164d30766ed8aa7979e26aa520cceb19ce17d46714a3f8c9e19ac2858e3e94770dec1fe8380946f28243359208945b023490d8238817f022c05f49858b4e2612514c4ef20e5289626582129443141c8fb4a198c720b5c49884d6942b022c84a4a0f87f248442444a098d0a1932503c66b0cc6181a4ffc1a90346076a4fac9c516d927c60a881da93d734841b88aa6935b26b469649e39e56084431a90ba93bf19dc06149db822200524ecc0ff01f2076a4eac7e7024a1f424e8c6211325273e2b58410939b025c0ed445182fe1142226c62108991abe01086c30d5e37fa4e4c11502a1271615082a5184d2706320863f1b4126d62b5840a93631d8421241378ba204da14ccc1f1b2a0a6466249af9fe6466435449ad855a2e7a4d3c2ad1a71266631c8280932f112c4c9c53b073d11262248dc8931f14946e5410b9b1633146498d25021635ea229c62108a5262e186824087db18740c342af81060aba059cfbd002a0fb4059839582fe0e5404d4987972a0ab414b8cd48517261c150828b1725261e5cd8297195106060c0817d0029200e04b839c85d3200c6b94137840a0ba409b42df9f7a040a138c27105bd260e75c8535078513b6276904e92ff039c12e405380a6013c0ed497d8b4a0f7a4bdc04900d6011c25e49798202076a4bbc30703b525c62748ed492db0a6c6f049678e5239fc90649618c3e)) (q (ReplayFast.packedGroup 6 0x240c475890103ba034416252d99e5625fa96ace3f0c9d4b4e2d98fa0a59b076c18592aca593051c17152c787ea4b1a489c66d1225336e14882a9153e089466d527f885a10a41ab52738b5a3a8a8f6c6651a9143666f9874c8b2b145c2ca50bb83ca47aa838c17b089d09fe30f827e823338d41078ea71866141c0e781d102321042690cd2121b93cbe0d98e9520e9348682987c897bb083c75390bb094511261c1844895ff29f461a821f17b929be53e829514dd24265b882ab1869241e7a68aff18062ecc5bc88f5244d1cf6484925f120e1fb439e8900905320ac41188290fa220b433c91ec8d5f2db43578b049897348410c8c4a8d5f06443574bdf9fae02b40418bde9cfb00945824d5fa4fe43626a4c66b0ce2177a401c533100532d67cf8dc10475195611d8dc10ca92ea628b8d5e935b2ea44d64c45a43226648364ba9a1ce309c1558b6c971b37041bc4a45948a089c5844ae9829e179c6228fae8a9b49cc2a643ed841e128c30f820f041a3a9c251800f00220fb2566ce7d15860ed4527436b959a2ba46a4836b1add253629e8309129a1e2a5b0c00d002641c40fe46218c421152152c7df01461ff2147c5f90bf62d82146c28d054a0a3c5c6428d97520a3465a495b9c7e19320e6c0a703b607340728014897f3cbc25f40918122256a780c00d1e013dee33b8f7aa443044434e440b9cee102a844d08910f548061fd92c09d8f023c8644e878c763a1a205d10908163c349104d09827e3b1a27fc4ff1a2218fc68450f5861243d2205c40b21de1a349109109140e3a74277875b001a27ac90082baa443102c8b3d0ef22cd1fde3fb831b10dd27d64fa8ff6a0130ecc55f4e87a4423a1a6edc5252011102e6ed8437081549ce70383369bb744347468ddb259a442427783a106f6167c2ce89891dc23a743ad800b25aa4b242aa925924e60d241cd8810a5930e842b483a10a6612444084ddb9bb64b347869108a19707548654ddba21a4b3488484ef0b3a167c3ad92d506f64b2419881c903964b64131924509ae376c96952d98a0a0b8447650d1a1a2410296bc09303b549ce1c0859f0b3a4b5c2ad864724e54b5e9018490a5ab18e415d50a39f42414c85152d39126225c44687db00c64b463408526a59f27244bb52cd9fce1a5419881c905c24b325c5c29505562e2a966c8ed22194b2e335850aa443381c91049d193a2177a964c4130435030633b80c09c43139c71081f6a58f16b41f24ff785723fdc16052c58c42122a95fc011257d4aee03187da8b931f6c44b88950b92223210dc4bb04351bf637e8248a1eb14f43155051894648fa4dfcbcf137d3cde08a82809a0f0ef40624ab586e62ad2677c6951be12a8e5258b2d044a2bf210dc60b2576102c10d8381154641446778ae3237a097c79b4cef8a321d12551caa31a0e33bc1b88744a0a30bbc45e440b8c16102c1318261070246f4551821b1e6f38d456482ef1111102e81a840b20a13a464468f371d223a62622c11903b526fe7678355137e14141704a85a08a428412e421b988a086c87a8a848477162411d421b843a086c57150f5844e086c638423b81d6097211cc24d1b9e09c411d90f504714b0e74f81c71d2d373e1268dcea5830f1c3dd85e8a57f003c0c38052a2c700248b152bd9f3e0992900c5350d220cc42ee92010f15170e26f84e51a19043684b846f021e04344ec8f7a80f300cc2e18078a0c307a408149b1822a0a1235ac08d018d172603181e30d7502e639885f5136100e605c80388b8703fc07c90608983172426085c282c71ad40b15257a4ae3b1295dc60b20694ae61308e3496572cac59852b799fe2a841128bf0a56b0aa466f52b3a0ea2f8a958c4fb0ef14abe04690c184a2430282fd05f15e9102e2ed8af4881337cc6e084090816141c7e04fd39fa608841118ae29e4f15d479352ad822a0a0a6becd7d1835300e6018bb28d5f1abc392831ea557448c61152a995f606445b14d65a0b214aa62dcc5b182608646b252a19d26377a4c9c3c50786110c4c9526189aa49827d1cfa3078548ae9158c6ca1cf0aa487349ad935a3002864c5a11be243226becf4d203520466be83ab90220eaa94cd12325313dbe6ab9123184131a675787ad805e069c0d089408ddb365c6348219184108a611485170dda1eb47b75055a0aa2f925bdcb7b178608645b650c7a542431c00a52a7a37e1682952c06d01f62072951c21918c14a861f88115057d4a7e77881aca53b4974604492d8d0619ec4964b43a53a2d0c0ca8af6a53b065c0c88bb0a45f48bc0fb50d38b12434a94dd03d1bbd4a666ae8d4b19121dd45d648118762204220ac1e3082946260e79188a52f377c762458387a645f42c1899ca52b05fc22a473d8cfe1cf221dc02d087529361538a4ca5271d1c2184ed380523b4a948c115002910362b5840d06ee1042947c40307f20de2946cdf306ee3eba945c26324e2159a489c5e31c7d1d164448517110d0e5e6e5839688932394464874511cd0466224924c822b046408a81da8a37216c28d851711a523ce48988f2a513372c1ce52879822469c5825285919e049440951df8d16477a6e5c5371b954a0e5b5917c8a7714dc29d8d0a87cf10f41f3528188e60f9a1d5cb3f0756352a93fc29505522f9293bcd5924ee35fa93ec66f1cb1499e43d8893112a38dc41d45dd8bba) (ReplayFast.packedGroup 6 0x1aec42d4b5183fe201c1dd870f05f202f405a81eb028e10c42f38b51033e336c25e83d304a649525a8c431017a0ef40d781791e9244cc1a788c500962d42403ce831b7a3c342a081310862104c7928265225e201a741cdbd082607fc1db8f0d0a823a0c792c131135936f638782f9082607fc0f58431029e179c6de81b317d63d1c32883f11e2a43ac8814f159d6649843458f249b7b179c0a78f0d03fe0edc242847b24c236f43288eb30f5a24048758faf00a203b475ec2531ead36f60f58f0d0a82254c86b8fa90506166c83691888e1f3c340ff8e771d7a0eec3878f011b6a3f1442d84311b7a1aea387c1ff1d7a0ef473b8f0d017a02d413284310e1e15ac4a384bd04a6442275ecebd1cee10c478a84131e1a04c47e2854104ca44bc8c44f1583662fac79f81eb23e62624328877f07e242ac93082650cce09740998283001238041094ec391fa2584345869c9d7b104c0ff83b71cee3c342a0829f1d0709946ef9188901b3d240d8480ba2f60f5a3ffc7ff114222e43f088bd03be47aa403c1971016203485d88069c770d1c1bd4b51836602f40d78f49069e0dea387c1b323e602f48f281eb131249840d7866502ea05ec7a483eb0e1d065e0cb8b509b7b166c1a381cb07a2199c198473d82221cf25becbf1224633b239ecdbd25a609f2171c481036507fe39e8ff70e7a07fc80685670d160b8c77584270f4a463c8b18eaf0c8e09941bd90d325810b8e39e81ff08620b8c757837b1c760b8c0628b7d1ca720444474b7d85c63abc1bd83fb0ace1d6c4878e531ead0b8e2b3868b201a07ac0958b7d04ca3acc89b8a3b11fa481c1718dbb036210441a78f4885c707ac7fc85671d7a0b8a51dc7ad1476240271dc46f21a1238e05187dc900714d48568f2c8e7b07fc1438ff9201a159c1af88030d1244fc775918f097607cc3d2842711be09942f48931121e159412a84ef018a35f439e480391c6200c5d0d05d0701200e471880303fe40342b382bf17420e041bc868b05e2457c773832d04a2093c928877f13be4b041838407880e076a4bbd0351e29238e40181ff1ff240342b3897709de41748508e3f06f61a2c17888e30c9d25de0ff82bf10063fe4806856717421a2c17883ff84ca0cb4128824f13be4b842f483ff12ed2e862b3900d03fe0afc40182f11b8e3ab41428ec3174225826e3d2f906f528667d485cc93bf25341e3423ba53608ea471c6490c8e4804487480383fe0b0415d84ef1d3a003482290a11ff2159c34592c31d3e1e2c0e5880304c9237e2418d8b11b107fe46f81ff0261237e47188508d7720243f388e711be077c35d48e39e1a26b2401ca19150912de45388650e2222aa241c80325ae2362171d00f23e6277c96c826483ff07fc17184598066403c09942e383fe403c741900d0ace47cc34582e505f22df4797906d10b6116424184b723ca481c209842705c6080c71d445990b6027447288d711c6116447287e70d02371a797c68b23e60a0c16590b10c3e25847c889fe83ff159c77581fe9c771f9c47388e10b9e018c11441ff8ace1a2c0f58e3b1e7207fc80690751e5e06c44018d5f1022235a83ac56723e60be43458265201a191c96d9075210610c47fb5075a0ea42c41658f9112013ce679c82f92125462642c88572176213a79cd18921ae06cc8068567212607ac4a981ad255a09940bb877f1e720b4412a890ea12747cc2b34c0ba25e10c214fd09318160a7c1518c00a1cb48448844ff786f20e040268ebe85c30b847fb50e3a1c63e9c872446788ce479a849cc0b256a2fc27d3c5f90bf6367a311c62306293d761508fa697333d746ac428d851a2e62625c11504f92f360318f22934f269c5e6909316dd243628b859288c324342304bd197a229fa5ffcc4b17fd395672a8ec504b942c6166893097433e8485849a79742269c60252f99b823d5a1e9cddf1c6a0f4a909d2130042009c582521396da008c57c50659b2e2b641128c20832f065c9094453a0ca05ec229425984b2083297bc19116a544660f59118a42f03941eb417f82fe1882758c01501ca3ac22d7c5050b5d119690b8464a5eb072c2a7500ba016453a7dcc6470c92177c3dd90269273420c7dc4911975a2f0c1b88a6688c324442308938918b231417c52f380a203b20cbc195032e2be235dc0630d754bc66378d9f043e2b7a977c1eb23454ba69748b9f1a5a0a6c6564f8b9f16216a85ec12b21794bb648985dea52f0acc8c6526b896249aa6a6d29706f51dd63ba8d4c9a9349c43248d48a23b24048b143d387a60f44074911c88a73a8c83284d308a5495602982cf24a94bae1fa8ec4a5d34b345c992e785563332966c293052a2f1a86bc1d1039606b2866c0932081336e3288133028e04441714373a19a336c1b683731571336e6ac836f15b531de16582cd259a37240ed4be997d20aa4578caf1042e31da5f4c2a91517089410c8a8a97a3435c66d829514de2f4410f8be899a30a44668510185523d321a8c35111dd1fb63f683c681cb03948804fcb9f961302972cd9f1aba0dc456f52e3935a41d46af52e1822a1e2a903c665240d4b7e0c88b70a5bb12e421850d794fe336c57f4f9da41a13a47ce4d5f9abe435a96dc253059e24060d381a103b523ae8418d211be52316218881ba10634847d747ed8946162a09bc67f026d0b1640d88c50fda))) (q (q (ReplayFast.packedGroup 6 0x1e2a133c2870286157c2ad85550d0e0b941af859d082a4174178915f065a098470a8fc725da10c489f8eeb11be3abc15f82671afa0b1220ac37b0b3a050c2af855b0aaa1a1c1308e3525da105491980c4882b050c343859d0aaa156c130832d0abe0dec71a92ed1eae0dec71a82f1050e18b474e8009001a0544218913f09064b1c447927725e2319410f8ad514a62b3c8cb8ab886932aa40c88a52828710540a18379009a0d24016806e869310541308ee7065a050c25d8379067a16742cf8ff7091e417402d915f1d5a0be42e682cd127a123431c929f1bf20d22246d00505064a7c829848c8b9b41b48b6885b10a60f2442b448f882a417415f82f102861a5425d915f1d5a0cb42ce82611f2e1e2c31c837920a60134037802d0b9a12341a4c379248a0d2483b448d91b212347294143882a3ab40a18f67082a050c17c915f065a3ab41bb905d0d5e1aec3d284010b3a167c16690b10d3a38ac24786390a16490a247c59d0b3e401470a929f091d1aee3578415028609848af8f9706ee2312357c41502860be482e86ba828710548af832d1d5a050c75f802f0be23d6c4bd810f025e05ec8818e491ca5050e20a826105e20a1c8af8f970b3a167c1968ead20ba0d7c7e182bf246e1abc9228e1511b2286424787a51022050c7b746af8b3a3ab42cf905d057e1e2c17d82611f8e0a1c8af8f9706ee0d7c7fe850b074219ac7d08e0b120e1aba20ac41506f6098471a87ed9e1a3d5a3e8cf01212d105641787ed0aba155c1bd82f10702104c1728e9d1dc20ac47308009001620cc3e8841521ee0b8c1a387dd00c622ac44d92d1114d1f4634a838106f60f043d28431069a0d1c4e8441586f60e042ae8009106609842ab8dc10d2a0cf420a8427069a4b142ef4415974a1f44411841510552e963ee806315123ad220ac06308292e8e1028710906715f41fa91be905f0dec17892f88fdb0bc41bd83810d2a40142ce845f0ad213bc97c445f8a624804498445d92621fb20a1c45d0286207c419845f105d2e86871829f10b52df610e8c2296cb4adc5b28adb044629ca5b2c2270442308a5a8c3b70c42122a553c37b1c6a102a14bcba3180e0a5c6574a0fa5663f124cbcfa721c111867f5900a88bb117423049779bd6428a087c10f230924de04a8ffe81d303a47b44259809e0962495c097132d23ae1af8c1c9167073c507482986be2a9a405c4ef20dd15c620f892a8403071c100456f853648a21ffc4e91bd10c361d78c5085c315bc2b8877882eb0b840ba82f107fe12ec49b417585c20cb419783ff0976099417c880b0a6a3b241268251061a1d340ba430da38a0c3434e908282eb05d409883ff1e1a20a2405c17502620b841ff84bb05f23c3440588eb0e9a20a64d3885090170be478686bb85921006836885082eb0b8417c832d080207fc0ba85351d921aec05e80b51fa244ca0bac2e105f23c34196832f03fe0ffc25d8265080220a4475874d1fee12ec4d381af02ea05ec6c7880b08b520a6196832f04a60b44167825503b605d440592611de1203679f81b102ee1dfa405c5611d86193c73c8e3e88c722ec45984630ff90b861ff821b20ba100440582c11d8200bc037804912f63abc8f989891e7e498433282e090170ffc10d905d101a438c42d440187fe2e841ff8ff710160ffc41482f1065a0cbc0ff83b704ca377c12184bb057e2d4420085590ac20de47dc825112ed10061328ddf21564984245838106f2409c8af8ead246e0a143ff84011e2d2d461de848524c22862414c21b18d20b02405c1ff076e09946ef83ff097615044058ff71359203610d89471f89202e7c591888fff43044ef470f8b120d2c75846bb83663cfc328877e88a7114c2678ea2894f3f144b48be287ff07fc253907d094e109c0ff86bb050e0e841af90ab24c209948c786971cee1e942f482431e060edc1de8f4109de1c3c7568eaf057e0ffc14282fb25321abe3578c008e1f463c6e3434b8696485a253c7ff09de129c406870f03fe202c345920712c2193c8ef8e3f1dc220a41324a3f88d2229a253c1ff08ae1ffc27784130a82202c2ac868b0c8e10c42ef856d094d202e0ff870f0ffe417427783a121563a743ad800906f60d741f783fb07ea202a387c1ff0e1e1ffc51f84ef077a0eec8b8880d1fc928fe3ff84ef03fe28fc1e085330ac61a2c3278e3f06924af251fc1ff076e3bf251dc68b147d20f679391eb107920a61e091031d26002c009915f12fe14241bd47ff83fe1aec1328c0b0e1e150420987ff050e0e841af82ef16fa0bc449b480d91fa42a2387c70f1dc21c3c27781eb08620fbc0ff83a10eb641740d98fa9090a11ec93083eb06f60fec405cf41065e22ac1778e808e1f07ac21886bb03fe202c1de80bd016a478c2b58015069e1c3c1bd82f1069e07ac8f1897b127e0cbc15f875702f61e2c86e8f1e8e1f0b04387826490171aec218882905e207ac0ff8a3b222e3d1c0d98beb1b760f048f1880d03623c54299834f1016476a51dc1ff090a498450c8a3b226e099249bc8a7115621947ca87dc90531aec0ff82c104ca44dc89781eb14763d1c6dd83c1126e440a387d13709791aee0ff8f0d0e1e0be435d84270d2e1e94781847f0262214483682c9105204944038b7716ca08645d24807863a22b235dc43116a2201c7808db51c163c341bd8347135a) (ReplayFast.packedGroup 6 0x76a471c8e3111d17ee5fb85fb0bf230d220ec40f083931de63b8f3680e700c403941b5836a3efc7c14ae395c635f26e4c1cf03d637240d68de381fa24fa6e4c04903aa073c0f588a5124e17c26dec43f249936d6131807692bf1dc40df8ef68c0f169c083895e8bb3476488345d78c0e16842eb85d9248936b603b8d998a322b6a6bec427068e37bc97a83d69aa30bbc5504ae3868e199c3388427202127de20781ef1aa220724e9c26324cd249e197840f1afa016407e8d9905ee27dc0d08f4902ee05ec3d289d3009a10dc84789b50ce2249a4fbc25f00b2366417882f71afa07bc3048f7713ee109c57149f780b2097c6cc82f11f8e374425d82f713ed36666be8925881e04ca02cc40f1afa07bc02c80b105bd01662078d7d1f7a3744197825f03de391c2b58901124a04cc178811900b242648878eef086d249620789251afb3744197825f03de0fc4089811101f6474408c8f569aa32fac0984d35a40e477a693cfcd1be60be488f813299a306ac08649399f9a0be448b843312723eba615c40f13f307bc40e498b86be01d402682e8924b0bdc099440f805e097c2078e35006e3d5a207c02f006640cc017803303de397c693802f04be00dc004898b081e27e417888ef04c61aec20c910f1a6a30ac564892519a2212a4fcc20d2132443a207c98b1a4e00bc12f803700120bd4207820d221e12ec440498b805e097c01b800913160bd46be498b9316349c219498b9a4e0cbc019825f001a098c6a88d9905e23ebc09889f913153666017825f006e00246bec20d1ead3546017825f006e002421b82f705ea18041068411036a2f446264d27805e0dea626c263189932be91e8834992b098c44b88951d22224a632c5250465318e767828498a32d2431e8b32989b212c41a88591c6e215a61dc2ed1f59129e14384a6939f176c4e7454989c61c0438186ff0f0a13243ce8549186f14342e04c3180ee086a60ec1431efd302e14d8e08980f093411c8f5e97b30ff402a477f84c23a740058f0d056213bc12f877f20e63a840e3861f208a14d40a18f5304a20bdc19785df116a10d435d8d909597011c076436186de0d845654bb985a2083a5d2c05314412e5621b910e95c72a2425b460f8c1e378c4ef425b85a2096a419c43715c514b64198d711aa22ed465e8c8f0a5a0bf42b749399c6a24e25bbc68116ed14061318f2117b242ac28049378176043229ec53d047906c60f481b1025204ac49b4b778d0622f213fc6851fde09fc5044a9f882640d454f8af496eb10c41a7843696bb02ec5694ad5a15641cc3114059869e0162569c1e9241d0abe1578b528a030d64213835c8837415484a42af98460abc6ce40c98a02032202ac05502a1051642588530836051254fc5db033501662b5805894df10c486a8436949318e487a83c6947706445a349d1949246d454e45d59fde17524c5ceb3215e249a49bcfbd12010e56245839509210d6e3dd835a925f446c608444995a611221cecd29189a087c5544097812e0e746e44929812a372429e898a855f0abc6bf49078a4a154246fd2a119691d1e3a38e0080af015c00a48c99a022b741138d9c8897025c1cd439d88960e72462d1cd249d230e12a8b948e8b04543a24875853634f212dc25b078d20ce4198d6f09c635b2419c4db09ba35c2411cbb5055635c22a8c4e30aa2381c6fd480194de0a441548a9e8ffb0f0c71c884c8fef2f0c040849e8fdb1fdc44547459e6e42bc4cc428b851630c22f4c4d109aa17a46e54137912e224444a883b026e218235dc92f0e891abe6cf8c971b3a332491d8d288d5b49748e1929c8d471114923444789d21a8a1dac3b5168a2d7c1d78b5c876b0ed46b683b11b590ed61da83b31ad1046e08d8446828b213c4298847028a20d2223c097088e24a2270c4e109ba136c61b468789c61ab2307c1db022a24da231c80108c5178671582cd2319175632692cb12b517363fe88bb063621d22d7cb55178a064469544df843e318a247cd271b363664663923b1929123657983af15d911961d783a5177111265618ab7075a293a20ac8b7117a21ac7c6868120cd0f4626f8332858b2ddc14d8c3a84cf0a541558b748287050c1e88685082a050c16291ab05ea099c4a38ead07a21a1478682e508ca0de49328c45244a1eec92c8955089111960a182c523560bd4133894707a23c34172841306ee180423289ad089111962ad82610b3a3f1c23243d182861a441e88415885645921e8c143058a46ac34882f504ce251c756805b1e1a0b941e88379188a0cf446488e10fce23940f185d487a31a4417a89471d5a016c78682e508260f44130859d133241b446488c311c21f9c0f182051f663e1c78743d1928e3ab47869261050241b422442c586f6050c17a8dc10fda099e17b814382ea167416282670286156c2aa868707a2105419e83771fee016c786855b0aaa3ab417c8261097617842e6890f1d85105617c8a3b0c8e3a921e8c2c504ce050c2af855b0096288449e860f121e18744d1866122be3ab417c9119065a098446c818707a24952162c143058a16742aa855b23da1a1c49e837b13464bb2162c59d0286099c1c0855b0aaa1a1c17c832d0bc2243c96e426784ce0bc45c681430ab6155434382c50b3a4bb2162c2671fee0e0482e82bf05e20de402681430d0e46fc2d7860f1d5a)) (q (ReplayFast.packedGroup 6 0x214204dc2471f85026604c80a920ba011408080fb00d601b404d8e07022a0bc44d882be822b02a482e8045065e03ec080806b00da026408a409b8132098c02280a920ba0cbc08080fb00d601b42b3809b022b0f2408a82830452060479940b38c6202ca04dc09901fa011446587f90152417408080fb00d601b417882bf022a26c400a818101360edc0cb40998202011405480fd04be3e5c04880131e5a46c413188cb0ff20cbc07d806b00da04e416590f9013237ac3a282f704ee05c4882860f1daa0f1a0b8c0a901fa097c79691b102023e5c048928f1e2e14d41e081710ac235220b8c48b084e47e209cc10101fa097c7cb8091027214d479691b1045a417407d8263057e200c8c68dc5040220d42b388550cda07741e091dd02e2213c50586fc815303f4022825f020203ec035806d00b60d7c1428377015237440fe87cb0562232c26c828705e20bdc3fc8395236202641e18e39084e12c21cac395130a16ba1cac3950b5e129c1d9802503220cdc39780ad170d129e57c8b57005218f490687310f1e171c2d38b1e872b0b646978b1d15ee2c5c59d8b451692041c2d3852505fa1b7a16cca3b176902a61428045020203ec035806d01520bdc17a842b10a2080408a84a7189502a6022832f01fa040407d806b00da02a417c82d9072a0f261008850872b08a416589cd21bd0b661e181379c72223a054c04501520a14213841301fa097c035806d04c60bc416c83c31c7204da16cc0fb0202431a09bd25f026d02a61428045020203ec03684310152011407d810101fa0f241e2806d00d60cbc142837704be0b6410682f9119613c415f85d5022a0e5400a43c9808a0b6417c825f00d60834142805b09620f2421844b184c61eba1e4c28506ee011419780fd020203ec3dc8e390792091c27883d712261a8c90243c98922249c81242d9850a0ddc022832f01fa097c08080fb00d60bc41e4888f05b238e21e4c04505e20a141bb832f01fa097c08080fb00d60f0c16cd1b10862206c7288ae8850b011419780fd04be040407d806b00da016c131837909760cf471a828505e20bd44a187cb05aa1d3472682d90786032411489870f890b6644888970792224a142c04509760a1417b9035050a040407d806b00da0b6425884dba17a380a258c25f06f238d407e88cb0ff22a2453244a7830227c216cc045020203ec03680a901fa232c5df87f8850b03ec08080fd008a097c1bc8e350f9612ec16a88cb05b20be4197828487b74aa45e94393878638e4430820510750b663fc8a65134e32ba16ac10101f615da142d165243208a41008954845318e463b40a9924e380a04cc7c71b16060496791ca808b011482e82d4808b237407e8b2711ba0114035806d06be02a408080fb01fa026403d801507e2350411482bb0f9508a65f8828b224502a646e8cec81333504077809919d9011646e80fd020203ec035806d01de0d7c02280a900f64a42054cd4119da2c9c04cc5c31ef1011682e804506ee08a446e80fd020203ec035806d04c60d7c08a80990302076c74f83312156159c3338cfb1d62129c1ae928f161a31040128f4d17e617ec88a8bfa813303ec080811501fa098c12f8e9f24c2159c04c839305090266855926118c60d72022c8dd01fa040407d806b00da011404c90ed008a08a446e806b00da02a468080fb0202026467b85231aea45ac66f8d0319da2e6c31e85508133026494840a984c602a4894856681530de4022806d00d603ec0808115002a02a421589571b1502a602288dd00da01ac07d8101022a005404c90cf06f202a482e822906be10c41f78bf1188627a467940a980da01ac07d8101022a005404c80fd0782024429a82631e4212c423984270ac6362c16c8a4904a232aa022c8dd0452011482e8d74808b03f446e8d410452237407e810101f603bc1af8d01188633cc5938cff18fa136c27d80450102149442b80a9135e1aa434d87791c4e168c1ed83ef1bda33e242bc02519d90b5611488dd1ae908a68d480fd00d6040472888dd01f601b46fc8e771bde08a41e283c305aa38043a688951d8a49a41bc42d5822a0b544e680148f8b216c42b87c510a522561eb837719f508a607e88dd1bde39dc8d4806b1ca2080c02d82631a82325444a8897181e46dc8eb82289bdf098c080825f1bdd38261608fc510a1381e0c08e969bf301ac12f820c9be7084c26989b091bb0b948d482ef11550fce1f9847788ee1e921c9cfd5002a3ac41c990cb11b90e561ca91c9092137be7888e9f2155362e6c58090977319ac33284a317710b3633282cd13310e161c28ef91c823a622e2c5a50b8936a61588e849a130ac41648a24994f06443fc46fb8df624ca279c04b09e52e763ad82ba8eff002c3bf8f9684030a1c2bb906c826b04d4023800904020694295497981f625e2056c0810de21aac3c28d77015a0c6c8ce436f86de0dc46d4435b8bbe0d6a423c8471096217442b8d090fa92e2e0418a111e863cf2146c28d1716329c5ce4deb81ca166a465c1e9119537a648086529afb15d44ac4bbd85fa3a3a5d8d2551d4d2e463a6843119f511961fd8eaa87532ef42328bb107522eaa5c7cb91074a2e3a4bfc97f04c904f609e8dba986b3f5c7a1919c8f8b079461a88591afa145c3e24d7d8bd63a3261ac5eb1d1a098c3ea84210d02018c7324bf7865a) (ReplayFast.packedGroup 6 0x7ec3e581030996430c4d540dd81b221fc02c825f04c60bdc15886bb00d22b6c3578e05228d036643f805904be098c07780d9050e0bdc17886bb1a52308c6ce806909ce2b6c07e8fc7055e2d4c8d88c970102379c24f8cc905662dea06cc25f01b221fc02c832f04be07bc13186bb05f2308c6ce84e701ba325c07d806915b503ee69480ef01f603f461587f716a5037606e90c10a7a08141e385e7083210cc814420584c603746e7853d04b5036606c84a5189907862959146828f0b3c7534145878612ec52384270bd1037600580131eee023416f40db803a2db400d8a7281b30bdc0a24059858e051c02c832f04be07bc13180db01f6417406c80dd1e42092417a87450679037606d905d01b203ec0a3832f04be07bc13190ab0a5e08a420040db80b207bc102810304c6036c85590c3009e051c56989ab01ba036453f884b11160c743fc40dd80b207bc102810304c6036c85590c31356013c0a38ad31e121a2478682b1061e1fb41ce40db81ba036c0f08f6281bb036c0f082051e12097c0f78f0d05e23a9c1ce40db858e07bc102810301b6037402c832f1bc2191c30e910283c326ac0f0433da0da31320f0c689040a3c2474b82c71e42051c56980590a82097c13188850ff2221c437887d03c247ac440831724824782163c059040a07bc1318ff9058e466c786905d219a430c17b89ab10f61aec93b42c784c63fe410281ef058e01647bb904101f6098c12f9105040a0cbc0f780d904520cf4777881113a50cf6131825f220a159c0a380590c8e243c83691cf0d9a3132163c103009e3d5a0a3cdd1040a0cbc12f826301b2225461580fb01ba3d5c0278bb91ca20cf202cc205065e07bc1318045020603740a38dd1058e036444a837b0262016424290ab06b90b1e0a38dd103de08140228f0904be098c7fc923f1ead051e0f78205008a3c24197825f04c6051c7fc9105247e0b1c7ab900d1e1a13bc1bd838105e2117c2b24147808a081456981ef0206036c784825f04c60fb40a38f0d09de0dec17b8cd51c6a11741e091030a6634d42b1445d99aa01141bd858714de10c42f183fb24e22d421f6c1ef008a040c06e84bb0a020dea163c045070210ac75c837a828f15040a384130b0d036617b82c7049212ec209854101b10cf648790aa858f0bc40228dc68493150447c8146840b3b8407c80fd0a823d5c7fa80fd065e097c0f782631c6a2ee422e866d1ec608148068ff90ace278c10785af0f5e0bc417a88eb06f6146c46888cd11a6399c3ae420584c6097c1978bb908ba19b471a80fd03de0ef405d882906f6081417883ec840b07bc252841d20ca40dc0ca8804828f051c06cc26304be0b9417b82f101b2227c42188bd10d604fc2e882c681b30b9406c88a1108a081443640d985ca19fc2ca85170f261ea4057883710c6036454486f6828f051c13184a510b1051e0a382e504be1be4252885b106a213c28b85750b2615cc17c825f0cae172c2cb87990f221c9c72284a510b6173c41a885301b21bdc78c824904060cf41169083029e348420846f985ca097c17a814510822274457886901b23a2c37b813f0df1051617a825f23563edc0a284a5916e357a0a3c25f028e079441e4147894a097c131814705ee0bc445988bc828f098c42c8147116f26b40888924828f41b40a380f91855051e08f832f05ca2254615845701f604c476d814700b242fc4334205827e081406c8e8b1c3e1be637c86571a8522ce42188b7174621aa30bce450e16185a1f6c20f07da42aa44ac9f72321220647c8263110a221c41c86bb03ca35f2334c8f90bb622020a3c28705f2097c0f7840f124e22444fb81a10ca2051c33489db03420a1c17c8dd1028e26945e88e3506f624e420c8298912302c40cf87c1828e27622ccc67f0b311d4e3c787c08737139c3a986e903ed039604980e50735215e6bf83a51ab1206e23e90dc84df0aac08385a704dd20362728ad08dfb198c37e4587808a0e02166c6710599013e027858682fb05f46914803850e31123e8c41324f11f1e0f5880c8f5f0a1c971454d89ca15323d6c42711650d2e004834a8eff0ebc74346fd8cda25322c1c1d10b051b7e048823c8d9b12ec68584328d531dfc74e46898d1214d4022825f1ef91a2629a8ec90d1207bc081468984be3e62333d13318e918c68f691350869037e06f90608c1f011403a458b8866436a297c52f0b1517560f780450a3e41748a38f77099a35922e1c7f9147e22b204acec92086373c04a82cf17ed007600e802714cd16be344890f097115de34992a689ff00b407e915a89b703f403b44d9832e1fe2258c66d0b6e26f21e4c7d11d0a0adc0cf81a5079224fc10d43c99d0a0adc1e4920304c9129e265821087933a148988e85056e067c0d28033079244dc0ed856b080d0f260468e85034a067c89b81db056a0adc1e4825d1c5a132c7e08e012262101e73b8430879302347428129056e00cc12a8284872b06ac32942859312480c333897e84ef06840d387ad008a24847bb8608840313fc6758ce50c7633a20c0c0250d9905c60ca81398052049c73f833a822b12ac7b881ac81530f3c1bc409b880e0f1a04cc4ef173a07ea036c4e90b8d01ae2e7890c808b011408080fb00d601b404c809b05e2380c49384da81370404952409981524174022832f04c60264930809b135a))))) (q (q (q (ReplayFast.packedGroup 6 0x92405d8007074237ec39a86c50e520cf4665819d049202ec1d08dfb0e5e1e14398878f088f0a1c2a8419d849202ec00383a11bf61cd43628729056232b205dc33d1cba001c07d92e50742067456f87f9017646f20cec24923821cd435880fb16ae2b7c05580ef237902be17e808718c9001e1d080fb067a092415882870312396c24f8007033a02bc9728d3d1b6647040ca872b0e5e36bc6e987850772361c8038ca3069342d412f8ce6815f067417282870562092419e80fb093e001c04e8e5b074233246fd87310f1e1cd4362872b0dfe169c4b68c0b02da3f240368d3b155e19e40ee815d0c7602bc80e8ff0833b0a1c1588249067a03ec24f83a1033a2aa456f8a9915ba18f46fd85a7088d067614382b104920cf407d849f000e396c1d083490087092449d87310f1e1cac37f873506e20274014833d05620a1c2ca89e71a5632b44f281071816169c7e481dd02a60bec0b792391c5a067426686d50da212ac38686a71906010c2624595849224ec398878f0e6a1b1439586ff067a0ac4143816d19961aa463d8c07043e30f21a4c49f074224ec39787850e56374c14382b104920cf407d80071cb634b46d081951b360ee46c190071936301c10f8c6e800f0e841e18595069200a449d872b0e6a1bfc35886eb166a32b469681071816001c17d8e931fe6320a375c7310f1e1cd4362872b0dfe06445ab816d163d165697b8d28893f35741588cb90492165468b8195067a0ac415b823f093e35ac6b682d918c20ee482b8d4709f2301c296449f8b2a345c11f8249032a0cf472d83a10c7a127c6b48b4518be0ee46a7845d180e323224fcd170c7a169c19e8e5b07420a1c37584c3093e39ba375c5951a2e18f412485a7047e165c1248d17032a0cf472d83a10dd61bd61dc8d568dd738642918781180e315a11fc33d1ab609240ca833d1cb60e8431e86eb1ad22d141dc8d4f08ba32340468e2d099a08fc17d8a328dd718f42d38195074213ec2cb8d570772352c2918e188b2b1654124468799660644590405d89ea1dea003c09f00ba001a033c617050e18ec3038817163a2a5c03386868db31fec30385a70036171c5618ab715821e3c91d8523151a132427d8c0715011b360c981950c2e2ccc59c8b37104e2c6a30bc0210c2d1aa631e923b120e32e232bcd95192633146c9923b1a4918765558ae70c7a2b9230bc01b0052293a2f4c1eb0359178e4d087b1208d173e27184e91a39172e2a183788b2f2cfc2cac1911a2d154631e84e3104908ae25284c70aa105b627481070b4e407a07dc0fb0456458417b832d02da011406c81e10b06164e3d2843682db03ec115849d065e0cb48b08413006207f426682f100b60cf4172807700de457c4a0816d0b26112c86492bc8b2703a471c8861111a1f6c194849b01a604fc0f186d88457150c01881f506f201dc4c5822a8a8700c40268fe90a7f011403740fb8a7e03f429f82f100620cf4705806f1b92011c07d89ff077d14fe01881fd099a0cf40fa853f0a860114037915f008e012419681db0b263d6c82c4593865a07d419e803103fa133429f8543008a01bc024804703b63ab48af82650e1e41620ecc1d90fc1150e03b822b85e2217c02d82e504c6221c17b825f0d76222441c822b0c2e1baa29fc03103fa133c19e835f00ea0044024804d0a860f0c1e285d505d225e4222853f22fa0fac8bd454386be01da19ec33d04920ac482e86a90a86092419e8ee120ba0d222a1ca9915722b7c5548a8f05fa1ca47348c0a8a7f0bdc219453d888e483219ec33d1dc2016c288450f80c61f32124c2f704910cf60a191bc858f137419e4249856e0b1c1248bc4858f0b1c770850f028614461968e5f00b1143e15b82c71dc2244428082f10a1e46f435d8a6a8a1f09847fd91bd214e2982280c32d1cbe036219ec63f04090b1e15b824900623a745e242af9b7e38b2124c2b7178e0b1c14382490c7a0cf415784a589c6171c76587b4855f0abc15b8af888bf3a4c8d8918d1bc9106681e918d1d250cf615b8bc705621062163c2b717590abe1578035056e2f1c124863d09c60ac41438501058e215c5c785a7067a02346ff8e2d018e098c266818909560bec7c98323117e1c7c2a1850e867b169c31e84e3050e0cf45d58b830f020bf41d486f50f061e7461b90b6867b0e945db42c78a020cf415782b7178e092431e84e305620a1c288845f094a11f416344a597022e142528b828a2300d41588e2d142a22642668ea10955140615b8bc3056e2eb414382b7178e09241d082af058e2edc252c5a70c7a138c2918a111c32127e3c3878f0a22170223ec63d09c614948ce87830753374c37f83a888bf2e5c5dd8b8908bb0bf44c744198b4e2e4a1d4c5a71dd90cf619e82af0a820efa19ec2af056e09242a08653178e18f41d48898855f0abc19e808f006a0adc71680c3018e13346db81b687db338c383439d806a2a1a19ec2b1055e096c04791b306220b1c01a82b7178e092431e8b8705fa38b40638879099a11f471942c7856e0ac45c942af8a820ee432982b7178e092431e88ac84b714fc93a84aa81f7457c01a82b700de0cb47168049008e076c8b884cd02f203ea124c2b7173d08162e38ecb0f6503ee1788e1501fa0ee460b817b065e0e7c8d788df04c903765368a9d15e6259c56140d983de21fc06c80dd1d0a) (q (ReplayFast.packedGroup 6 0x235202ec05d01f62aa202ec0bb007e03ec02e8adf24762a3a02ec0bb000e0174124803f020e03ec19e82b1056e0a1c036865301ba138c31e81710ff6071455f81b300cd05c60c4816d148503765628aed091a13940b8406d81f62b7c05d803f050e169c271863d00da1e742e3406d8176001c01f80fb067a092414386ff0e96302c17d82af00da293c29c8335157501b631e85a700da12943cf87851422294481e80d50872465452a40bb867a03ec56e405d807e03ec19e824906be01745798ab101762a5417e8c0b0e0a1ccc4b88ac281770cf407d805d15620d7c003824905620adc06e8189032205b452e405d81f602ec55984e3007e25241af8249050e0b9455289710e561cd4398872d0d8a1e3c02e40bb86be00fc07d8249050e02ec2d384e30c7a0f7c12d8117149d0cd606a844901062ada12dc28704920d7c05d803f0b4e18f41ef800701f6096c0c48195066a2afa1efc0290a790cd60b68a8d04de0e7455b425b81760d7c01f824912ce0712122c66d1b79071631e84e3007e001c07d833d04920ac4143923b151a096c36c416d806a1ad208bc0210322181a082c3b30aa1035621e903c807f0ac466680fb067a0924143803f199632e406a8cad09c6331c1d78104807f0ac465c8249056203ec06a833d050e00fc08b8cca81ab03546644117999a1694014853d0c7a32b201fc03f0562001c07d833d1996332406a88f1236a0e946618b1f07da330206ac371153100fe1588ccd04920cf472e8029000e0a1c1af89710e561cd4398874b0d8a1e3c01f810918a6464c7118df6807f0ac419e803f1995010e1f3801322e900fe12482b1199a0d7c07d838106f632b44b8872f0f0a1cc43c782870c7a01b42d18447074a330c8ac8cc0800f0cf412482870742001c1af803f022e397402180d5020b4704398878f0e5e1e142a840d585620b94143824901f6001c1af803f022e0cf472e8043195a0e848e087310f1e1cd4362872b0dfe1cb40b689e700bb169c036862f1f9219e437f896d0ba204fc4b381dd181605bc0b68085155e3f7c06a8169060a1b1c02e8492810b259c0ee86ff181605bc4b685a7020e00a40ae80d5060a14943bc803d0bc613d47ba403d807a021434c40d58ba20ca409f810700521c6438d87170e1a1ea40e2878d098a411c06a84f50b1e1484122857880870a1c1588249067a03ec08b803f000e0d7c0828cb312ce00a41d08e5d23821cac4f789ed1562041c37f8c0b03ba054c398878f0b4e01b47e48679047e1b340218d3a847f05bc32287bf0f6e1ef48cc803d038904161d0800706be0cf408b8e5d04924704398878f0e6a1b14395874b0dfe00fc07d82b1050e05b466c8a9d020a06543438cd7043e0ee461f838106f6495c1f783f512fa333a082c3a106be4704398878f0e6a1b1439586ff02da1a6c014833502ba37dc0828cd3199e08fc66b83df07c643f42f583e5250210c21f2c3ef07ea0d0c65f43e38b4616e44dd83e9085620aa1efc2050b4626ec1f58479105908fe1af8335020a18fc163823f08e1045e01f80fb067a09241588287022e0f7c72d8d1d158632f431f81950036181a1efc03f022e18ec271824901f60a1c68b819507be181c00d8ab887bf0ac465c423f8872168c1f5419d8c6a045208bcd171aae00fc1ef84dd033a027400380fb067a092415882b7050e0ee41c0837b07c62b0c65e801b020e169c08b8d6107ca318411f84fb024e14b428986bc87cb495c6e083ef05861d421f1c03f0c7a06741dc83df07420924158828707c60f9465c863d09ba117464443e5990e11f465b43e39c5a133425582fb1972352c29185a70a92302a1efc19d013a00fc1d080fb067a092415882871a36396c6b48d6d19760ee431e8d4f08ba32346038c5f047e1b620cec19d1a2e09240c88b3e8797405c605419d9a2e2cfc19e819d1ab509ae37f8c0a833b06746ac40838a46020c7378f432341067619e8e5b0742092407d8617007e18f461a8539000e0ac41e1838106f60f143688abb151a37d421e83f5079a0f2c38485b107ca0f9c2598d0b07c500fe6ae8d2d04920cf405d8e5b007e0e84003835f23821cd43588b570322018c055403f807e0cf472d82490562333408383a1050e35740b88d2c807f0cf472d80bb000e0d7c1d0803f0e56395c6ae403f8dfe001c07d837b070200d412480bb00360ac46668107050e00fc34c807b1b3e067471a8dc100ae0b0c136826b1cea168c17d8b6107be34c417e8c9c833b067400380fb06f60e0419e8e5b0562366c1dc81171b0631bc90a85232561045e1fa8e2d099e0f941f4847b0882045c4ec8f00807f1bfc05d803f18de001c07d837b04920ac46668107050e3704161826d1cea168c00380fb06f638d41c08d8d07bf0fd49758f0507c9067600380fb06f60e0419e8e5b017609241588ccd020e0d7c1d082871b6635c469f91c102e21cac6d8874b0772067401f8c7907a64bac7628da307de16ac1ef419d8742041c69f81711b620ee46c491c10e56006c34c8087194a087c6038c78817703ec56f4007800e02ec6ae40078176345c12486a9003616540ce84dd0176001c15882870c7a181c65c46d18786006c26e82870c7a0e8461a8cb919121b44380872106491b4660582fb1d251aa605d80fb1571144e04685128b2b02ec24fc33d1ab506766ac80bb8562) (ReplayFast.packedGroup 6 0x38e44268871024a04e209bcead00ee0cb409b82f88457043c19680c7035a0cbc8af807702860634756822b174a2ec41e382531326076c93682cf0f5a27c2115c32d018e2504018810f035a065e83d8b7a826f10ac4f840c7865a01dc08780c702860cbc8af818d1d5a065c3518136832f07442398f0320b2264c1e18fa3030e14dc1148310818f074403b814322be0cbc196819720b20f0c26685370a76372c063822905f2179c83687c4832f0cb41978077028606343518e39032e0be4115843109121104946422b83a205ec1bb843125262ba484181c584aa2daa0cbc2f5207609fc97488d6831b104c02d87a503660f143dc81970f9e206440f85270ca619f4410410f821e05c616a8946821f00bc19682f702e224847bb8609021e164a0b8c2b3000e0a1c01f802f06be01140308143021e3abc0cf87b917fa406c37685ff1382106c613412d825a3b7c022892082db067c8fb81a5014d055e2758007066104e618b8b9e824f078c7944117909a216442a87d5070a213a084c125173d03fe1c883d881f70aac1d9863d0455000617e829109ce190429283230e3e1c8c6e986e5046600040fb40dd8d12031206ac2bf000e0aea063c0071df502ee8948264815f01140a140a5800e3c32043d22d07224132042c8e30ff1020e2fd91d517e901b60038e8480bf17dc5e3405d9c6a4a0a01fc04b2102011475f403b85ea0832010c06d004237440038e8512a500860038e85168e01746478d1d000e37440368083010a32f43e48d711ac22ed40c480810042284c01f86bf00761aac05280ef1c1a017c5614085810601746478d1d000e0bf4424406d9ba23474003806c810737444118d1c80db3a1416c87f880c30cb44a0405d80822b0c6b68c07043e3182020c0070f9500fe6b081091d3500f603487ea803713a48104007807e01042d3803d0492017400d8007050e018403684e30c7a020c03d80850c0e06240b68c88810b18f427185a705fa14941d487830f3a152c2e0850d0add020e0428249007e00f4020806d0c7a138c0418a32810b00f4020806d0c7a018401f85a7000e03ec124828707be1fec91d818902da4212041c061007a00fc17d82fd055e3232036c04100ba00fc19e8249093e01b460587050e661ecc6ce406d80c200fc02085a7007a017419e8249050e0bec17e82af19420dc403d831b12cd018619e8061050e092401f805d007a010472d8d5b00da06440838ed302720dc48e3406d8b4e006c0838b5f168e0dc41638ed3067201ec0c6872b0c6e1efc1354061807a010431e833d1cb600fc07d8249050e018408b863d0b4e2d1477983de80c300f4020863d067a396c01f85a700ba0924143806100da01ec58b82fd0b2e0f2a03dc37107bd01b631e811680cf0eb4041404387ea010a030c0610492010401e863d007e06443fd805d000e0ac420c8c07043e2c3c0418c5680c300f4020833d1cb600fc124805d000e0adc14382e50c7a169c00d81070c0e171c1028b4302a61e743cf896512c61bfc3c2896d18160bfc0308b4101aa2cf429190b70ef2164417084f709f640e2030c74b0b4e464c7e78439207a2cf429190b70ef2164417084fb0e25010619e8da100820174003833d00c2450495d4061808200f402e8249007e041c00380fb067a0ac41438dff1cb64b94062818923fa01547698c9080ab0bf403187d68083357419e8e5b049200fc08380fb050e01040c492e51da501060338061008200d400380ff20463b341fe82f100a9019e01e824900ce06445ab406784920cf401f805d007a03bc07d80671cb62d5c07783b301561ac439a92e51cad019e00d8d6f169206445de8c91180e137a030c0fb06d60cf4131800706f625447f7917d01b101066ae824900ba0cf4020815d1b55010602e836f0492001c01f805d007a0a1c272801b020e3b4c19c8189032a06440ae872b1b4e2d6c6e9803502da327c0578a871b0900f66968249007e0a1c02e803d067a173c0208d170b4e006c08383b30f6a129409c872b0e6218cc37f878f12da302c7e4806113ce01b2030c37100c244ec8cc88fe80830cf4695403d867a010459b89ed13de00fc2d3824900ba006c083800701f60a1c68e85cf1a76413c10287b312ce43f433c872b0312055c0a985ed0dfe05b460585a9190a05bc11f803d08d6387429484f50b750106033818909c600fc2d3805d000e03ec1248287010a0d7c05d8b331a3600d40208ef5000e01ec2928b33006a092402e801b007e041c68a80871892142479580c501fe3b32042c03f0492017407d8287010a02ee4f390ff00d90216143824901f6001c01f805d00ce062404284e30b4e2ccc68d807b006a3bd4292824900ba006c01f81071a2a021c82b8c48810b0d94020407b966605b4640404189c6169c00d810713ce01b45998d1b008205b42928c8080db138c2d3801b0a7a25c487e86330c5e1cac042872c80832ccc6898035008213e436e86a500f6031a033c067045a01b468b4087810e38a2036c03f0492017419e82b112ce0dc43574067807e169c124805d00360a1c172806d1dba0ca44f3806680db092402e801b007e041c14381270d7a1bfc60582fb16660abc640406789c6169c00d810702ba1fec39489671dba04e4319862f0d7a1b0436183710a8a1bfc26487a31816174c7e4877d0bfa13f43d3870b0e2a))) (q (q (ReplayFast.packedGroup 6 0x46e448583a5142d070606e896b006a070c51a80b91462138c24b81c11302075c50f82af031206a40d1852b13ce18f43fd89cb023a00548a7808d142e26dc1d28dcc855f00d41258dfb0e561cdc124825b950e285a125c3a1074a285c07e846083af0f743a5879d1472279a0e0c0dd038225aa0e1ca35017228c427180dd12d6289c4fe83af229a1d9c398833b09da37ec00f89951302253c0e0c0fd0791037605c8a3514620374513863b049627f206eca35017228c40eb89fd0382287c0e18a2309c6027424b8499092a0ecc6fd82b10e561cc421e91b90d361bfc3c7891d22f2248c4e583f515c60a6c4b68fc9141a037447b41d7946a02e451881c1143e070c51184e30936260408989e70c7a0e2c50b91b907ce27f44e583f507660a5423e845f136d070e4fe83b3056e28aa0e0c9fd004a070a0dcc43d1205037617584230372070432d849901ba154c49983431f11070e1d9914a81bb126c24c8344817328d406e81d713fa13a41af896b22de285c05c83b704b6289a05cc0251456070c05c8a2283870d7c0129153143e13a48b78a17145600940e182af141a18b4021824b144d09ae2d692731d660fdc21f83c683af27f41358a3509d2075c06e896a856f126424a85f506da10943af83d084d709ac50b40b98932125405c42b192d6285c4fe84e903ad09ae06e8a3512d627f451582af0c5a092c51386470c92279c1db80250a66070c506826b0dca1cc491387b3132a253c2778b73009a0d6a157c53304b6289c1db856909de265401281c3141a09ac372922713cd09ae24c84950e9e1d841ee8a1f0086288c2fa836d0849096e12d824b892e12544b783b11695075e1d383890e76286a0e1c363241a386c1a040b986da02e490640dd8496075c0e18a3501ba09ac7f6849508ea229a125ca1713fa03744db838f0e7e1d9c3a787410dd228d40eb826b0c5a0f7450f82af144e3eec4f3898100521d2412542af892e12541d1846c84d7125c24a856707420eec1de89b7142e289c1c7873f0ece11b412dc63f13cd070e0eb80dd013a150451a8497092a09ac4fe825b0c5a070c0628d07074226dc5138a17071e1d8c236425b8ace0e844db8a17071e1cdc39584ed1bf626541e489808387197424b81b90386196c24a8eeb1db224d43cd87f483af075c125cee11329075e4fe80dd136e28d401581d70496285c1c787410dd21d244f3424b84c63fb41dd89c30189075e13184950fbe28ac04e81b9038603cc3598e4504c219740e184951082086412540dd9f3209842a0809d0d12037412d808d0a6a3b240eb826b89fe456c4a78035132a0894515425b8cba126c0dc81c30cb612543f8879b123503767cc8689013a150432e849b092e06e40e1865b04d603741dd8ddf04b61fbc3cd891884d709847cc40dd81ba3bac2b3425ba26618a434486591e16341a12bc02509ca40b2124c3a5070d06c60d885e884672fbc1d98bf8845b422c325422b8f72120c40841d9805a068c33941b5959206d41b68360836b06d41b48367158106d655a8d44824f01940f1876f0ee21b2435b8169037e049a01cc0450071065e0f491f71cd64a4406a418d84be20fa0a2d05d0289043e0878b0c828b030409ccd750237046c10a822318d5046e5be8bd4821f043c10a82231629043e584821d15f5030e0e789408183046c03b814306ee0d7c8af80c105e20bdc0038287021e0cbc19682e5018604e40a282651f3e17243dc91c71c724a1c93686a304322e947a68c58828b3bfc2d090c90ada38e41c9889710c21f6c41d86fb0f5504e660c807706be457c75683a1027237c477f85a10af62b2c7e39059244625044f887f9002e0fbc601833722461cac1ed869b1c4e2ffc580819116d104e61e28457074201dc1af915f00b609947cf8993028a128480d84152246076428b8c22818701dc0a1915f065e0cb40168661127e030c70581d102f605e40d183bf235e3a4c1328cb5137a097208dc11b01fa011413180c105ee001c08786bb031a1fe4076810f0182046c0c681390ff10636131804505ee1aec06c825f01fa17a40d983f30b06274c21a83fb2516471a09cc263008a030417b86bb0236097c06c8f7701c23dac1788fc7124203f40038287021e300c2ff91c724ee403446c923701a9046e060825f008a0cbc1788fc701fa098c17b8007050e043c1d084370d7642743fc8c030bfe03b658492df18110306060825f008a1f2c08780ed021e030402280d90f96097c02e83f3032d03b64d68c4c818f1ee440888d922fe159a060c32f00ee0ddc0a180c11f3e37c413240c1865a031c016893f00de073c0e880ed018e03043d2832d127e074403b8377065e046c17a8ae90861046e196893f00ee050c17c8d0b12560efc21d40c1865a031c49f81d1039e00b403780770286457c756867102721e940c68f6505f210ac0da8675023605ec06041b5805a01bc8af843b077e12c44b9418d8ce2073c01681432062103421882f504fa06d40bc89bd01830efc0604139865a031c09bc93f03a2073c016806f01db27fc4b940c780ee050c8af810f065e0cb40c680c7035a08ac338866d01da09442c28257062a076c09b87f905ea053c09c40ed845619b4338832d018e14ac08781ad065e457c03b8143031a03b40ed813705ea053c165831304ca1fe42bd81398272291c2184139a4da) (ReplayFast.packedGroup 6 0x31c2ac856117ce00ec71f40c781323fe475480c706d207fc03b40c785ea045a04cc20b018e099410581870d1624c412a84cd049a3a7c0e38623047e02645b2420b807609920c3c1870aca13bc5b280c78286031a0c3c26504aa0934345856109ae38fc31c8be7001e0044105832d0c9e29a40c3805284171a2c06f864e84130164894403b8a06141c487868b0946477c12f8ff9007608246fe84f3220508260ba8143140d045e0ba807680770824281868b0946187c01d850916ca0cb41bd8116807700ec78641178416094c10485030a0e243c3d2868b0946187c5e782030a820cc46f980a51abe26ac08b87a5055d045e0cd8aad0826233446890bb11a5031e1328bcf065a1a2c12a80a5018e14c429985591262230c5108ea912ea26ac43d8c1b24ee0eac08b40c784aa09341968f2b009e076c34580c70ac238fc26b83c717ce18e4903800f002229a40c3c479090a061a063c0a504aa0cb4795804f03b62f3c22580c70cd60b4451092071d5225d422b89ab10f6306c93b8117844a1f6444386bb10fa034c685905b1cc62212063d00d014a09545e7868b121e477c4b087af022e3aa410989ab001e25d4063887a822f0bd4178811710b50816685843083a71d34887418d8286098c2b389370681028e05187f881bf157c89480df058e30c206fc55f0ac21564894864901bb27ac0ba403b8eb63a7406a800d0f15000e0e98649000615642b089eb071205d41c48649000615642b089eb08fe074c32380450b0e0dec218834d068e177c29782430319000e1b680dd01be000c8448d07164d000e06f800319f645a401d40df8006182c0e982e103fd0376001860b19f6074c06e858703fd037677588f8800747cc06e838b16622cb426e80df03a60db43168b25051a2ca419e85a5173608140ff85eb085a16fc7ce84890f3a000c21c83e0840b1374022813114960a1c102428d8716037459280df03a60db4324828d225207fa146cb23166243bc89c826b1d762e6c58c828d0052006a1c5d12901890cf65988b23164a2ca415585a507bd037e3248e771c5d03760e9836d0c92037489c80df0679063e0228e3a81bf192406e9139013a074c775818f03d238bc02280df1cbe0dec88283fb121d037e717804501bd063e77581d3038103768f9836b071643bc1b686490c5a0a1c1c6826b01ba33ac6708cdd0b4a009429e40dd87160e3408f920b08260db422b9129211210b43fc80dd031e12a43b786c923fd0e3614385eb06da18b45cd8ca719d635e466e438b83a60db4919833da25207fc84441d38c8e156c7688555127a47b40e98eeb1721074e0e9855f04c602120e9c5550ab6191c49e91ed0b3a098c1b686490c5a0e2c1c68d07165a0e3c0e98b2904d60cf20e9c287166213742d281d315fa417459282051495074e1438b3103a62c921c7c36b071b0e2c2aa855b0c8e24f48f68ed124650e2e25d8cfb0aaa156c323893d23da3b443a6438990fe0db61af836d1dd611fc3248647211a441c1c487bb1fc6389425983fb0b5e24c42bf83cf0aca313c2778e0886db0db41c4ca3d19f50e1e1af88f886db0db48bb438584760dbe1268cb486db0d7c90485d921190dae83d813117350da6905856686cf238447288e70fce1a0c20b8bcc86cb146c6c8436395be309c1128d9e86c309f4969828086b72f0467e815b15b10476143811d1f8909be6958ccb19322f146d0826f1b010d4e71a8a76868b064419243438fe6229a1a0c0450a210cf675d80d4867700c4702806e866b07ac3ab432982622f1a191c5a7053643f218bc4bb03e618042d74313897210ba17fc1a3016e02c43e042eb85ca47ca170c04504350b5e89a890e858f39dc0e082bf8d2238ba15dc3d30886111482842b7808e012488e42b1875e3082157c88910be1c4444242a587ea113212dc1e70d02018c21082ef12b23e940b5865f037e06ec7c7421189460842125c41321b108fe16b8507042600443c54043808608fa124c0431bb1075e02186a68387010c36d41c182ea10da0dcc0f9079100ee209860b11f1005634682630b3a3b8400a81b90bae050c03b803b05ee07045e888ce838343fc8de880110a100ee131859d0d1a06e42eb85570aba44d42af8957065a09841078ea70076134c7788972837306e417b8263002a3b8422c84008373098c4ba859d0d1a070200ac59d0d1a098c00a897503720706503927d093a102a0dcc263002a403c2ce868d05ee06e200ac59d0d1a175c17b82630b3a1a342eb80151e0206e617a8998802b098c2ab855d226a24f43468f4b0b3a175c0a18639248a157c1dd83bd017a3d4405a8ef103720b24285842f07ea0d4c889801504f239ea0dccd73182d0476114906c81bb0a9444940b9854e385a021c9fd038628d405c8a3109c603744b584970382265401581d7143e010c19d872b0e6e092450b83b90371010e0eb8a1f074a285c21e870709aa3acc4c0894b0ed20d7c3738733008604741d28a170e0e13541d0901480870e9450b870709a20e8421e8e4b221603840218765144627fc4ee824b129d075e01583dd07360aa44f341c1838603744b580b9146228d424b80350382096c50f83dd03ae0e344c09143142d096e4a7801f09c6047412d833b0e561cdc124839d142d096e01a83a504b504760c481ab1302279c31e87fb139616d408e881b1376)) (q (ReplayFast.packedGroup 6 0x3969748da9135902be566839a8003069401980af2262207407c813d1f9a04cc88f81b9122e469400084b505ca219c6af8366815f04f425a81ab033e069405780e50162023c33b84530806378c1bf88f9159246ec56b40e5806602bc7e68007022604f425a819f034a47dc0b6860900a60dfc47c910e815f00cc48b813d096a06ac0cf81a5015e378c0728107252e113c168808f1d2619ac0b6837f21d2426c32b4107815e06940cf8de3000e04f425a81ab020e23e408591f700a6443a085c0b5011e1b5a083c0af01ca06940cf8de305e2001c09e84b50356050c1bf83951b820e92072c1a5033e378c09e80b1042e05b41bf40af834a00cc40e80e501f204f425a82f904960694019881d037219440008917035602bc90383692591039609e84b505f2092c0d2819f1bc600cc40e81b90ca2000448b81ab1f0a4b2414c82531c6a0dfc1b240af8532116c6c74001827a00cc0728d27015e0e540728263079200cc48b813d096a06ac0cf81a50312098489882f1145a3a9c2f8800106fe05b40478677080641c41d2400191f246f45728a7515c22a6c5488001155502be09480e504c60f240198917027a12d40cf81a5002a050c05788f9020e0984753910e820f23bc0a7904906a20732072c26301ca11640d2819f0066245c0728651103a07540858133020e060a085c263002a155c2ae83bb05f23dcc1e9826124a90396131819f034a17c40198917027a04a40e9810b028603940b680a720d20d5a072c4b5002a1d340d58033029214cc7fa80e51c25052622983930dad042e25a810b20961d32085c395050e06ac0a4816d011e0234229810a8293098c564814883a7098c0cf81a50be20f2409e84b5016a47dc029913103a505261bf888b237a187209ec149027a06ac6bd4149829203e40a480b101fa06ac301813d034a00cc4fc816d0972247a0a4c149079200cc48b819f034a17c41bd91a525f1052609e860303560694189413d806606ac1d1813d122e15ac04683f9011e41c40a48755073a0eac0a18395074d0e8e1ce803307463f341d483aba26210da1d4c19f07460694089842b0cee18241ce8a6e874b0d0c53b43a38066067c4ec81a50cee076c1ce83a3139e104421b8143074a44dc7f38264874f0d0c24743a58746473c20843a3833e27640d280a71d7e076c6e88f5704a638d21cec1ab0f490e6e52c900915d50c9631e8324852b18d4625429385262f1c5cf8295172d0a4e14992e719610a4e14988748727114c8384391852a11f21c7ce85000e480c742800704c625cc1308e2d094e0e24205438d817a039a186c30d098e48e21c5c5f7184d0d061a0821684b7145c12d40c38392030a0a3c1cf028d025629a8094848b198c12241458cd6051209ec1c90279025e6e58096871303f4705434b80220d2a083c263020d09ae8158fef0ca609ac21884110c9a13c44d1436d9f4205e42d9830e86d7145440143598d16231216dc60b17410ade1d28b8a828b1994232413d83aa04f2057cc1d008e012400784bc80df02bc037807704c6097c0a2895708663b3c02e8f11007642aa0a2c06f00ee097c7e3814480df0ddc03782db20ba0b040228ead056e1a44877899908010ade1bb806f05b6417416080451d5a05d474686950b3a480c4cc82b685b741741608e77008a3ab48af895702ea1a54130859d06623e5c0e381c906b20c5449e869d0bca3c4416d43599f8a0b047c0835886d3094c13242b7857a0daa037c045005e01bc15b897b007e3ab48b187c705090d663a387c4815f02bc0ddc21700ed06664d880d48147028c3f041678ede1db43648e4302ce06ec0cc406980d237721a6c52b022d0cf634591cd1eb21932194cf57014a102a17fc1b309b10b865e48da718523f646b142d585aa00ac0118b3e85ab39f460842d18b6e458c228418b8016003c32891a2813339dc04c415386b210ac1ae41078b0215fc843407b88723f82021c5a7004a0a6c3cb810700f625c44b383230e56062c33c81530dfe010c6054127883e049c80c42c7a0f60ca215dc1ed090206ba10bc0d9000e1f2c742850081b307bc197825f01b20b5416387a507aa0aec668826305c21aec26d82d105f20bfc10b42bb97720f4c15d83b92511085e83d8a6b16e2085c5bf42d181b20b5407084db04be0bc41688f56858f0b8416a84db01b2038412f88f9067a0b1c1a6433d85c223e416a84db01b2038412f833d05e20d361688b94867b098c35d84db05f2313435682c91ead0b8606c80e104be0bd416882d509b63d5a16ac50105c2140419e82f71242097c1978c4d05aa030428042d585ee0bd416a8802867b140417088f904c61aec0608d9085c3030425d42d19c6a30cc1eb41b784c62d7405882ff036e05ec2b388d911fa487a163c2f103de103c448841c855f146c42d88d30fca096c468428da2be423c3a6423fa4ca2822025c04b022d082e6948c010446337a0ffc2b7022d061e01b80071f99045e29f807481bb00c475b804b0c1d031e0ba82651cee026434580c70a6a14cc2ee8654818f39dc04c82650d1627ac4ab860b09de0dbc1328f9f06ee442204cc03b013213bc09c40998412031c04c8c30818f00ec74f82090396099454285590d16037204cc03b1d3e08240e58265150a156406f868b0c62449412e83c70c3e199a01dc2090d16099412a80990096) (ReplayFast.packedGroup 6 0x2961d08db71c7102861788198802b044c05282f7023222a43488065002a1f7405b883f0d0604544c881271f6a149c3b7877111361b2439c86b70f2a03d407881bf019a033c0b287f9014244bc090887f0d321464809872b0f6a0dd2093c5db024d02de2ed8115016e049e209860c816f03447da87710d6e251405b41198fba019400a81151152046441f86831e6a2bd47da41198fba22a434180a5050e019400a81150d22090c3fc88a315ea26440a08fb52256149c3b7876b0ee20b9c44d86c90e2a1adc432858902ca03d407882710cde048c09081bd019a033c0c888730c221a8434f8303060a1c0c378826d098e08c2052c065002a04543ee80a5114e04c483d88a90d0604641728e31114504665cd8119082e0bb447041199f6a1dbc3b886c90d6e3d3c0df806302c9029603288a70bb61f7400a869111521a0c052880905da049c409842b0c09029608c87dd11521a0c00a806500c60294172907b153e05aa052c7dd002a04c408c907b00c622a43418b9b014a0bb40db88ce823300540988851021222b200ac7dd1152044c8ae82e50076005408c84570ca622b208cc0630d06398c0df8f23082608fc456401591520054089806522620464316915d08ae041c1a1411980c61a0c0f18e711cc61dbc79a81bf01a61b2441f8851113630ec2c4905e8227019445340159152019443f8015125a1a4445381d3024d019608986911e06019205bd1bd01e901963ee88a9016e159c09991ab10fe019443f80770a322bba089d1f10232044c8d588128227044c4ea806506be36b44544119a0f2044e09880b7173e044c416880711d1044e42881090ff102de0f98eeb230241f473b82e505ea02143ee899120f62194078813f02c502960f384af12be15c204ac03b043501c64b98070807700ec089907d012a3fe405b81e50076044c7758119097610a4052908901d209941aa82f5227e0e12052c11903ca00ec05b809502263bac0628077014a0c5c132825505b9046601d81131dd6079404a80b7018a01dc8de86bb010a296a089c03b012a02dc2b387a503ca0edc03b80a510fe03a482b8f56812b079405b820500761a4c0f9826103362ee449881470dbe02540898eeb140247f4802818a822700ec34981f304c2066c08c811283370b245ee411380761e943498261177224c40f9819b0c8e44fc8568112833702540f280c5016e00ec1308e350d261e94074887b177224c405281f31ffa083c91f82f1133a306c4d9884a831718ac49e4095807612ec037818b012a0edc05b905701d221fa08cd1630262463c10640958f4a00ee05b81e500ee066c08c81e504ca0954129832d065e025405282e5237a2b6c35d82f705ea08a465a8d5f0076211a0cdc0b70335081603b818a8233079405b80770b3e02948de8f5702322f5c56b4119886e0bd42178261065a04620f8c491207617a20f4c0010261079601c8216836f46a40638a3682130c74084411583ba07943e94015a3e6005408a826505ea06dc1b7803a836f04540cdc1bb031702947ab4115822a282450380071d0a01dc8488653031218b4196818b236638e401e8add14a62ae415b8ace822b04548158685205e066c50486530c32069c3d791812122194c22b8a091fde104c1758395023e1a148178eeb0ca248848d991a51c72236c19f88c6822b282430d91f305ea44c413f80150ca626b419684850d0a40bc13288df022a46b413788a9109a212c28c8856802b005463981e8802b08b47aa8ed100ee00546dd8beb0b3a44b41968329090608ac47581b683d344842ad855505ad06de835855f10f5065e86085a0831f3c74163418d865a08a20b6c1eb066a000474a41438012003c1038f1a81d30d7c070807713550386174835f042e03a415f80e082171ee43518e3881d30d7c4d58217020203a4347833081d30d7c10b8e7701c30d7c21b82e88193135413d8240816f00e40a140b39d5e086a058c691227100168e087350d6206448d080051da5021e3a68ecf11d901ae017811700b325ec26d4039808a098c02c806b0072198c335816d016501ae022806b09de02da035c0450072086c043826300b24984855806b0ac614cc1bd80e101921d6c77083c101622d7424540e1808a0dec07082a520c503860358045077a11cc7848a6f0c41032602280b7807202ce12f90e4816301148ab81f11d71021e01c91a880d7098c2b38059a25200e601c8209008a1444058808700b202940f78263201a063c070838104be42e4323837b0166487c12380b7091246ac2b6841305ca150408588e711c201ac42d40b7a3164ab420040b384c63fb40648475040902c601c8209008a144447e9207243e477c7f6408786820eec01c82092166487a02cc263008a00e402c900d0d123d140f480a524620d041048001016e02c40db8fed01f203a47a489b1032e100202cc04521e100e602282630ace00e44cd80588073098c2b38039077a0d0201cc04506f600e4052825f06a500e614c82630ace029422b818d0072498434481ef06820eec02c80f90b3603a405980868533115c3d2846284232914111822114b5074e1728988839b0e842b387b883730de4037837a835f004c00581ef008a0b7a0d2caf115fd05b62778f40829320c444b413d915204ce4568547111d044e95f8210821702944d6410783d605ec7a38001035d)))) (q (q (q (ReplayFast.packedGroup 6 0x16347af8ddb01f72e1c64d80fb1905061e77280cd0dca131c3a9415d805e045a039c07301d1007e5a9801f02ba2d3c2fa8b5682bb05740ff8dd1030d07fe654801e830f2be40ae818714a6056c59381ff163e3424588821f16a507fe00d8b57003e17ac529815b164e057400382f9058600a44b687050e663bcc906418784023e6c00f4161805e07fa0aec01f02ba32a20afc4231f6105760af803b160a006c0dd8b3506be01145ab925b12961ee46348af8803f007c0ae8b4f01822d4c00f8b2704462c1406e821d1621007e00f815fa27a2c1200fc01b14a6007c5ab820500762d545a98ef302be2be40c38b4d0b4a083c7ce415f80360c8c58f821f1a122c420aecb5702ba2c9c0af816115f2294c01f8b11043a2d4a0aec01b08260844529815d13ba2be439a86e90432374458242198036007c01d8b551dca2cd2108c01b03762cd41af85cb22022c12107c63d166908060608b2683db055c2b34147828e24a40ed415782ae01bc10081ed01d108060f6837b0076098c5b2838f040a08049019088840b08145a94201807607b4205837b16ca3c3427781fd0012167c2ce855717ce086c73b82611ff60bcc21b41ed82ae01bc95c832882af055c82e809482af055c01d81ed0582098c7fb41ed80760b6a0bac26324063aba0abc263007630c2081c9832445033631e80cc81f3006c6128c01184e24bc6ea829c81c700943c440d99c6a04e2053d285173d01d624491df0921014602889c704be38d403a81d103aa03e40d884eb1ead0146028920300ea01444e3826504a644dc275910880a301444e38dd100ea029c75e8264814f0cbc01d8261014e44c43288df125e5029e01d843107ea33bc27885a1218a245c2be407580a207ac03a8001033e457405381da80eb07ac02889c702060364348868b0d2a0cbc05381db0c6a24040bb807516ea47da03ac4eb039a038c03a817524c2283c15740e3878a3a34100889881b307ac1f8815701b244c4071803b05ea18043288bd9052a076c480817b078a4a246af87fc81c7457406cc98903d6014401d80a71bd2076c480817702f610dc218834f0f720f148fb89050b7a366a053c3fd086101464e381ed0d2e0e7402883f11cee1e9491a8a01224e00ec0d08901014e2f641fe82cf05a60bc417a85770ca20994944823b042101460ea81d103da1a5c0ab89c71cee000402880d9124e460c7988eb90362103c76282f90a0a336a028d2351cee000401d869714020144107826501c603ac93f8399042338e42e4420f9cee00ec34b8051041e45144dc85a0841f109c2bb407586be01d473b843680eb0d7c10d802f00ea013407441078abe031e01c803b018d011e1e6839e801f045c0248047001e06ec0228eaf223a0a343a681070ce249344da420d837601144a3420995ba47d4554420794ce2f0c1138b9a840b2c9c1138a5283e7139c0fb41e59e0e36720e9cc97043230e20dfcc97044a2a3a0d7c265047a1bbc0d741979552089c6944195a2224434541821d15b501ee164832d065e2f72013c695032d006e00d8c11004e32246ac807b044a088c80d8ab919da09347e39173007e030417a82f105920de44d9851a80f7006c6088d5900f6089455c407b80f6006c34a85a120fe406a03dcd590036304401d822319d9012e01c8174804f006c60880271ab600ec025402780363044013804b99da088c6ac402780f62ae402580270002062a025cd170096006c6088b3f05aa35dc6e986e11dca357203dc01b182208946ac406784c622a2013cd59004e2ae400d82251821009e5d680670096006c608802709ce345c15381f70dc2374c6bb8b3f0a4a08bc121807a8103013408b407b8036030480d926f09e5019e00d8c11175a009c02584e719da0a840fb86e11ba635dc7448b3f1a96345c07e8bad00ce06240ca86f508c1019e00d8c11175a009c15088f503ed012e00d8c1109ce0bec03d81bf0096019c6a987c900360b02033c01b182235745d687690dca1e3c67682a30101012e0338b3f006606fc676801b1822088410a8ab9009631620dfc07b00ce2cfc3b98bad1aba01ec17d81bf1aa61f241788fdc837f006c60887690dca1e3c51c8d1680f732e417e8d1680cf357417d801b1822019c5d681bf1972044403d82b30506134c2678d170a820aa431e885d065e256a03dc1bf1972006c6088023013a1494273854113f633b415181f71cda1b8437286e30e6e1e3c3c290031aae345c180863d216e15d40e990fb00f6354a0e9c5ef0be617dc12441bf803630446f38d1680f746e486e8d4b1c7201ea040cb990b89019e00d8c111a2e1da43728723055a18f41a2402181021bcc4f0401b9ab2006c67680211572087406e8c58808745741c44021803633b41138d58803700ec0038dd11ab63a140fc81fb175a357459f800b001a13342678d1705fe019c29c8ca71a96354c4dd89d68033006401d8a2f004236745e28da11016087c6368d0919960a6c00d8042837b33ec6c8821d18cd06de01d8b648337084455141998c16438c5f1885a831700bc8b1811682cb3aec15c41639552299c6538a52803b00740fb414184a2277a09fc13f02822f1c1548a5e82830a9c1558a7c827f2e7c60682ad14e104ce1198afc824f003c005811682330a1c746411594ea2b945ed8a5682270b6468e40cd89ce3f6a05bcf6d15b9) (ReplayFast.packedGroup 6 0x2d920adc03b043600ec0ad905d0331056e0c981b7050209f40ab803b0006056c93041b78076046c10d41938206055c8e9804a82b7037c4b041038076086c02ec03b00de05ca001c1bf00de031c0f6803b020607b40db875b003e00ec00191f302b61fe448881932495000e01d800305d601740ad41bf837e07b20e0cb2b051e2d620dfc1bf003e00ec30591f321c6028e0518896837f00ec081d1f30189031e0ab856702ae031a02fc05f1735034619580d103850246127809113fe040a0dec8c31cb101a66b38c8b18261dd45d74019803201a2032c01900c9005600c80148167006405940a38032028a0d8c019257906be00c85c88187006406141ad803207620cbc0190381021600c808480c3006403041958032143a0c1c019079105d600c828482e70064618416380323fda0adc0192111052e00c8f00829300647bd4147803225d201ec019007904de00c897282370064756410b803245c205fc019017d040600c8f1281fb00648de40fb8032403a077c0192189031600c80c481cb006413240e380321fa2070c0190fb9036600c87e281af00643ef40cd80321f8205dc0190fb102e6217821a816f36e44c4407797f608946874045808a01da053c24d17720bc4196832f04b230cc0a340a591f2212c4378885111205cc44140818712086a039c131014d019e01d91088073118c2458a768033019c01c800703f61334022806d1e12007c6e8803b0036397413180ef04be085c2f481af06be058c00c80fb0766038a033c039008a01cc7ab405d9222329c87f4039808a2d94131825f0176019c01c805d04c6159c04082ef23520522033c05d22d6035c265825f232246a4332814b11d900e602e80450072056c103805d0072019c8b580a5044e367a052c28900ba006c177822705ce0ffc6644039808a00e41d08add032a301c54780a522d62aa456f83911531029601c804515ba1494033801b1cba0e8453391c10e5e1e145548e6f15bd00e61319129007213bc033805d008a38b478690331e1206c456a87ed032d019e033805d06be0384022837303de097c72f8e351d0a02948d48432814b1894052406786be01740708067137e0d54052c0b111d9019e033804500ba132c06b891102b63662040c045016d017602281952352080c67f8c43008a098c12f92110d7501160228217235239dc89480a5010202e402e825f01b101767cf805d027102e602280310a86375c338917c814b0204022810104be3f1c09c854303c245f40e786711a6e10dc0de40818102019c12f8fc7014a14644768cfe814b011407e810104c604e482e81e10baa254408588f31b3902060228067137e03a4444851705de33fa039c25f2422085a038c007105d015607e8070805700b4040402780a603da012c1e91359008e0398025004e01cc61181571b3a163469480230c82006c1d7802b097d008e0ab86950b42009c694832d00e6098c6cb802315b601541c182f124923d5a02ac02700e6308c1548d9e804b006c0138c2316ca0154012402384c604dc0114055805a0292013c055004e02e2052c07302ae1a542d081c5027203046da9155022d009e00d8055005603940668027014a055c2c686950b4207140e98525093a0e842a640e5804e039400d8055014a01cc2c6802b044a06fc1b18ad90a4a1dfa072ccd100e6036c0668055014a055c270858d135a07cc37386e30e661e1400d8337101a0e84072801b11f6252c6c140cd804e046c074835f014a454484285250199046e074835f00aa454497282a921fd033602a801b005602942c692e5019a43fa013c15702360234013411b80aa02e6012801a80ab01cc0ab8055003e02e48d3801a8173006c0398c0102ae01540118a73014a13842c683711cae1cbc3c28e0f184d0156039805516da02e40ba807300aa2db45b280b98002043202ac0730172046c0c1805514e5060e1318e0b0352068c6f1411b840a01cc5f886610235039634a8ec680ab055c039821f17aa060c03981572116098c2c090a500f62f845f2831100aa300205cc073184202e405280730b1a006c613811f00520c340728fc4817301cc05c8a7306e2006a05cc0e906be4542052c07302ae02946124073871e01ca052c01b004a055c05286611e0d02960ab922a804b0094011807306c50096039802304c2007c052802501d102960ab81e50766496c7b140259c6a3d5a011c02500e6055c131858d003e1a54196915f1be2009c0528c231b3a325c69480230a4a02e417f8bc3054e329c71081ad07421a8c42b40b984c602e2052c02504c6029405cc07701823fda052c15700e6138401286950b4207142bd826322be009c03b835f1be20cb400f921300362ff45bd81910ff20ce491181ad0e6a432405286b10dd202e45ef4025804a0d7c6da402580e6055c00f80250036469c77482231a810096039801f02ae163400d802520020cdc39a86e903fe08046128bf10a9a130c1c5851c84030a7c89141ff984633fc8fd820a80e709840ab82630b1a007c0ff8201041e006c72e83b300e6095c39787851c220cec06e8c9718fa087461c407384c60d7c039420f83fe08160ab916704c239dc10d8aa7086d08060ff81571a02367434a85a10402071410e8c6c8403055c46441ff82ae007c00381ff008237440fd801915b907fe6e8801f00360ecc012800704c2)) (q (ReplayFast.packedGroup 6 0x414c0b680c10166153c06e40f193fe097420489c881bb05f47d0866d0cd63cec1b680dd04ba37043e840dd850e03ac0738e3d002e0e1c07c40c390a201b400089ac81831a4406082f7018607ac06e92651f41037608181e91d0a2144957824f0239030e06082f703d23a140a582f710a21a441b540c18d22262404040958c3e1a2c00f80090c99020e1978083065a04342098009026e052c04e8197020602ac04a8e7308ae03840318613114d02ae8298629030a4abc12783c70bc234e40ed409585ca1fe40ee819708c6038404a885105e2026433d80ab117221a403181a48157065c03186128133065c460825b117502560cb81250212025473888ba812f09c44284083818a0e843fc809d004612ec2098e7705ca01b40418287231e0e2404b915710ce03840ee806302d21b2c35b80f0812f05ec07e8ac10bfe29e2049c01f031d023e0bc839d0575021618e8d288107007c011818e80ff151c56e40218042048425640219ce21db472181e70042048c589407d80de011201fc03f1541017e5508059807e011200cc019063a065201ec03d008a065c6cc887a806300c4022401fa0fa3bac0628085003d0106018803f138a00c403780590106010202cc03f00de265c01f8f5d00de010630580310582216a01fc01b00820d7c7d887350dd200fc5cd8a4d19bd01060378031008200ac57e40418062006c01f8b9b00de041c5fc823319f62634020802980520d7c27283390e6a1ac402d8181015601fc03e815902aa075c35980f480832e6c0c88bec807f01bc00d8031020e0d7c017805f09ca045c01f804106661cc4397878f0f0a023c5fd805915fa04145f6403f811e0d7c00d8fb10e6a1ba402f8ee300d600fa047c28702e100fe01f8031021d017e1af801b00de041c0188bf91f621cd4374872b0d3600bc67d8d11007e045c623804d19ea017c48a8e271a0a0fbc0b2405f805e045c6748135244e2cba020c01b020204ca018c031008201bc047818b0712017c0e08ca7148100c6020803103fa133406e81270236045c08180e702ea01240f5921a811f01bc020860b1155017e5cd8bc700be17e45e5406f802a01bc060808f07420ddc04c80970a3e133c06183c3078a024c08d903f086249a41f788ed1d01030e04b80dd012e147c26680310186023c04c80c10206046c1c480e703d606740ba40978182025c09c409980de01ac0b083c4812f01bc0478661078a0f0c08180c104060ddc7cf8015012e1a5c93484b6812f023c093806f13260f141e180c106ee128473b92688127030473b408f8182023c001c68b23e639dc001408f893a0ddc0818f9f011e066400a817e811f127473b816103e1004e04c81eb0d1648c405c902b1fde0e5c04b92890696002c009808f01264bbc90b8651068e487445240df8076037a080c92f02020ac20d2c5170eb1019628c81968047008c032413d804604f20ccc0230399065e01188a88327008c5bb417f804606ba0bdc0230d7505de011883081a300ec231848b1b4e0b846998bc915c2369431e80070556034207cc0f91e9a006a0a7c291199904ee53d863d025b2bfc54581a481433f0c050412b8f160bc434e40e5837a0972071cf611551034603180e2805700ac1bc405780460394447862505e2015c7008009029e0dec71a8253003623245b283b3075e0ad400f835b13fe031202bc2f11c021894004814f0bce4a3433081c521ba1ee48ef80d0809f0bc470082730c4a053c2f381eb0256013c0ed817702f6015c949908e81cb0bc44ab843702e50346248903b03d6076c12980e4819f006c56d804501ba0d7c955409f973e04b4554402188d239c43b687a11c861dac38a87770cfa0c9c8f48a0302de3fc430a871d013e190c2d3813b01a2075c067802082cf09dc028c05106f50056011801482af02646f441038046039206fce77001102e604c9090816712ec00440999dd60022008c01104d502560ee81668007000c9294067835206b202ed2e512220aac87f404b8f321662004c00900ce01740ab842b0095017643f8067002201742e1841302ae150445388a90a3243ca033c05d007602cc0ad803b012a4174160405d82b644c4033810300b9019e0ab803b032e086a008c03b1d3e072c001868b0ac2037c00492d5230e0042004c15b0012055c04c8a2909de42a485585630a66019c0728ddf1ca9019e0dc800920ba10bc04a400982fe10c48988193021a00ec05c809902fe10c40ab8a07001244c424590ef0006458c237806706ee06c488140678d2249f4033417f8172041e01d860b0207055c02540b9885e02e445a805d00763f4c2c540b982ae005204cc003020e026421881028133000c2b08559007649ea008c15700760262004c00302ae00ec07280091e0a0262004c03b0012017405c400982ae42ac072817f00063c140cc90270cb2055c0728f05215601bc0ab80e500760f040dc86671a9a0d74004801102ea04da0ccc157215614cc2b19027037213bc0378ec500cd05fe0cc800d1d3a000c23c815724c206640bf8ea31d7600ec15e815a8333000c23c8157215606640db805d01ca3c1481341b7812a0666001847902ae49841f483b7007610c45038455038e1a44198419380760b020bfc003076e3c5c23c8157215600ec0068013002205fc94a84ef0cd6056c7d589f482b7056c01d806f1e1a) (ReplayFast.packedGroup 6 0xa1c014803f03ea306491786e50e4635bc601832500a100fe0fa8b791766316c5b380510bea18f47e587688053006c143804506be3d3200dc01b10a200a40b890e6806f01f40228309060e0f1c0ed80a904a203bc1a6402982e200a4022807d020e00b468f4029973e214401b8189005a07d41568851008a01f40838b39134e2e9c4f98028806f41ec02d809e805b00dc02d8045007e01bc1af802d0712127403086610346013c05c82f7050e0e8425d803b03ea448c02a8bb3182a1904028d2a31ad9013e428806b008707d44d64037808a085411182e500de19846388e7700860b94043402186360082008c34700f2015a001ccd1002200dc1728015080e23b473b8161007a000c2488a6f009d00de03b8067002200dc03b80c700fe3fbc815816100a201d203fc0c702c2065c02a80e1111e018c03f4037807a0bdc03b8011018e35044474011812239dc0448161006e122c00a84070d163a7c0e4801101c223b40474011807a00547008ecf056a004201bc09102c22d9408180771e0a02548298479012202240b0811f006e45ac0fe84cb22c602340a9837a811b39dc20984311c0223b40464095812239dc004808902c200f411c9109006e45ac04a848b231a2d84097409588de0cf2048c07700ce0224197803d05ee11bc01d80770862024423c864d0c36040c897839f0785024601e808905ee0b940b08413023e122c94b808d832e038402a867b00c62aa40b585cc8113059c03b404fa2623b3c7d78509009d01de0448077085e02c421b408980ee10dc17b803c80ef39dc032801f1116058401d80fd0411011e09d8a7e807b01dc19780890262194403b8dd103d200ec01e806f10a2357c08882cd078a0f0c1bd808d034e068423d8dcb0596011c0ed4089802a223c03b803b03d238e4098807703d200ec01e8013011101de09891f3007a024478e806f09d63a3403b8aa0811f018c550403d807a023c048d15d0261023e01e86010c0604c43288dd10376214407e895715522004046c7ff0e7900f621b801f02b600043d28131090200f4044cf1d22810196044835f008a019456d408b86be0194022806901130d7c07e4083a1ce242203cc0ff0e8d01a647c883280cf10b421381971156228c8f780e080ab026406c40539cda3232025c3b5044a02ba010c16f0cf611a4369802080730cbc0c64035802e254a019c2bd05162142013c11d01422142000c00103d221440c1802702222f8a013c75500030434000915d0252040c0cf839d000207ac01980e700d6076c10d8cf1086d005e00b8025021a00cc0f5800122ba02dc1ce81ab0862040c08889691352039c046856b0c6900960128e2d006a3a142658271004e04dc1a4810b017e084c18a80890cda09740814027804a3a1406a827500da39dc1388e2d099e133401a8017066a44c44c4866302063e4411a89ff029a10c2012c01700720d7c03780db009607ac0bc8e090076014c02a808f08ee03ec0a38627004a0a1c13881510c6a009c07c40559c12015417b8025804a214202ac0530862005a029ce0900960cd40bc8039002e109c215805510a20be4836806904f2040c1c6805280ab005c01c84271c1200ec025833503d6040c029912f017a02d42b58635012205f407340538206025400b80fb028e014c243404b809639dc0118083002d012e08181370296005c0258e0900a70cb419780aa8097005c01c806f012a118c24590648073040c00b803903d605e419a804b00a616240758f9f1bbe45244ff814524d60ff42174053812a00e419a804b03da019c22b897700aa008c0294055813a065c7ab825504a623ac07e80bb0c262212025c01700ce07ac05e80b5011e10bc2b58ebd0c6900e606280551e0a012c6ef83b90f4a03141d08017007202547ab8b651b82393c13891a5018241b407e80ce80ab005c0258bcf00723d5a025cf9f013a02540cb87f901d2222c05d887d03be15cc6e180d3110a03cc01186b90096222201cc06f00a9005e03c8017030a05e404a808b143a12ec085803880f3005c0bc8079026e03da03cc095002e05e404581c7039e052408581d1020601e4336830b04ba026c1eb80c31b81026e00b81d102f2071c0e78149018a022c50e810b0436025403c866d0616040c12e809b0cd612ec1d080b31dae030e1388400818321440cb87f908c60a5c18e8517118102ce5e7906d1a6e06d46aa409b85ee100203cc017030a022c03c810303a205e409b8a1d043603942c489bd018a02cc8fc83be80f3005c0bc808b143a0cbc10d4017802e086c03c81eb1bc501e6040801780f2009c00b81cb03aa05241c480c509760e84060809520a6030a03cc06d002e026c03c8773061d026e060806910a2427c1788017026e052c081832d03b6054404d9053062a19ac336825d1b821b3a04dc017029604dc060806910a20bc419681db02a20cbc08180d5018a12ec1d08389012a1bf49578141046e026c20283d70f86030e81a80d080d30a1c83682f905962fda00bc0170185009e1278102802f07ac6f18017004e001c7ab4053827a05ec07e8aee802f00040b681eb018202cc17d91fd1f423cec336810300da030c178817d1bc6037400b825d00a609140784017850e090c0c480eb01ce38f400b80bd02fe30640348d19157a0c7c07e919f0e4903760f580c305e23e84331806d0206))) (q (q (ReplayFast.packedGroup 5 0x133c0068283239a042402a40138526004c9668ccd0556099c10f8a6280272aa410f82c518a9003e007895d0005003e00280030017000453f8083027e04b410f82ab16c500160018287070200f4196800520da0a4c51282cf05ea4844143825303b607e40cb87f90016003428b835902122302003c03d20da001603d825304aa00e2001c851000a01f417b800700060014428807d00e100160008851000e040c196832f05ee005c08d8005005e05740738049009a062c13b8157133e003c6168c05185e18f402a4005802e06ec015801b002e06ec032800110a2001c60c82f700260e841719035182630145b78005160d004e00085e90366214400384bb2076004c581888e803721440038103002e049c50e82e505ee0bc4032805b037630645c6801b097600041d09213032e1fe407080ed180607741ed8517066e22e4395819322561a6c4588e27225e011a00dc00705ee049c50e805b0002065c3fc80ed0a2e033405188971616119c0bb801f1171005e42882f700ca0bc41c0803e800700040bd80fd14f1000606f80030036086c0008287000600740fa803d0515000600b88510006006c0fa9109020608e412180010059005e001801d03ea00ca001c01700060a1c01e804280072144032801d01aa005c0818243000600040258028802f005c17b804e802f0144197832d020607d41298255004a000400b8026804b00940228103049a0194121801d003607d442882f11b8200a41be80fd02f6217c444811515de2b044e88a5b152609a40af4051803607d47ab404b8036012a014c287003628140fa8c1903ee448c3708c5d1ba6029c014404f90a2011401240478e86228201fc19702f602ec44480fd10be19fc0f190990eb100b600d81f5033600fc0168aa0808b0074154814e807f006c1118221152639b4577402d803607d40cd82251a1a39b463f401d8206006c022801d10a20cbc012802d007e35cc12a8be8807f439c428402d803a214401282a9008a006c0fa82c90259009600d80e2803b07d4022803b1832040c121801b050e0acc00e86e11ba60cb419782f100ca00fc053825304aa009c0128f4d0053006c01682250051011600d81f516c900fe00d81f51832007437287230f1e036c53f8a7b008e04b419082fb1fba3d340c384c118a62ea2016ca4f1586278454640299ada014c5a2401b8036011403e81628037006c143804500fa041c08d802d03ea484c01482c101aa306419782f1065a00fc0e280a7020648bc7e1812b04861b943718a1905f6065c39187f90226013c190863d0a8e31440568c90809f2ccc7368c80807f07d40148bb3005a01f402281070036) (ReplayFast.packedGroup 4 0x160078011002a038404580310026065c2098fb50ee21adc34180631e9e096c5508527019623b44508005001a10c2009c0fd1aa22222008c07d16c9003e06b806300fa2a8417382ef10d2255c45c400780622bd4003400d80222142005c1430205000600080ec800b16240814003800a06ec0058003050e0dcc01e805c80170014005801f002a03f40bd806880170034002800b00060a1c44584eb01fa00d4554831910dd0036002832f00060a1c172800d003e00543fc817b239a2b1c052400d800a000c172888b001a008c17a800f0826004c0cb867b050e0c7400c880f20ce2052009c003050e0014039400f801a008c002888b065e03f430286690c390036002888b00061fe40bd80848017000400280fd14e5001e0008c1e800b000c0028287041a001c197811b00de00c44d3906d06d6002c69083610976092a003c0050712000c1438005041a00c4003400b8236049c197832d00620a1c836836b059a0be4165803705061a7412880c8800f00043fc80ed002a498c0cb4005801600140018287070200f4003806d065a435c4a98013255a133c0fd400b80060e040038d09050e00f497440078702000c0058003050e001c1c0400b850e00f40054005802a000c0028287070200f40078013001a000c1438092801b0a1c0fd81f90ff2)) (q (ReplayFast.packedGroup 2 0x39dc070800900060054000811900c6017a000c001000b00ec00140019cee065c002821b0062001c00a91f301021fe40c592630001001e002800d043605cc003805501c2065c02c88ed012e096c43b80210ff22624332800b02ba0102003c21b02e61a444a28006801b001410d805905ce0bbc43491d31171) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26410 : (runProg 6 (evenMask 217) (s26410,get4 s26410 0) p26410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5087 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z915 u81 81) u86 86),(R Z6548 u98 98),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2229,(R (R (R Z7241 u40 40) u94 94) u104 104),Z2229,Z2229⟩,Z3107⟩,⟨⟨(R u1 Z200 1),(R (R Z5376 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u81 81),(R Z6769 u98 98),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2389,(R (R Z7434 u94 94) u98 98),Z2389,Z2389⟩,(R u63 Z3270 63)⟩,⟨⟨(R u88 Z396 88),(R (R Z5796 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1456,Z6908,Z1456,Z1456⟩,⟨(R u113 Z2632 113),(R (R Z7671 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨(R u79 Z658 79),(R (R Z6143 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z7069,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R (R Z7801 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5164,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z984 20),(R (R Z6632 u40 40) u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u12 Z2261 12),(R (R Z7274 u40 40) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u127 Z3162 127)⟩,⟨⟨Z258,(R (R Z5395 u22 22) u86 86),Z258,Z258⟩,⟨Z1302,(R (R Z6822 u40 40) u104 104),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7486 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3323⟩,⟨⟨(R u12 Z460 12),(R (R Z5841 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6969,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2701 49),(R (R Z7702 u94 94) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3601⟩,⟨⟨Z704,(R Z6256 u98 98),Z704,Z704⟩,⟨Z1924,(R Z7123 u94 94),Z1924,Z1924⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7832 u40 40) u104 104) u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5323 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),(R Z6700 u122 122),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2328,(R Z7333 u98 98),Z2328,Z2328⟩,Z3197⟩,⟨⟨Z295,(R (R Z5417 u22 22) u86 86),Z295,Z295⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z6845 u98 98) u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u49 Z2511 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5964,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1786 u33 33),(R Z6995 u98 98),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2753,(R (R (R Z7734 u40 40) u98 98) u104 104),Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u15 Z737 15),(R Z6348 u122 122),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z7154 u40 40) u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z2987,Z3880⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5343 u22 22) u86 86),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6732,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2357,(R Z7360 u98 98),Z2357,Z2357⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5566 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1392 u95 95),Z6874,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2545 49),(R Z7637 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u12 Z585 12),(R Z6060 u94 94),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1820,(R (R Z7035 u116 116) u122 122),Z1820,Z1820⟩,⟨Z2796,(R Z7757 u98 98),Z2796,Z2796⟩,Z3729⟩,⟨⟨(R u15 Z762 15),(R Z6500 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z7195 u40 40) u104 104),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u127 Z3057 127),(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5108 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R (R Z6568 u98 98) u122 122),Z961,Z961⟩,⟨Z2236,(R (R Z7245 u94 94) u116 116),Z2236,Z2236⟩,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z221 65),(R (R Z5380 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,Z6777,Z1289,Z1289⟩,⟨(R Z2396 u106 106),(R (R (R Z7446 u40 40) u98 98) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5800 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z6914 u116 116),Z1491,Z1491⟩,⟨(R u113 Z2636 113),Z7683,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3569⟩,⟨⟨Z671,Z6172,Z671,Z671⟩,⟨(R Z1893 u33 33),(R Z7079 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u127 Z2852 127),(R Z7817 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5175 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z6640 u40 40) u104 104),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2274,Z7283,Z2274,Z2274⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1306,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1306,Z1306⟩,⟨(R Z2476 u40 40),(R (R Z7571 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3372⟩,⟨⟨Z491,(R (R Z5846 u42 42) u106 106),Z491,Z491⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6976,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2713 49),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3620⟩,⟨⟨Z712,Z6276,Z712,Z712⟩,⟨Z1932,(R (R Z7127 u94 94) u122 122),Z1932,Z1932⟩,⟨(R u49 Z2930 49),(R (R Z7847 u116 116) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5328 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),Z6718,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,(R (R Z7343 u94 94) u98 98),Z2340,Z2340⟩,Z3217⟩,⟨⟨(R Z299 u86 86),(R (R Z5514 u42 42) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1369,Z6851,Z1369,Z1369⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3434⟩,⟨⟨(R u79 Z551 79),(R Z5987 u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,(R (R Z7000 u98 98) u122 122),Z1797,Z1797⟩,⟨Z2774,(R (R Z7740 u98 98) u122 122),Z2774,Z2774⟩,Z3686⟩,⟨⟨(R u79 Z743 79),Z6416,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2002 u40 40),Z7163,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2991 u42 42),Z3885⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5348 u22 22) u86 86),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1236,Z6744,Z1236,Z1236⟩,⟨Z2364,(R (R Z7379 u40 40) u104 104),Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5571 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1403 20),(R Z6878 u116 116),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2549 49),(R Z7641 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨(R u12 Z590 12),Z6068,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1827,Z7044,Z1827,Z1827⟩,⟨(R Z2804 u86 86),(R (R Z7763 u98 98) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3756⟩,⟨⟨(R u79 Z786 79),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7224 u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3068,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5120 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z6584,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2241,(R (R (R Z7250 u40 40) u98 98) u104 104),Z2241,Z2241⟩,Z3124⟩,⟨⟨(R u65 Z232 65),(R (R Z5384 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,Z6788,Z1293,Z1293⟩,⟨(R Z2400 u106 106),(R (R Z7452 u98 98) u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u65 Z440 65),Z5813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6925 u40 40) u104 104),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u20 Z2656 20),(R Z7687 u122 122),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3578⟩,⟨⟨Z688,(R Z6196 u98 98),Z688,Z688⟩,⟨Z1899,Z7099,Z1899,Z1899⟩,⟨Z2870,(R (R (R Z7824 u40 40) u104 104) u116 116),Z2870,Z2870⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5186,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z6647 u40 40) u104 104),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7287 u116 116),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3185⟩,⟨⟨Z275,(R (R Z5406 u22 22) u86 86),Z275,Z275⟩,⟨Z1316,(R Z6837 u94 94),Z1316,Z1316⟩,⟨Z2492,(R (R Z7585 u94 94) u116 116),Z2492,Z2492⟩,Z3380⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5852 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z6981 u122 122),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2731 113),(R (R Z7722 u94 94) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3637⟩,⟨⟨(R Z721 u94 94),(R Z6308 u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1942,(R Z7133 u98 98),Z1942,Z1942⟩,⟨(R u113 Z2955 113),(R Z7851 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5333 u22 22) u42 42) u86 86) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),Z6723,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,(R Z7348 u94 94),Z2344,Z2344⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z308 15),Z5547,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z6858,Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z7624 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R Z562 u76 76),(R (R Z6004 u40 40) u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,(R (R Z7018 u40 40) u104 104),Z1808,Z1808⟩,⟨(R Z2778 u22 22),(R Z7746 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3704⟩,⟨⟨(R u79 Z748 79),(R Z6448 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),Z7175,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3025 63),(R (R Z4761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5354 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1262,(R Z6753 u94 94),Z1262,Z1262⟩,⟨(R Z2373 u42 42),(R Z7389 u116 116),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5754 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 Z1421 96),(R (R Z6882 u116 116) u122 122),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R Z7649 u98 98) u116 116),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3521⟩,⟨⟨(R u15 Z622 15),Z6084,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1834,(R Z7050 u116 116),Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R (R Z7768 u98 98) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨(R u79 Z793 79),(R Z6528 u94 94),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2191,(R (R Z7231 u40 40) u104 104),Z2191,Z2191⟩,Z3082,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5157,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z974 20),(R (R Z6604 u40 40) u104 104),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2250,(R (R Z7256 u98 98) u122 122),Z2250,Z2250⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5389 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z6811 u40 40) u104 104),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7472 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u65 Z449 65),Z5829,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z6959,Z1507,Z1507⟩,⟨(R u20 Z2666 20),(R (R Z7692 u94 94) u98 98),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3593⟩,⟨⟨Z693,(R Z6232 u122 122),Z693,Z693⟩,⟨(R Z1919 u97 97),(R Z7107 u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7828 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5317 u22 22) u86 86),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6660,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2295,(R (R Z7300 u40 40) u104 104),Z2295,Z2295⟩,Z3191⟩,⟨⟨Z286,(R (R Z5413 u22 22) u86 86),Z286,Z286⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z6841 u40 40) u98 98) u104 104),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2504 u104 104),(R (R (R Z7590 u40 40) u98 98) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨Z512,Z5865,Z512,Z512⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z6991 u94 94) u122 122),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7726 u94 94) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3654⟩,⟨⟨(R u15 Z730 15),(R (R Z6324 u40 40) u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1959,Z7148,Z1959,Z1959⟩,Z2966,Z3874⟩⟩,⟨⟨⟨Z139,(R (R Z5337 u22 22) u86 86),Z139,Z139⟩,⟨Z1167,Z6727,Z1167,Z1167⟩,⟨Z2350,(R (R (R Z7355 u40 40) u98 98) u104 104),Z2350,Z2350⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z320 15),Z5553,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1383,(R (R Z6865 u40 40) u104 104),Z1383,Z1383⟩,⟨Z2541,(R Z7630 u116 116),Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u12 Z578 12),Z6032,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R Z1814 u97 97),(R Z7028 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2787,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z2787,Z2787⟩,Z3721⟩,⟨⟨(R u79 Z755 79),(R (R Z6468 u40 40) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z7184,Z2029,Z2029⟩,(R u127 Z3049 127),(R (R Z4789 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5362 u22 22) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1273,(R Z6761 u116 116),Z1273,Z1273⟩,⟨Z2382,(R Z7397 u122 122),Z2382,Z2382⟩,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z382 88),(R (R Z5772 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6894 u40 40) u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),(R (R Z7667 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3539⟩,⟨⟨(R u79 Z647 79),Z6104,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z7058 u98 98),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2829,(R (R Z7795 u116 116) u122 122),Z2829,Z2829⟩,Z3765⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z6540 u98 98),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z2219,Z7236,Z2219,Z2219⟩,Z3087,(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5095 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z6552 u98 98),Z917,Z917⟩,⟨Z2230,(R Z7242 u94 94),Z2230,Z2230⟩,Z3116⟩,⟨⟨(R u1 Z201 1),(R (R Z5377 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u81 81),(R (R Z6772 u40 40) u104 104),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2390,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2390,Z2390⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z5797 u42 42) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1470,Z6909,Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨(R u79 Z659 79),(R (R Z6144 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z7072 u98 98),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5172 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z985 20),(R (R Z6635 u40 40) u104 104),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u12 Z2262 12),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u127 Z3163 127)⟩,⟨⟨Z262,(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),Z262,Z262⟩,⟨Z1303,Z6824,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7487 u116 116) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u12 Z470 12),(R (R Z5843 u42 42) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1525 u22 22),(R Z6971 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2706 49),(R Z7707 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3602⟩,⟨⟨Z706,Z6260,Z706,Z706⟩,⟨Z1929,(R Z7124 u94 94),Z1929,Z1929⟩,⟨Z2912,(R Z7842 u122 122),Z2912,Z2912⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5324 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,Z6713,Z1129,Z1129⟩,⟨Z2329,(R (R Z7336 u40 40) u104 104),Z2329,Z2329⟩,Z3200⟩,⟨⟨(R Z296 u86 86),(R (R Z5424 u42 42) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,(R Z6846 u98 98),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418⟩,⟨⟨(R u15 Z525 15),Z5968,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1789 u33 33),(R Z6997 u98 98),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2756,(R Z7736 u98 98),Z2756,Z2756⟩,Z3680⟩,⟨⟨(R u15 Z739 15),Z6404,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R Z2988 u42 42),Z3881⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5344 u22 22) u86 86),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6735,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2358,(R (R Z7361 u98 98) u122 122),Z2358,Z2358⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5567 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1393 u95 95),(R Z6875 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2546 49),(R Z7638 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨(R u12 Z586 12),(R Z6061 u98 98),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1821,Z7037,Z1821,Z1821⟩,⟨(R Z2801 u86 86),(R Z7759 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3742⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6504 u94 94),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2125,(R Z7216 u94 94),Z2125,Z2125⟩,(R u127 Z3061 127),(R (R Z4798 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5111,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z6572,Z962,Z962⟩,⟨Z2237,(R Z7246 u94 94),Z2237,Z2237⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u65 Z225 65),(R (R Z5381 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z6778 u122 122),Z1290,Z1290⟩,⟨(R Z2397 u106 106),(R Z7448 u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5801 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,Z6915,Z1492,Z1492⟩,⟨(R Z2645 u116 116),(R Z7684 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3572⟩,⟨⟨Z682,Z6184,Z682,Z682⟩,⟨(R Z1894 u33 33),Z7095,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2855,(R (R Z7818 u40 40) u104 104),Z2855,Z2855⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5176 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2276,(R Z7284 u116 116),Z2276,Z2276⟩,Z3175⟩,⟨⟨(R Z271 u22 22),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1307,(R Z6834 u94 94),Z1307,Z1307⟩,⟨Z2477,(R Z7577 u122 122),Z2477,Z2477⟩,Z3375⟩,⟨⟨Z502,(R (R Z5848 u42 42) u106 106),Z502,Z502⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6977,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3632⟩,⟨⟨Z715,Z6280,Z715,Z715⟩,⟨Z1933,(R Z7129 u98 98),Z1933,Z1933⟩,⟨(R u49 Z2932 49),(R Z7848 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5330 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),Z6719,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,(R Z7344 u94 94),Z2341,Z2341⟩,(R Z3224 u122 122)⟩,⟨⟨Z300,Z5542,Z300,Z300⟩,⟨Z1370,(R Z6853 u116 116),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R (R Z7616 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3436⟩,⟨⟨(R u79 Z555 79),(R Z5988 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,(R (R Z7009 u40 40) u104 104),Z1798,Z1798⟩,⟨(R Z2775 u22 22),(R (R (R Z7741 u40 40) u98 98) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩,⟨⟨(R u79 Z744 79),(R (R Z6423 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z7164 u116 116),Z2015,Z2015⟩,Z3018,Z3886⟩⟩,⟨⟨⟨Z174,(R (R Z5349 u22 22) u86 86),Z174,Z174⟩,⟨(R Z1256 u17 17),(R Z6745 u116 116),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2368,(R (R (R Z7380 u40 40) u104 104) u116 116),Z2368,Z2368⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5618 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1404 12),Z6879,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2550 49),(R (R Z7642 u94 94) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3508⟩,⟨⟨(R u12 Z591 12),(R (R Z6075 u40 40) u104 104),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1828,Z7045,Z1828,Z1828⟩,⟨(R Z2805 u86 86),(R Z7764 u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3758⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6512 u94 94),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7226 u122 122),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3071,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5150 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z6588,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2242,(R Z7252 u98 98),Z2242,Z2242⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5386 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R Z6790 u116 116),Z1294,Z1294⟩,⟨Z2401,(R (R Z7469 u40 40) u104 104),Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z441 65),Z5814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6927,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u20 Z2657 20),(R (R Z7688 u94 94) u98 98),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3579⟩,⟨⟨Z689,Z6200,Z689,Z689⟩,⟨Z1901,(R (R Z7100 u40 40) u104 104),Z1901,Z1901⟩,⟨(R Z2880 u40 40),(R (R Z7825 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5189,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6648 u40 40) u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7290 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3188⟩,⟨⟨Z277,(R (R Z5408 u22 22) u86 86),Z277,Z277⟩,⟨Z1317,(R (R Z6838 u94 94) u122 122),Z1317,Z1317⟩,⟨Z2493,(R Z7586 u94 94),Z2493,Z2493⟩,Z3392⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5858,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z6982 u94 94) u98 98),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2732 113),(R Z7723 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3639⟩,⟨⟨(R Z722 u94 94),(R Z6312 u98 98),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1943,(R (R Z7134 u98 98) u116 116),Z1943,Z1943⟩,⟨(R u113 Z2956 113),(R (R Z7852 u116 116) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5334 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R Z6724 u40 40) u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R (R Z7350 u94 94) u116 116),Z2345,Z2345⟩,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨(R u15 Z309 15),Z5548,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1377,Z6861,Z1377,Z1377⟩,⟨(R u113 Z2531 113),Z7625,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u12 Z567 12),Z6012,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1811,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1811,Z1811⟩,⟨(R Z2779 u22 22),(R (R (R Z7748 u40 40) u98 98) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3706⟩,⟨⟨(R u79 Z750 79),(R Z6456 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2025 u104 104),(R Z7177 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3036 63),Z4764⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1264,(R (R Z6757 u40 40) u104 104),Z1264,Z1264⟩,⟨Z2376,(R Z7392 u116 116),Z2376,Z2376⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5758,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1424,(R Z6883 u122 122),Z1424,Z1424⟩,⟨Z2594,(R (R Z7653 u40 40) u104 104),Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R Z6092 u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1838,(R Z7052 u122 122),Z1838,Z1838⟩,⟨(R u63 Z2814 63),(R (R Z7777 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z6529 u94 94) u122 122),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2214,Z7232,Z2214,Z2214⟩,Z3084,(R (R Z4884 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5158 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),Z6608,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u12 Z2251 12),(R (R Z7265 u40 40) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u127 Z3152 127)⟩,⟨⟨Z244,(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),Z244,Z244⟩,⟨Z1298,Z6813,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u65 Z450 65),Z5832,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z6960 u94 94),Z1510,Z1510⟩,⟨(R u20 Z2667 20),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3595⟩,⟨⟨Z694,Z6244,Z694,Z694⟩,⟨(R Z1920 u97 97),(R (R Z7111 u40 40) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7829 u40 40) u104 104) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩⟩,⟨⟨⟨Z88,(R (R Z5318 u22 22) u86 86),Z88,Z88⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6672 u122 122),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2300,(R Z7321 u94 94),Z2300,Z2300⟩,Z3194⟩,⟨⟨Z288,(R (R Z5414 u22 22) u86 86),Z288,Z288⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6842 u98 98),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2505 u104 104),(R (R Z7594 u98 98) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3399⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5886,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z6992 u98 98),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7730 u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),Z6328,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1960,(R Z7149 u116 116),Z1960,Z1960⟩,Z2976,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z5338 u22 22) u86 86),Z141,Z141⟩,⟨Z1168,(R Z6728 u116 116),Z1168,Z1168⟩,⟨Z2351,(R Z7357 u98 98),Z2351,Z2351⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z328 79),Z5555,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1388 u95 95),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7631 u116 116) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R u12 Z579 12),Z6036,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1815 u97 97),(R Z7030 u122 122),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2790,(R (R (R Z7752 u40 40) u98 98) u104 104),Z2790,Z2790⟩,Z3722⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6476,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2099,Z7186,Z2099,Z2099⟩,(R u127 Z3050 127),(R (R Z4790 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5373 u22 22) u86 86),Z194,Z194⟩,⟨Z1274,Z6762,Z1274,Z1274⟩,⟨Z2383,(R (R Z7416 u40 40) u104 104),Z2383,Z2383⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z385 88),Z5775,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,⟨(R u49 Z2598 49),(R (R Z7668 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨(R u79 Z648 79),Z6120,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z7061 u40 40) u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R (R Z7798 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z6541 u40 40) u98 98) u104 104),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z2223,(R Z7237 u122 122),Z2223,Z2223⟩,Z3091,(R (R Z5083 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5105,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z922 20),(R Z6556 u98 98),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2231,(R Z7243 u94 94),Z2231,Z2231⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u1 Z206 1),(R (R Z5378 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1287 u81 81),Z6774,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2394,(R Z7442 u94 94),Z2394,Z2394⟩,(R u127 Z3291 127)⟩,⟨⟨Z406,(R (R Z5798 u42 42) u106 106),Z406,Z406⟩,⟨Z1471,(R (R Z6910 u40 40) u104 104),Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z7676,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨(R u79 Z660 79),Z6156,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,Z7074,Z1873,Z1873⟩,⟨(R u127 Z2847 127),(R Z7811 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5173 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),(R (R Z6636 u40 40) u104 104),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2263 u42 42),(R (R Z7276 u40 40) u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z268 u22 22),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1304,(R (R Z6829 u94 94) u98 98),Z1304,Z1304⟩,⟨Z2454,(R Z7488 u122 122),Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u12 Z471 12),(R (R Z5844 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6972 u98 98),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2707 49),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3603⟩,⟨⟨Z708,Z6264,Z708,Z708⟩,⟨Z1930,(R (R Z7125 u94 94) u116 116),Z1930,Z1930⟩,⟨(R u49 Z2920 49),Z7844,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5325 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6714,Z1148,Z1148⟩,⟨Z2330,Z7338,Z2330,Z2330⟩,Z3201⟩,⟨⟨(R Z297 u86 86),(R (R Z5474 u42 42) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1364,(R (R Z6847 u98 98) u122 122),Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420⟩,⟨⟨(R u15 Z531 15),Z5980,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1791 u33 33),(R (R Z6998 u98 98) u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2761,(R (R Z7738 u98 98) u116 116),Z2761,Z2761⟩,Z3683⟩,⟨⟨(R u15 Z741 15),(R Z6408 u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z7156 u40 40) u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R Z2989 u42 42),Z3882⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6737 u94 94),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2362,(R (R Z7370 u40 40) u104 104),Z2362,Z2362⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5568 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,Z6876,Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z7639 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3493⟩,⟨⟨(R u12 Z587 12),(R Z6063 u98 98),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1822,(R Z7042 u94 94),Z1822,Z1822⟩,⟨(R Z2802 u86 86),(R (R Z7760 u98 98) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3745⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7220 u40 40) u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3062 127),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z6575 u40 40) u104 104),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2238,(R (R Z7247 u94 94) u122 122),Z2238,Z2238⟩,(R Z3122 u116 116)⟩,⟨⟨(R u65 Z226 65),(R (R Z5382 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R Z6783 u98 98),Z1291,Z1291⟩,⟨Z2398,(R (R Z7450 u98 98) u116 116),Z2398,Z2398⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z434 65),Z5807,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z6920,Z1493,Z1493⟩,⟨Z2652,(R Z7685 u116 116),Z2652,Z2652⟩,Z3575⟩,⟨⟨Z683,Z6185,Z683,Z683⟩,⟨(R Z1896 u33 33),(R Z7096 u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2859,(R (R (R Z7822 u40 40) u104 104) u122 122),Z2859,Z2859⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5177 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1023,Z1023⟩,⟨Z2285,Z7285,Z2285,Z2285⟩,Z3177⟩,⟨⟨(R Z272 u22 22),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1308,(R Z6835 u94 94),Z1308,Z1308⟩,⟨(R Z2478 u40 40),(R (R (R Z7581 u40 40) u94 94) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3376⟩,⟨⟨(R Z506 u76 76),(R (R Z5849 u42 42) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6979 u116 116),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩,⟨⟨(R Z718 u94 94),(R Z6292 u122 122),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1934,(R (R (R Z7130 u40 40) u98 98) u104 104),Z1934,Z1934⟩,⟨(R u113 Z2952 113),(R Z7849 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5331 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R Z6720 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2342,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2342,Z2342⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨(R u15 Z302 15),Z5543,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1371,(R Z6855 u122 122),Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨(R u79 Z556 79),(R Z5992 u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,(R (R Z7016 u40 40) u104 104),Z1799,Z1799⟩,⟨(R Z2776 u22 22),(R Z7743 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3701⟩,⟨⟨(R u79 Z746 79),(R (R Z6424 u40 40) u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2016,(R Z7166 u122 122),Z2016,Z2016⟩,(R u63 Z3019 63),Z4758⟩⟩,⟨⟨⟨Z180,(R (R Z5350 u22 22) u86 86),Z180,Z180⟩,⟨(R Z1259 u17 17),Z6746,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2369 u42 42),(R (R Z7381 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨Z349,(R (R Z5636 u42 42) u106 106),Z349,Z349⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z6880 u122 122),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u49 Z2551 49),(R (R (R Z7645 u40 40) u98 98) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3512⟩,⟨⟨Z618,(R (R Z6076 u40 40) u104 104),Z618,Z618⟩,⟨Z1832,(R (R Z7046 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2806,(R (R Z7766 u98 98) u116 116),Z2806,Z2806⟩,Z3759⟩,⟨⟨(R u79 Z788 79),(R Z6525 u94 94),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2135 u97 97),(R Z7227 u94 94),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3073,(R (R Z4869 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5153,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z972 20),(R Z6600 u122 122),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2248,(R Z7253 u98 98),Z2248,Z2248⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5387 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,Z6791,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7470 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5818 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6929 u116 116),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2664,(R (R Z7689 u94 94) u98 98),Z2664,Z2664⟩,Z3589⟩,⟨⟨Z690,(R (R Z6207 u40 40) u104 104),Z690,Z690⟩,⟨Z1906,Z7102,Z1906,Z1906⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7826 u40 40) u104 104) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5313 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1063,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1063,Z1063⟩,⟨(R Z2293 u76 76),(R (R Z7291 u116 116) u122 122),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3189⟩,⟨⟨Z282,(R (R Z5411 u22 22) u86 86),Z282,Z282⟩,⟨Z1322,(R Z6839 u98 98),Z1322,Z1322⟩,⟨(R Z2502 u104 104),(R (R Z7587 u94 94) u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3394⟩,⟨⟨(R Z510 u106 106),Z5863,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R (R Z6985 u40 40) u94 94) u104 104),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z7724 u94 94) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3641⟩,⟨⟨(R Z723 u94 94),Z6320,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1944,(R Z7135 u98 98),Z1944,Z1944⟩,(R u113 Z2958 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5335 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),Z6725,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R (R Z7352 u94 94) u122 122),Z2347,Z2347⟩,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨(R u15 Z315 15),Z5551,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,(R (R Z6863 u40 40) u104 104),Z1381,Z1381⟩,⟨(R u113 Z2534 113),(R Z7626 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨(R u12 Z569 12),Z6024,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1812 u97 97),(R (R Z7020 u40 40) u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2781,(R (R (R Z7749 u40 40) u98 98) u104 104),Z2781,Z2781⟩,Z3716⟩,⟨⟨(R u79 Z751 79),Z6460,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2027 u104 104),(R (R Z7181 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3037 63),(R (R Z4785 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5359 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1267,Z6759,Z1267,Z1267⟩,⟨Z2377,(R Z7395 u116 116),Z2377,Z2377⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5759,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 Z1427 96),Z6884,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2595 49),Z7658,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),Z6096,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1844 u40 40),Z7055,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u63 Z2815 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z864,(R (R Z6532 u94 94) u122 122),Z864,Z864⟩,⟨Z2217,Z7233,Z2217,Z2217⟩,Z3085,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z979 20),(R Z6628 u122 122),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u12 Z2252 12),Z7270,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u127 Z3153 127)⟩,⟨⟨Z247,(R (R Z5393 u22 22) u86 86),Z247,Z247⟩,⟨Z1299,Z6816,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7478 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u65 Z452 65),(R (R Z5838 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,(R Z6961 u98 98),Z1519,Z1519⟩,⟨Z2668,(R (R Z7695 u94 94) u98 98),Z2668,Z2668⟩,Z3596⟩,⟨⟨Z695,Z6248,Z695,Z695⟩,⟨(R Z1922 u97 97),(R Z7117 u122 122),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u88 Z2889 88),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5319 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6676,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2326,(R (R Z7325 u40 40) u104 104),Z2326,Z2326⟩,Z3195⟩,⟨⟨Z291,(R (R Z5415 u22 22) u86 86),Z291,Z291⟩,⟨(R Z1338 u122 122),(R Z6843 u98 98),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u49 Z2509 49),(R Z7595 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5956,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1765,(R Z6993 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R u15 Z732 15),Z6332,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1970,Z7150,Z1970,Z1970⟩,Z2978,Z3878⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5339 u22 22) u86 86),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1181 u95 95),Z6729,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2352,(R Z7358 u98 98),Z2352,Z2352⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z331 79),Z5556,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1389 u95 95),(R (R Z6867 u40 40) u104 104),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z7633 u94 94) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R u12 Z580 12),Z6052,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1817 u97 97),(R Z7031 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2791,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z2791,Z2791⟩,Z3724⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6492 u122 122),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z7187 u122 122),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u127 Z3051 127),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5374 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1282 u81 81),(R Z6763 u122 122),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2384,(R (R Z7427 u40 40) u104 104),Z2384,Z2384⟩,(R u63 Z3267 63)⟩,⟨⟨(R u88 Z391 88),Z5777,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1452,Z6905,Z1452,Z1452⟩,⟨(R u49 Z2607 49),(R (R Z7669 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3542⟩,⟨⟨(R u79 Z656 79),(R Z6128 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1868 u98 98) u116 116),Z7063,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u127 Z2837 127),(R (R Z7799 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z6543 u40 40) u98 98) u104 104),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z2224,(R (R Z7238 u94 94) u98 98),Z2224,Z2224⟩,Z3096,(R (R Z5084 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5107,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z960,(R Z6564 u98 98),Z960,Z960⟩,⟨Z2235,(R Z7244 u94 94),Z2235,Z2235⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z213 1),(R (R Z5379 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,Z6775,Z1288,Z1288⟩,⟨(R Z2395 u106 106),(R Z7445 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5799 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6912,Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R Z7679 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨Z669,(R Z6168 u122 122),Z669,Z669⟩,⟨(R Z1892 u33 33),(R (R Z7075 u40 40) u104 104),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2849 127),(R (R Z7816 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5174 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z990 20),(R (R Z6639 u40 40) u104 104),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2273,(R (R (R Z7277 u40 40) u104 104) u122 122),Z2273,Z2273⟩,(R u127 Z3165 127)⟩,⟨⟨Z269,(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),Z269,Z269⟩,⟨Z1305,(R Z6830 u94 94),Z1305,Z1305⟩,⟨(R Z2475 u40 40),(R Z7567 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3327⟩,⟨⟨(R Z484 u42 42),(R (R Z5845 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6975 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2712 49),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3613⟩,⟨⟨Z710,(R (R Z6268 u40 40) u104 104),Z710,Z710⟩,⟨Z1931,(R Z7126 u94 94),Z1931,Z1931⟩,⟨(R u49 Z2921 49),(R Z7845 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5327 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1151 u24 24),Z6715,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2339,Z7341,Z2339,Z2339⟩,Z3211⟩,⟨⟨(R Z298 u86 86),Z5512,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1366,(R (R Z6849 u40 40) u104 104),Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),Z5984,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,(R Z6999 u98 98),Z1796,Z1796⟩,⟨Z2767,(R Z7739 u98 98),Z2767,Z2767⟩,Z3684⟩,⟨⟨(R u79 Z742 79),(R Z6412 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z7157 u40 40) u104 104) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2990 u42 42),Z3883⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5346 u22 22) u86 86),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1235,(R (R Z6741 u40 40) u104 104),Z1235,Z1235⟩,⟨Z2363,(R (R Z7378 u40 40) u104 104),Z2363,Z2363⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5569 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z6877 u122 122),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u49 Z2548 49),(R (R Z7640 u94 94) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨(R u12 Z588 12),(R Z6064 u98 98),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1826,(R Z7043 u98 98),Z1826,Z1826⟩,⟨(R Z2803 u86 86),(R (R Z7762 u98 98) u122 122),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3746⟩,⟨⟨(R u15 Z767 15),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7222,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3063 127),(R (R Z4819 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5117,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z6576 u40 40) u104 104),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2240,(R Z7249 u98 98),Z2240,Z2240⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5383 u22 22) u42 42) u86 86) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R (R Z6786 u40 40) u104 104),Z1292,Z1292⟩,⟨(R Z2399 u106 106),(R Z7451 u98 98),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z437 65),Z5810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6922 u98 98),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u20 Z2654 20),(R (R Z7686 u116 116) u122 122),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3577⟩,⟨⟨Z685,(R Z6192 u94 94),Z685,Z685⟩,⟨(R Z1897 u33 33),(R Z7097 u98 98),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2860,(R (R Z7823 u40 40) u104 104),Z2860,Z2860⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5183,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z6645 u40 40) u104 104),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7286 u122 122),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3182⟩,⟨⟨(R Z273 u22 22),(R (R Z5404 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1309,(R (R Z6836 u94 94) u116 116),Z1309,Z1309⟩,⟨(R Z2479 u40 40),(R Z7584 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3378⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5850 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6980,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2727 113),(R (R Z7720 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩,⟨⟨(R Z720 u94 94),Z6304,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1941,(R Z7132 u98 98),Z1941,Z1941⟩,⟨(R u113 Z2953 113),(R (R Z7850 u116 116) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5332 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R Z6721 u98 98),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R Z7347 u94 94),Z2343,Z2343⟩,(R (R Z3226 u94 94) u122 122)⟩,⟨⟨(R u15 Z305 15),(R (R Z5544 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,(R (R Z6856 u40 40) u104 104),Z1375,Z1375⟩,⟨(R u113 Z2527 113),Z7621,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3439⟩,⟨⟨(R u79 Z557 79),(R (R Z6003 u40 40) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R (R Z7017 u40 40) u104 104),Z1800,Z1800⟩,⟨(R Z2777 u22 22),(R (R Z7745 u98 98) u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),Z6428,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,Z7168,Z2022,Z2022⟩,(R u63 Z3024 63),Z4759⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5353 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1260 u17 17),Z6751,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2370 u42 42),(R (R (R Z7382 u40 40) u104 104) u122 122),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨Z353,Z5700,Z353,Z353⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z6881 u116 116),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u113 Z2574 113),(R Z7647 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3517⟩,⟨⟨(R u15 Z621 15),Z6080,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1833,Z7048,Z1833,Z1833⟩,⟨(R u63 Z2808 63),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6527 u94 94),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2189,(R Z7228 u98 98),Z2189,Z2189⟩,Z3075,Z4878⟩⟩⟩,⟨⟨⟨⟨Z35,Z5156,Z35,Z35⟩,⟨(R u20 Z973 20),(R (R Z6603 u40 40) u104 104),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u12 Z2249 12),(R Z7255 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5388 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z6808 u98 98),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z447 65),Z5828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,(R Z6936 u98 98),Z1506,Z1506⟩,⟨(R u20 Z2665 20),(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3591⟩,⟨⟨Z691,(R (R Z6208 u40 40) u104 104),Z691,Z691⟩,⟨(R Z1918 u97 97),(R Z7104 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7827 u40 40) u104 104) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5314 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R (R (R Z6652 u40 40) u104 104) u122 122),Z1064,Z1064⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7292 u122 122),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3190⟩,⟨⟨Z284,(R (R Z5412 u22 22) u86 86),Z284,Z284⟩,⟨Z1328,(R Z6840 u98 98),Z1328,Z1328⟩,⟨Z2503,(R Z7589 u98 98),Z2503,Z2503⟩,Z3395⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5864,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1735 u33 33),(R Z6990 u94 94),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2738 113),(R Z7725 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨(R u15 Z728 15),(R (R Z6323 u40 40) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1958,(R (R Z7145 u40 40) u104 104),Z1958,Z1958⟩,(R Z2961 u122 122),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5336 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),Z6726,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2348,(R Z7354 u98 98),Z2348,Z2348⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5552 u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,(R (R Z6864 u40 40) u104 104),Z1382,Z1382⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7628,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3458⟩,⟨⟨(R u12 Z576 12),(R Z6028 u122 122),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1813 u97 97),(R (R (R Z7021 u40 40) u104 104) u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2782,(R (R (R Z7750 u40 40) u98 98) u104 104),Z2782,Z2782⟩,Z3719⟩,⟨⟨(R u79 Z753 79),Z6464,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2028 u104 104),Z7183,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3045 127),(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5361 u22 22) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,Z6760,Z1268,Z1268⟩,⟨Z2378,(R (R Z7396 u116 116) u122 122),Z2378,Z2378⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5769 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1433 96),(R Z6891 u98 98),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2596 49),(R (R Z7660 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),(R Z6100 u122 122),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1853,(R Z7057 u94 94),Z1853,Z1853⟩,⟨(R u63 Z2826 63),(R Z7788 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨(R (R Z889 u17 17) u22 22),(R Z6536 u98 98),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z2218,(R Z7235 u116 116),Z2218,Z2218⟩,Z3086,(R (R Z5078 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5161,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z980 20),(R (R Z6631 u40 40) u104 104),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u12 Z2260 12),(R (R Z7273 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u127 Z3154 127)⟩,⟨⟨Z249,(R (R Z5394 u22 22) u86 86),Z249,Z249⟩,⟨Z1301,(R Z6817 u122 122),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7482 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨Z459,(R (R Z5839 u42 42) u106 106),Z459,Z459⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z6964 u40 40) u104 104),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2700,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2700,Z2700⟩,Z3598⟩,⟨⟨Z702,(R Z6252 u94 94),Z702,Z702⟩,⟨(R Z1923 u97 97),(R (R (R Z7121 u40 40) u94 94) u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u88 Z2900 88),(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6688 u122 122),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2327,Z7330,Z2327,Z2327⟩,Z3196⟩,⟨⟨(R Z294 u86 86),(R (R Z5416 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6844 u98 98),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u49 Z2510 49),Z7603,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3415⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5960,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1770,(R (R (R Z6994 u40 40) u98 98) u104 104),Z1770,Z1770⟩,⟨(R u113 Z2745 113),(R (R Z7732 u94 94) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u15 Z735 15),Z6336,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z7153 u40 40) u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R Z2986 u42 42),Z3879⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5342 u22 22) u86 86),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6731,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2356,(R (R Z7359 u98 98) u116 116),Z2356,Z2356⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5559 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1390 u95 95),(R (R (R Z6868 u40 40) u104 104) u122 122),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2544 49),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u12 Z581 12),Z6056,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1818,(R Z7034 u116 116),Z1818,Z1818⟩,⟨Z2793,(R (R Z7756 u98 98) u116 116),Z2793,Z2793⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R (R Z6496 u94 94) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7194,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z3056 127),(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1283 u81 81),(R Z6768 u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2388,(R Z7431 u116 116),Z2388,Z2388⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z393 88),Z5784,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1454,(R Z6907 u98 98),Z1454,Z1454⟩,⟨(R u49 Z2610 49),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u79 Z657 79),(R Z6132 u98 98),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7065 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2840 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R (R (R Z6544 u40 40) u98 98) u104 104),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2225,(R Z7239 u94 94),Z2225,Z2225⟩,Z3097,(R (R Z5086 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26410 ok26410)
