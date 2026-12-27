import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7748299120674179547148) (lf 57349)) (node (lf 127004935774343) (lf 1135020368882270286) (lf 7748515314347014651954) (lf 127004935774343)) (node (lf 5436399625) (lf 7896161321232462676012) (lf 5436399625) (lf 5436399625)) (node (lf 7047258149) (lf 936853736860024868) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3539291) (lf 7748371182666264117268) (lf 9597722763)) (node (lf 95119232770189) (lf 94565516541968) (lf 909830484728037436) (lf 95119232770189)) (node (lf 7583965263) (lf 864793390553235514) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 107215269134352) (lf 990873288056700948) (lf 14295408787)) (node (lf 7852236857) (lf 8043555121041219354652) (lf 9003002014245277368400) (lf 7852236857)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 122609505796166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 878304193596047406) (lf 8560226089090658467876) (lf 270363)) (node (lf 4362575901) (lf 819747498674798632) (lf 4362575901) (lf 4362575901)) (node (lf 139103053766869) (lf 909804096918732812) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 7748299118475156291592) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204359) (lf 3391803) (lf 765688906225369100) (lf 1204359)) (node (lf 3825541157) (lf 1117010368419266646) (lf 882808885621522488) (lf 3825541157)) (node (lf 12175328519692063694914) (lf 9298167914032467279916) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927751) (lf 860285396503117862) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997286160605188) (lf 3309923) (lf 7231925398996240449556) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 864793387331960848) (lf 1044942872669372484) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 9298113881832055013440) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 122609640030264) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659209) (lf 756694358065217564) (lf 7748398213060121411620) (lf 10134659209)) (node (lf 135801968418983) (lf 864776897878818844) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 1135043453861691504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 111057050468426) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564827) (lf 1116999921649516590) (lf 1044926379994841126) (lf 1564827)) (node (lf 139100905906333) (lf 7896161319033439420456) (lf 139100905906333) (lf 139100905906333)) (node (lf 1826911) (lf 860277698713649172) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 7231889363602151653384) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 1098955282677432332) (lf 2483200005)) (node (lf 127554691563656) (lf 1135043458626453624) (lf 120952453644344) (lf 127554691563656)) (node (lf 1663173) (lf 864786793483468846) (lf 1663173) (lf 1663173)) (node (lf 136355080093924) (lf 105014769418282) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222795) (lf 3449251) (lf 846758098504220692) (lf 11745222795)) (node (lf 7583670313) (lf 981901273039798288) (lf 9003002007648207601732) (lf 7583670313)) (node (lf 8929206032956583854226) (lf 8043735292514105196622) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 1004417078730031164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 909817289648832548) (lf 12550627475)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 909832137216704520) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 1004423677142073424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15100813469) (lf 864793393975787578) (lf 93464394399786) (lf 15100813469)) (node (lf 8657575993) (lf 9298167911833444024360) (lf 8657575993) (lf 8657575993)) (node (lf 141302345474209) (lf 936853735786283028) (lf 141302345474209) (lf 141302345474209)) (node (lf 3318163) (lf 1044909887320424456) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 936825694213242892) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 927833887449874448) (lf 1098999263142838328) (lf 8633913991695816810658)) (node (lf 44535523139655) (lf 1135002771931398190) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 122607492333618) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3506559) (lf 936830091722801172) (lf 5570256915)) (node (lf 1089973376620322978) (lf 138546787516432) (lf 134148203937862) (lf 1089973376620322978)) (node (lf 64327403610181) (lf 8265105231896812109908) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 1004417079266902084) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 783720904101576748) (lf 882795692824231972) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 7895981175048344272936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 765688908842614796) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 134155384815704) (lf 1056891) (lf 1056891))) (node (node (lf 125905692598437) (lf 981891934036115520) (lf 9002956957358282653738) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 819749697698054188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 860280998322323492) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1044909887320539144) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 738667308461096972) (lf 548869)) (node (lf 6715398561535624495238) (lf 1008922871206674467) (lf 97862441025586) (lf 6715398561535624495238)) (node (lf 5973352517) (lf 9150539918246993887276) (lf 5973352517) (lf 5973352517)) (node (lf 1908965) (lf 1004418176631062564) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3342685) (lf 6936723450620822208532) (lf 11476787339)) (node (lf 11611234445) (lf 837765192095219728) (lf 8560226102284798001212) (lf 11611234445)) (node (lf 62127843434513) (lf 8265096210403906191418) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 105015977410616) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408773) (lf 116561319460880) (lf 9003001981259928535060) (lf 14295408773)) (node (lf 4093943829) (lf 9297933718055750565916) (lf 1098993765584666706) (lf 4093943829)) (node (lf 990909030104334484) (lf 9298167937122211463254) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315284712) (lf 14965997638) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221207) (lf 927848737299611694) (lf 990882084149723172) (lf 221207)) (node (lf 4094009373) (lf 837761897184313384) (lf 4094009373) (lf 4094009373)) (node (lf 139103053766813) (lf 1004418175020449804) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 738665109437841416) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3375425) (lf 765688908372852748) (lf 1597579)) (node (lf 57727112224777) (lf 119857707090010) (lf 1098981670956531768) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 6863008546213539004462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 882810541465698342) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3375473) (lf 801722103438393364) (lf 95118293049477)) (node (lf 3154485289) (lf 954868679756480528) (lf 9002920942854914785348) (lf 3154485289)) (node (lf 102158438020456222074355730) (lf 9150548936441364922432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 127556167467064) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738647188) (lf 878301993364799516) (lf 801730897383931940) (lf 10738647188)) (node (lf 1107989974220062870) (lf 8265069172313467502620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135254830145686) (lf 105015977697340) (lf 135254830145686) (lf 135254830145686)) (node (lf 16846250203) (lf 1044946177043005514) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826967) (lf 864791194952532022) (lf 7748515307749944885286) (lf 1826967)) (node (lf 1135011022429847708) (lf 9150539916047970631720) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 778319) (lf 1004396185324437524) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 8560054936911655288840) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 846753701665669132) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 837755296490422288) (lf 111056580591672) (lf 90068884478223274941366282)) (node (lf 1663117) (lf 7896161322331974303790) (lf 1663117) (lf 1663117)) (node (lf 136355080093864) (lf 882798991828877354) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 13892968591) (lf 3219847) (lf 846758099712180244) (lf 13892968591)) (node (lf 4362412049) (lf 1135023662652096528) (lf 111056580591686) (lf 4362412049)) (node (lf 48933972369477) (lf 8265105228598277226574) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 1004423675799896124) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 990882084149461028) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 1008892085954936860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398212635) (lf 105012487979016) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599005) (lf 1098992666073096272) (lf 16980599005) (lf 16980599005))) (node (node (lf 303139) (lf 963877535123947578) (lf 7674692304856976687146) (lf 303139)) (node (lf 140750441922720) (lf 6862972516317008347180) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564941984) (lf 1004418175557320724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 7674692286165279014920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 9002956940865608237068) (lf 11208351879)) (node (lf 1417261) (lf 1008898681950502928) (lf 7748515319844572790844) (lf 1417261)) (node (lf 43435743043599) (lf 9150449851752004452406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925293) (lf 882810542271004722) (lf 1925293) (lf 1925293))) (node (node (lf 12013707411) (lf 107212852920336) (lf 1098959680724058132) (lf 12013707411)) (node (lf 4094107699) (lf 6862945485923151052828) (lf 9002947967751213940810) (lf 4094107699)) (node (lf 51132995510293) (lf 8265123246295321624660) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 990899676537126980) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 878307491996762156) (lf 936838887815823396) (lf 88521223348365)) (node (lf 1548349) (lf 9150359772062875484200) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1004400582834143244) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 1099000919389798492) (lf 1007727) (lf 1007727))) (node (node (lf 1026913085091496068) (lf 107215269527616) (lf 846774590507515954) (lf 1026913085091496068)) (node (lf 6912860231) (lf 837764096207568940) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 122606552809508) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8117504215927661133832) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7674584201973245181964) (lf 286739)) (node (lf 8486322024707295297670) (lf 1117009268907638868) (lf 8117504239017405317170) (lf 8486322024707295297670)) (node (lf 5973254153) (lf 963864885774172204) (lf 5973254153) (lf 5973254153)) (node (lf 2007269) (lf 990882084351082532) (lf 2007269) (lf 2007269))) (node (node (lf 13624500363) (lf 3440993) (lf 9002758786880050085908) (lf 13624500363)) (node (lf 12684992653) (lf 1008901980485435408) (lf 990895278289256508) (lf 12684992653)) (node (lf 62128917192721) (lf 1135009369001164858) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 122608700391480) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 119859854393360) (lf 747687702794911780) (lf 5838921751)) (node (lf 11363716799950966112276) (lf 783712104586002460) (lf 1044956066809086040) (lf 11363716799950966112276)) (node (lf 1098999269653250196) (lf 9150593986731289870426) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200461544) (lf 127558314950726) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 9003001990056021557284) (lf 86441664369572614215221262)) (node (lf 106115557187741) (lf 7896071247040891846696) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980386013) (lf 990868890211549196) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 7674584199774221926408) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3522881) (lf 9002812825677532119052) (lf 1089541)) (node (lf 92919941079177) (lf 123158389456992) (lf 107758045659192) (lf 92919941079177)) (node (lf 14698504331) (lf 9150404811357684154414) (lf 14698504331) (lf 14698504331)) (node (lf 1108016365787996326) (lf 909832139229970470) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 774704907278172292) (lf 3506545) (lf 882786895388934164) (lf 774704907278172292)) (node (lf 4362461225) (lf 105560632983568) (lf 9002947964452679057476) (lf 4362461225)) (node (lf 133605361361107) (lf 9298140903429819285568) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 882810542942093372) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 878307490923020316) (lf 7674647265562168016932) (lf 1269787)) (node (lf 8120639543) (lf 8265096193911231774748) (lf 8120639543) (lf 8120639543)) (node (lf 6510288983) (lf 860280996443275272) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 945870283775557712) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 945847187119161382) (lf 2214830097)) (node (lf 516151) (lf 963862686750916648) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 846758100181942292) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 801715506368626696) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 882782497476739084) (lf 11074117765)) (node (lf 129204361732267) (lf 85769423388688) (lf 1044949469739221048) (lf 129204361732267)) (node (lf 1810641) (lf 9298113871936450363438) (lf 1810641) (lf 1810641)) (node (lf 7181262891) (lf 1004413778987139114) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 3441021) (lf 882786895523250196) (lf 44531361882121)) (node (lf 11215908652483279650832) (lf 1008926169741606928) (lf 990906273405468742) (lf 11215908652483279650832)) (node (lf 64327672045651) (lf 9150566958536455831630) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 107764957888580) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537050976269) (lf 878307491728326696) (lf 846766894597242916) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 1134992876326748188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1044940126038065160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 1044957723190165586) (lf 17249050845) (lf 17249050845))) (node (node (lf 1351843) (lf 107214866874426) (lf 882798991359115306) (lf 1351843)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 876645) (lf 990873288258060308) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 7674728314962298044424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 8560280119092047478796) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 783720896249823248) (lf 9002893916859104002108) (lf 33538124898341)) (node (lf 131405532717199) (lf 9150539923744552026166) (lf 131405532717199) (lf 131405532717199)) (node (lf 2072749) (lf 1004413779524010034) (lf 2072749) (lf 2072749))) (node (node (lf 12013756563) (lf 107213926793232) (lf 9002920916466635718676) (lf 12013756563)) (node (lf 4094058533) (lf 8264898035527627112476) (lf 1098989367538155594) (lf 4094058533)) (node (lf 102762974726248130400518164) (lf 1008922872280514644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9150697582724241866934) (lf 1044957722250641476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730837) (lf 94568939651116) (lf 1044925280483328036) (lf 121508719730837)) (node (lf 68723839311931) (lf 7084333443002902364200) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 1004406080392364044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 630578718380752904) (lf 2105595) (lf 2105595))) (node (node (lf 88859811120685952419553314) (lf 954876383787122766) (lf 945853783786061874) (lf 88859811120685952419553314)) (node (lf 47834057990151) (lf 8043645201829859950636) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 882795693293994020) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 9002956938666584981512) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8560027917512914272268) (lf 1204357)) (node (lf 3825541159) (lf 1008923977362178134) (lf 990889780731117618) (lf 3825541159)) (node (lf 7047094281) (lf 9150566939844758159404) (lf 7047094281) (lf 7047094281)) (node (lf 16443547813) (lf 1098983323445657636) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 765693306419363860) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 864791188308672528) (lf 9003056046445689634876) (lf 7449468971)) (node (lf 1728595) (lf 8043735284817523802176) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 122609103093816) (lf 7852679219) (lf 7852679219))) (node (node (lf 1761431) (lf 13087146000) (lf 765702100364902436) (lf 1761431)) (node (lf 65424633258023) (lf 837755300114546716) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 9298276025712291807322) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332443) (lf 936859785985917002) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564833) (lf 1008913530592428078) (lf 846767993437749286) (lf 1564833)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832803997) (lf 1044957718492545036) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 747672308692598792) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 936825693676175372) (lf 4630585349)) (node (lf 92919873962120) (lf 136350381572208) (lf 111055641034808) (lf 92919873962120)) (node (lf 14027415749) (lf 9297996778346138517550) (lf 14027415749) (lf 14027415749)) (node (lf 7584161833) (lf 990883183862710310) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301723147) (lf 3309941) (lf 81369766494228) (lf 5301723147)) (node (lf 7583834159) (lf 981897974504865808) (lf 9002956971651933814852) (lf 7583834159)) (node (lf 133605361344659) (lf 1116998268758130752) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389566549) (lf 909830485197799484) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 8560090981101837107236) (lf 10537361555)) (node (lf 4362543145) (lf 8043744272225569259548) (lf 4362543145) (lf 4362543145)) (node (lf 66526963769429) (lf 882780300131205128) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020102025499227619420) (lf 114355585351760) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6509830161) (lf 107214598438966) (lf 9002812842170206535722) (lf 6509830161)) (node (lf 1564855) (lf 981877085260431400) (lf 1564855) (lf 1564855)) (node (lf 106389051217826615441096736) (lf 1004410478975811604) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 74771488768008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 936825693676290060) (lf 13221798021)) (node (lf 129205167055019) (lf 783718697226534928) (lf 1098993765584617528) (lf 129205167055019)) (node (lf 1613965) (lf 9298140893534214635566) (lf 1613965) (lf 1613965)) (node (lf 1925323) (lf 105014769680426) (lf 1925323) (lf 1925323))) (node (node (lf 1204243) (lf 3359103) (lf 8117450179329202356244) (lf 1204243)) (node (lf 133603213631667) (lf 123152819290128) (lf 1044950569250865222) (lf 133603213631667)) (node (lf 64327135158293) (lf 9298167932724164952142) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 909834883244310596) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 963877533915988008) (lf 9002857874867945439268) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 6862963506918730334248) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 738667311078342668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549821) (lf 127550328922200) (lf 16980549821) (lf 16980549821))) (node (node (lf 1351717) (lf 927848738507571264) (lf 1044928579018211370) (lf 1351717)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1098983322371915796) (lf 942187) (lf 942187)) (node (lf 3211535) (lf 9002893888271801679880) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3211609) (lf 6936714443421567451156) (lf 1138699)) (node (lf 3020201997) (lf 927836086473162768) (lf 103359999164476) (lf 3020201997)) (node (lf 1071978771065200782) (lf 8265123229802647207990) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 7584210991) (lf 1004418177570586674) (lf 7584210991) (lf 7584210991))) (node (node (lf 46731190509587) (lf 107214597963792) (lf 9002947938064399990804) (lf 46731190509587)) (node (lf 7852154917) (lf 6420241642551826022428) (lf 990906273405534288) (lf 7852154917)) (node (lf 134704470319301) (lf 1135023662652325972) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305946681) (lf 111057050353734) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117414157133615939732) (lf 1135014320024813612) (lf 909817290588504100) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 9150368779262130241576) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 105012756267020) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 630578720528236552) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 1008919579315667022) (lf 7674692309255023198258) (lf 96218610196615)) (node (lf 7047012421) (lf 9298023798844391161900) (lf 7047012421) (lf 7047012421)) (node (lf 1990819) (lf 122606552924196) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 9003056017858387312648) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 666609716570521612) (lf 90117)) (node (lf 100617059360903) (lf 963886881576763476) (lf 882803389405626418) (lf 100617059360903)) (node (lf 7047159879) (lf 8043735273822407524396) (lf 7047159879) (lf 7047159879)) (node (lf 7852564549) (lf 936838888822538276) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3178845) (lf 738671708655091732) (lf 10403029131)) (node (lf 11611234469) (lf 1116987273641295888) (lf 7748569363040101335100) (lf 11611234469)) (node (lf 5436465169) (lf 9298023806540972556346) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 1044940128856637490) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 113260637044752) (lf 1044916484390453268) (lf 117108525670547)) (node (lf 3825508373) (lf 8264916049926136627228) (lf 9003056057440805912656) (lf 3825508373)) (node (lf 134705007206549) (lf 9298140915524447191126) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554793) (lf 122609640030278) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 864786796906020910) (lf 9002947946860493013028) (lf 270359)) (node (lf 8389140541) (lf 9150404808059149271080) (lf 8389140541) (lf 8389140541)) (node (lf 121510733455517) (lf 936853735249412108) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 666607517547266056) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3440955) (lf 6936741460621285212172) (lf 1597575)) (node (lf 2751766537) (lf 1135024766928781398) (lf 936852081955274808) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 1116987273641852972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798663) (lf 105014500982822) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3342691) (lf 801722102230433812) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 102262098051088) (lf 1098986069003124804) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 8043744292016778559552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 12818513976) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805747849) (lf 878294296783290396) (lf 765702102512386084) (lf 10805747849)) (node (lf 855784546461073558) (lf 9298023790048298139676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135254830145746) (lf 105013293342740) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980598971) (lf 122609103208522) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826971) (lf 1135002774548742190) (lf 7674692302657953431590) (lf 1826971)) (node (lf 864795044787617948) (lf 8043735271623384268840) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 765686708141637640) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7231970430594467725324) (lf 4630683653)) (node (lf 1400875) (lf 756690501989793808) (lf 127550328717368) (lf 1400875)) (node (lf 13624713357) (lf 9150449847353957941294) (lf 13624713357) (lf 13624713357)) (node (lf 1117020816129425576) (lf 122606955462698) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706443) (lf 3506553) (lf 7453331363877431509012) (lf 13892706443)) (node (lf 4362444817) (lf 1008922871206674448) (lf 9003056050843736145988) (lf 4362444817)) (node (lf 8929206034056095482002) (lf 8265096221399022469198) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 1004418178241675324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 936838887815708708) (lf 14698111123)) (node (lf 33539064487979) (lf 981870488190664732) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 909801897895477256) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824769596) (lf 1044949475577888848) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1581217) (lf 878307492936286266) (lf 1098971775351849002) (lf 1581217)) (node (lf 96718788228421268288241696) (lf 1116985074618597416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345375905) (lf 936830092729516052) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326211) (lf 1098953083654176776) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 8117504218126684389388) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 954855485616750608) (lf 1099005860212703288) (lf 8633859947400709554314)) (node (lf 61028331806795) (lf 7822284278442500816950) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 860290894866645042) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3539327) (lf 945837291111759892) (lf 5570453523)) (node (lf 1089971177395601554) (lf 1135043453861691408) (lf 1044956066809086022) (lf 1089971177395601554)) (node (lf 48933972254741) (lf 963886876006727764) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 1004418178778546244) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 878297596391964716) (lf 8560172045895129923620) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 8043555127638289121320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1004396184787566604) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 1044957723861254236) (lf 1056879) (lf 1056879))) (node (node (lf 774711505958748292) (lf 1008911880586788928) (lf 990885382684606506) (lf 774711505958748292)) (node (lf 14295801989) (lf 9150404810258172526636) (lf 14295801989) (lf 14295801989)) (node (lf 1990885) (lf 860285396368900132) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 1098953083654291464) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 6936714439023520940044) (lf 90119)) (node (lf 8486322024707362447522) (lf 1008922875703066708) (lf 1098976173398474802) (lf 8486322024707362447522)) (node (lf 7047094341) (lf 9298113870836938735660) (lf 7047094341) (lf 7047094341)) (node (lf 16443580645) (lf 105014367027236) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3318163) (lf 7231871355800711905300) (lf 13624270987)) (node (lf 103915460010125) (lf 864786790262095888) (lf 9002947960054632546364) (lf 103915460010125)) (node (lf 7584096337) (lf 9298113878533520130106) (lf 7584096337) (lf 7584096337)) (node (lf 1076488969238724782) (lf 122608163455032) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670533) (lf 117658683621392) (lf 9003056024455457079316) (lf 117108525670533)) (node (lf 7852236837) (lf 6862972507520915324956) (lf 8560280157574954451026) (lf 7852236837)) (node (lf 1098999269653364884) (lf 1117010363386036310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477940) (lf 120952655151174) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 221199) (lf 954858789453594670) (lf 1044925280483475492) (lf 221199)) (node (lf 8389107757) (lf 9150422822457658785832) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 105012756414476) (lf 15101305045) (lf 15101305045)) (node (lf 1958079) (lf 6936714436824497684488) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8560054939110678544396) (lf 1335443)) (node (lf 3825541129) (lf 119859854573658) (lf 107756837699640) (lf 3825541129)) (node (lf 14698537163) (lf 7084369475098456277038) (lf 14698537163) (lf 14698537163)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 3441009) (lf 8560090972305744085012) (lf 10537246853)) (node (lf 4362461229) (lf 963875879145439248) (lf 936856480538820676) (lf 4362461229)) (node (lf 120410953392339) (lf 9298122889031309770816) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 127558314950712) (lf 16846315699) (lf 16846315699))) (node (node (lf 10067542152) (lf 837759151358033948) (lf 6936777502612443775012) (lf 10067542152)) (node (lf 9076653868811560468630) (lf 927827292662120476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 860264503768612872) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250171) (lf 1044957722653294666) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564815) (lf 878307492667850806) (lf 9002893904764476096550) (lf 1564815)) (node (lf 1135012671898615964) (lf 9298113868637915480104) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1843423) (lf 1004400583371014164) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 7231925392399170682888) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 8117414146134136815628) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 864776894657298448) (lf 945870276460675128) (lf 90068884532266470469812234)) (node (lf 14832771269) (lf 8043735274921919152174) (lf 14832771269) (lf 14832771269)) (node (lf 136355080077480) (lf 1004410480452206634) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 927837190347636870) (lf 3375485) (lf 8117414150532183326740) (lf 927837190347636870)) (node (lf 7583834153) (lf 981902372551442448) (lf 1098989367538040902) (lf 7583834153)) (node (lf 64327403610195) (lf 963883577471844430) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513108) (lf 1044957721713770556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 837761900606865448) (lf 1044925280483213348) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 9150593952646429409308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 74773166751752) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598973) (lf 1099000918584492112) (lf 16980598973) (lf 16980598973))) (node (node (lf 319523) (lf 981891933633462330) (lf 846770194340085802) (lf 319523)) (node (lf 1597507) (lf 7084333445201925619756) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 105013293285396) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293449) (lf 846751502642413576) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 990868890010189836) (lf 11208417415)) (node (lf 3020251173) (lf 92366493253648) (lf 882808886963765308) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 9298023804341949300790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072805) (lf 1004410480989077554) (lf 2072805) (lf 2072805))) (node (node (lf 14161191059) (lf 92369915805712) (lf 7674755343157132083220) (lf 14161191059)) (node (lf 3825623077) (lf 7084306414808068325404) (lf 945866978328461386) (lf 3825623077)) (node (lf 64327672045589) (lf 981901274516242516) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 954870334929666092) (lf 945846087204782116) (lf 121506840682645)) (node (lf 4362575931) (lf 9297933724652820332584) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 105012756152332) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 1099005865245966440) (lf 1007711) (lf 1007711))) (node (node (lf 1026915284114751620) (lf 1116999922857476160) (lf 882803388063350834) (lf 1026915284114751620)) (node (lf 5302181895) (lf 7600923344060025405484) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 860290893927120932) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7748371178268217606156) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1135023667417153620) (lf 9002947954557074407474) (lf 1384489)) (node (lf 7046995977) (lf 9150548925446248644652) (lf 7046995977) (lf 7046995977)) (node (lf 1876165) (lf 1004423674189283364) (lf 1876165) (lf 1876165))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 6936741465019331723284) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 95665028186128) (lf 1044938474623008828) (lf 846771849111306380)) (node (lf 12396716473473078771728) (lf 927847083871420480) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577380161132323209296) (lf 12818366520) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237139) (lf 123156241842192) (lf 7674593222366639472676) (lf 1237139)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1098999263142838360) (lf 1499191)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 134153237332038) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 981880387217866798) (lf 9003056033251550101540) (lf 1319067)) (node (lf 139101174472891) (lf 8043645199630836695080) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304989) (lf 1004423672578670604) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 738665111585325064) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3547567) (lf 846753699786588172) (lf 872488965)) (node (lf 128104447402149) (lf 1117015863829921888) (lf 990899676335603768) (lf 128104447402149)) (node (lf 15772246155) (lf 7084387489496965791790) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 936839988334166054) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3178869) (lf 81368558534676) (lf 1171471)) (node (lf 3154452497) (lf 1116998268757737488) (lf 945863679793578052) (lf 3154452497)) (node (lf 120410819158163) (lf 1008911877164236864) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 882808887433527356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 7748434241857140441124) (lf 3959660571)) (node (lf 35737953558569) (lf 954848890426392604) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769431) (lf 122604673761288) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084829) (lf 945870277333106768) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 9002956955159259398182) (lf 4362346525)) (node (lf 516143) (lf 9150548923247225389096) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1004406080929234964) (lf 1843297) (lf 1843297)) (node (lf 1157563659344150720) (lf 8560090965708674318344) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 7674728317161321299980) (lf 13221601413)) (node (lf 102815948431499) (lf 1116978477548142608) (lf 1098992666072973368) (lf 102815948431499)) (node (lf 14832771213) (lf 963865985285799982) (lf 14832771213) (lf 14832771213)) (node (lf 13355992209000575352874) (lf 936853737262678058) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5435957261) (lf 3473789) (lf 7674728321559367811092) (lf 5435957261)) (node (lf 11216124835160998084624) (lf 119854284357648) (lf 1044949469739221062) (lf 11216124835160998084624)) (node (lf 51132995624981) (lf 9298140911126400680014) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 107758515437636) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237020685) (lf 927848736896958504) (lf 7674692301558441803812) (lf 51129237020685)) (node (lf 103916399648939) (lf 9298275991627431346204) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 860268902083624972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050813) (lf 1099000918718709842) (lf 17249050813) (lf 17249050813))) (node (node (lf 1368227) (lf 1135009371618508858) (lf 8560172049193664806954) (lf 1368227)) (node (lf 680003) (lf 783720900679024684) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1004423673115541524) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 7748515291257270468616) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11342520455) (lf 3473751) (lf 9003001976861882023948) (lf 11342520455)) (node (lf 24741897609229) (lf 819749693805658128) (lf 909830483788480572) (lf 24741897609229)) (node (lf 1071978771065200842) (lf 9298113876334496874550) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 138554170441900) (lf 936853737799548978) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 14161436819) (lf 95668450738192) (lf 7748569341049868779540) (lf 14161436819)) (node (lf 4094058517) (lf 756690506821730332) (lf 9003056054142271029322) (lf 4094058517)) (node (lf 121510330785989) (lf 9150593983432754987092) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730829) (lf 107213927350316) (lf 1098968476817080356) (lf 121508719730829)) (node (lf 4094124077) (lf 7895990182247599030312) (lf 4094124077) (lf 4094124077)) (node (lf 12839366271999406669852) (lf 882810539720867852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105591) (lf 6936606350433440595976) (lf 2105591) (lf 2105591))) (node (node (lf 88859811084653856798556166) (lf 963883583041880142) (lf 97862440910898) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1004410480049553444) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1044909887320686600) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 9002749775282748817420) (lf 1335429)) (node (lf 2751782921) (lf 117658683834454) (lf 1098976173398622258) (lf 2751782921)) (node (lf 7047159817) (lf 9298140892434703007788) (lf 7047159817) (lf 7047159817)) (node (lf 15369543845) (lf 1098968476817285156) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 3162467) (lf 9002776801278559600660) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 1008906378532012048) (lf 936856480001867844) (lf 96218744414351)) (node (lf 50033618231379) (lf 8265096213702441074752) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 114362027737144) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 136352529055760) (lf 6936741473815424745508) (lf 12282159251)) (node (lf 65424633258007) (lf 9297996768450533867548) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 1117015860944175200) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 936859779543466058) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826977) (lf 95668451278894) (lf 91264163184678) (lf 1826977)) (node (lf 106115557073053) (lf 7896134297435675148328) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717661) (lf 1098983321835044876) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 747672310840082440) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 76971719983116) (lf 1409392645)) (node (lf 127554691580068) (lf 136352529055856) (lf 114354578571320) (lf 127554691580068)) (node (lf 14832771275) (lf 7822284274044454305838) (lf 14832771275) (lf 14832771275)) (node (lf 8121032745) (lf 1004423674323501094) (lf 8121032745) (lf 8121032745))) (node (node (lf 5301723143) (lf 3252619) (lf 1044916484390191124) (lf 5301723143)) (node (lf 7583686673) (lf 1008919572671741968) (lf 990899676335767620) (lf 7583686673)) (node (lf 8929206034056162730178) (lf 1135012667536048192) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 1004413780195098684) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 9002812838871671652388) (lf 10537361547)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 8120901717) (lf 105012487831560) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 122609505861712) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6510092321) (lf 1116999922186387510) (lf 846770192461004842) (lf 6510092321)) (node (lf 1564847) (lf 9298140890235679752232) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537184) (lf 81370236370964) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 936823494652919816) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3490127) (lf 76971720097804) (lf 1105927)) (node (lf 129204361715851) (lf 819747494782369808) (lf 120952453791800) (lf 129204361715851)) (node (lf 1810573) (lf 1008901981559586862) (lf 1810573) (lf 1810573)) (node (lf 1925291) (lf 122606955724842) (lf 1925291) (lf 1925291))) (node (node (lf 3422724115) (lf 3383707) (lf 8560172037099036901396) (lf 3422724115)) (node (lf 133602945163411) (lf 1117015860944044048) (lf 1098993765584617542) (lf 133602945163411)) (node (lf 51133264076869) (lf 1117005965339525198) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 1004413780731969604) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 1008913530189774888) (lf 882795691616272420) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 7084324435803647606824) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 1004392886252634124) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 127558314950744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3020234789) (lf 954870336271843392) (lf 1098971775351963690) (lf 3020234789)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 1099000914557960212) (lf 942115) (lf 942115)) (node (lf 3457297) (lf 936823494653034504) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885787659) (lf 3359067) (lf 7231862348601457147924) (lf 2885787659)) (node (lf 4094009357) (lf 954857684640038928) (lf 1044938474622861372) (lf 4094009357)) (node (lf 1071978770998050958) (lf 9298140897932261146678) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960527) (lf 105015306551346) (lf 7449960527) (lf 7449960527))) (node (node (lf 5704491029) (lf 102265520603152) (lf 945837291514511380) (lf 5704491029)) (node (lf 7852154901) (lf 6715389547731715719196) (lf 1044949469739286608) (lf 7852154901)) (node (lf 117112149942421) (lf 9298276022413756923988) (lf 117112149942421) (lf 117112149942421)) (node (lf 66527500640313) (lf 122609103093830) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 7748569349845961801764) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 76972189859852) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 8559919828922833928200) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 113260637323342) (lf 9002857882564526833714) (lf 127005338443943)) (node (lf 4765294601) (lf 8043708252224643252268) (lf 4765294601) (lf 4765294601)) (node (lf 8929278100447367282850) (lf 909832139095752740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 6936642381429482881036) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 9002677717688710758412) (lf 155653)) (node (lf 127005875364007) (lf 981901273039798307) (lf 9002893911361545863218) (lf 127005875364007)) (node (lf 5973270537) (lf 8265096202707324796972) (lf 5973270537) (lf 5973270537)) (node (lf 7852564517) (lf 1004417077119418404) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3244381) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 103915460059277) (lf 1135001672419213328) (lf 936852082492309564) (lf 103915460059277)) (node (lf 62128917192783) (lf 7896134307331279798330) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 113262784528400) (lf 1098959680724205588) (lf 10537312389)) (node (lf 7852204069) (lf 774704905331245084) (lf 990907372917162066) (lf 7852204069)) (node (lf 134704470204565) (lf 1008923971792142422) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283625) (lf 12818513990) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270351) (lf 878307492130979886) (lf 945846087607533604) (lf 270351)) (node (lf 35738221912093) (lf 7084387486198430908456) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353243) (lf 936825694683004940) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7231889365801174908940) (lf 1204363)) (node (lf 7046766629) (lf 1008926174237950042) (lf 103359999082552) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 1135001672419770412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6912794663) (lf 122606687027238) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3506539) (lf 7674647256766074994708) (lf 10537246859)) (node (lf 1071961176664227982) (lf 1135009369000722448) (lf 7674755369545411149892) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 8265105220901695832128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 14965997624) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970997764232) (lf 878296495806578716) (lf 8560054952304818077732) (lf 87970997764232)) (node (lf 1107989974220161190) (lf 7896134290838605381660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060220809366) (lf 122607492390962) (lf 122060220809366) (lf 122060220809366)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 1135014320159031342) (lf 846767995316830246) (lf 1237135)) (node (lf 1135012671898730668) (lf 8265096200508301541416) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 778331) (lf 860278798225293332) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 7674611221371986198536) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 846753700457709580) (lf 4630814725)) (node (lf 32438747504683) (lf 774704900767711248) (lf 134148203790392) (lf 32438747504683)) (node (lf 1810635) (lf 9298023799943902789678) (lf 1810635) (lf 1810635)) (node (lf 128108541542568) (lf 860290894329774122) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745222791) (lf 3539321) (lf 7674692292762348781588) (lf 11745222791)) (node (lf 7583834157) (lf 116555749425168) (lf 936859778536783942) (lf 7583834157)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 105015977639996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 945846087204667428) (lf 12550627467)) (node (lf 32439015923739) (lf 9150566931048665137180) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978131) (lf 936853734980976648) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599029) (lf 1044949469739343952) (lf 16980599029) (lf 16980599029))) (node (node (lf 1843361) (lf 927848738104918074) (lf 7231970447087142141994) (lf 1843361)) (node (lf 106115624304800) (lf 1134999473396514856) (lf 106115624304800) (lf 106115624304800)) (node (lf 1153045214564942032) (lf 1004417076045676564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 7231970428395444469768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 9002947933666353479692) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 963862685005709328) (lf 882808885755805756) (lf 8633913990596238000266)) (node (lf 44535523139599) (lf 8265006136212335362102) (lf 44535523139599) (lf 44535523139599)) (node (lf 2072811) (lf 846774592856358962) (lf 2072811) (lf 2072811))) (node (node (lf 10134659219) (lf 123158389325859) (lf 81369766608916) (lf 10134659219)) (node (lf 1089973376418857106) (lf 6346436651858344083484) (lf 1098999263142838342) (lf 1089973376418857106)) (node (lf 64327403610133) (lf 9150548947436481200212) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 107758515585092) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 878304193461829676) (lf 9002893903664964468772) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 8264916056523206393896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 860285394758287372) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 1098999268176199772) (lf 1056863) (lf 1056863))) (node (node (lf 1026915284316102818) (lf 1008913531800387648) (lf 1044928579018358826) (lf 1026915284316102818)) (node (lf 1026937276495052932) (lf 7084387488397454164012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 1004400584444756004) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 909801897425715208) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 7231862344203410636812) (lf 155655)) (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 9002920932959310135346) (lf 8486285992611741450374)) (node (lf 5436383241) (lf 8043744281021662281772) (lf 5436383241) (lf 5436383241)) (node (lf 15638241477) (lf 122606553071652) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3375457) (lf 7748380189865518874644) (lf 11476885643)) (node (lf 12684992677) (lf 954858784151683088) (lf 945859281747066940) (lf 12684992677)) (node (lf 6510223377) (lf 8043744288718243676218) (lf 6510223377) (lf 6510223377)) (node (lf 7584211049) (lf 107764957872184) (lf 7584211049) (lf 7584211049))) (node (node (lf 954848892909928580) (lf 117660831105040) (lf 747687701855387684) (lf 954848892909928580)) (node (lf 7852236821) (lf 7084333436405832597532) (lf 9003002015344788996178) (lf 7852236821)) (node (lf 1098995421161226388) (lf 9298276023513268551766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708437736) (lf 122610311200838) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 778267) (lf 954870335063883822) (lf 1098968476817227812) (lf 778267)) (node (lf 8389107741) (lf 7600923341861002149928) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218709) (lf 76972190007308) (lf 139103322218709) (lf 139103322218709)) (node (lf 1827007) (lf 7231862342004387381256) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9002776796880513089548) (lf 1597587)) (node (lf 7046897705) (lf 1135026965952036954) (lf 936856480001851448) (lf 7046897705)) (node (lf 15772278987) (lf 7822239238048180518958) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988677) (lf 3457393) (lf 9002812830075578630164) (lf 11610988677)) (node (lf 3154485265) (lf 981890277923356688) (lf 8117504248913009967172) (lf 3154485265)) (node (lf 133605092925651) (lf 8265123235300205346880) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 134153237332024) (lf 16309182643) (lf 16309182643))) (node (node (lf 10738647176) (lf 878304192388087836) (lf 7231925407792333471780) (lf 10738647176)) (node (lf 4362543159) (lf 7896161312436369653788) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 630578720997998600) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 1098989367538212938) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826959) (lf 927848737836482614) (lf 91265371258918) (lf 1826959)) (node (lf 532543) (lf 8043744278822639026216) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 122605479067668) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 801715505160667144) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 8560136003903971360780) (lf 13221568645)) (node (lf 102816082665643) (lf 981870486713761808) (lf 114355115524152) (lf 102816082665643)) (node (lf 1712325) (lf 8265096203806836424750) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 105014769532970) (lf 1925227) (lf 1925227))) (node (node (lf 1140973581) (lf 3391869) (lf 8560136008302017871892) (lf 1140973581)) (node (lf 7583637521) (lf 1008923970718318608) (lf 945870276460675142) (lf 7583637521)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 1098981670956818492) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51129237069837) (lf 878304193193394216) (lf 1098968476816965668) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 990866691188293640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050869) (lf 122609640079442) (lf 17249050869) (lf 17249050869))) (node (node (lf 352291) (lf 1008913531397734458) (lf 882798990151155754) (lf 352291)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 81370236518420) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178765) (lf 8560136001704948105224) (lf 3178765) (lf 3178765)))) (node (node (node (lf 747680011046158471) (lf 3359063) (lf 1044912086343942156) (lf 747680011046158471)) (node (lf 4094009387) (lf 1116985074618007568) (lf 8117450201319434911804) (lf 4094009387)) (node (lf 100949364644900102929432590) (lf 8043735279319965663286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980418733) (lf 105015306403890) (lf 16980418733) (lf 16980418733))) (node (node (lf 12013723795) (lf 107213658325008) (lf 7748542319452104507412) (lf 12013723795)) (node (lf 3825623061) (lf 7822176177757792567324) (lf 9002956974950468698186) (lf 3825623061)) (node (lf 64327135043605) (lf 9150566961834990714964) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1044942878508122180) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 963877534184423468) (lf 90165859631140) (lf 103914386137229)) (node (lf 35738222026797) (lf 6715398561528040243240) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 122604942196748) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 1099005867393450088) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 97861232951346) (lf 1368103)) (node (lf 6912925767) (lf 7822284272944942678060) (lf 6912925767) (lf 6912925767)) (node (lf 1892547) (lf 1004406082002976804) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9002947931467330224136) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 738667310608580620) (lf 1106053)) (node (lf 2751782949) (lf 981902379597906006) (lf 945853784188928050) (lf 2751782949)) (node (lf 7047159889) (lf 8265123224305089069100) (lf 7047159889) (lf 7047159889)) (node (lf 1876133) (lf 1044940127917113380) (lf 1876133) (lf 1876133))) (node (node (lf 1155085) (lf 3490145) (lf 765693305211404308) (lf 1155085)) (node (lf 1433647) (lf 1116988373152940048) (lf 1098981670956761148) (lf 1433647)) (node (lf 15101206735) (lf 9298086860234290741312) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 14965850168) (lf 1990771) (lf 1990771))) (node (node (lf 1237127) (lf 123158389325840) (lf 747687704002871332) (lf 1237127)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 1099005860212703320) (lf 31339772796967)) (node (lf 48934106587207) (lf 1117012562409291866) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 134148203995206) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 981891932828155950) (lf 6936777503711955402790) (lf 1319063)) (node (lf 103916399599773) (lf 864783494948585512) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218653) (lf 1044940126306500620) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 8117306057544056471560) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 882782497342423052) (lf 1409359877)) (node (lf 128104447402121) (lf 1117015865977405536) (lf 1044942872669356088) (lf 128104447402121)) (node (lf 129207314800843) (lf 7822257252446690033710) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 91265841168422) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154255887) (lf 3228021) (lf 936830091722686484) (lf 3154255887)) (node (lf 7583686697) (lf 1135012667535654928) (lf 8117513256112264724548) (lf 7583686697)) (node (lf 133604958691475) (lf 9150593972437638709312) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389599349) (lf 1004410481660166204) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 801730899531415588) (lf 6107144219)) (node (lf 66524816023607) (lf 9150539909450900865052) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 846751503112175624) (lf 8120901719) (lf 8120901719)) (node (lf 70926889558109) (lf 1004418179583852624) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 990883183661350950) (lf 6509830173)) (node (lf 1581247) (lf 9298122875837170237480) (lf 1581247) (lf 1581247)) (node (lf 53332555800657) (lf 882810540257738772) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 882782498684698636) (lf 11074183301)) (node (lf 129205167038635) (lf 1134992876326060048) (lf 115454627168312) (lf 129205167038635)) (node (lf 1712269) (lf 8265123225404600696878) (lf 1712269) (lf 1712269)) (node (lf 1958123) (lf 936842187357421610) (lf 1958123) (lf 1958123))) (node (node (lf 5435957257) (lf 3506557) (lf 7748515297854340235284) (lf 5435957257)) (node (lf 1466419) (lf 1117012562409111568) (lf 1098992666072973382) (lf 1466419)) (node (lf 64327135158341) (lf 1008919573745631310) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 122608700407876) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51131384569877) (lf 954870334661230632) (lf 846766895805202468) (lf 51131384569877)) (node (lf 103916399648923) (lf 6420241649148895789096) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1004384090159480844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 120952655151192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 936842186350706730) (lf 1400995)) (node (lf 1614019) (lf 9150368781461153497132) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1044940126843371540) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 882780299661443080) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342520453) (lf 3490135) (lf 6567779561946705330196) (lf 11342520453)) (node (lf 33538124898317) (lf 837764092583575568) (lf 936852081955356732) (lf 33538124898317)) (node (lf 999913480378728590) (lf 8043744286519220420662) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1957999) (lf 936846585403932722) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 107214061027344) (lf 936830092259754004) (lf 7748434236364146507923)) (node (lf 7852236851) (lf 9150341751067296202780) (lf 945870276863344720) (lf 7852236851)) (node (lf 134705007206611) (lf 9298167936022699835476) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077785) (lf 1098986069003329604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6936696433977169445004) (lf 1116987276527599660) (lf 7674755351953225105444) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 8264925063722461151272) (lf 4094124061) (lf 4094124061)) (node (lf 12839492372788973043740) (lf 882782499154460684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105583) (lf 7231754255613330292744) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120682653817520134) (lf 981897981551394894) (lf 990889780730855474) (lf 88859811120682653817520134)) (node (lf 5436399685) (lf 864785693971841068) (lf 5436399685) (lf 5436399685)) (node (lf 1925283) (lf 90164651614244) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1098953083654438920) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 6936723446222775697420) (lf 1597573)) (node (lf 7046766631) (lf 117660831318102) (lf 9003001997752602951730) (lf 7046766631)) (node (lf 12101532535098593296392) (lf 1008900882047959084) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7047274567) (lf 1099000915631702052) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997286160605194) (lf 3228003) (lf 801722101290909716) (lf 9887652997286160605194)) (node (lf 131403384971431) (lf 100063074762768) (lf 107758045675588) (lf 131403384971431)) (node (lf 63228026216531) (lf 954868681635692608) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 114355585286200) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 138549404860432) (lf 765702101304426532) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1135030259722092640) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 1004417079669555274) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 107214061568046) (lf 936839987327336486) (lf 1269911)) (node (lf 139101174472877) (lf 8265069178910537269288) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353181) (lf 1098955282677751820) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 8560036922513145774088) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 990868890009927692) (lf 2483134469)) (node (lf 1044928033423917192) (lf 138549404860528) (lf 115454224416824) (lf 1044928033423917192)) (node (lf 1712331) (lf 7896071250339426730030) (lf 1712331) (lf 1712331)) (node (lf 136904835915945) (lf 1098983323579875366) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301985295) (lf 3375481) (lf 1098959680723943444) (lf 5301985295)) (node (lf 4362444841) (lf 113257214492688) (lf 1044942872669519940) (lf 4362444841)) (node (lf 8043744303020015894674) (lf 9298276011418640646208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 936853738470637628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550643867) (lf 89620667564060) (lf 846766893926121508) (lf 12550643867)) (node (lf 8120639529) (lf 9150548916650155622428) (lf 8120639529) (lf 8120639529)) (node (lf 8120967257) (lf 74773166604296) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658288700) (lf 990906280049344592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 1135007172595253302) (lf 93463186440234) (lf 1319069)) (node (lf 1581121) (lf 1008898683024703528) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 122605479182356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 74772696727560) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 1044912086343794700) (lf 2617319431)) (node (lf 129205167022219) (lf 837761893560287248) (lf 127550328864824) (lf 129205167022219)) (node (lf 990906280788394124) (lf 9150593962542034059310) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943819) (lf 990896932791222314) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3408255) (lf 9002893894868871446548) (lf 5570207763)) (node (lf 133603213598867) (lf 1135030259721961488) (lf 120952453791814) (lf 133603213598867)) (node (lf 64327672078421) (lf 1135020364117442638) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 936856487451033668) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 92369916395560) (lf 7674728330355460833316) (lf 85837127663780156267462668)) (node (lf 138001260044443) (lf 7600833269868454576168) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 860278797688422412) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980353213) (lf 134153237332056) (lf 16980353213) (lf 16980353213))) (node (node (lf 88255274378863047984037892) (lf 963875884313002048) (lf 8560226092389193351210) (lf 88255274378863047984037892)) (node (lf 6778691653) (lf 8043600165833586163756) (lf 6778691653) (lf 6778691653)) (node (lf 106994141370981130044981282) (lf 860278799299035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 74772696842248) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 738671707447132180) (lf 5033271307)) (node (lf 33538124849165) (lf 963864884028997648) (lf 7674755365147364638780) (lf 33538124849165)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 122607492595762) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981046450943836164) (lf 107214866432016) (lf 8117513229723985657876) (lf 10182981046450943836164)) (node (lf 4094107685) (lf 7084324429206577840156) (lf 1098992666073038928) (lf 4094107685)) (node (lf 134704470319253) (lf 8265123247394833252438) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943320) (lf 114362027737158) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414155484147122316) (lf 878301994572759086) (lf 936838888352776228) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 7084369471799921393704) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 122604942311436) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 6936642379230459625480) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 113262784806990) (lf 882803388197666866) (lf 100616656707719)) (node (lf 5973352519) (lf 8265069181109560524844) (lf 5973352519) (lf 5973352519)) (node (lf 7852597349) (lf 909817291058266148) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 666609715362562060) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 6272631652368769122316) (lf 286725)) (node (lf 127005338427527) (lf 981901280086278228) (lf 936846584397217842) (lf 127005338427527)) (node (lf 7047012361) (lf 954857686519414828) (lf 7047012361) (lf 7047012361)) (node (lf 6778560549) (lf 945860936114782244) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3277149) (lf 9002749779680795328532) (lf 13624254603)) (node (lf 12684992683) (lf 819750793317302288) (lf 8117504244514963456060) (lf 12684992683)) (node (lf 53331750412305) (lf 8043735281518988918842) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 116559171977232) (lf 8560280123490093989908) (lf 14295474325)) (node (lf 7852204053) (lf 9150359765465805717532) (lf 1044950569250914386) (lf 7852204053)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284712) (lf 6376063046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778273) (lf 927837191689322542) (lf 9002956954059747770404) (lf 778273)) (node (lf 68723839311901) (lf 7896044225443127574568) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853149) (lf 1004417075508805644) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 6125057697579801018376) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7674611223571009454092) (lf 1335435)) (node (lf 57728185999397) (lf 1008926176385433690) (lf 1044938474622779448) (lf 57728185999397)) (node (lf 12175328519691862294538) (lf 9298276000423524368428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040927463) (lf 860290894061338662) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3285391) (lf 7748434233061047418900) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 927847081589604368) (lf 909834882774548548) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 963875880890449984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 122610311200824) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970997764232) (lf 783715955829489692) (lf 9002776810074652622884) (lf 87970997764232)) (node (lf 1107989974220161174) (lf 8043708243428550230044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108007568553951382) (lf 122608163479612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 878304194132918326) (lf 7674728331454972461094) (lf 1564823)) (node (lf 1135012671898730652) (lf 954855487496159272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 860280997248581652) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 765686709349597192) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 7674692288364302270476) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 783712100156669968) (lf 936859778536783928) (lf 90067113590792198824411146)) (node (lf 14832722061) (lf 927837188266770478) (lf 14832722061) (lf 14832722061)) (node (lf 1117020816129425576) (lf 882810541734133802) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706439) (lf 3187075) (lf 7748479269057321205780) (lf 13892706439)) (node (lf 7583670289) (lf 1117009263874179088) (lf 945866977925742662) (lf 7583670289)) (node (lf 51133264076883) (lf 8043744299713359953998) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641205973) (lf 122608163684412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111115) (lf 774711505823563816) (lf 90165859516452) (lf 14698111115)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 936823495659749384) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 1044957723055947856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15101075617) (lf 954870335869190202) (lf 846770193132126250) (lf 15101075617)) (node (lf 1153027620231151776) (lf 9298275998224501112872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1013431976714698912) (lf 945860935041040404) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211529) (lf 846751501434454024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 945832893468000268) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 981877083783626768) (lf 7674728343549600366652) (lf 8633913991695749628042)) (node (lf 61028331806791) (lf 864791191529979958) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980467885) (lf 1004406082942500914) (lf 16980467885) (lf 16980467885))) (node (node (lf 10403094675) (lf 89620666875920) (lf 990873288056553492) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 6420223628153316507676) (lf 1099005860212703302) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 9298122900026426048596) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 122608700555332) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 864785697394393132) (lf 909817289648947236) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 774711502401011752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 801717705861644300) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1098999263142862940) (lf 1007735) (lf 1007735))) (node (node (lf 8412490009117514285188) (lf 105564055928896) (lf 9003001993354556440618) (lf 8412490009117514285188)) (node (lf 5839118407) (lf 7822257251347178405932) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 105014366765092) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 936823495189987336) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 738667309400621068) (lf 155659)) (node (lf 8486322021408760414342) (lf 116561319690324) (lf 936846584934170674) (lf 8486322021408760414342)) (node (lf 7047159877) (lf 8265105209906579554348) (lf 7047159877) (lf 7047159877)) (node (lf 15638241445) (lf 990896932388569124) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624369291) (lf 3408225) (lf 747678907909849108) (lf 13624369291)) (node (lf 11611185293) (lf 963865983540641808) (lf 9002956967253887303740) (lf 11611185293)) (node (lf 7583965201) (lf 8265105217603160948794) (lf 7583965201) (lf 7583965201)) (node (lf 7584211025) (lf 107758515421240) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 119857706909712) (lf 6936723459416915230756) (lf 1237015)) (node (lf 7852040213) (lf 7822203199355556839452) (lf 9003056058540317540434) (lf 7852040213)) (node (lf 9003002017000365523092) (lf 1008926170815397978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754200477928) (lf 127556167467078) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 188431) (lf 963865988708352046) (lf 8560280132286187012132) (lf 188431)) (node (lf 106115557187757) (lf 7822284270745919422504) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890928797) (lf 122604942458892) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 738665110377365512) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 6936777489418304241676) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 123156241973344) (lf 945863679390810168) (lf 7046766601)) (node (lf 13893197963) (lf 819750797209681966) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 122606687141926) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611119757) (lf 3482023) (lf 846758097833099284) (lf 11611119757)) (node (lf 7583686701) (lf 1008911876090232848) (lf 8560226106682844512324) (lf 7583686701)) (node (lf 118211795902611) (lf 981890279399964736) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 134155384815672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10738630792) (lf 864780749122306076) (lf 801730898323456036) (lf 10738630792)) (node (lf 3825655849) (lf 8043735265026314502172) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882133) (lf 860278797419986952) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 1099000918181838922) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 954870335600754742) (lf 8560226090190170095654) (lf 8191210140627507527822)) (node (lf 516155) (lf 8265105207707556298792) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 860290892853379092) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 7674647250169005228040) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 9002857861673805905932) (lf 10000375941)) (node (lf 96218878664843) (lf 1008892084880637968) (lf 990906273405468728) (lf 96218878664843)) (node (lf 14027366541) (lf 954858786031042606) (lf 14027366541) (lf 14027366541)) (node (lf 8255266891) (lf 909832139498405930) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957193) (lf 3416479) (lf 9002857866071852417044) (lf 1140957193)) (node (lf 7583834129) (lf 117655261069328) (lf 114355115524166) (lf 7583834129)) (node (lf 51132995625029) (lf 8265123242996786741326) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 1099000917242314812) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51129505521677) (lf 864783498371137576) (lf 7231970443788607258660) (lf 51129505521677)) (node (lf 94905178124558541550600218) (lf 1116978477548830748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 1004423677276291154) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 417827) (lf 102265521045562) (lf 7674728333653995716650) (lf 417827)) (node (lf 581699) (lf 8043564137036567134252) (lf 581699) (lf 581699)) (node (lf 843877) (lf 122605479329812) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 882780298453483528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1098955282677694476) (lf 1122313)) (node (lf 3020251149) (lf 1134999473395925008) (lf 8560172059089269456956) (lf 3020251149)) (node (lf 114912858300559) (lf 8265096208204882935862) (lf 114912858300559) (lf 114912858300559)) (node (lf 1876141) (lf 122607492448306) (lf 1876141) (lf 1876141))) (node (node (lf 14161207443) (lf 94568939094032) (lf 909808494495481876) (lf 14161207443)) (node (lf 7852204083) (lf 7895963154052764991516) (lf 1044946171204403274) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 9298140914424935563348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 1044942872669577284) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 981891932693938220) (lf 990882084149575716) (lf 121506572181645)) (node (lf 35738222026781) (lf 6862972514117985091624) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 846753702135431180) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 6272523563778688778248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88858040197222780681601030) (lf 1135014321366990912) (lf 936846584397103154) (lf 88858040197222780681601030)) (node (lf 5839052807) (lf 7896071249239915102252) (lf 5839052807) (lf 5839052807)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 945830694444744712) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 8117306059743079727116) (lf 1138821)) (node (lf 57727112241189) (lf 1008923975214694486) (lf 9002956961756329164850) (lf 57727112241189)) (node (lf 5973352457) (lf 981879284283686956) (lf 5973352457) (lf 5973352457)) (node (lf 16443547845) (lf 1044957720103157796) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3514795) (lf 7748398204264028389396) (lf 24740957921293)) (node (lf 3154468903) (lf 1135002771930857488) (lf 9003002003250161090620) (lf 3154468903)) (node (lf 15034097870) (lf 7896161332227578953792) (lf 15034097870) (lf 15034097870)) (node (lf 7852679251) (lf 111057050353720) (lf 7852679251) (lf 7852679251))) (node (node (lf 1499287) (lf 10939662352) (lf 8560036937906308562980) (lf 1499287)) (node (lf 30239992635415) (lf 8043618171436002656284) (lf 9003056064037875679324) (lf 30239992635415)) (node (lf 65426915254355) (lf 1135026961187209306) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 134155384815686) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 1008901984982138926) (lf 9002812839971183280166) (lf 1319055)) (node (lf 139100906021037) (lf 9150449844055423057960) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 1044912086343999500) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 8560027915313891016712) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 76970512023564) (lf 2483101701)) (node (lf 128104447385737) (lf 1135030264486920288) (lf 1098986069003108408) (lf 128104447385737)) (node (lf 8634058124478159274122) (lf 837765195719196718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 990896932522786854) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3277173) (lf 945837291111645204) (lf 5301739535)) (node (lf 4362461201) (lf 963883575726948368) (lf 8560235113882099269700) (lf 4362461201)) (node (lf 133605361377491) (lf 9298167925027583557696) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131093) (lf 122608163536956) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 8117369123332002562084) (lf 6107389979)) (node (lf 66524279136297) (lf 9298113862040845713436) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 882810539452432392) (lf 6510288981) (lf 6510288981)) (node (lf 68727329235005) (lf 114355115524159) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 100066497790006) (lf 6936777505910978658346) (lf 4362346513)) (node (lf 1564859) (lf 8265123222106065813544) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537232) (lf 882786897200971796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 882780298319167496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 8560172032700990390284) (lf 13221666949)) (node (lf 102816082649227) (lf 774711497837576208) (lf 990907372917112888) (lf 102816082649227)) (node (lf 1810629) (lf 981880383795314734) (lf 1810629) (lf 1810629)) (node (lf 2056427) (lf 1004418177033715754) (lf 2056427) (lf 2056427))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 882786896731209748) (lf 82209907356971112272592904)) (node (lf 3959873587) (lf 1135026961187029008) (lf 115454627168326) (lf 3959873587)) (node (lf 46734814781461) (lf 9150593980134220103758) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 963862690173468712) (lf 8560136017098110894116) (lf 51131384569869)) (node (lf 103916399583387) (lf 6715389554328785485864) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 860277698176778252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 122610311200856) (lf 16980549853) (lf 16980549853))) (node (node (lf 1466531) (lf 927847087293972544) (lf 93464394514474) (lf 1466531)) (node (lf 1663171) (lf 9297942734051098345516) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1044957719029415956) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8560172030501967134728) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92368171745412) (lf 3539287) (lf 738671706507608084) (lf 92368171745412)) (node (lf 4094009381) (lf 864785690750451728) (lf 945859281344315452) (lf 4094009381)) (node (lf 8781650092566125297806) (lf 8265105215404137693238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 1004417078058942514) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 100066497314832) (lf 8117504222524730900500) (lf 1220629)) (node (lf 3422855189) (lf 9297915703657241051164) (lf 9002956978249003581520) (lf 3422855189)) (node (lf 121510330785941) (lf 1117009263874408532) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117288054694580748428) (lf 1116999921515298860) (lf 7748542328248197529636) (lf 8117288054694580748428)) (node (lf 8389107771) (lf 783718701655769128) (lf 8389107771) (lf 8389107771)) (node (lf 123709890978005) (lf 1004410478438940684) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105567) (lf 630578719320277000) (lf 2105567) (lf 2105567))) (node (node (lf 100617059377319) (lf 1008919577168183374) (lf 1098976173398360114) (lf 100617059377319)) (node (lf 5973270597) (lf 9150449846254446313516) (lf 5973270597) (lf 5973270597)) (node (lf 1990851) (lf 105014366879780) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 8560280116893024223240) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 747674509863337996) (lf 1138823)) (node (lf 31338833174537) (lf 1117010366271782998) (lf 9003056040948131495986) (lf 31338833174537)) (node (lf 1663051) (lf 9150593961442522431532) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 860280998456541222) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997285959254020) (lf 3260771) (lf 6936777493816350752788) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 1116992771199516688) (lf 990899676335620164) (lf 855780147877691534)) (node (lf 50033618214931) (lf 9150539929242110165056) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 122609505796152) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 138551552344080) (lf 7674611236765148987428) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 8043645193033766928412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9298276029010826690656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 1116988376039227438) (lf 91265371144230) (lf 1269903)) (node (lf 139101174472861) (lf 927833889731887144) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344028) (lf 1099000914021089292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 6936741458422261956616) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 1044912086343680012) (lf 4630618117)) (node (lf 127554691580040) (lf 138551552344176) (lf 5906153528) (lf 127554691580040)) (node (lf 14027415693) (lf 8265006131814288850990) (lf 14027415693) (lf 14027415693)) (node (lf 136904835899561) (lf 860285396771553322) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 7231970434992514236436) (lf 81605370723237347941498886)) (node (lf 3020234769) (lf 1117005965339246608) (lf 1098986069003272260) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 7896161339924160348238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 936852082962071612) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698127515) (lf 107212853608476) (lf 90164651556900) (lf 14698127515)) (node (lf 66524816023593) (lf 9298122869240100470812) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900407449987498068) (lf 122604673875976) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 14020102025499227422780) (lf 990906273606893648) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12953329821) (lf 1135014320695902262) (lf 936842186350592042) (lf 12953329821)) (node (lf 4362575929) (lf 9150593959243499175976) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471083827036192) (lf 1004413777510744084) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 990866690986672136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 1098955282677547020) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 864783491727163408) (lf 134148203937848) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1116988373153480750) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1044940128319766570) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570224147) (lf 3441023) (lf 909808493555925012) (lf 5570224147)) (node (lf 837769598262853778) (lf 136347495825424) (lf 127550328864838) (lf 837769598262853778)) (node (lf 51133264076821) (lf 8043744303011894837332) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 936856481008582724) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736230924) (lf 1134999476013858856) (lf 7748515306650433257508) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 7822194198753371848744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 860280996711710732) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 134148203995224) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 963877535526600768) (lf 9002947950159027896362) (lf 95119098552453)) (node (lf 5704818693) (lf 8264961094718503436332) (lf 5704818693) (lf 5704818693)) (node (lf 1892581) (lf 1004393987374891044) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 990866690986786824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3490139) (lf 7674584206371291693076) (lf 5033517067)) (node (lf 103915460059301) (lf 1008900880973791248) (lf 7748542341442337062972) (lf 103915460059301)) (node (lf 6510223439) (lf 9298167919530025418806) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 990896933328093234) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 105564055535632) (lf 9002956945263654748180) (lf 10537312403)) (node (lf 4094107669) (lf 7822194192156302082076) (lf 8560280156475442823248) (lf 4094107669)) (node (lf 134705007206597) (lf 981902374027870294) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950812216) (lf 114355585286214) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 8117504231320823922724) (lf 8117414157133615890572)) (node (lf 4362575917) (lf 7896026211044618059816) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 909832137485139980) (lf 14832853205) (lf 14832853205)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415))) (node (node (lf 127005875314855) (lf 1117005970372755534) (lf 7674728338052042227762) (lf 127005875314855)) (node (lf 7047094343) (lf 927836088755142700) (lf 7047094343) (lf 7047094343)) (node (lf 7047258181) (lf 1004413778584485924) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c105421183a60842132c1d504c94d16044934485bf075c16f42e383ae0b8a261c3d9098512f61ec84bc8413074c10445298b5e14a2293c5af0a4d0c8e1dc8322864f0ee419346d581821b52173c1d705cd0b860eb82e085cb075c172426783aa099a291c5af0a4514962d78524878b0ed41e245c98b5617222acc5ad0ab115562d685548aa716b42a945578b5a155a2e3c5ab0b8d17162d585c48b9716ac2e553f187b24fc2a17c619273d4ef60e893bca75706fc9d553678b5e4d9a3e3c1d70f8d1fb63f68190a85b182c321942b8bd61b3243ac89710e920664608818a35704f40ba508ba11646aaa14c1bf078d509e0e183c6a84b0314060802ea84717b4011820ca8430ee43728117064d507e2d187a50b7546a615f82c11561423684684cb09ca138486a508da11a136426a90d6a11b43ec27692b2897f0f6425f508ba116423427691a8a117136426a908aa83b06cc1b7813302b14ade27684d9256d506e3ce85a7281e126c43d887d11b6233c446886f275e060c28f54198c12191aa0bc79d0a7215aca019415836a504e44c941182b21fa641987e8a81f04dc38d849b0a99503639183608b7f168c2df540b8a7214bc5d743e5809a0f9280fd08f234a054480f54098772045c19154078b461e749d786fd280b224445fc8c1117d500e2d181b50ad616ea657cc9d194e126c6575401a1ba4afc26692b8a7ff442496084d7261912fe35684bea3670f641ea850c814704ec0518174a35742448d984d7235549c6867928f09ae49c225fc0f3097d0d8e1db8362901b209c40653fd833606a409253fba7da4fe60de819d02f1130607584c0a7ef4fdc26784c722c14fde8c284db22bd4fd67098e09098e38329f9c067041d4fc62d685af09754fbe317862d0f1d4fb60de8124a7d70aec62153e987b203ac25f53e78e460d8a9f2c3d9097d1f2e44587caa7c7045c19453e1a5464aa423092b0a7bf074c315820a86cb0edc1b253dd876e1c8c1b253db827a05ea9ecc7930d6a1cf2152c3bb05494f5e1da81bf078907ae0e8861903d5091e0e6807b048d4f5615093d38d0e1a0c2fd53d1839a01ec12553cfa79e4af4203929ca79f104c1fd92de87931ec41e453cd81a603547b853cb8ef61dc438753c98f2a1cf29e3c3b70d3e1a8c1b3535387a219449a993c2a78b0edc34f86a306c14f0e0e6807f04954f060e8828b276d20ee445883aa77f064c0ce812ca77b186c02c81e8a777186436653b980a2078a9dbc05103d54ed630887590d991f8641387e08e5f17a42f5872ea76703ec0ac53b18c1218ac9c742078f021df410382a6a75f14e42dd53ad8f62071c1e353ab873e1eac1e353a98f320f0a9d3c5a30f4212442de53a5900a1fca9d1d38f0f4e1e3a097c7b1025d4e8603f8248a73f074402a81e88b9b0ad41658a8a825f16ac0e385cc825704ac0ca812ea73b03cc261431d87620c729cdc0390066414a0f3c60f03cd4e66017811b05b60c9a9cbc88f272b233c3f2539383864e4608c812ca71f1c7c38e85fa83cf07440f3420d83a608329c6c3b50f5e0f229c5c3b507914e2609a854e88ef16c40648476a70f20bc44ac89711294e1608b9383838604b29c0c71b026e0d329bfc5ab0b1e17229bec5ad076e1cb43c747c78d5a03cc171417f8d3a17ec37086d082fb05f40c9817e8e2323243e3470d8e221dcc386536f8c264dbc918537b844a09ac0ee5379844a451a9bbc1c302514dd60de8128a3830a5c8e047c190761f043fb9373844a07729b8c45320754dbe91f83f90c124972423c847118e20d29b6c123024206ba9b5c603008613b41f053698d561cb417253678dde047c29347df914e1f7a9b2c847118e1f329b1c7030e0a1e3a9b0c197032a0a943c18328a6bf1c842aa535d8c1e07929adc08501614d662d585cc81cb039c07281ae88ef1a2423b42a387760a8a9a0c5b10d1211ea432c1d72681200e2d884768f8b1f14401483f918e211a3dbc7b7107d20164638804908304640d747bd8f7a21923dcc7b910814d5e30d934ca6ab212c45d8862a6a71094405c84f10151ff646487fc853f0eec14f484f8f82213a9a8c7fd1192201a3fdc8c70ff54d3e1ea83e4901322ec404534d83a207aa9a5c8930fb722bc3ed411b823a046c0175349822a044c01743c7876a0f1a9a3c721027e1552634c81f11b6232a5c1c0e905c51b563bc8775049e0a8a367c6d50bc61b3a5becb7d06760cb419c8b8296fb2df4634832f172d2df6198833d16f94d160e9829b04bd4d0e9a184c709b648ba9a1d231099e49529a0c0e90d460b8a99fc195033a05ea99ec1bd022e04b299dd33b267a47bc17a9252a67b0c041749212a67747e491182ef25154ce60e980230bda084299bc197033e05ea99ac3f90826103c7ee5331882a49ba0eec1c903b94cb60e985eb05b20842993d32d26624c9a992d325266a0ba417e9130a66b47e41759152a6634cc48ac82eb23f54cb6996830105d20bf489d53338ef21dc409e8362a6630bbc182912aa6474c8c4f48901130b0aec4c25323a646267415b8918a64f4cb4993532f81d200bc2fb82e4a65b4cb417a830b22514cb68a682f123ed4cae15c9329859e2a22993d13d23d20be49145325a3de450c1789222a6470ae416788f4a6431de43bb931f80d201ac0d7531d85720b3c54a531b809e043298cc1bb0785) (ReplayFast.packedGroup 6 0x14a2a82c2cd058e2da2a81c5bb2a034f8c39e545f8f2e517aa7fd425054953f61ec83d70aa553ee0d282a2a9f302bc083817ca9ef0324152547b85762f529b0c599033a0454089945328f64d82a7ac6dd063953ce21881470aad4ea69d4812d025604249a453a980e601d49a493a9005d53b621594eca9031ae407d910890af520442b54f182221b749bd54ef8f62172aa76c7710eea53ae2ab94e9833e200aa73d38b29cb1dcc3ba94cea9c71f9c41254e18f62162c2e5546582661c5ca32815aa9bf15e42e454dd8b161722a6dc04f01611f962b687e4a9b3093c15154d7875e207c3e1834d021e535616a8326a9a70c148bf54d1833e155aa66c1f705420a7c3c194cca99f07dc15294cd834a0ca2a65c4ab26cd524e1c79492a86f0324a1b54c981361f5c41e54c78e56531612a8364a9530edca5454c380924e6401754c1a7c616eaa5fc845026a1c540c885190a9952f608b8128a97714149a7457d827e15f40bd41e58c320792a5cc60f276d52de02594b58c2a4d32a59c87d111d516e3d4945aa96309349ee548d82665232a57c139027600baa46c37d291952b609e93dca9571b9c3c754a98e4e0d8ca53c6a70f1d52960df93daa94701540f554a180aa4d32a4fc82f112a16faa4ec03f013d526e3958364a93312ac2aa877b0a4d525e2b687970b7952563d59426a927509ca48c24d0ee21dd41b2819f28cd523e3be8364a91b1c5c1a7548b8cb60982a44c617269d409e13c9026908316bc4205487914e20aaa42c10501fe00baa41c245069d52064388520a89702cc0c5944aa8ab04fca2a547f827e514aa3ec4ab0a4551ee055810b02ed50063d09401274d51e614f82a50d060992a3bc1a5024951d608d8328a8e702f423654718e5a1562a37c53107ce1b740888520a8db045c193546b80320b8aa34c72702820b741b35467849a0a8aa32c73f28c71fa446b546180ce0832a2fd4010b795176315820ca8b707042ca85caa8b316442e553d583824f52a2bc61503c9153e38a854ea8ab10ac2ab5447836a511aa29c1bd020e05daa28c42f0125513e2158476a89b05243968556a8970d3c12182a2a893012c0f45447a74e51169cb815aa8874e1c2de54418cee0f9c236543f80c21ed441a543d80964eba20ec3e7083950ee9cc8076a87304d438a849b0a9950de34482a2a86b07142e45433809618540f454318e2e1cfaa0dc7bd1071503e1c782e4a80f069409654018e7e4f8e453888e87930ed41e453d58b26172a3f7c80d0fdd4ec602a93af8c1e07a29d4c10102514e8644e888ca733018c03281aea713070c9c5537b832222829b0c0a5005d22be38a88aea6a7012c0f1532f8f2e15b42dd531981e61ab417251a9802a008408648e387724e62470c6d92835237e29c940691bb0ee49f148db87764f5246cd08d2801233e3ce93ae919b075c99742bd857a46a2464c5a5281d231e03f93528b9b0b342e648c183a64ec245dc3ad275122de32893a0915f16949c4489783324d82445c04700ed21fe300937a849707341254249839a0922214c3d1085116f62d185bc863f0ec418f41f5839607d20f8c1cb03e107ce0e581f283df072c0f7442587a210921a5c3af069520ce1d6931887870eb41e143e1879a0f82252c3d309490fce1e783f289430f4c25044a987a612a2251c3d30945153e2d2854e88d716a423547d990661f62418c83310612076419881c8323225c0c847e7912e1f9a42dc89710b5211644b887e904f225c4224013904e004a3fcc8270ff11f5e41387d68f7f222c3df47d591161f52456c8af11592166457885890d72304435481591822052438c8c110e1229e46788cc90fb233c43e4869919e21a2410c8cf1041204e4678812913b236c44e47c391b61f0a43dc8db10f521b646d886c90a7236c429481f91b6207a40bc8db102d229645388b6910f229c443488591762212425c8bb1095204645d88108fa322ec3e840bf919202fa43cc8c910f12176464885c901f232440747f1918e1fc23dac8c70f69217e463885e8edf238c3b748a391ba1dba450c8e10edd227e46f876e913b23643b74653914a194a2eec89f0bb9226e44e85dc8fe3226c2ee47ef914617723f5c8a10bb906463f781908fb31fc40c847c38fd6064205fc7d9017d004e3e180128f7f1efc00947bb8f76004a3dac7b500251f960da85a30b7a223c46787e50266056446687170e7a223446d881f05f60d321a8c3af06a10d261d78348869b0ebc1a6434f875e0d3a2a6c5a50a99147e2d3851e8a43169c290446d8b5211b2211c3d10845109e1e8842688430f4421044a787a6129a2ddc5a30b7516de2d185b68b73168c2dc541f8376507aa06c3b728190f961ea83e4a6bf16b49af43c9838e0f229f9c1d327e54f9e1db93e689830f6426053b783a24eda9dcc1d127714e9e0dc93a6a78719449e14207818a081a9cec6ad27394dae1e6936aa6ff07049bf536983ae4da29c0c3af27014d760e8935ca68f16249a342a187760a82153c3bb054d07a60e881e883c707440f141e583a2079223dc5b108f5097e0ea825e84c70754131426183aa09822a8c5ad0aa110de1eb84369707075c5c144758b6211d2239c5b108e511e62d88478864b0ee4192432987720ca2195c3b9065512ee1ec84ba86cf0edc1b34361876e0d821afc3b706bd083e0e9820e8417)) (q (ReplayFast.packedGroup 6 0xab41618c409a8b0cd454e4b2b9e0a4f7c123878b035606640d08d451abe38546fb8de11bde355cad68e3708ae113423d8dfb050e383c70084611bd605ec34881571655357e9ef82470f1606acae095c51c8e397c6988e4d1abe033c226844108f2394c71e8e4e9a8b3c149ef82472bae57046a28eed1e1e35446ca844d0882033c137807b1e863ca4ad784610ca256ee3e6883f0849351612395c11a8a113422095bb1a76101c20c8efcab7734ac2038d789a8b570c1234d419b060354a454d3b83561e2c23c8d3b1a8a56ec6a055d79e0a4f7c3c581ab1c2a37dc6f78d572bab113422084791c0237ecaddc4611e271a440698abc9e0b4f7c1238f052b823c4a782d3df1e0a56eaae8c24704d238dc13c826b2ba211646af55d3846a04b29efc24707720eec9ef82352ba53c161fd84111e09574e0d3819902595746134826b1c6e391aae7c07b00fa391cad68ed6ab9b0a4cae5c65b04cd572632887ef2785570e76895c12b85092e402824aab8f57041fc84131a7556deadb8e829c6f0edc1dc83bb04c238dc12f55c585063572ae1c4071a6d57061189582ab7f0b3c15d8c3aab7b17c43664e6dab6e39b46f78e6905d63a32736ce6d1e2738541fc8df69d271a8407584fd27c939b67368f1305d63aa41fc8e92ab7735441fc8d3a9e2756dcadd8f129cdb56dc17c8e6d2b770fe474155b985f239a2adbc3b707720eecadac2e105be17ac0108210ab670edc1dc8ef32b4239a2789c3b7077239b4ad08f12ab63021413355af80f6026aad6c3b7077656ae331809104cd562e32884249e63118479e85431e61370679e81531b81561613c81dca9171e2c23e81ab08f236546bc8d7f1c7b11843488abc9c6f17a400f82109c4701f47114e2980fe19442134e2790760f82711c7f70faa027a710c3b7077203cc35682e69bbb01646d2c61b269d35761db83bb2915091e1db83b92b0a562c6ee82470062389c0f08e371aba00fc01d8e291b4a54347118e2105de52ec71e4e37ab1638c46ee4e27848e00c4ac594b51bb9091e123958b1bba0edc1da8e371c4e0a341d24e279b4a389c1db83b92b5538de6d2958b1bba0edc1dc8e371c4e56ae18682f31c7a3884ad0c6a305c138de71883b7033206841da828d0eba5682718c615051e4eda123d58b1bba0154a5a82471c7a0ee41db950d1c42562c6ee828d05ea389a70fc07b013d34be067809a848f562c6ee80550c324d341478d5d0506387c03d828d1c4e091c13495850ef21e1c04f809b02ae033c71b8d2f0a061d5c11b870f0d9d091eac58ddd00aa18649a6826907720edca868e21033206841da87cd100a56ac7138283051e387c6ae83432786091c71884451c6e05ec0ab8b1505720e0c3388b50ab57562c6ee80552b531864accc28d26991fd63e887f4ab175664ac555a780ae566aad2c60d269d568e0b7931aab4305dc1d1559f8eba0e9aacec1290a0a1c2aac8c60d034e0664ac8559b8c2e52eaaccc3b707720b84a8686a31b4a0c3c71e559780ae4d3aacac61707c9564e3ac83a4ab234d3cac780570249563e30683e4ab1b1a842605589834e06640945585ab0a3884ac68ddd2b1238f41778e22ab1b5614ac5ce2105d6388aac4d5851c4250bc6d282ed1c45561e025861903d156161db83b905c20b7ca8685e30d4600646d281e91c7a0c3c6ee558387720eec0338208ab030e0c45d557f875e1c5c44e557d86e2044436e82d7065a0c7445d8817105155ee0ea81d3054155e6abb848d08fe2adaabbcacd09063322a53c6ab294d55d685a9253061e450aa6cc02f284a5362ab9c2a3054a09440fd85faaa33071408c85c90ee614a2439c55f0e2a1e5c0da9497071a540242cc1b9016e54642df4763816e21cc4368859111a11b43b19556aae3070c1e2556f82921cb42aa556d8f4e1b1438555038f2e540aab5c7ad0e1555a63d69560a8b307143d49458aacf04cc38b834caacb0e5c9ee54ef838e53baab1c7970abe16f2ab0c1c10b91557e3d694dcaabb1e94aab555b87360f1aaacc77526420a92aabc1b9091a16faaaac56d02b5554e40c8822aaa32084451554f8ada2eaaaa6d3e30e8551961be9464aa97552c11782232295552e7e082251f111db64488893117e22b4380876d0d2555262b3856519e951160da81350ac251142dd431f8db60c7aa9ac13306fa1c5ca9a554782aa055c8015545aa86306c2b08b08aa87157c2b68b009a1b14f42988d010abe3432a2fc71528bd550636c86feaa7f05ec9ed813b04c9346e1db813d035d335e09e8364957f2afc68d8adf090e336a55fcabf0922122466b4abf95b6121455f553d8d12032423c54518276030ca2854f5822253d2a9dd50d264d54e604295378cb6098aa56c399295954d640f834eaa6704f49f35531865a2a7aa97c6a30da1192e2ca81c127b5192632485df0c9552c609e94b0aa5b044436e819110360c72101c0c504060a92a95c101021200baa94c0470161549e2558526aa37546c0a182deaa4b184436654f78d1253daa91c29f034a0caaa8dc7c72a360b82a90c5e32781547e38a873eaa3b0c1c17d831ca9c7538c0ac551b8d5615529b4c77b26d20c9aa84c5692a115466235951790b2224aa8ac0af072a4f6aa89c3230dd20b92a88c139020605daa87c2d72701543607482deaa17047c2945509a7924f8c9d355078232) (q (ReplayFast.packedGroup 6 0x1e142d68f5b0e0e3d1c29a8d109e8f16d42268f46abd716ac2d68b410a662d12af3c4fb2b6157961348dd72bce3bc430995e52bd309e470b55e789d6054c17d936b1d0a20f46e087e11ea2037407e55e580b24d32af1d36b061e3bc41868e170c263b2c02c9598abc30fdc78855df8b5616b459b8cef0ac233d2aeec75b0b3d576e35182e4abb3577476555d1887a11047a38ef107ea3c4205dc5af0b5a4e7427b8e8505f6375a05cc0b901761ed2abcc19b03464f7c7188176aaef18649db4dc18b5e16b4a454b3f86a60e8a59ec0451b812cb67ad85151e2107aeabb8b2d1d5616ac2d785ad1ec62cf46eb81eb19fa2cfc59d81530ace05546cc8d091d9619ac9e083031c2d2cfe59681a3167d07ae59681a303d62cfea2995792bb107ae5968b3d27fa375c7b18b3f1d5606a43c282ff060e0c0c1768ecb1eda385c74286c90d82512402581eb04620e5c19482e0967b3d8c75585af0b5a041caed8b3f2ba23db43628f5b167a158429e8d00967b14f459e55d18efe1ddc35895de967f57442d785ad167d576eaed8eaaabbf1d7c18295dda7be385aaedc7770b5616bc0cd87850e1e341c19d9489a7163292596c5ab0b5e16b459695771ec6522467e95db2b623d442a184cf1e56110477855db9bae4ff427584e91eda565477854899ec616bc2d685b10aba331ca448acb090e576622a8f46a91316bc7b1855d0b5a15ac59c819b034605dcad881051ea2133c2688ef129123db2abbc4512aed2cb6aed85ad0b5e337c2d58ce10336068c7b18561165a5764aee8f2b0a863d44ad8845502ed577621e95d98b5e16ac67085b12bb232faaedc5af0b6232fc2d58ce108a2576623f8f46abaf16bc2d6855f0ad2337aaeac5af0b5a339c2ae8d02967f340c2b08b3eaba316bc2d6855f0ada2ce2abcc5ab0b6216bcabc55779e8e16ac2d785b12aee3d1c24585af0b6211fc66555cb83761e9438a855f07065604a43873cab8f06a40cd812c9e873d0c6cc55c3852e07caae0c0eb098556de30a939eab6316bc2d69592ab431a849f8559381d612f2a45c3d92739506e3ae81710b3d4f7e14693398c2a52827a1c3f91af93cf67ab8f63081e3baa798c7970e8516563d485952ac13ca659b8f198abe2cba787c72d02920d92782c1d303a208ea77ec55b0abe155458f4edda80a1bfa75ec4f907c93ab603081f29cdb034c04d4e5f8bb2129a729c65100f609cc2138851101a1f5c3fc824901360acc0ee4e4f8e421542726c07d013538f609f85588c970e643254d6b84a605141af4d659aca0bac6b54e37a8360f82710c21503b9371e1db83b502e2371a70cc0450c0e0f82703c79f0786231437f4e01876e0ed4ac94dfb862a3a326f0ce47052e08a26ecc7c31051369e0718da69b8f1d6c1d34da78d36129a6d0c297116d366e3ab8d538c221b4a462c831118930b61228def185a379a6a8c16d05220e8a616cd57185a366c6a983b7076a35441d381731c1d366e6cd8de29aa7378c6a98d9b85d237aa6a9cde31aa2383c3ad82ef1c31354626d8e0a9a6317c43654c2d9bc634c46ab8da104520c541db83b907760ed417482ef1bd638640b683a707460a146f08297185630b419d86c5186134c61768de2848b34c46a882451aad34ee10c8d3a848b38841db83b907760ed416f950d05c200942f886a304ce37846a9824505220e92122ce071bde368426b83b70f1a0eec1da8291074605cc9a38e0f0a1e11246fd8543190e312c1228c029aa738646d0830d1bd535466bf8d311aa235047188d531ad536563fd81f29aa70c1c6a94d519c3238c46cd4d3185aa34c430386052b6534c66a08d511a6238046a88d411a620c3c6a94d319a620c3c1db83b906063652698c3b707720b847108dc71afe376426a85f11a62369c0228229042a09ac6e04e2789aa0f82700cd7f1b35370659581dc9b2b56847564d838c1219026bfc3b7077256826a8cd411aa236d26bcc05d00e1354618782d52b6535061db83b92a1934ee14b83bf05a134c61db83bb2b61311e26b83e09657389c3fb424780fa150c21342299b2a11646ca8d4127be1e2c0d583bb076a11342208479045235e46c18d7f29161a442308c93056e311a114c1ab1b2a113422084571c0235445958d410c02091c1dc83bb2672074c0d082292b06019c0268213042207742f487f30fee20fc3ea8d31012600bc69d807b2b5e387c0698efd1e32370432880eb084e3cc42124d3b9a8239341ff8e529a63365422684571c02354412383b7077638dc143826700f2026c04f80d31c7908a66ca844d088238046a88b2b1a8218041db83bb1a7608a406781dd0fee1f54ad7809b1a6201e4ae54e3d9e7a055c75e4d319a8239342038d309c0336541ed95d1165537de6b982731c8d365659581d927be39b41234d519a822cac01e80451aa23b446b9845507fe3b726a8cd41165600f422c844d1af20ffc6c14d41a7be091c7548b2b05d656da595cb2b27be350470a8df71aa20fe46ca4d51965635046fb93df1c2a1e2c0d58d57007e57546f74d41848e57047008d411a5734ac01c80331ae534ae69b803f1a55350612395c127be11342208d411aa234ec6954d41a7be00cc6a04e0188b2091cae093df1c0200e4ae38d509c03091cae093df1a6e3b442038eec96574f7c1238f051656365422c95c31dd9365622c8dee9abf) (ReplayFast.packedGroup 6 0x133c2638ee6893b56841f8cee309b63d3206fc49d00fa568406f85431dc617fc01f83e1107a1f5c1f8809f0296055c2b38ec30eb2577a1f8c26929460fc224fc65b0ce5037e24e807d2b42037c77185ff007e0f8441a883d107e1f5c2138651093e395c04f87c107e309e470440df812a12740cd81a30b5a037c1f8817b1d6a055c59743f18b5a16bc66f8a050b623304308807d07a24f7c3ac8df30da600f43518e6b1d02038c433801307e23b5206fc5b10b5a33042d58ce9012a184424e807d0d62066c0d185a10bfe00fc1f08835107a20e441f885f0fae221c1238e810bb2193c25380df01c2127c5978575013205ec3988797016e06e41b4873b0da623543518d250321127e2d585ad19d2052c0ab887f0ada577c1348759294609e46f6449dab42025478f8f271db617fc01f84cf07c220d442f861108ba12746d38e710d461b4c3ac8b1702ae3aea24ec47d1e4e568478f84cf007e17fc1f0883507a616ac2d785b10a8a2cdc6708cc31412127424f80b91df618741f887f10f6a19ec03d846b10b6194a59bcf270c2202540cd81a30abe158458b8b3702f64f7c6ff86d30d4639c41758e98962f02540cd81a30ce21d64a51817b1d7637fc13e8afe9603185cacb487f8b5616b443f8ce9180615b43388cee90ff16ac2d6856b0ade30543388d12844f568404a819b034616b46e98dbf02ee37242a1887f044e2cba43fcdbf1ba656846e485430b5616b40ab8db310fe33a42b6875919dd21fead08dc9044f133c6dc861707ca4ff2018c0950176066c0d184c5044e374c6df817700fa00c458084f91b7217fc01f83e1106a20f43eb87f9013e055c6d98e5b050e0a346d4887f1b452c066e980950336068c0bb8dc90a862c0458b8da30c02349c729cdb305fa36b2693c03d050e394c6d44b018b5616b45808c1502ae550c6d9875918352c5e3bf87770336068c2d6828d050636cc1b283c702ae2c5c1b58b1e8063089c6df80bb1d9220d46e980950336068c0bb80bb1d961d641348611098a0ea46938dc9006236ac1a9826f1b5100c62a182691b4e218c42582470ba23a149a6803100b20f846dc4ec99d923b2e13d8db29d9309a404a819b034605dc6df8e5b1ba53a1613c8da29d03150c6d34e5b8eb2217c41f84c50752349c6e48543048e369c3288dab06a636a2693c4f9102736e4252c40f1b9d089e05d84c50a0a13f411388131a4e3d5c7a78f271dd619442ff803f07c220d4402885f1cb6385c74080e30d36129428a8f0c9cb71dfc0d1834106ca4f449ef82731c25349e05d84c50a0a13f4113881303461dfc3bb87851a4e3c7c7918edb0bfe00fc1f0883510be396c2ec8e851ce21a8c70b83651d571c3c9da4e8589fa3c7c79184c501c63a1272dc85f100a396c70b8e7101c61a6c742c4a50a2a3bea72dc77f03460d041b293d127be09cc6ff4d278efe068c3288d271dc6150c1238851109a20343de8da71cd6385c1a0836527a24f7c1398df29a4f19442ff803f07c220d441e8805107e1fe41238d271c2e39e472d887f1c11396ea5193df04d23b0c1a193c29c2f1a8c6ebc0e905c9349e3bf81a306820d949e893df04e63822409ce4b081e396a113c4fd0a0a131405d82270f8237cc7098e091bfe17fc01f83e10a8601f441a883d1072217c3eb88871b4e379435180e905ca0d4c6f68157013e0e2c2ba47c18506528a113c4fd0a0a131405d8601007a09e411382871e7a204c3e083e0902716ac2d785ad1dce3b8c76d8543182a14c46064227898a141427e8279012a1dfc3bb85ab0b5e066c0d185ad02f6089c7738ee31db63bac75a854302ae2ce45a095eb0d8a2d1c1e383831df9089e01e860107c200f43008835107a20fc42f87d70ff207741138e9900fa027c6938ec91d86150c3588e991b4e01f4211809f084e026c2ec81b1016e129c06f80e11026349e0ab8ea690271684693831110261fb26ccc619165b012c9a6489f8dfa22fc44f47df8a862c9c1f38b388fbb16b42d884610a862c9a3ddc7bd0f750fbea02870085170a2cabb41eb89f2568205dc0bb1b3207acaf08f5a83d7116477840bbaba23cac05d8e171ec61f7c77883ef2b423d442a184cf0b5a16ac67481eb0a623d6a1f7c7df1de200fcae88f2b1c2e3d8c03e83d103d616bc2d684c5165a3d441ec939d09fa3a146eb81cf01b6054c07e87dd0f6a0fbc7884b2d965a07aa3efc1eb1d5613e43ef4eab9c2e3d8c30895d11e5656847a88eab2b2e375a755c0950336068c2d680f702a605dc2a184d3165d385e70b8dd71d96366c3518e8505da3aaa765c1eb09ea1f7a70bc1eb0a0656c43ef40bb9eda385c7b180bb1d560c1418095d88fbf2cb47a840bb9eda1f7c76583d901753b2e7b687df08ae14323efcdd72bca3d4476587df1072578a765c0dd1e8e00ec2d585ad01fa0c340a58ecb0eba167aaf2c5af0b5a0f649ce82fb1d093d1e2768f46abc74dac7a3c4571de1385e7b695d11e5601f4af495e51c2e375c0a9809f0fae20f4af14e17abd25794ae88f2b1eda01f47a38ef10c06139c1f0883d0fae027c0ab8ecb27be385c1828eaaabd300ec01f8dd71e8e3bc2af2c2691eda16bc2d695e51e8e57b47a880eb0986178ca5095e8abdb3db477884e70c060f8441a883f2ba23cac03e81eb0a86108c1f38f109e8f574479581eb2bce3d442a187770b56)))) (q (q (ReplayFast.packedGroup 6 0x3d5c0a985af0b5a16c43ee84390fbe3c8a3eecf3b0fba11047914edb88b23b5665780069d972e842998ba49d9316bc2d68eab8d42130a742c6a30d9939be7948b309cdb115479a4e5f88aa3812043c7f10c9a021a72dc79d2889395e11880769ca3005c9a64e4b8a86397c1234e2f8806001a713c5671675369e12695649b430fe40034d7d89d6137c7b04d3f89be134c7a64007800e34fc20d8f089aef4e949e14d2587321d7a595c0e90219001e6d08df90c023494780863308aa1144226843d1afa3c3476a8007007617742748b2a9a4b349475b8e2f1b4e36cc6fc82fd1d29349634886331c5e369c6bb85e90b5a36cc6fc82251c4e00242528d7d1a4a349c0438f031e1a3bec2a18bb903fe219474a8e2d85d639ba713cda71c5e36cc7138df89b5305b4a6d4da79b4237e478b83051d2936867178d770bbe08c4a244d778c6638bc74a8d771bf21f046d983071e2d35de6bb8e6f1d2a18cc7138305094a3c5c6d08ed5081e3c226d0c7770f0a185c282870f2a5d35de717806703521e1416a8e95064e083c11882eb1bf1282630e8a091cde368474a4a098c6618746d487c114123a546d382fd1e2e3adc3518d769b53187c30e8da91a7e38bc7138a091b663c5c1838e949c4f0c0c74a4db38462561a6d0c63305d60bb46d04da9883618747844da78c660c141838da18f8228226cdc0f70251361e0e6826d1b4135de3bb87851d5535c66b882eb05fa399a6b8ce8b05e239826b1ccc10ad2334a6aac5151a01349627e95b099bb3d0c6bb4b35844a02ea252c0090176355425284591b71021e2d685b1010e10da3e0cb3508b61f02657c40307f23b9a59ac7c100123d0c22b8d76965f187c14b831503e123361718366806300c45a847c180121f047188f431aee11346c347c180121f047188d548f8318543bf877727be233432d82830f821d7c33948cda7be02ec3c4877f035a1ddc2d7819b034616b41b28b2f166a579c6928e311ac635c46c482a3078e1a4466e8e170a0a35a44668caf06860adc61b4cdd9ae21dfc3bb85ab0b621d7c6cf87371a3a11fc66e4d2588b2364a59ace311aed2cbe7188f42801302ec0038009087a11045978441087a02ec6928b351dc13496220843d088a02ec59a80950336068c6f98eeb27be3ad40bd815701a602ec3488a5099f3055c04f4b2f9b8a102c6dc4ad389ea568255fc6b719f1226e30d80552975204e10993bc8a93126c66140319a2e158468e4009807a02ec00385ad0b6209e42ee87f70faa196421e8441086e2cd403c8e6d1dc1001e01885490012001a3ddc14b013d0f462d585ad28350026004845701762cbc6cd8abf1dc5002605d850308ae00f43008b2f00120f4441e87f90bbb00f4300827926e50f46207881280133b9c20a84511dc1001e0188549165e02ec1e88007001200fc22b889b1db63b8c6f987bb27be3ad456984c50a063bdc77385fd0d2e1bd499c82831c961944ae485dd114a0ddc35d4ad3965e115c77180bb157f1144770869101a623362d785ad15a50f466d486b10062152405d87770f0a0f444668d250e0e16ac2d88451157e3812466c2692671226e6f993df04f63ad21e8c0310a92115c05d8da90bfa2cbc04a877f035a068c6d38edb1dc637cc3dd83d10d2e01549ef86151d6a4ce4141809306ca392c0e686512b92226c1a188091cd622dc07488cd05be0a5c0f481fd1c59369e6d38db32671369e05d85fd165e38246ff84d500fa11441f08da71c0936ce05d85fd0f121dfc0d687770336068c9ef8283078e0a8c1b28e271ca20f846d9883d0fae114404d80d31d81394659784d509c23d326d9c0bb0bfa0f8441e87d71b65389e03e807b1ca136ce04d809f06ea36cc1c38dd399020aec6194db386ea0e043388c829b5300c42a48d9b08ae37cc77b93df10fe3ad473582e91d21366e6cd80ba9b4f034ca644d9b88a22cd2569cac515a6126c5674d2782e216ac2d685032bb9349637b8de8966f196c1324b3587f2102c7804b2f89ee56c2504c61d1bf121fe35185031b35204e7738f611c4e3d322a4c0311b7e36f42288dc508c2371405d85b11e2500c605d80310a92204a3f5c7eb19d915262a480ba8fd733cc2b08b348a9311346e283ff1b7900c6018887f0a921fac50495e701761ddc3c28707165e579c59b854308063c0a59bc5ab0b5e16b468885311a012cbe2d585ad0b623d342a18d1119a211fc59b4a0990fe00c42a487eb2bce02ec50486f5165d2cde2268f3a965f02ec784844d07fe3cea504c5ab0b5e16b47b08f530a8614f429a8cfc909f2cbc7b086fb1d5d1fae05d8f2308063bea008c54307a2091c426884f0f7a1fac00884a68f77187476a469587a23a0407187ba8a9302ec34a8ee708063b522a3c5490a8e4dea34ac78500621ddc383887f0176282434a8b2f8dee1bd47524a09941202ea34ac6951413103c7b046998b5e16b4ae04695807e17fc3bf87770b5616b427383e110722294504850719da33cc2af85610d7633ec59a86950d321a5c3af83991bae39e2504c4e70bfe16bc2d683d9273a03ac26186950bc61aec39b8a09140a0be458bc40f1cf92826a50840f051a3b1a502c40f1c1921fe05d8f5708063c3233dc0570ca7184c9a742278c2a0a0ca5040df89923d5a018c0310176089c58080df1e79127605d83f91e19037e06f849d0a8b) (ReplayFast.packedGroup 6 0x42129b9d3732c65426e84d826b210d59d631a95e8ace71adc37f56718b1a17229e7c3812c39063e0c7846ca66b4f3c99a566f855657ecaf2ca812bca2fd2b36c389164159ae209840722b559a629e966788fe5872af4c53d2bd1599602283e0abd31e84af485beacc70e049c356618c4a0fcab2fc297116d047e08f8328acbb122c53f4d959b2a1fca413c82711612fae5f582cf14f1596e1678beb17de0f9c78f534b837214f42df934b01ad3ab63128eacacb3123c2408a789f4b473c8ea83fb1f49595e20292d2acab2f641678a729abf03c46af565383660e1c45d56518b32514ab27c03d2c9656bab26c03d0006592e3fa81dc83033bc4324415f9de22c1a0aec15d0302057aaf7c0fb282d5556465873aa7c715b4a2a93e32aa90286af782c1014157be52182c715c92d561548b5516ce2a041598bd2aab30af4af78b672ab22a023f2c7970fc959261988a98ac8f0b141638aa8ac8b0b141638ab2ac872e5419a8b80a22f08b410c9116ac83317c1568adeac7f29b41638bc2ac7b29ac5308a8b890a29a2155c2ab058a0b1c1578a8aac7701ac1075639ac723f0410e8f98ac7308bc10d91a0ac6f0cb45c04f87845608647c3563584ae0e92b19d17320fa0bec897563198c20ab457041678106059aaf9cadf058632e2154c2a9058e0abc1608a58857b57cc15e82c5058e297ab17d62f2c62105c2048f8cac6345742088f90ac5f3e4c8be840d22c158b60a48366ac170304b05562b8eea4e22b0bcf912c2e457276ec6b51dba16fa55fc6b5157d58a61618cb3192632e40dc80b7090e1e7423695170b7d4cd67f993351fa93fe67f18ff907f23f62154d62914d60aa45495629855a0afc5bb4d5f86aa0b92155cd5f15620aac54955f3abe60af453550db85ae55da7b1d0db1ec6442ab13c7930d6a1bfab12c0d32029588e80880cf1f2158868c182ef22614d46b078be3065a2fda0b3c16701612d565aa82b5059a29c20f9d35103e52d5652b82bb16a9587e1fb9168ac335864b0f8f8d07ee3e3ab0fc4050822456ab0ec1bb293d586e35b9602ac333e4c8b083fb22d9585e1fd9168ac2b2fac1f38beeabd71e6caf5561386ae0992b08c8310785583e198833b17b158362c58f12ac17021414f560987ce1482b03c39305c95416a828a82ac0b06ec29e949eac0729ec1678beca70f507c9c38832a93f1e94a4f8832ac032fdcaffc2cf150557f660586b5181157eeafd82bb057229daafdcbcb059e29c2afccbf9059e2a12afbc59d021957d60fb88dc81430b34522409d8db61c02001c0a100060272af9c2c3057e2e52af8c48717fd57beaf78a770596295aaf7c2cd059e2d6aaf6d4050b7d57ae36d86930e0222fc45555e9912622b434955e5856e2f4aaebc29d0d15575635c86b7184d563607682e2aae701540f15567836a517aaacc2c917e91a5614e8260839f073c34a54d9aaf65362a96d3d32ae53b9e2d3952c91c717dc4714d65848a35926bcc55d1dcd2cbe10e8b2e988f010c623421f843e35e2a2fc55f28bd1d8e241876290b3121c42c55558f2a1d0aaa4c1b52aa94d860ca9360a90315bca4048e18a6623823f2c3770fc9506e313941a9e8f03c47a34f3d836a3cf2717c5611c5d54e601f83e0a9c3575caea54db8ac25522a20c0c52ab150e62409440a20f1594a1c48cf8b46233a08ec11d220d3af630b8ebca9630df4ab34397872e52c2a4bc1c729c115f60e0857ca8ab06d4a4b53478b0e515245bc1cd116d20ce3d288329e4f012ca6d49ed892a3c9a4e9c2892a71270607b87c0928713f4ac6492f8b5a4d1a495c92f1256274c1b7894292570dc41c3892a925f27044f6837d125d578e13b826b239157861ff840b22b557761d283ab027a0d9aaa5d54b044208b47cb55d980aa57460b8810cab930394086559b8092566aa85c6ef2a15570631386290f1d556e0df955aaaef1b6c18e4f0f872a09347875565810a020415155438b7a545c23654db846e079aa64d2ef2622150c98354bb8382171a55ccab9091a120c6674ab995a211fc55c54458bda1794320543da87a1034200929ca87b3f741fa8fd499ab06740ca817695774ff455d8483091e335255dd3fd1576120456c465d8cba10daa0dc6550c1217ea9fec48d091611fc55e510783fa0ca2830c22b2a953db67b680d501a63de27b6cfe7019e41827b1c4e709da441a7add3fd1eb63db42038f629eb74ff47ad8fd107fe3f5a9fed41b1eda4ff47b1541b9eb63f3a9fecf6d08324a6a7b1cf63255d3db62068f6ca7a30fe42059168a74b4e941fc83f526054e96973840b25a94e769ce82f7061e484a9ced0f905f242929b9d37305f20bdc8745373a1460c3c90550aba6e6487c18790aaa6e70be417b910a9edb104c1fd92d29ec7106420092a09eb73d6c7f583f91fb53d6e20583f51fc13d4611b943c9e8f068c0d08f43a94e0b9279ec5610b751f7629987dc9e77168c2d38d069e570b5c1884f298d0217ea793c579085653b42e58193032e155c791c77d10053c7e05b84890cee11b2789c1c70f621722788c08504c93bf63d387069de31ebc9c44e2f826a38ba773c52b119252cc2dc4edb836a056276ac1b9090e558a717c1b502b51f7e16282cf14fd1f763ce954083d70c3c17d8de4800f001c0cd81a30c663b540f58edb1c5e363c7a6800901ee115c0bb86330012)) (q (ReplayFast.packedGroup 6 0x518c9ec4bd597aa2fdab07c193078d58262b79694aa971e4caa556038db61c02b00c70723b957c60ce935eaa9706d46ec54e382660dd49d953cf896210ac2a851dd8caa19ca794c1d303ae0c926ecc38d0ada1ad48ee85ba97df21f445147018c6a1c025f5d4b106fa04cca714a7d8c4e190253cd39502b122ee04e877527125a1a3efc6851e510276344809d17fe16a4383897112e64f4cb5c87750f062a0405b87df271257d45fa8be1075a06dc2568c1102220d24611833514f230740e285c92ce24dfc2bb8c25160a305c1c388bb026a376253cca81036e57c453c43498eea1e0c1a44a798f4a0cd429985bf0a3e22423efc689013a2ffc54080b72d7219d43c18c072bea2f84a838483182214b442b41c7960a0e1c612418bad7617ea04ec09d03161f7c0e386830d0e1c1c3c1954b0d7e55aa3efc7df031602740e387832c0614b4a8396bc8fbf5ae40c5809d038e1a2433a878317d65964afa96552a0e1f7cb5e8a7707ce230e196923e91630e3457e41c7838e4e3204ed62b03161dd404e81c52c02172429d88b0813b5ae434186870d121c1c3c186412c56552cb0095f501391f7e16780b710ae2fba04ed6550db61e6c31a8beb2c1e0274461887510b61f7c78f8a7d095a586c53c4f1f8222582253cc5230d424c523efd5072cb5147e45f851f0d6255020c5d62b03161f7c5f9487183f201b2429c32d279d062eb1586830d0e1c1c3ba87832a96062c29b853d2c0658041a4c6bf0e15062e38386870d0658acaa58689092e0a54b4096b90eea1e0c78f82cf037658cc448888d10e2207c42996ab031629e429186a10e15062e5f581f72d7e0c94a668a7d05aa1a8c16c824307ce50e496a8a752476062c1808348ad570a54b1596811e3e06ecb198891117e1e84b5c87832c0218d4b5a95f52ca93c7eb15868917d61e843c18a772aae223442996ab1e3d5afe0fb811ead7b2fbc1678a7caa97552c167896712d217eab5dc3d90a45539e0eb83d90d5a17ea53cca7914e651bc53e4897a9ce07dc44b497592ea25dc2fd56b9ac565562b5bc85b28715ad619a809cad6715e42a8451f8dba04443be878310e2206428f56b185f644d29bcd37924b9304eb588c1f0a62304ab58c53d0a6a303a45ed17107f6458a436c86d117a1c0228fc51f29ea126416a86ae895b12b429156af8eb61b3aaa5c8f111de17eaa82d50518454186830954a97ab2a0c15b8bd4ad5b14d442b56ab87ce541c5f751198b6e446444756a18d6a1e74b5056a9836a292ab53c5850aad59ce45f9672ad4b1ae407d84eead471adc35a8baaad4347742db569f88fa16dab4ec47f14f14776448888f117e229c37f876727b116e623f8537036a15ac2dc51d58112098a455d1d5115609ac8ee569ba5f64aac1fc92cead3315640ce852690af044442b56978e2a04d4b4ac73d2d27518c0ac56918e2e0d2aa60d4c1286159f635a967c90af0f9c36e8856a74b4e9496183ff254546beb489181042a46bab48c225043a444aa09c35304c116e6a0985b89e635304798568f8f3a1ad4aa64707ac561c1ab46c1110a3d4f8e1c493e2aa9b15b4a2a838d2a995a2e245853d2bd55a26b059478a7c71ad49f15685ad0a2bca15fcbc5057e2b82a0ad4150b79449e0fb823aa037449c137901aabe357c45405685960a0afc5285139aa0a0b04b1f50ab8f3a2f0a842d0ab210a44e48c9539da73a460c83f82fb226159f639d87670dfd59d65e182bf15bd44664538f30a0434464804826b2041446613c826f223157ae31a95eaa2730bec1879138abe70abc1638a94a93f122cb3a4bd1a93e0b1c15d8bd0a93f2a441578a7e8e0f1c1caac4d458af21712413c1930aa91c1e30486110eea1e0c384967d0e0e209c6a2934b8eea57e242bc85708d93516155868900de184c30a86090f0657cc24b8abb115609dc13c934b05862b64afa81bb0a7a3514a4f534b957632cc6498ab10f3a02dc9a5568384ee09ec80a48aba7a24602383c82717ea182430887750f062a0415b8bd311561c1c611853d2bf23072455c775115657e60e2955da6b211442e448ab8f0657d45f08a810d122ffc60e955d112221c4a379507182122a62b68387270d209e4549558883b12043cd86350a6a1a4c413841c9153182430887750f0622a4162968311525a1c3d182cf058a1a2433a87832cb218d434988ab117e57e4b2a8335013a14d4a838a7cabf31e0cafa48a98c1218443ba87830e1222a2458c58b2c0522a6b4386892d0a1df43ba86750f0619ac45882c72c8a2a9c55a879b0c6a16a424095f5038a1a4c54c88a907621b6c44e957f0e2a2a8455681490af2155c21e85ca91631a2433a878317d6596453b96012bf257d42d4879b0c6a595434983b10db622c4454889d10b61c54b2d8bf10af25462b43c2ab2bf5440e86b90e507f2440ab42c6150c1218443ba87832d0a5a1c3849644ad0f0b1c1628aaf05561a245538485092e18d48c0826b04760a748ee51d5a7a209ac8ea83f9239d5a1630486112bf61a243ba86750f062aecb4287df2bd25a0ab42c7750cea1e0c5f98a77037259d4b41c7092c015a062458bd10d1212045fe567fa74a4ac29e8d3d122b959f6b3b955886570674195567b8aae15440a193e4abd318d40dd95e8acf32a741618c66a8871e94a218832acef18543048240ac671e842df5085a156) (q (ReplayFast.packedGroup 6 0x5604b86882d105220acb0188bf2afe229c3ee86db27b22aacb24855b095a51b4a8882e4ae0701a406388dd0d160b8ab66d31d0d6a5b1c3ce96cd2e0615b41c693eb1e615c0eb818a50ae1b1acc29c85692a055b66b6c8aa2ac4f149c4ef48c5918a589a9e6d3cd2072033c7dd570b83aa07441495709871a2ad2410c2d711462084a58570780c207d2b7cc3832df15c160ff866f0bf55c0eb758a4aadb34cac5504a499492292c1be8aa0ac935924b6c570186ea0ddc59156ff922a266415b89e4ad831e7cb604c5d98ba2b6a524c371070e2922b7ec6b50f2606dc19d9581118a5502b7dd2e1262a0fe495f40d78eea4e2406b96c7038a5b3ab79c30921f156feadf96f319395bdeb7282b718c15bce15b8c4eac07580c55456efa4a21bd492956eda49a5b4697e86f725f5580e56282b9151937661988c6a963f157c58f48e3988a0ddc6194893a15e47a417b913c8fb706ec2df40d7830a02bc471848d2c06238c0dc877527125bbc3ce908b012a16fc6ec88930fb65bb419d8c41016a035c03796d0addb238c3ba93892116580c6ec81b92dde1e742df88930fb6226441880952da201bc06b80b51882579458856d1830a0a3c12056038eea4e242d993ea9bb3238cb7781b91bb1238e0c280af0eea4e242d993eb11c61dd49c496ef2c060cec55856038eea4e24b7796cd1bb319d4a4f48e38eea4e240c296f30eea4e24b6696ef0f3a16fc44c88312da21dd49c496cd2dde1e742df88991062422c7829323030a1e0cb0196ed2db2292c08e88dd1bb2238c0ff96f72dad5bce24586712de55b5eb6b8ab4ac07224445f9602adf30ddc64056f78caa5b6e33685faac93592416796daadeb1e74b738dd92dc95bce55888a915255bc6120823b00e60842b77c77527124c72a3ec5330a7230f4a3e8c4eaddb5794b75c2b9148d238e79480a7015a238ab74cfc307f648dab71d2b125aa0fec7f64c31865a30c2b24d6e318cd54c6a989649156554c619d9530adcf2c84586c2bb16195b9665d82bb188959860309660adb32a64b6c8a9cadc70aec61555438f2e550ab70c6b50d6e2b22b6fc38307022952b6ec917057223fab6dc2b7185d5b6615c8a8691535b5c15c88a914a15b5e54b82b915c15b561fd92e0ada707149ac56cf8b92114c9ac56c9987a2aae5558a8ead8f5b24b634c3d987a0aec15b8ca6ad935b4c16796ce987b30f41678c52ad8f5b2456c4aab95560ae45674c5d98ba0adc65a53eba63a4facb63853d2da732cc15b8c5aad8f0b3c15d853d187d4fae9f5853d15b14fae29e96c8a63b5b1c98e8cb9056e317a98ed31d27d55b1eb638adeada32ac4af28a50ad9f0aec61f56cd83765aa2b65c57f09861432b64ca9105722abab63d31d15655b160758506ad331df43c19698ad87420c01e9002ad831e4c65b56bfa47e49741fc9230a98315b4a6056bd84a6024ab5cc23106515ab63cf83c2acf3484c1789182ace7454c8fc82f925153fce35182e29fcf3f9c7f9841907fe3f727f9cff308024b7a7f3cfe7259e101c97d51e3a3c60a5c8da5669acd2103c20d8fc4acd349bc2088fccacb74a4c93584131f9550f6a1e8fe725560fec96756298c1a29f2b08c2f323ed57ae65d8b2106fa32029ead229215e0bec8f4535b9646158465851bb823a238a58dc36b07020e0c58d519999c646ec51a4ce38a7a4662624c53b0a6a312415c8ce2992f325c29a96c0a37714c451051998a6a2862845c60914f93c7e14b908a9927466414b91ba96170e041b58b0a9627324c15c838107062c4a649c38107062d4255ec78b0efa1e243ba96be954f0d9c1d348778d464eea041c083010206ba0c2c1852d7121b6078835505bd063e36c83e7031e148225cc4b90aa9215e5df85311765147e04681ae830b027443682c505862b7c3c1877527120aacafa8a9d0d12215c38396632cb64f4c36d83350f3e2af43ba86752d860dfc5678535030a147c23e882d2bca4f54528486d813a1dd49c482ab0f0657d443b82c72c8a2a6416383310db61e6c1558689154e5b0c31a8aab0a6a21b243bc09d0eea4e2415587832bea32e4b3c8ab105561a2464980b70cea5b0c24196ad194d215e04e877527120aac3c195f50d12215c16182c515be2a7455e935b066a0dfcb3448578f0602743ba9389055657d434486751576215c163964515322abc29e83312bd5215e3c1809d0eea4e2415595f50d12598c3838675197232ccb3c8ab119261e7429e86db066258a4aab83e7112259ccb5e418590ae3c7c0c2961110ed5b0e3c19506ad8314b464f4c97995214ec64b56bfa7de0842b5ec78313d2327465384ad27a55ad6108801526995aae29e954aad2b0f641ea8506abc7578c8a9826d223d5a1e0cf8366ad0b15fc2a854638e2a159c09a9462ad0315fcab7567f87b255bc5165479803e0314a3c535b99660b0c56c405180a24d6ab3ac77d0eea116c3af5663acc6245c16189e6acc70b1416388feacb7596c4f482c31231596e16282c71201548e0ea81d303ae548a050c0a12d0944e689c9674857f0afc16082c714dd59663ac86d2a8e711fc1f394730b7d545e3138644a9bb0714a6e486d90da3c7aa39d51728e55956246969c817b02f423f8856abcb06cc1c083c2a74b4e94b3f48bb88fe16da04ec8bb013a1dd49c495e4ac370cecb31468b8bd617c4345546382b2) (ReplayFast.packedGroup 6 0x23740e0973b0d9e4c7462b964906622dc264bc1c12e76325ab1ac5932e525cf4b9c80552c695cf60ef81e1269e07042c9973b21763122b7dc3312c9131266249334ac6b0a340be54fb8382164ca7d54538382164ca2994fb892a171aa29c5932e52067ca2981c102ee0414a7d808b2daa0f240d581a521765cec2d595190b9216543b9844d28a605dc082963528765bec11a8329192f5cf4624cc49192d5cf6367931d2c92315c198925eadf71b3cb64931d0a6a315cb7d4c4998924c72b74c241047218ac6c156d58ca61172a7dd0bb0196164ca8c9729266e53ec1d081c1033e0f24a2990bb2e76018c2e3844d2c6b1b3cb64931d0a6a315c95f96d51fe9315e62b96e096e35ba49224a5996e20b3c15c8a5896e32dc415d8a5ea9f70f2485d80cb00d2067c031859303825ca40bb933925e708e4aac50bb8382164ca7d90bb020a03fc97997291e2617242ca8775025a4cfcb9e812d022a0754b3e94d92c695cf61439732ae771eb42e454fba5e6164c0e085c9025a1dd4a7d57398cde07a2b51c10501fe0eeca1281af02765212b49c2412ab14dfe66a8124a62f1254a9e52f3ae52164c979937f2c1a041ca2987750f5205f40cf813d05460a1c1d252f3877607042d590bb02424bcc09d80c1035d4bce0e08593217617243d687750ee63c4c08280ff256e008c03b95f52d7651149798a3b13d60b3c48d52f387aa5b94b5f833b066226aa95bd57b005e509403382a4a177164c0e093170b91336e3678cdb25e63d8c85d8c9f059633da85dc33d24c642ec187914a9ec75a4c95b8f62a5e71b3c9798d0bad462ea435c8bc699b71b3c66d8d0b2e472e5cb90ca6d059e2f0a66dc2250c7608b466d913ea343085411091a0a62f5ca40e0859302ee067c09d813d02fa1dd41518287166d4c3e0e982a690e301cc43852f3a61e442c979931709a62e8a685c6352e422f14b918bb899b718e468583e719b53aae2888eab0a111fd63fa8e1ea5e74bcc98b8543261d5cde08b8124ae6b21d442d818e9a6318446988672ae6717cc2f28672ae631a8425d572f84725cb63158640ac8f17ac3204a7b94f6591c16782c3180d29ee53d8aa8ae572b7c1618c2294f72b141628a7aac8f2fb4b238c9cad275a4c96157298b26070422a85c697ef2fdcb228cb8ae4f14b4508441d8cee1072b92c5df0bd219caabbc1d70226045cabb57238ac61acc9ff5721975218d45d3434d8cae19ca18ec82d1052206440f834d06395c7e1ce9494ae3b001c05d570f838a5b063d69358abaf2bac5cc837d17092d461b88b509a3b0a74b87421f9a1e34742b38b48806b00d410f48e18aba238232fc65f2bad59c63ce96c08ddf0714b3846958cbe1a52256c6e70959047e377811eaa670e64a9945478b4a151aa5fc5a5297d5c6e3ce85ba8c4f189cb8cc60d0c895c5e50e8a2b0936283ab8ad7152536100c9575715881e0fdc9695713a526102c935571187ee103c20492d291b3236484684e3099243fa58ecc9b163a158464c570f80ce3f4ab7bc19d0aa920de2b88885106d5a4e98784d72215420684096f7210d420626a84ed210159a615882cb189d082e316820a8fdf19443f788b6acb75a4c5ca55d78c5a575a81ac6270c1e19127bdd6692cb53dc67b8841320693dde7bb83f91ef54b9e20983fb25cd562e03f958aae0b133426f930cae070e145fa56f9a092455413991caa16f0ad416589829fe342c485e84d5216d3f4e316820c9f033e0427684d724b13e0691b84d9245d3dfe7e98f7f1f0213547c24fd39fa613b426b8ff09fa73f6426c8fd2adef135c8c356f5a2be41ec26c9164adcf5b94508852d14415b9629a853b14055b6631396cd8c121912b49cb8906de2bcab21d6431785215e42b85350a7a2ebab45d68b1f9a3f142058fc8ad175a2c20c841324cd5a2e937840d251159f69a4812c870b0e14582836d1631593e31a92faa1fb43f426a90d89db704d42b08edaabd3122caf4505d87f641721c2c38506de2fa2a3ec2732c9d4fae126813d072a0d929a5d6930e7d374e07586ae98af1ad435b8ca1056e3142555c2b7193d035e9a580d69153077c03a824081af1dd49c481850cea035c4548671155651fa61ec6111d092aae98e86b52d8e06e43ce93eb2aae527c448888f2df222fc453967d0e760cec38b8dd29153035c3ba9389030a2aacb4540d78eea4e249918655030a1e0c06b88dd28da0b64794970481af1dd49c4931d2d8e4c8c06b81850f065924454833128fa30f433881b928fe315cb7a4c3d8a66541c61e547d8efa51f41ca81d519ad22a63ba93892c9254c4454568b8ce25b5a454c77527125b1c991931d01ae061433a93eb2d16245c5588a9328fa19c44544f2b902a3caa7e1cfc3019e41020c5c4ad03153b763ce8edc8fbb1e7429995ed0fb9572e5248ab4aaef0b8c2fb9348aa9706740d2809326912c4ea3f8b13071a5b9aa88d577069b06241a6547d8efa1e243c181bd027a0e5466b817506c6094c08280ff290a4d24b818d1a98af1ad415b82cf0676572c588954b28fa315aa3fd6f7059e5b92555c77527125b64b63931d01ae5b341bb87172a222aac46593d90ab615a42af8aa928fe2ab2555c77527125b643ce85a30cea1e0cabf86d90db62aacb24811928da4c642935511837a1dd49c496d90e2e0ddc35a879d0b4619d43c1833b0376))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8483686bd0d861d6c238967b1d2610d4691817e88e31c8483686bd0d861d6c9af967b034210d40bfc17f0f1d034666885a70dce168c2c48b3b01f63cec2d28cfd098a12c42d08ca51a5236c47498c77284211c4074812326362b3469a80d11add31de2d285a30b4e33f463b88651cca0b5c64781490e5a0d8a238c6e52842045c3518dd7029251c49be8471035d32961c094271949162626286e719a2168c2d384b10b4a33f40de85892e7e1b4c34f85a30b4e334437385a5268e33f268bc6a11aa5162609f892f0b123a4c3ac817899a327b437385a50b4e11f468b46e799a25d84373819708fa4d62668ccd11a7b11f4215847299a31b9c0d287830a511b9e25886e71a7a1e0c6688d458d42148a668c7832d7612c466886110fbd34f623e847899a316942d1847d2da62892665c3d70c225d1a373c47d2eca5cfc258847d2ec61a843c196bb0d021a142fd85a313da5d62258c47d19a212c46a2847d19a212c437387730af2171c0ca8528956f06542e346e78b52169c3738ccb091e2ada373c4b113da334225bc143005d12c6668973f0b52169c2d184b1199227dc4fc975b0dce34f41f2857f09561bac39284b72e9217ea69ecf0707fa105c69e4f079e0e10046a546e78b4616a425885a72a0e332225bc4b70dce148a78ac7df08e611e421a81a520f617ea258c4b119a23c5425b84ab07b25cfc23e975b269e10ac00d87df08e55d6ebad8ee507ea3c1abadc3fd08123b4ab42c7750e1629f278ac5a70b465a12258ccd10856169c2d1976719a25cfc78a847d2eb65da42ac819f100612c435c8ce0aed311f43be84729e4706740d28f230ab15d9e23e9762aecb10ac40157638a4a148c0d2878308f1345eb878d0099a35d8423e8cd11a2b162c80d4cd1aec23c542d2847d19a217143d687a91a293346bb0847d2da65d842c88d171e2a11f43ba87ad08f2334268bcf150b4a11f40cb85c72d824d643d4858b1a2b5d8c2478ceb1a2a1acc68b4cd18b5216946688cc0aec72b0456a86b315ad5d7e2d2975eaec316942d1975f9a1e123c568575d88e611d43c181a50a4d5d6e23e94e90b4e168c2c28d08aeb3244c2478a2ea9a311cc23a877d29a153a62a885530efa53a2a38c14928e15a662c28550941715fc5055685959a123c68244b18b4e168c50b85a91992169467e8a190efa1f7c258968499a316a42d28cd08e535a6423947258e4a1ca42fd575794fa11e2669c6290dce17ea668ccd10d66334abaac05709f64d3aba9c4e71ea95d4627b974f82a62134ba6c8870ae5014e029934eae971eb42e257498cb21542ba3c6590bf55d0e2d485a500fe1944214573f8c265d0a27bc5a90b4a5cfa260c4f709815d162d285a70d2e1282ba1c6092e86102c2048f58ae87182477784151dc95cfe03e8422ae53054c2b956db8b4a169c06e84a2acd7108c41f88829e2b3d7c1fe8f14a88703ac01753578dc6148a98fc2832a6d38863038e20a3a701649ab51cd9e4e183ca50812aa25b1e842de47ef839a1fba850c1bb2885395e02580671cad41b635e86c30fbd40b61dc86e50f1d406e0e285c69f63406c13c826b20593e8698f82109f2f3ec418782f921413e3e8e691d3080e3e827c6d05520b60fe483648bd9f1a59ac45e4f8d9f2e3e341fc8f8ea0f71bac2944fb1a0f60bec8964fada94e0b827d5cfb11f5a0fdc7d546a98d52284c35b8a408d531ae435a8a108d4b1aa4352878ead271b9c3c786a90a4d58d6315820ea91b1e4c634c717291a31a439e56038d3e1a743c753cf8e4a4f3aa80c72306cd53ee081810b28493a963cb85690d721c5ca8085b69d473a9475181aea8a71b8436f85faa6ff199cb6d52f383ee5334141823a9b4b495492f84d52461315e08b81c50dca50840948e172ad5312637295f48b7f1e840dc84910b7d2dde3ae81768b2b1b8c29444bd94b22ddc53582b7172904e62c995190271078eadf96028273165409c41c1ab82190209cc5932e52514c09c9733097a078c0e0937f020e164cb94945302725ccc25e81e303824dfc08294a10c1e0f2485d973b1b4a31220f1c1d10096315c0f18073295d12f61e485932e5204e4b99945303825cec25e8c57027a0e940be81052ab201cca578cdb8bde179c2bec6411e0912f61e4813928a642ec0e085932e7616ac25e8d1b022e04542be9693192f5cbc3244b718c5608e22bec5df04224bca25ec3c9027253ecb9481c10b260e942be817b02fa04ec0828107097a11342c99729079204e41d281c102fa041c85d973b16e218246244b718b265ca41e48139074a07040be81072e7642ecb928641189112f6b6a84378cb210da09cc1390f62556a09cc5932e5242ec09c81c126fe041c99e8c9682732dc42c981c12a2a53ecb94945321765cec62b813f027604e4b9f84bd2e8219a421b82670526058cb1a807519b558d62c9972928a6315c5b8813b0382545485d973f2e8219a4133829302c653ec09f8437027212f4b9d963519b7192466d563580e658d4a228d830bde52bab1acf052c695d060268652ae7f164cb94945318ae04e409f81c1020e171c2268eaa96e307042c9972916e25cf6083973999aa04a25b8cb712866164cb94945316e2315c02581d1217601ccb1ad323295d315e0e085ab02ee4db43bc85c896e3164c0e090bb2e7658d432482330c1e077c320934f0c52) (ReplayFast.packedGroup 6 0x158489694b30a992c2e2f085f10da5226e44d8a6f059e2e6244dc2cb059a2ad23fac89b1d8a1fd403d8b0b1c1631de14691d296171fd403d861311363b1411483b7033206841da8c770eb20e941d38291042a362c01e8b0b00ba3524acd83e509fe05da63bcdb51eb9226e63b889b1b960bcc6bf8e7a962b2c6cb808b1498ef226c6f08dca91370edc1dc950d1cf6226c17a8f5c91371fd403d8c771136382a63bc3b7077254341788e7a987301f467c4b0b84d208a459a8c771cb11fd65858dcb1b2a02543fa8b771d8a30e473d8d7f1bc30c347ae4c398fea365404a8b0b18722dde1db819903420ed414683a316ee0e9261ccb0b1b960bcc7624b0b9b2a02543fa95c51cb208a41db819903420eec1da93df1a823b1473d8343052e30cc17a8b0b07063d740bd8757187136563fa8e311b151fd66ca87f51b163544ac447f59b2a2cd472c8de10eb2382c0228229076e0ed413983a702961fd47104d959c16365473d82f11d8937866f08f5c9bdf139ca9c4de19c1636d66ca82f91cf535461db83b51aa136c60b8959e9b2b35fc7ae83b7077254341878dca9b270e741e34d738b5e52aa6b2c4ab2d0112ce2b6837d28610d2e121834a8287050c25985529aaf181ca9c4d4f8092510a278c5bb09e221a6434888e8c97516c22a864a9a8b121ca2a4d3dae4a506269bcda303d6387269ac393078d34ae2ef85eb0da534a61bb88169a471ebca14451f84be022428f4d018dca1c3a67fcf811fe1334631e863f0bf532966b28d56886f10dc22e4ca38bde179c32041d983b23e5c90282f721b9323e26484e120d132362ff8603262931d6918925509ae42e255bcab72539190e2f685e50c8530a62f785e70c852f2e2f485e10c812f260ea930e9677164ca5d4b3986760e0c35a831094171b9419347bb8dca23722e7c03b02a2027a03dc3b707760ed403d85cf1aba391c6f0826d17960dac5e445cf80f6173c1418e471bc21eec7348d7f1a823bcc1868db48f7708a41db83b907760d0c6fd8c288b9f37bc03d82fd1d1901ee1148eb1166a391c6f085cf1a6e017410d87bb04d20a441468d731a5601ec6f747bb9d62380477987bb167237ba3ddc3b7033206841da93df074a0e8c7188b768b9f3ac459a8de11c8e0eec1da87bb0b9e3c9c6f7826b2bf62f4a2e7cb351bc2391c114826905220a346b98def141600f410a8ed7116e201c40287fd0fe607742e7860503e237ecad947bb9d623bb459d826905220a346b98def007a17743fb87d50ce235ccae783b7076a1eec1d34b3ba96e3ac46f78e011de62ce659c830f1b692ce61db83b92a1a56e259ac2871ab9282ead680951bde37dc01e95cf0452282c0308ed09417391c1148de1042a282a24ec0492b9205949b641e780aa079a06fcb3b1e821134775849d089a3bac06f8e131ea22ce206fcb351dd6116406f4b3998ea353a59ac5ab0b62125c59c40df81be2cd41098c8d0c8a182c7b483051d4d323606f8b350c56085471d4b3b8b5616c455d40df81be3bac786844d1e820ff47ab40df9b2600f459d860703ba1fdc41d83e1098a32347b495a101be3d3a646c4e11ead31de14b807a98eb0fec7864b3b84f2364c22c84551dd62ce67a083f51e192b2e3cb8f30956f4b8426a92d6894f1a5c253407b80f6282e50585d10b9e07ce0f982489417077443787f30baa2014124486f9b2a077240bc33105ae1c5c3c986b5102e5552411c1c50251205e40b881f2a211ec679588228e9f15b40da95028e53158c46446e7832a4e2a25bc87d10dd12c636386bf0bf505fe1dd86870f1d03460bf84b108fa5d6c06885790dce185c2e385c503261eb425b86a109f21b2a068c4b12eb6185c0bf80d10b5216942d3847d198e1ca427f8591038a4d64b6087731a8a1b2a394c47d203605fa373c7a90af6171225bc5550ee2171221ac147096d05fe55d80d18962184423e80d1086a05fc25894ed0e9e15fc36944f59692123c52744c188fa345221ad7610b4a169c21a8cff091e2b2a21ac0d10f5210d4379817f0ee612c423e973f0d965d6c27c84ff156e149a21ac17f01a211f4bb084350ee604640e2901b0252130429144358b4a169c2d18cfd0f5a34020bfc0d1086a1ec43d487ad02fe12c435187730d621dac2d281870eca169c23e84f51a06328c680901b0ab61b9c34e833528da31d2373c5a50b4e0da41c3837116724ccc646469d8e7a521cb5644f581a212c435087730a4510d60bf84b10d4203443b985a50b4e168c2918cfc82ff03443ba8d3c81a312c423e80d102fe10d427a86a10d3a1ca43738f230a4d1b9e2d285a30dcd1ca627a843502fe03442d285a308561b9e2568ce889eb5cfc23e843509ea1ca4373817f01a2168c5058f148e530f641eb872889eb1b9c21a817f01a212c42d285a308fa33a427a97628dcf168c373817f2ebd1b9e23e858988565342238c42b29d510d621a817f0b4a168c2d38cfd085616942d185a719fa11f4a68443582fe169c2d180d119c216942bf8cfc82ff11f4b6940d188fa05fc2e280d10b2205fa068c4b1098a034437986ce82ff034437984c509621b3c2d285a30b4e1b9c67e84b108fa16142d285a30b4e33f439084c5085659ec35094e881a31b9c26284b10d621dac2d285a1031a061c3b285a70b46334467e8a19142e3cec2c48b3b01f603441b496091a12)) (q (ReplayFast.packedGroup 6 0x121c24889fc924700a400e89510162248ca498897125224b44f28ef112812796b8f8d291289248e49182cd127d27861eb83d929fa15440cf877d0545277e1eb83d929fa15444edc1930ee20f1a4ecc5611459270e8c8913705de45224d5c3d707b2393a4b4c9cb026253f24a8d59f07aa0f5c22e83c9092d24c63d5938890f7524c43d48d391a6159c2b68a2691a724ec2af893890f7225c43d893b125a24a42af8d2912722504a7e8193271921ee2b3856d144e27344da94fd1a52064c9c68a348b97172c2b7856d1419172e49a856912750c6eacf83d707b224044ec831b0efa27a416389690b9615444f0887b126225444f2867113de1e5438a8567071a234c39f495187b20f5c2a889e113d20b1c4b48951012a277c4f487a10ac206c4acf89d9091204d42de888f272a0e34aa4495187aa0f5c4a8845c90f70f641eb831b0efa172c2a889e113d2240416389692b3e276424486750f0602dc05793eb0ce2270c4f783af0e3604dc3ca89ab13ca06e443d49ab8b960c6c3ba956090f716a41ec95630abe550ca2f888d06d221ec44e933f0a9a1474b1345cb863627a448082c712d21df43c1959f13b202dc2d483d90ab6172c4f281b9274e223444c887b135624c42c3859927d627844ed89c3075e04dc46494010fb126ae4f48901058e25a44d589df8ce227ba4d5c9010ab60c6c4f487830b9627949d3888f114e1e841c689ab2a3e27822e5c57913c216444f787150b2624c409a858b13b657242ad89e9071a172c88396bb13bd172e1ea83d9110221ec3f488cb02b24f2407b908c86a30464292431b920217dc1ea83d913d20b1c4b4831b0b9619c422889ef06a2276c2839525038a557a1a8d0bb13d21e54acf89d907ae0f641c6856f11a61cfca8f835091a7240405b88d510b650e4a8c89de915b03ec35c96088d2717dc01685e507aa00741ec810d0da23d8a2e5d5c913d20b1c4b4867113de1e54349809508b653b4144829112620a8c0cf819729fa172c4f094910ace51944e1469393d20b1c4b4867113de1e54acf89d90cee12241ea83d708ba156c2bc859313c224c41c6951f11a622b4b8786930c6a27aa18dc9e91202573cacf89d9091227940dc87a1063624c4a3789ef28aa223c453838d1356517c4f0546f93d20b1c3388968a803043cb1349ab87ae0f64a3884b3138525460dc89e9058e25a4acf89d909120f5c1ec867108a227bc2b6838d2802517c1a8c71328dd0c6e0dc89e9058e25a44a8959f13b2122405b95ff0636156ca8289e10ce2157c4f7431b8f42567c4ec86770b7a223440f80af2b3e27642d4867108a227bca8289e10e2a517c1b4933728ce0a9415189c303ee090c1d781372afe0d444d5831b0f8557fe4f482c712d202bc3d081b909120f541eb845d0ce2156c2c3859913de16f44f089db111e1c5445386b90e7157ee0e2973aabd71b8cb5d55cf93d20b3448055c9836242ee85d8930ab7b1b14b4a55b987ae0f643909698ab67161ca82559f8d12567aa37c55113c11d8e1f3946f0a621d8aacfc3d7019211eaacdc3d507b24c12aaac5f70bca1b4a982d30525761354989555387b214dc29d852d146a4d5c50c5511846e50baa82c13f29f953d61eb86750cee11ec4f8496b941e0b1c4b554ab87ae02d405b94aaa9db02bcb9954eb81924d02999d333285153a64d79367140552ae4f8934113193cf609981b50f3a14cc79e8891111a223c45f881f272a4e040ac82ed05f65502a21d68322a950c60de8d1aa6fb0dc4b865347a4a6460c17e928aa46f3bc4aac5165a2ca48dc18190dca63718447b4530f9a9e04a28e0c229043208546f34b7996f22f0a8d5c39523552dd65ba8bbca343122c535514ba6da05da89cc1452d79445e95592fd09da43d273dc7ad0e1d087673d911704393e5e2ec84a083b33e5c0ec494992ba252415c894e859329945c882cf05912dd653482bb16e93ac632a86570f1d329e75883c68593329c5d882c9159d44b6882908305f242a286cc66f0cd217ea836d1392a093fc6b12917c99772b841648cba9f031dcc9c54aa985962aa2659c2c919653da69e985fb0cb60a8a7aed0f501a6400a7abc6e52ad932463d3870e96a3455413c9048963357ac5a88b19070e32425a8c36f16a13d3e2f095bc9e832e7c2438bbc9e77294415b8b109e631e0c3ba870e9e571af436185fa9e470e6c9eb4f15832e0a8a786d18b0dee4632783d5652a513bce24887e4993b3274b914eed837a5a8c0944c9d993a0b341658ab2993b2b7c1648cb897ef2fdcb9596452bfd2b165628ba7059232725c7c2cd059e2e3a641c38d19052de65bc82bb14d93bae91784cb246d3b5e86e84dd21b1323e647906709aa41ba768d65f239d3b16b348c3b056a327272cd601054937de32d8e58988317c46fb4a938b9a31045494eb1832e0a92620c2b305622ac2549ca9305923102753d1c1233d087673d910d043a452a746d6cb0a2139ee11291a09cd3452c37a914c99971a846654e6594be0cd452d4e59966e098404482a49c8f116c0bc4e3b845a08848c54e138cb60a247884e0b87621b6c4504e01822e58ea0ecc1d922c937ee0e197369bef094446d4de186ee0b5ca87955329e916362c687a90b91372e2f585e30c8136d60fb82a48e031b6429a87009b2b0e3435a87429b1704cc1be815a9a931ebca134cf9836a) (q (ReplayFast.packedGroup 6 0x165c0868757220926ee1ea923093670f6492a4963877e55c447c4959805a0074ae8495388a245f226bc3d707b24bac26b90ee8e2325cc16782bb050a258a01cc9bb07aa00e44ac91610e22415422a943c8e230f5401c8fd5006e254c109929d00be0f5c9538279019e01f404d87cf0e2201c24acc3d50072179400e923111865664935495387aa17942f68645266901fe2f2801d2b3100e6095807f07f60f5499a9445007248fc46193df24f1230e1b483bf0f7f352447c407f8072230c1ea93350bca3f7403f803f1ef2261410982331f7a3e6c4ad87ff101251144df93c11f560ba47e5407f87aa4cd42f285ed00fe084c322407f9fba00e41ea933507b201fc11989b328464d9cacf895907ce254a03fc03911863f747cd895b0ffe2024400806103960f5c7f283d91fde0f5499a85e507960074a228fbd269a26fc7d580e305d21efc7e5807f04fe3e9a4dfc5e5003a4d3413483d71fca17dc01682e305ca1b941a08329278606547d3938d049a4c8a4ddc3d5288a4cd201cc3d52c32181c01c83d7137e0fec11192c9247e0c0c18282eb05fa4394970920924f2385c1a983411376475a4dfc3d52c32181c01c83d71fca3ef41108303060a0bac17e8f831fea3eac7e58e1706a60d047d389bb84d635dc0ee48c3804617b418988c313760844142832d1f7926ee2fb8313005a0b8c4dd48c38bee0c4c01682e313760fec18980230bda08444618284937726ec1fd9209247e0c548d649bb87aa3eac7de83151f3526ce01185ed0466083a01cc039008a3e4a4d3c75b0da526162f2801d03d125e630381dc92d349241df928092cb1dec3b8870a92b71894b83494d87aa0f6484692bf220a135c984494187f64162496c9bf26ce288a494c5170a99249608c8968920315b40da87970a56441ca5985ba91f327a448082851309234e49689451a5224a243dd37303b20fe484247e390360d4c1e247c391a6256c4a2431b9de20612160c57b13550a1618d82850f861f8c43d8f23037e17dc189802d05c60b049d5938d12f225dc694896507224cca160c59d0b2606fc16085870b320b1c51f8a311456283c1c5938d03721c54b868a3a90f70b0449f959f126612242ad887b128a1d74a4a487b879224ec1ec81c327164e341e2877312820da419896a10a66148c49b47e38f860c6c14282c1126221ec2fb802d12521f8ca4982e510351f8e49f82c712491f0e18d828511f25ccca4982c12b3e1f0c05b8a01138a3bc43f18d2913fd1f0eacf973329260b042ad87c30fc706c42ad85f7005a3bc417287e3103626b44dd89bf134e1e4c35a871706fa22b439e89af11aa22542bf858b13663b544da481b8386045c7c083268fc700b41eb83d9026204d409989cb134e156408b93688f87567c3f1949307ae0f643e18131026a04cc4e585590ee24e223f1c3d90b4e16a41a889f28f87524c0d8959f129a226477887c3021e04443f189d91de2277c1be8817146a35144ff47e387b214944e447c38bee179436683b10f8606443f1881b104a27844ea838d276605644e380f7236527864f78a410662436a4a6c3b1292606c4acf87d9021e04444a649df9de2044408793ad06d225a44e48817144125a61ec8524929b27644b483d907924e244a68a1893b30f64511894d271125a61ec938913ca1dcc29387e5139125363b9852691f324c418d48ed936a4d9c50c42c185820f2448a42c185822462259c39329290b061608ef112350fbe1c98d4885831e842ad83ef11d206d4acf8905090a16f444a86770b520f644a688fd075e0b0447884b311421b6c36c858591f24d9c48644b387ae0f6438987170e36247c48887ab073a583c2ac42c1929a23f41d787a10ab60fbc47481b52b3e241424285bd111e229c44a86770b520b04476889711f212cc36d891f1142161438d8910929b1e842ad83ef11d206d4acf8905090a16f444a86770b52524c478894d058223b444b8e0b11f125361ec83d728e2244409a8715123e0e24af7859712110fbeacf89050b52156c1eb83d907de23e41d8864312361e7436d89190cee121431b888d113a1c4c71e89110e2a167448f46378f3a14f42db43ef837e0fbc9c6891a87df0f649b3890d0db214cc3ce889711da567c482833d1232121431b83ef0b6d0a1618d82852b3e253448d94451e26246431a89050902245424b853d25f525461ea83d925c64a8426792d8929b2464acf890509020f5c1ec95eb121a0f9c32188e9129a53bc96892c5259a24542a1856d1222393c48f494d9e26125a321c1bf27190a1618d86430509248e4918a350f4228ea491c79b0f3a28c243dc1bf078a17942f9839b0ce5190e79193ab2e650a1618d89510052007405882850792248c43d8095129a190c338895b93b228da321c31b12a200a400e80b1124621ec1e4959f13d63bc4321849707aa4ab496883f925fd2536acf89eb2926234c4a6428593be0a144f0494d8362256c6c5894d059a27424add395111e51544ad82cd146121ee1e49493012a567c4f5887b232225a4b8f89d492d351544479395217655247178968a323567c4f5889702661f941ba91910ac238bca2387e3103e543c4dc519187ae0f64b8f8a2d271244de3b88550a1770da4ab8487b912e06c4a498095139a26d4b8f8a3710f6362c3f1881f13df0b5ca5849eb93ca28c424489f893cb) (ReplayFast.packedGroup 6 0x188e1ea83d707b21454310830522be45dc80991210c0654e441a883f2b161184228917a8c430f541ec83f7245d18761ec87190c3a188428187ef060a188a3f7c3d9242e14549054719944250844d883d51de223e4196867da3d60fdc8f6461d87b2187431083030c4747b428a91f08c430f648998515225d18761ec90a70a2a428a2edc58b1275173e1ea83d9240214548fe454b87b24d9c08b8a030252071426bc531141911b6262802d07aa00741ec846d2ba22362236c4c50bee17944d34271807211b413e8271205111b60e78039202a09d48914427808a181c71b8e80884b140c4ac43ed8442086488a43df8dca0c920e7c03904d2179400e934c819b0a144c6403980720f5406681cf07da08dc95e923107be4afc38686f712ee0c04146926a87bf033400e95a907aa073c06692310bee49ac1ef83bf084d073e06685e5003a07a40e783d7084a4a0406680390bee17942f985ed003a08dc9779249051a56a4978870d0dee25d2212c1cf019a17dc1eb8369084a4bc492489691186109e47c9495277510960e783d7060249220e7c427084a033401c81cf0bca00740f4934d1ea208c4146828308da135c41a88050a9622dc4638ea68a97475c1fc91e489af03e4a9c446d87960f6494a928d24f24a4c8d291cb0d2e187414b87ee884f033401c801d2b523d441e08427007203347a8801d2b5210940e7807d007e00b4236883d0fae027c61c814b021a55c428188f9077e496a236c5f70bca0f54a9c84c509ae5afa213c0cd0bca00749a68283007236ccad48425039e00fc2fb83d507b2109c2369539098a31d426bc8c30da111b603e8095106a20f440287d7013e173c80f8d872131109e03e803f07960f6494692792192469462380dd039650fa212c0cd007217dc00e85ff07da08dc646925d2b524a4c46183bf11f25254a9243ed930a03321f5c13d06bd0f7e1ea83de839f03342f2801d03d2033401c802907aa0f5c1ec81cf254e4acc82a83eb25560a3ca9484532a0a4aec2a1896e87d7073c1ea80cd007208dc1eed2bd07fe4a720e7c0cd007208dc1ea8f8d2d7e231c0e783c1a4f20fe494941cf819a17949e040cd839e0f7406683c107d24dc492643e987ea48fa1e0c0cd228e03341eb92490072008c00e83c1042601da1e0c07d07ba0f0401f89790fe61fdc3fd87d501360074011803900ee03341ea96bf046a467c4b18eac8783033491f4173ad360fd420592de81f30f541ec8ab707f24c1c26a9314819b231c0b980cd12a6174c0b983dd039e0f64022822103ba1fcc3fb87d5107603e43ae928d0d2e1d5c94a40f98ba60f741f0883f0bb617641ee81cf0ab60f2c1ec83c125ae0fd497a845320ce01f42128427013e026c1f581350e3215340d887b5110203e4a0843c18d2e25320b9c3dd039e0f5c8bc92810c0e011411081dd0fee20ec1f084c512b2135a066c8c7039e26cc0b983c1019a1d748aa40cd87ba00fc1e581c90c0e08840ee87f30fee20fc3f887d5107603321e0c3dd039e0fa4303804507810fa68b6901507ea114c8be43c1839e1d741ee803900460f2c8aa92792092072411083f903ba4a4c3f9888b0fe208d431291a482e726cc1e088c707ba073c01c80230796254c0e48607008a08840ee87f30fee20fc3f887d5107603340b9927920920fe43129293234a08d444541738bee17941ea83d907c213140b983f50da62ada0b9c46d07f20fa431083ed0c460f641f084c5084215042d2867d02e6114c2cf92f51e6e5c3c49284d50a96227c510467d898a17dc2f283d90da6323a236d05b08a64b3a066c3dd039e156c1ec807d013e026c21384250362120c066813507d219f423692d710aa311c53c495387ba254c0e749b387ba073c4d98953a2da0fd44a949b387ba231c2e88045044207743fb883b060a0c0c1ee81cf07c226cc4a6c4c50bee17944a686d312b24a524d9c59d137d0f063c883c1271223e24b1c023003a0adc03b88f904763bc4a2244a98b4e169425448c786d2258a1efc8c324d50f761ea916107ba4afc18289ba87bb0f540e783dd21ae4584181923087bb17dc01685e5003a140cafb86d2839f00e42fb83d507ae0f644f581cf253a4a9c95991610a860f744f785070a120484292923105fa0bac93592031abe385ca7e834106a628548e883e7118d0f761ec83d525660074011803900ee131426884d3257e435c9a183dd05d6480a1eec03902461794a978865271a312499141cf803a008c01c8077042627ac1ea83d9039e4fdc26784e709d20f741ef92d7261243ec4d981dd07f21fcc98387fb046a46c4030862503ea0c4c18a88652429073e00e8023007201dc10983d9039e2cf48c241cf803a008c01c807704260f5c0e78b3d22f1073e00e8023007201dc10989eb039e2cf63038b3c839f008c00e803900ee17dc01685ed22da0fd41fc917d231608d488a806108aa405401f807d039e44d417187bb1b0535163e689ff907e091a4f7c3d707b2281c4d594fd2a0a154450981930ee217242e549eb87aa462495d92dd07f24c441ea92bb008a181c96e8039004600a42f9801d00ee084c11a81dd24b646d43f980610c4a21bc3fd829523c607d4133831524320d4c4b19290929b17dc2f284c50da625324f4cef111f1279677883a693c347cc17c925e93bf19c44b749d9820e14224dfc02d003a)))) (q (q (ReplayFast.packedGroup 6 0x5cec3c887710f5206cc510855114461b2c50a83870ade1accb82969687970f2c2a5807f2ad211a4296807f2ad2152c26b43cb8a960f2c236454b80fe0f541ec89d888db152c09c8a1880ff116c03f4425841e0a921e5c5352e4d056e77584e1099249620acc1bd02ea02e60ce812880ff01fc492846d0a62056203fc92502b216cc03f91990bee00b417180b90bca00740f4842500521b94abb87bb2d7208cc09585030e1901fe492807f02b215340ad8d49284223e429883ca8a9b01fc05c815b1a9223e41c083d50c3a4882212c159084a1534492854a8a9b14ac2998a108a97280c29c8a20884b05642d995eb0a6211a203fc07f0171056e0ac85b3124a46620acc15b0b1624948cc815906d2056c2c5857f144e166449d854b146e02e42ad85e5003a07a49a6827f1de223e43cc854d01ee109438c870d272a08cc41587bb2bca0cb44da454d9de246cc0958f511b663cc415096fe82b3056c2c58925143202e42a681590c3b103c1fb841124f63d447e3454d82b6162c2a58a370b3224ec49287bf2331152e2cb815a83235c7c47c415b8e7e152c30e879f0c46156c2c885791426281c38a81350a6a2844b878d4910aa125447c815b1212283c4f883ad03661e8c0c8454b8f3e188c05c85f7005a57642c8854b0a99187630e86228f3f14b4311473faaa628322edc415254102e62ed862301721e7c3f687ef0eaa169c28982d50ab64664aa98a0d2842165c2cc857f136a28dc49d8a270dba1e5438a88a3114e1cfc42ac3690f7f0e1c3df473f8f2a1cfa3f7c3ad07660a144cc47ed8a62188a3cfc5db0c4614c451847558cee19e44fc959f133119f616782bb050a23e477889a08bb7188c05c859105aa162c2a6c52d0a6a156c5088a130b2615e4a10970f0bb615344d78495026a1c541d881111212283c4f881b10f2a064605b86770321188e4928621943a243428dc2cf0576146a1e5c32d136102e649280b9079611b649b85991406164caa943cb817211b430e83cb0b3214c449d43cb8bee17941ec86210c460f2c0ac84d709c21324369928e8c431884295859d126918862ce893a879718841e5852b0a5e28d21e5c6210e6224d41e58a108c4728dc2958a128c4335241c188f8879717dc2f286f30a66283408383ca8c3b162c2c985db8a5a24d22a6c52d140d0f2e36691b2817302e449283cb19c5146e14289908797162cb7240b9924a11b405c854d14420f2c2c58a028797052c1e585db0f7d0f2e262802d07aa00741e5851b021a42fa2edc3870b22288a2e7d59f1319153605c858b029600b400e85912aaa043430e451b805a00741ec84c50a9902e60a5892508da00b400e83d9017211a428d815909ae15361e584c9021a431a28dc54d0a3628422a6c52b146a146e6a4838111f111a6aa98a0287970f541ec84cd09c649a205cc9250ab60f5c1ec80b90796286450a81b528e216044e48a230e2e52c43cb837d17d6207c07b88cb23661ac439e43cb817214c41e5415987aa0f640ac43cb8afe289a0acd2690a2a499205cc46d0172056451a89f92b3e26646a488f9057228c20acc0b9124a11b40ac853113e6567c4c882b91439056e1ec85190a3649da0acc8f91a92466205cc4c5124a11b42ad85970172056414288f902b63524510415b8796056c05b8d49036a04d44d08a3b124629041d9867f0e2a064428c8cf8879712146a48a3a82b7352448d41598a62288c23f83870f4a06d409a94150b7a03dc44791b3114e1ac431140b9826a0f2c1ea8a351432239451b87150f7e0eb40d983870b9e176c3f38845297e05640ad854d08d200ec06e915124ca02e441a8d568bb70e1c3cc88d50e7d06462d281910fda228443e89288b9f0f5c1ec92730a2a49fa2c1c67913f911b6492846d0bee00b42f2858312b2280c2ed86d30b9e152e2a582e28c3b17dc01681c5297a0b8c2e7c5cf07ee4dca2edc46d0b06280c2c884d68b0717dc2f2861d0de6160c8d9875b0d99160e30e81710b0624dc29985da8b07140c30e846d0b0618842fb802d05c60f543aa86f90cf91d562fb802d05c647dc3f783311361188601680f706d217dc1eb83d910360b94b038621144651c450a9463036224322c1c17101ee0da42ad88f906761e7c0d983c3105a20bc40a87e716721c6442a85330eaa160c516485587ae0f64a0e8719100b2724a388a148eab0da42ad87550dde160449d8a270e3306cc09a81588c471c543cc873c8b070f5c1ec94710b060e9a30ec46d06d217dc01683d707b2166430e82e305ca51c43108a211eae1b9431194bd0386243447c82cf1439188e50a8a230e2a24dc09a855b01ee140c385956b0f2228640da934a8c4317dc01682e506a60d0417185e50c461d6c21286cd0c421c6440288551186092c81b83031ff9230e1eb90df060648e242ad1bd06064252402c3d524560c0c868471980460f5400e915b081e58648b88077046a1eea310c3d507b21454310871907ee457a38cc3d507ae0f64181900121aa43b412590968c4717dc01682e506a60d041ea83d707b2188c38c851525da41a48c391e104964ae238cc3d507ae4b2c82f92a322e6476c125c07d007a181c139865104960f82311c3d507ae188c38c8605060a48e481b91bd245601f4a9c82730ca2092e12588348e330f541eb915b22ce447480786032a7220d4402826f2785) (ReplayFast.packedGroup 6 0xa141b88622869f188423687930e2e0ebc2cd807f07b24d9c2c6837b0a9628345038a03026e11a44f88183104a20bc450867f131a0a141b88833067e0d3c4aa82432999060e44a8875108a16ec2db854f03061184290446980fe567c4c68909141e16fc33c93a086f70f649b3858d0c4211b43c98717075e0dec50c861d144e1ca4422875511410dee23686210d660f649b383130f261c5c2c28a15026e1c441bd970d0e7a06ec4658285103e520c234458588da18841bb88e10e2e5c340dc891088db02d41e589450dfe02d41e589450b0a1884236859b14260ebc2d1879d0e2628b42ae85cb111a22743ca8a012b3e17b23cac677147d1c4e05a83cb2b66251237fc139146d188e19a88328bdb188c4d245cb8f3a01fc3e185b68b0b0f5c1ec87130e3638f451643cb8b9602d431083cb146e06d403f879d075e166c50985ed0b09188e33c8a3e8797188405a85cb0c460f2c3cd8a3e8c470f5c1ec87130e365acc51643cb8c420ebc05a85cb0b36284c2f6846d07ae0f643118a012b3e12544f689a5147e5d742c68a2d0cf20f2c5114623816a172c51f80b50b96247c2d48621016a172c23683af0cee228442d80b7124a50e451145ed88da01fc1eb83d90ab615942b58a2d146e53f42a889ed033a1dec3898a01123e28fc29385a90cee12243cd8a232e6a22822e5c14b075e18842cd83d707b21c5c3c985ed0ab6172c2b3856f140e152c4848a0f29fa15444f6819d033e1dec4f894ab29ea149c2d488a12d6e280a2f6c37d0c421e4c38b80b50682166c03f85f7005a17b42a586a905ca1cf440b88d1135e22fc37f833b103623e22f6c59b0bee179405a86cb0e2e18841be86b3291a01fc3a7814b0682008c1ea85ed07b2188c93883a707520ef414287950792084478f89988c47166c0a587ec816b56e42cd80b503232424507896b059e06421e5cbef119102d605a83cb0c4616442b2859b0bee179436887be8c47188c05a86210b361644a228925027224d449f89370c6a0f9c4a847d9827224ca311c3cb016a188403f83d707b2188c2c889fd288a18d4a6446238c46125405a4637893627ca311c5cf0169152e310859b07b2152a1e5c0b50796173e1ea83d70b221f6c22e43cb8c4228ac2cd8a07016a164424a944513ea18d44a883e7124a285205ac6210b360f5c1ec8923016a283c5188a2b11c2157450e936713720f2c33a85cf050a23e44ce87ab0cfe27f423d8919032e364c9d589730fde24fa2e7c07f066a4e1c1b6867112e50f2e1ec88e1143a4d9c4dc86db0e36168c2ae83af113a223446781b9123102d6491859b016a281c513807f079624e40da856b0b0b500c447939529c50f2e1e582c513bd02d638d80b50b4a248c310859b141a1adc311451b89365a3205ac923016a146a2a5c6d90db653a228dc71b0b4a0ebc310859b07ae0f6448488e10aba24342a586db021e2274446863708fa1214bae8904821f19dc33c89052b3e23d205ac1370e3616941d786210b3601fc0dc84910b7e223405a86d91af2043a05ac07f0b7e22342d286210b360f6405a8a0326ce26bc36d810f913a19dc33c85cf13e102d62d2855d0a3601fc2df8899111a06e41ec882b10aa227436b8527021e1f6405a80b70b09215633b86790b0b1614acf846890571b6c0dc86350d6e237a410c6770cfe26723f6c02d003a04323edc029003a516c33880b08f7f01fcacd459b8b36188648d867d1475166e49286210fb61efc377859b1462245424b959f057626623edc7bf0dde166c51889150fb6008c1ea801d07ae511431a8f5b25a601dc1f389f92b3e035c23947db8f7e1bbc2478a308b37166c246848b1231166e3df86ef0fda00a41ea801d07ae1c4413487db0b2e166c058845d092e567c41082ad132a15843f74821858e24fa3f7c07f012e586c1c482ad050a396c4ca47db8f7e1fb4488807f0b3623a42b088212c3623f425988f88b371efc0a5859b07951c463df87110ce223c2388c7bf0ce21c42380c47f091627f2377c7a90ddd166e03f879d0fb6224445f87bf06761fbc38086b1127e0f541ec81070b36143a410c3750ac23cf23f7c1bb06761f723f6c581135511b61ec86d908d90fae1c883ea8f87122c51f47bf80fe5ccc3d1c26900711e7e1c1833b10651e562fb802d0f291d563aa8a308f2b206ca0795708e7f19fca3946238c3a1fbc03f87550c6a227a30ec3d90db21b6c476458d8b4e169450a458587b226b49b389f28a970f642c2446d8db624b2234c3d912fa4d9c4c8407f924a01fa1e5d3ab11f101fe03f858d0a9657ec518858d00fe152cafd861d08da28dc3f783cb127611a42d385f7005a0f5c1ec87550f2a188ca388551139a0b943899421136a1b7441046238b1a01fc2a595fb0c3a11b451b87950eaa0f2c49d838d07b20f5428386b10fde11a42d387c3144e04d438a93c911aa232c4228929113918762c6807f0a9657ec506852d08d1152e2a596e68b1b14c4234454d8ac206d43cb969688db01fcade4469879601fc1ea83d707b224dc2348a030a0e142435880f708da28640da854d0d8a288c2b68797071a5a5c50a94711392385c5f5942105ae26c22a6c4691406152e236919889af1eac6c9446d87b201fc1ea85070bee17940e2973b0b1a1b32234c3cb126e01fc2fb85e507ae0f64262853714323c4c0e285c911f2)) (q (ReplayFast.packedGroup 6 0x268c9d5892687bf0f7c49889a287bf3bc435a899e8583075c0ea82c106be276c1b042c1871e25841c989a303ae07541f589270bf200ac0e885e700360b044c586d3021a03ec35c909a85830b04b06899685830e4c4d1836903ae07541f589270582264c28d86b10d6a267c1ef84ca8a370e4c4d181d703aa0fac49382c1132621cc245899a87bf20743f481d703a607543d7896507be1c2c1b0897b0dae1b8c1b4898f1db60444a8e44cb8582264c38a87970ac206d444c88d7110216f439e88af0d62132c9ec899e8997107c23e82c1132616940eb81d303aa1ebc4b283df0e160d9c4bd86d70f06067c1d8876f1006118c4c342c182920b0225ec7430ec21d0225bca6d14ca14cc534446d8c5608d49f94469a8163b2a1ebc04d00ed0f56a1e83d707aa10241fb8fda87b30f64202841725a10f667f483fd1fbd0f5e1ea8fcf07fa3f421eac405082e104494d43cb89c2132c95a43b389ba136c26392b886f715942b7856b1a250d3e823928702a643121a1c1b5036606c455742c183ae07543968366850b23dc47f891d11f655f44854271952612f20e7c01d034a030c063930f025906465628b8f1552298a0c7c01d0d7e1b1ca964183880e48aa05ec67f0179043e7dc83f91f8103e61fd84132485033611a8644816b11ec24b407f8ad6538a00ec01d13d201fc3d180b511e20b1448c40b5803a1bcc33e82c312e500e6b8e8708805b104c8ec40298dca0ca2011c7af071e509a00ec07f032200e413480f9019a02d4310801d11fa2454a5680291232274c08795e90509007613480cd016a008c1ea801d288a00a42ce84551eb601dc01682c713a100b6066859b0bca1c8c1cc94ad2a6600b44e995f52a5e1dcc3af402981f2033401485f307aa0f5c2ce845d092e567c0c1818e832301fc07c83d5288a0644acf849715765a6a0c8c029003a01fc01c82690162073c06685f3031e098c13896f907264c8a07cc925019a173c07c8191019a0b04310859b07b212542c889f10fb227d44fe94450aca18d4985419181f20334160859b092a27c431b89f481f30334160859b01f21644b8b94450272064431086350b361a4a07cc0cd016a18842cd8029003a03e41f38a0306f62724338859112da24343259445143a24dc05886350aca025c83840f987b201fc96b40cd816a18841eb83d9019a03e41a189d528e228b44928a23093628fca22863507ce4b621a1c343019a17dc2f2859b0d960d3c49283b28687188403f85f70bca166c36580cd0d66158c989862100fe17dc2f2859b0d960d0c06686b308a24bf21d9c0f9016a0f9c1bdc3d707b2201207cc0cd0c4203e4359837b140103e606685f70bca166c365807f07aa511407c92be86f7567c4d2891f057628fa0c7c0b513a2260415d88fc819b166c06689f12b3e263448482bb141d03361a1859b1426033433b8a0e819b166c06683d907ae02d44e39471140e1c542d286210f26152c03f88a110ea216c0c78925140503361d683b301990d0e2cd8343141e123c484434f80fe0f541ec8ab686870d0c2fb85e50b361b2c03f83d507b20fd455b434386860d3c2c3859b0d5217dc2f2859b0d960f541ec92b906860d3c1eb847d27c20f2c24d85930b360dec38089f886f711f41eb83d92eba24341bd8a18879711f42cd83d707b227d42c9975d144e24441bdc4912e2d0d3e1a1847d07aa0f5ca76845c86870d0c23e85f70bca166c365862107aa0f5c1ec834f06f60f2c23486b3128a59fc2b292b5253e126c2308a232eba2802234c3d507b24b0495c8543127215bcb3f43cb8bee17942cd86cb016a18841ea89d513961acc2b192c086f717dc2f2859b0d9602d431083d507ae0f64a3894d113aa271435993e0869f17dc2f2859b0d9618841ea83d9069e4ae4359891f091e28fa1a7c59b016a0f5c1ec834f0b3e51c44e688fd092227421a7c59b0af224941bd849b069e24421bdc90d069f123cb8b43438bee17942cd86cb07aa0f5c1a186a925510d0e1eb83d9068613541fa92c6868717dc2f2859b0d960f5c1fa92ca805b17dc01682e32a65060e13194ac816b02d409c8182816b11b4310859b079624d435985f70bca02d43658341005a0f5400e83d9021a0b941bb88d324e2206c1d3418388da0f2c05a83410c42166c2fb802d030624ec49a851b11f20b9440d88d2830711b42cd81832a0a0d0c5068a270ac60dea1a1c1832a0a11b4310859b0686281c2af834f1a5226ba1a1d5050c4211b43c987170bee17942cd80b50d960d0403f802d005217cc1ea83d707b21acc2b4851b27fe0d3c14282e704ce48748f38343252e1cf40b688d508ba2254b4f41838ab6188423687930e2e0ebc2cd807f0b0e0d3c0c1854b141a26bc2d184b708d20a144f8898d0cfe228444a88ba8307156c2c381830c4211b41ec837b0a421b5c29145218ab614842d186b30f261c5c1d7889d11961ce2290c51b11f20a14359855b0f261c5c03f83d707b219d4290975d08f611f40d285b70a4e223c3b988a70e7a0da4a1445219042160c4c4451b8e2e06ec9be44b786e20cd49c3437b88da18841a78d291369060e1a7846d0c4201fc0c1837b1432187451389b50a3612dc394437b88da18841a781830b0a34a44d841838b1a188423687930e2e0ebc2cd807f0a9628345038a03135e11a409b89f1030620bc450867f131a) (q (ReplayFast.packedGroup 6 0x6f4b9e458d8b1a1b4a416c6a9024d205630896588f63182c36945b98c1219ca09ac5b10b5a16ac5cd8bad175e04d42dc44bf8fb205da234c1bd02f10c461888139175d0c4623487a727562e444ab81bd06220cb45bf83b9022e1eeca108e170e4652b41cb882104b25184096439783da4fbc315971c862306f4749892f175a11a49d58b910d6203dc2ce8397105a2054188837f06d62d84a8a8b8686230c4416a953328422e1c3d88b7e88d34eac5c885b31d2624bc5d68bb3020e2e84234855d097e2e1ca9986112a5d1ec63d8950e9103031c017439790660dfc1b58b61170e0e5c5b982b714c912fea0f888d103e0dac9c3833b065a2ecc5bf86c5284212fc16a892f27022eb243ec1b92e190b0638b82c08b0312aca9385812be112262448a8a90eb01b401748738eee1dd40f68229035e4c8408b86a92aca0842438c7830eea1c2242dc5770b920654a9346618c56074c305870526c6580c33085fa819b18ac066485587164f62422c33b118a560200ec01d1dd920ae00e8f68904b007498d4821803a3caa40ec01d21b1205e00e94fe900b007462047ef803a353a3f6c01d19a112c600e84b08fd300749bf4725803a1c923f1c01d19a510d600e84348fbf007495b47db803a53ea3ecc01d295d1f0e00e94528f7f0074b5147a3803a51d23cac01d2cf91dbe00e954a8ec700743ef4761803a506a3aac01d29b11d0e00e952c8e830074a42473f803a54aa39cc01d27a51ca600e93608e430074a614713803a4ea2388c01d11b51c0600e88c08dff00749d146e7803a4e3a08dc01d02351aa600e9348805f007401745fb803a17ea25ec3872ca6521c25e4693abe6590233fc67f04d6409a33fd11f04de404233ec01d26c619842584679a6be0e9a33ac6750a7a14c450f4675946614d450b464b8d7215a439e43eb836a0faa03fc1b500fd0f2e26e83ca884f133c213463783861f8a311ce3116ed18860228e208bf3031443845cd8b9a29621d8c5f9076102f629880bc8b1b1eb42c6461d808a25e22fbc7212d4d17d63018dee8be715fc9e740d181a2370a2f6c0d11dbd17960688d468b9f03447a245cb81a23cfa2e2c0d11c6516f60688e748b77034474e45b781a239522c9c0d11c0516160688d848b07034478d454f81a23cca2a5c0d11e91151e0688efe890b034479c446b803a0a54059942487d71e5ca6043b18dd246ea1d6c5310e7d0db63cb954c86c357849e8432b84da34ea18bc36b2e01009e013831727560caa1a2c0b3068a0adc15d89e6868b5b74059432b868a598c05988ef057625c2013c317292a009c05983450656259a1a2c671062d009e01381d703aa0c5ca0680b3055a23ea013c2690166009c00d80b1068a239c15d893c868b0de42a543178bce17d418b82690ce50c5e18b83ad01660cae15b88ee862f0cacab880b303ae074c0ea970b06da0c5c1d88cdb07d624ac224845506c20d7cb87877d033e200c55d919d052e46fa18bd571062e0d121d8c36d075a0e0c19689bc86db0db423582eb016607440e981d5076111ae05981d303aa324a1d8d11b052e443a1d6d5710166279c15d88fe86db02cc0eb81d303aa46dc14b9194868f034475f434587d624aa195d57105630cac15889e701660a5485b432b81660a544a442b1856202ca18cc03f1c3d0c5e0eb81d303aa0d841af877b06550b0609988ac850b075c0e99408822304642ca40b7832e4e2a059c2c10b0a153c24b82c1063202cc2428345090e245a059c319058202dc0eb81d303aa55ec14f87830cea1dd43be89170166067c0d2952306ce4e243d088ff02220b14477411191fe06ec47d88f70b46044418b836d123a0a1419690a10abe15a41a3436d83760ec41d088e7065a0b5c09990a11dce15ac2b0890b068f241ca93890e862f0ec40eb81d303aa47e48e48317234504461b483eb0b2502de05b83190b6e0b040eb81d303aa55ec14f87750efa067c0cb8367022225744a5894f078e160caad839d12421f944af4111858202dcabd87832a461dd408893891351044616080b706320d1c08881d503a60a7c0d2957b0efa1e243ba83bb0bce3c140e087630b2a27721a3d62b2af50446abd87750b0a4e244eb40b786320b041a382cf06820ef41a280b706e20db43388a3c816f02dc0dc81d303aa55ec14f87830cea1df40cf81a52a4626dc0888335147216543b18a1a82231e941d68833214220bc2ad885b08d6107c2948557143628a436e81110a8d0d1e16082cf03ae074c0ea957b053e1df4b4389ce868b16144fd43198a9e0b04517957b12261dd4167938913c50c5e1a28347062e0c649bd45b7858216142db85bb090a245c24389fa8b77179c2f7821303a2074c32291ae8b6f153c51782cd122512162a782c10b0a16dc24289128b6f153c1608585092212244fb459ba262450c176907e8b2723fc47d836f11cd1216242890286db25c44f3836d139d16362c585c48b0b03243448bc88a9f0b04abd81d303aa0a7c0cb87750a9e17222c1c2c70139153e160957b03a6075414f81970eea11449ac454b83a2075428d8521a01609bc88d451b84d609e481143eb815e5c2a160c99b0582260c16788f287bf0c9419187730dcd0b060eb81d3058250244bd42c19de20fac1ef82c112fe17e40eb899f05ae0cc48fb93b523d1132e614821c87d70b044bf837506ee) (ReplayFast.packedGroup 6 0x38221cfcd7d03d50b5e15c841f0ab6068c0cd803902ee0c74ad0828b11890ae615c81eb09a613ac23342b985720c7416b839f03d6150c187846786063abcad08ea085af07ac2ad81a3033600e40bb80ab014a0ae418e85ab0b5a0b5c5618ce90606076c2a18ba508ce0b0c64d44678b5e16ac67085ad19d20e446448de118de0ec49f88ea085af1cc40f5819b057216b42af88cb29c22b04187830303721f7416b82c3271a32621cfc5ad158233bc1cf82c3193107ae01c81eb1b92119c2ad81a3033605dc2d585ad0b6214746df854319d23304560848708aa371228ec0390ab6068c0cd844902ed07ae2ad81a3033600e40bb80ab057209a42d785ad1b825cc425d85e3269a07aa233c0390b5e16b42338dc92e6210cc6ed4467898e373a16bc5ab0b5a0b5a219c4dd1b9d0eb62d585af0a7a0e8629a8ce085af33cc676855f19f500e618e816d007219ec2ad88c0807300e41d682d729c214ac18e82b904d223240b683a0875b0ae41348609075a19cc3bb87850bd22c2c3858d82875b0c741cf82b904d229ea1d0cd8f04f2383201cc5ab00720e8464d877703364e2a1d0c5ab00720ae41628cf0807300e416bc31d05ae131c26887591ec10b5ead8831d1e9a13743ac8f52807356c418e816d01ee0ae4134803911a236240048ea105ae3d4c26e8f4c85af56c4a5187b11c121a8c1758e78807356c418e82b904d21ae401c8391075a56c416b8f53098e3d8216bd5b10ab6528c70b93f505d639e42638e7c807316b42d58563144a0c740b682b904d206b40d4877703461e141d28cad08ce0cb419d833918f234445db8327065204741a982d903da1d0404984330fda00e215cc3a1057214742b182d7063a156c2d5819b034605dc0578a7f18420e7c2a4cbf3059e30721d0c2d7063a16ac3c295b10b420e841cf88d917e63a84196833917be15245b245a1ab620c7415c851d0ac60b5c2d58c2111a20e6c75085ab196e1e14196833918fe2f042a4d5f52d8d147616b82b9063a156c2d5819b03461e142d68c15015e0e6c0bb8cad08ce0cb419c8c79176e57d462a82b715a1119ead883ad875a131c75043ad835a06a40cd81a31d450b5e15c831d0b5a15a42ae83ad05ae119c60d839b1961119e1d0839f17e10eb62d785ad1a060e8460642d7857214ac2ae831d06d20b5c1d085ad0b622fecb3385ad0b622fec3d281bb0f0a0cb419c8bdd16c657d41d68bce85af0ae4295855d0ad20c741b485ad1196587419c8bbb0dba0b5c1968c7a85af16b43c48785299e0adc62c42b9863a156c2d585af033616b42d882b919d2300c6608cdf2a2a0e6c1d08c87193233bc0dd957d18da0b5c5d1833907ce3a5216bc5ab0b5a33a42d78cdf0b6233043c288dd0f4a06ec0fb83ad18950ae618e83690ab616ac2d7819b0f0a119c28e82b91816339ca8a839b1916328438d81bb0f4a0b5c639854906722eacafa81e28a9332842d78ce70f4a1c6c0dd82d718e606a43c288331052207ca6a938085730c741d08369073e2fb42d78c010b56119c28e87a507322f9c38d81bb05ae2f6c3c481a90f0a0c9c16a9381103e20a4603883305720ce45e694cf16bd147660283a119e9119e18e83690ab616ac2d7819b034616c42af8715180a330c67080af2a2a0e6c0bb8c89193656c43cc85491bc231bc46983af035216843c28ea1064e3a5416a84670a3a55449c048d3ab62234c7818f010a8610f477d48d38b5e16ac67085b107ce330a2a4c5ab0f0a0cb419c8c6f174a57d462683c3856e2b0a18ec55b0336068c2d6817b015e0f0c18e854911a6302c2af8c0291a715a42ae8c1a8a93068c2ad819b02f60f0c2a4831d11a623542b4855d0eee066c2d6837f078e32c246ac1a30ab6066c0bd83c30a920c74469877711aa157c1bf83c7194123562d6838b19dd234e22a8ec0863b15240d1855b033605ec05785ab0b5a234c46c88d51d82113c21f8eb5063a3aea46cc5ab0b5e16b46078c150936301246ac3c311a60e2c46848d38a92156c0cd81a302f256c4736817a8a930f0c2ad819b034605e4ad8817b015e16ac46585491d8623544698c05071633d246ac5ab0b5a30541c58d1291a716ac2d8856319b2120c56e45498786232c2d585af0b5a16c44698ccf0a923322469c3c3119616ac46984831585234e46588d10b5616b42d88563157123462d585af0b5a3424689849b19e9232e2d888cb0aba157c66284871591232e2d685b10dba121c6b146dd958215a456b43c38ab6066c0d181792b6205ec057877f0eee16ac2d8875f08aa112422c94a3157616b47608f1d1dc23cd47028543099e09dc601431d8a86133c67442d78dba0cb416b831d07852326a50860f1381231e75d8e7102da0bdc6df48c59bfe150c70448c38b5e16b4ad88dc12e6234da460c19b034605dc66e80f7001122fe00f807691773d4c1878e0883d707ac6ed8da305f236aa0f5c1eb1d0e0bdc70e46998a221a6428348af8b5e16b42a18d54841b1b943dd870f0c565184106812b267a46a239ec6b90ade1cf2456c6650cd61f0a451d52f0f762192450c6511a8a30e22bec0c3018e1cfa265c30f21390d16371870a855b0ab445085e70bde15f40e881d3099623aa156c2ad01660aec14289b6855b228401380b3068a0aec1568a3912e20e741c78a3d1a52273a450cef10689227e0579650912b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc9de40878086021c6d68043026a4f7c6f4413585f200e406f8d2700863aba07ec0390eba037a06cc03908b6037a043ce8b0087010c0438f512b8d021e0d48043138210ca021c0430352066c3c2808703da0ca41624087808606a40cd971d0c1604a402180d9042600e406f878d0efe06a43bb81a30f0a021c2818d271e520c9c19486a32a5e385c1cb85fb041a09641b240438eee066c9c580d906720cf43c287770e16010c2d585af195214c465a40d981b2072401c80df051638741808ded02e237e409a80e9008603f428082d6851703640e4813501d200e406f830505fa3c5c7678171008603f428083f71ded03f60d4819b01f904d624084871d0d03660d4819b1b361e140d483ad064e00e406f80d910fe368a06cc5af0f0a06a41d683270d4600e406f8ad30d6216ac2d682fd01b204d414585031b9e37246de8515175e2ed45d6854d0b322bba09ac03901be2b4c2d7875b09763b1c75b8ec30a0614541888ba1026a2bba06cc78503520eb419480d92e3a066cae943ad8352066c162c0870251036601c80df01b212ec0e4875b058a0c0c17584a51b9e36ac30586a30da613fc6dc83f71b790b1606c84bb0072037c0e4875b1c1a368c1768de50d460a2c27f82c51be50a2e3bb87850d9e1ec438741c9839238741838da283930c0c1828dda81b31e140d481ed0652021c0218785035207b41948087090200e406f819b01b238746f2830101d237b40b8812d058a01246f985010219036601c80df0352066c18282fd1d0e3b3c074817101b203f608680490259036601c80df0a023bdc1fb8f16810f00e406f88651a4e35c46f282e91bd9010e7b083051c1900e60d4819b1b3603f43c281a9075a0364b8e81ed065202ec02186010392282401c84c50b5e129400485051d2621946b68e911d4239841e69665084e1a6c41a80871d3103f63c281a9075a0364b8e81ed065202ec02180390516129428288650a3a0bac2078e6a81b3110c06c80430072156c2d785ad060a0bac07e8e86888703640218eaf08860be473044438072156c2d785ad01fb522c28340d981b20eb407e84a505170c0c02140fd80860eb43c287770e12579c07b80090176213c145830501f90a2e0d681a90336068c74a8d6d1d423a8c22188af1d31010e1d680431382119a07ec4591b3d036674a80d9089a3a7a06cc3ad07fe02ea021c043075a37a46f980d91c3a11646ad83070011036623f803880870eb405d80d900861f0450240d9875a02ec50283ad017636841d687c1138202ec01c83db0ab607b406c850f1b822c5c17682fb1d5d03663c281a906520eb43e080bb0bfe00e426283e1107a1f841ed80d902a6055414580fd07f20bb474a428b875a270401c855b0b5e16b4a45850881fb399c1458d6881b303f406c80db01ba3b247f98e788b6320fc42f8e4a8b43183c119939e8a8b1d6474244bb8976394c18183091d1512ee6f48da305fe37b2243c3051bc9120617782eb1c390eb60cd81a9075a0fc67a8812c875b0fc43c281a906520eb424086410bd6121c01c81a90b56066c2d8812902020b8c24b8abb1c0a0bac73b44878b5616c424b8abb1d3d12063c287770e1606a41948481090e12ec23388650a3a38b41fb82eb1cd514761758e7c897700e43c287770e1611fe0cd81a908fd121e2d585b11bf238341fe84971c09120674a81a3035a06a40cd8ea300721e143bb870b07ee3a4423fc5050251119e0d48433833604a21f8c1a90336574c3158645075b182c01c855b0bc6183434c439f8c56191218ec62b28310b5e1fb8df2858b0fdc6fc42b98cb61d64143867283d72954526855f149d00e6162803903d602ec16b82b9075a32bc78442c583d61ddc3c2870e83d70ae40f582c50eee066c9c58789035a06a40968235054a078a01cc2b9007216ac2d687ea83d707ac0f682b90f1206b43bb819b27160a9476241eb842607ac30595c72892033471282211bbd0b5e0d4819b05ae049caca81ea858b0ae401c85ab0b5a0b1216bcb0103d50b165768ba50ac22e8a15cc1eb0572134c26382c50c2e565c6e742c58a8a0ae60f595a107e207acad086170572565c6e442b983d6568469f41eb807216ac2d681eb05720b5c162831d073e15ac687439f8b5616b423f8b40863b15742b28b48858b0b142b285ab0b5a16c4593856b199d0b5e0f582b90b5616b42d882d70aca15ac2408cce85af07ac15c803909020b162d585ad0b622ca42ae8b2685730b5c15c95b1058a13ac21942c59bb63d2c27482c485af13442678f4b058b113477b42b99ea63cd4273844d1dc507ae01c87770b5616b40f595df0ce20ae459982c515fd0ae63bb803903d6577c33885ab0b5a0ae42b08c0319d60b16162938916390ae601c81eb2bbe16ac6788671180a0b1c56141eb807216ac2d681eb1e322cc20f5c5ab0b5a15b42b38ce880730ae401c851d1e5e07ac2ad831d061e55e46ff40398ab6068c0cd803902ee0c7414582b906d211243ac8d531bfe1a8c46342b98572156c0d1819b007205dc18e846705ae0ae41cf841f0ab6068c0cd803902ee16b42d884bb118a330456084871cbd12ee2ad957906390b5e15c839f03d6156c0d1819b007205dc18e85ab0b5a33a42a182d708ce55e445d44678b5e16b425d952111850e7e0f5855b0346066c01c8177063a134c1cf95a10516) (ReplayFast.packedGroup 6 0xbbc2b8912f0e6e147c8a840e18a861be46fa80e110ce218443187c510f2212c44282470ae215cc2ea864f0e6a053c0a681f129e214fa070c6970a8637d474084a1094e44bc28c851701c2068c4288889048e15c42b9864f0e6a053c9bd41a3801a1f143eb81ef03460c4c13d826f22a244741a9950c817f1a5c2a185b501a601f42118851109a21243eb87bd110e217425084a70ae215cc24985190a2e00340d180e10e6a1ccc0a7868f055e02fc9bd401190be004488983fd222900462a180610c4a00442e888e1048e1454428884d1fe21f143eb87bd03ea3ab425381a9052a0a5c0d1912311b6510a42fd17b07fa4612008c62500c201f42a1869700221934328885f22fa3fc489184610846214442687c50fae1ef40fa8ead094e06a414a81a30a3e510a42fc6970df2145417784a110ce217c3e288b31d5a1aec14a83fd0e6e447c898851f22a5237eac78505118e08dc8b9918d089a0ff48c144f3889a13ca46ac27911d11fc647485d111bd13ce46382370426563c26284f311aa1fc483f90f521e6145422b90f708b211047ff90eb007a09e42a188e591c207743f9883f10be3e5c12348e18a8617442e9824726aa12823f8c8d5118e08dc109845908821fc4472827911c1239647388e50ba22384474c0d3007a592c46c48e787fa43ba472c46111be23861fe900291bf034c03e95bb11b1235627988c7046e084cac790e121c641f446f90e909fe439c22c84411ffa437c069803d04f223643e687d5107e1fdc46a824691bf563c27986b108ae142a279c8c7046e3af427990e9060a41f2279d58f09e63af44638235046e084c470910521064404847860500c2189422c8f5d20065b0c46f827903ba21bcb2687f30fee0a540ab87fb0faa43244ad88d9062a43bc85483532b552386463823711c20ff483f48e1ab1e3af424c83fd060a230246fd00328fa426246dc65b0a3d236601e8e4c91ab17440ee48d3896206b2468cd151575023e047808b0671232e8a388c9842a467a463c3d700c6019c31388c58c92230e77882708c4f189c15248c1a5ee13ec87c48bb94c20f9c53248afa0de0ff482f487f861e4312427c2f105c5191e46e87bb0c52191a419c7250aad1fc61fe90828fd711048b347e1a6325134a4547dda25a0c3c17b921a8f831f0418182eb21491f0685a82f723dd1efe804914902a641da218c4310aa51e3e0a286ff828200ba25ac4b50a15165683d85950dfd1e360198d2e8f133f2c1fd92788f0b5c54b4d477f832e51da3bbc3b9022e06ba3adc0c3092d1c863d681c50dca045c3dd95d30e1d1c6e12b8145291e0a8a380c61310551bfe30686468af71ea42bd85c88dbb1ea42c885c88d970714352c11902511a6623582a68cfb01ac03481ae8cc305840d746338a06568a318c32d106517fe2ff863121fe139c86a4631899e134486e45ffa1fa44222d7c357011a2cda2d6c08d035d16ae37287088a9b1c5c1be874e8a3f0a1ca09451d8c121c041a644d989fa345a25dd6470d95001e0038660894b001c33e449d800e3eb2243c007229512060038eb088ff001ca18401d800e0072233c0070a3d05fe003817e8887001c24e4433800e5a4a213c0071e85070600381c087e3001c3df4083800e020a1e9c0070d490f460039602879b001c7d043ad800e50ea1cbc00720590ce6003936c8623001cae042f1800e529a16bc0071a350b1600387208517001ca54425f800e4e6212cc00727dd092e00386fe841b001c9b140e5800e03920e6c0070f1d06be00381ae839306f4b9c41ad8f861c2a0d4d135062a44520d1c00f000a026a0cdc00703a61d143a6866527de17ea07ec067046a517206fc491173903662f585e30c89021e2988ce480870a0c1b240398c220ae2004c28323a5001e04380430efe06a40d187851cc2001c75780091d160c2c1868de91b5a1f042d083292a1a089c1b240098eee066c9c5804301fa390c01c80df000e3abc0048de9061e36b40b8875d088a0f4422b80d9074e3a642628e911ada0d0412540fd8086001c75780091bd20c3c6d680871cc20d4c01c80df02e21ddc0cd938b050e0e8a004c0090086021c7308789035a183c07e827f06a64d749a68233002e0a9412f40fd8086002430793c11c860a340218d6d1ea234cc3c481ad26ba08cc71282a5052e09bc05dc0cf14e1002602185ad0b5e021c730948b1d42001c757869707a600e406f80bb141217f40e480fd001237a43e093c109b235b41068e43039a11141468e9923a6194474887f1106a54e2106c777033609fc1a9938b07490026021800700123aba0e4c6150086001c7578de900130c3c00480d91ad9001e02180871cc200e406f81a90f0a0724b8e81ed0652219400384bb0eb618443bb87850e1e3a12003c043010e3984351878503520724b8e81ed06520b8c00c82e10176075c30c934d000e1e243c2820d0c6217ea0e4c1a903360724094420d8efe068ca6241c98c16010c0438e610d46075c01c80df0f1a1dfc0d487770336068c3c28d2710ca385c281832906ca54bc36983971042096409682350419021e02181a90336021c17982f11bd20fc43e0408780863a2c04382f7008606b40d4819b034637a40e480bb1d46010c7a88d33080a3a520e4c04305f63abc17b8de9000f001c0e4804b2b5107260f68633008634cc2098e91026b)) (q (ReplayFast.packedGroup 6 0x1a1c0f8453f9f3e09bc7b9452181a6033c7e4451f804e02fc134851f03e20a8c279859d267205f228fc19f032e4ce40ba44f38c2a127a230c2c72cd90c8628c8672862707b411482f1064212042fd427784de41220fac0210fbd02fe05f831304d211840fa845504ed07d6b0581f50a3e018c14f4461817e11542304465833e065c0bc446184ee019c05f831304d21184ab281f488c71dec3b8870883eb011c01380b1037a1d040fa4277817e116413b962e88c3009c38381850caa1192225c0dd20fd07c63c187750e0e061432a91dd10421c2205fc27703e209ec05f844d201a40541fb900e817f09dc0f8827b06261184290900d017e1824231865b004e09a422584f2817f004405f94f68a4309dc0f8827b20220fd480744a78776129a230c52104ee07c413d9019089a1184806452184ee07c413d90190a424042253c611104a124c33941f184ee07c4226914f22a209dc1fb944283e309dc0f88313094e53dc8a9853f1f16105ca21453f802245441fa914e894f09dc2318313004e09a40f8844b8c12196c25341f184ee455c29f827703e2112a29fc27722a6148620a94428a2f48a418790ae894f19cc1dd829d0c56146a16ec2dd0bf5120e43f928a84ef120c32d8277062609a425384590a2e115428f968b0c1213ce339823909e5147e0428e13004e54a409e845b0a3e3964152866b030a1ce435e96748a3f011c0cb846b01fe05e228bc4830cb60c4c1dd802704d20a7428b86090c5619cc28dc6410a331f0c125451784d2129c2418e13010a0c4c14d827708b2009c28a84552d15145602395290a271aa423f44a78906196c13c8277062609a428994f7094e182433984f30a2a410c00882388a2b182413b8279203a085418982950a2a411c228904b2066411475688011076386418184c509ce0bac7fd904f114640ba28ac3f5208913ceb6c82bd0f56329a253c27904ee4134279827704f2129c82645138906196c13c827706260eec0138269053a144c82686090c5619cc32087c3000e1e9c385451384f209dc0f884f3a086113482383ff208907c620781f0894f09e413b83f92089124e3a683d0890709dc135851b08b2471422a95e307ea471a232d1dd0c5a2084b3a44638a4209b413d900688c3103ca21444b889a453a1e7c30722b10c4eab882aa83eb1f6472341f1ad062d420d1c7d9035d036e074802e81331aa49ba405b8662319201dc05b0075004e3a583108023115c226901b034607c46c18629211602fc0098459089a02647938011157607d406d8247aa0e304a0fac67f1bee357439181cd0e9a03720f8c1a30cca0ab4ac7860d0f8655b20d1c099017e18340d191dd0ce6196c0f7c2a12cdd068e30697251de219020a6c11301e900a608b802881330044ac7804d089a116422086690ce2231c11b809900e6053427c81a283974c7429a96c8834703dc15681a30252064c0cb81a901ea4c940178287012506a635187ed1879068e15681a5022e044c354876f22720b7c1439324829b231c04c82370022113400980dd86060c1c8c140db860645f204cc44d11a2563a014c029065218a4320405bacaa120c5fe403bad3a29fa009c4590026084c05f83d700c6189c00f8f51007609a4a9b902080773d44009821307ae01942ca805b089a02fc00880f708ae110404c910d227e40248a187bf2282072c1e7803b01a6000c230807d0f9a1ed441f80dd01b6068c2114099919208548cd83fd2339004e2208f510026004404c830f089a450a04cc457002602fc008814d01320c3c8a0409988b211841e780f7061e443480487bf03960184312803b00fa034c04c87cd0f6e20fc3da83f30846037406d8513034715048a2948b22510536187913e80273d4405f8441002502fe31582352e31004e008958f098a02fc0a681a309f211348ce923b2286491c927924d2496072c03083cf0082150c28a80dd0946219c009807d08b240e20d1c44d24a5053627f844b24a502fe22b80bf24720ff492440bf8022563c2628459029a13e405f913f247a490481b804104f2037403e80d3013616c43e640bf88c202fc07081a2829b49148a681f120810046ac78011029a11340d481ef029d07c623080e083df141492f83fd248906a685a850524a5053600888c7046e084cac784c5029a11040d4844d216a48ec8a1850109f61814926924f2496145434b85430942219c22c87f9207200f4ac241a9889a491a0a6c011029a06a41fe8441247106a62209248829b00444638237029a44fc0d1c3fd228d053e85c83fd2165053646382130c0a23540088459206e02fe1fe903a802302fc008958f09e613ec2828501118e084c2268459029a0c1426288c126024bf483292d50a86145401e827911c9053618288af04f2235406980e10ba2236423087cd25b627fc97240e184f21fc205fc011060a563c2798505017e110496540bfab1e13cc28280bf08824bc205fd58f09e614141fe844d08824ba2008c8c7046e00443f588c7046e004405f844122f102fe463823700220ff4226844122e9004622c88c7046e004480a900f089a0ff4808401189e6237cac784fb0a02231c11a823704261314226801122fe46241fe916e8023164c008916d222237d48b4916b01a616d42a180bf08ca118c0708295052e447432d814d1d0244bc28f830122a1053632d8863110a) (q (ReplayFast.packedGroup 6 0x1bae1e9946c8d270234b0946558c1e3c9c11994a10c6f1dfc15245958b2a08e2009cd3d0ea655641da8d3d00265062317c4d3221116ae30794a08b2b18ac1e6426bac2e09ac7d242b98cb6127c15c87c30ea61c2a287c6091b065c943a9874b0381119e14e8238806300c42b6855f16850ec63c187750e150b0e393872b0fd90afe393836682cf45841fa916c805b059c01682a884f709ec23342ab8ada2c7a0b3c02d04d2059c778966e84df120433941db8e5a58b20b3c02d017e09a4b37865504d2076c03a94b504d200b4b37972502ce1a4cb78827904de196c31b826082cf09a4016966f017e195413481db008e52d413484552e4a00b415580bf03b659bc023845908b6274c34982ad0476019c1088167103602046d483b1005e4ed4079850f0d6a0b0c84d916506060374205919284f318447a7867284df3ec413786f7204109be137826b04f240aa157c42f10050aaeb1882c7055e2a5a0edc1db12620afc01682a904d25c9415542bf83b600b41548241017e4f7c6fd42ab848208fc30a96b483e31ebc2d541db855600b60f8802d03b609a43df8ef1030a07d415080771cae011c1e4864e805b07c413481db005a1efc3d580bf0e961bac15f862e805b07c43df81db04d258041518197271a515c0ed9437005a11642ca46eb8f56076c05f82690eb216ac0c280b7054514fe6d4853e8c5f0eec15082a300d21ed20fac01f03e916be8a6912905f641da28ac6eb1eee104c82e431b8f4e0e5a15fc6870a29076e05f81db0e961d4c134865b03e219ac3df8393166e007c060831b052a02cc1dd81cd054a0f4c317820e83b71efc13480bf0b5e07c41dd9725093e1c1c0e181db07222cdc6fb80c11c0206ba0edc1f1057e09a43df8ef120da1ad424f861109e602841e4873303b60cf48a647338d6a02fc1b487350e6615b429e8aca8f7f09a40f895588f6b0964107473594d20b1c5de4733836a06c453446eba0a2415c2038f748caf195c39385fa83eb00540fa467f9ae61bac2fd405b80b632d2316c6db06623b7219aca9b066a2aba313cab5155a517c55745ffa25a1f74b58918c8b6b16d48ad840322c516d620783f722e1145614a80b3030a1a0c289c82110e1129ea3483670e5617ea14dc331067618b20f8c29b052a02cc05f8269296e129c28981f10546065c9c587530a29144e30a8e510a25145613480bf0c2a4d3400b851327be47743bf82a28a2713cc1c98b3689bf13b427592ba89a7138c27284df2581129e134829b296e02fc9ef8615052a02cc1dd93c123a64d3400c84a703e25334151819f032e3d6c289845102ed129e14d82690c2a474c05f94b727be0a5405984f305721d740f8823f03f616d413b850f17ee377453d8cff1ec617fc7bf84a70dee104c26992b88a270e8c1d58753109e5402253ccff1ec61bdc9ff43d38dda1ba42fd4357852a02cc1dd825706ae1aa40d74167808e059c9c481c310e50b0e36782c30c4d0d8621a855685370a5405983bb017e09a41208361047607c41e481fb07a6193c32d85af0536129c9c48ef1038601d419c88410ea606bc24f81130d52178c3098e8d01220b0c9a0849727490f4e13484590a2a1cca1b0c269047607ec1e983610c26116422685b52e1e193a1b0c3d3047607ec1348295016607c412085130e66193c1b084512bf5144e1348295016607c432d829b094e1c321b0c67f06c209ac13c902b081640921b0c36104dd0f4e11d81f903ee07ec1348295016607c412083bb017e01d41e9861308b211341f28d150882193c23b865b0b5e0a6c24f82b911a217ec19c875305e24e721e9c269052a02cc0f883bb017e144c3a587530eba1d6439a82a3032e06941e983a3093a0fc443d43d38546067c1dd950107a61f1c1a84735877616bc14d83390a2a1cd41d18487837a121a39ac35310f5145614d82950166559428a8e128a2709a414a80b303e202fc1d283ab0272144c399864e8a270a54059829b04ae144a399d43704d23c1c22a8139157622aa384d18b22c20fe48b64595889a1652016c8bd04d600b2378cdf705411a3e32d85fa8cab1d4c9c4464fa86e2aec24b867e84df449413790188c5b2a641638c668c4f453413591c28b6b0a5405983bb0cb60a741904595817e19fc55d94ef0eba525c29fc2691a620b0c7d843d3839a0d9c17886f085870b0c1e98ac7058e33da1e9d6e1058e2afa161c6b90d6e2b8c1638d2084f70d5c0d74277852a02cc1dd87530cca19ac1e985fa84db1d2c3a981cc817f09a405f9457058618b413480bf23a618549a6801700964c7c13686270a7e104413b426d8c5a0b0c05f82690c2a4d3400b931f0096474c136827b1ede409420890288587165405f82690c2a4d3402582c323a63dea161c2c30b2b02fc1348615269a08cc0259339004e1dfc1528e590f061dd40c286870d06147e410870a858702fc1348615269a012c11f81fb04f618b48e9802703e216d428f82c30b2a0efc1c48a4a8b6b52542da462d9c6202fa314c08901950de65908379190115062a0862925321be494946298dee1bec94a4627a08609bc8e245d58baa49bc20192648bab0fdc207927a805b3e3c2ea802d1f4517561fc83fb1f5117463e187088b6b0f142798f148b2b3dc481f4541a452489c37a92248a4351ac9a644618a42411a161c2c308c109de13b91ca83e3) (ReplayFast.packedGroup 6 0x433c17691fa84ab0a2c12a832e80b7016c196833b18f9035623080d301aa3dca036c6a900d90f4e1e988dc8aff15f43bf4427811216b2197c28b0afd09ee19789188307475413d40ab81560294354410f81d2109a07cc18301f2043a431c863124f3ef44939230925713149f28cfe87eb0fd47f149298026295a493c3fb247d10ceb6f97091495060e91a81831f6d0c96192832307a6069432c84329213069421942f585ea0c3484e46c98ace3442360c6c10d9217ea0adc15b1b49095612a85fa90c724244318fb68f131e249354925844208ac7c849238c1a565a490d4d3260121d6049876f10e9079e0f3891b8792556215ec503121608320f3c1e7057a004c48d491d91b6354a488c91123dd0af677881c3123a079c15e9335089a3f9a48fc41b1f9d247691b8648894b0754252491b96b62d9c1678a5692332da41988b56922f065ca0347859cca29b20f3d23703cd0c761d8860b2a2d079e09581e72ae641820f3c12b03ce0c7410d44a5894a092a12dc25b054d0cbe19e832f17c5086e10d87851f0d0ca61e98328922b1a2406482a68aff526c2fd450d8a1a14442bf948a92270f4c19244718afe11c2185c30b2445244692982f92285092e382870304960f443d8490f82c619f2486c56715a1242e34f87470f61242620883f71f7103c607883648a2f145c89e4385870a0b92483c76308e509ae1bd856904d518be31784d291b717c446d4905ae261024998490386165bca241c48322a522d684096f4910b177c9f94825910a22d22acc19d104910d621a8558909f004c42744a78282129a47fc7250aa923f62ef942a8d170b943458426909f02cc4a382b512e11c26017838581da213a1bcc38506f25c0a2dac5b50e1123ee3d68d0091d31c8c188481190220b422ffd5cd06b20a4a0ecc1d90bfd18e631c88e88c7718ecb5f48f98c2212043a2867285373fcc35180f101da0a6c17048f780964ebca2486190e1923d634583d091e708b4110918091e30bd4185913091df019c68e87b5872e1ed2476c6c50e1923ae33883a690cf219c8a1463b8c7648d41fb92428c77100c207922a8c7318ec31c8cb891d318e45ca45d18f4e17420a8d28720c6054487b48e7a0d6054488048e58bd2178432242cb859a0b2a470c7830efa1abc3b148df899e4c22165c2cb155d1cd63d3873491b7178c339448989122de2468ce3b26f1233615d8b6c9197232c15a82cd152d232e57082b318c123265798bc5177a0fac5c4448989120ad41668a948913317c1598ade81bf58f47a0963d0912037a450c76308f120ae39c82a48c7318e431a8b968f470f4c3d1480b916e202c7144825832a05d2018c5b300611c061568700833719ac0cd48178ade5a92160c37705811cf61c6873c84eb09d4450464b8f2e192a0c7c2ad031d073e0cb81ce8e570ab441544e5855a20921f8c1bd07e100b6016872a89bf139426f4805aaf6205a3a1c5e110091c46156874289e70ab438842d180260b42169c01305a501461408050836b06d49974431850613ca0a3c14708611c6e060871a8c474f7c3114621802618822fcc1150bf109660f682588edb1e6c3b648c18f065a1245fc7931b2922ce1bb8ea4813b004c04e48af86120c2c85e42dd82820b72317c4db0c5d134e45784d31dad22c60de80a3013122be95d92bf09d6435a046c089011a0ce2317c4e10c5d22ae00c83ac81bb0374aba48a3802e22fa05fc0bf22f91efe35187be90ff2e441f38b8c864f59c43cb8cbc82370c9c794811a90f3454c112928890e73eec111914290cf0894928469d8f261a723d1cf290f45218e202922a90bf09fc553485d84a60d9a16ec02705ba0d92427c0f1035d0e861d08cf287fb0ff491683f7247520ee012814511990ae608c95070f0e0ae216ec25505ba0d8a18bc31719051fc60468266810f14dc29e80868fd72c6caeb47df8446463a3eec6e319211f1611d94b7047d19fe33f81cc8e571cac4588bf887d70df41f5421b8f0a3e2410d910c8f7f1a8407a4785842a088c1108f9883b34dcc1fb81d88e6b1f0c2e8874503990fb61f688ca8a7f14fc29b853b183d1cae1c1838116111c1e7e5929308324a120c2c6f7030a105c20092788def3f249428655880a49d2327d28524ea0fdc93345db8eee357ca0443fd88120ff491542598452096229fcc090a7a3012225d54f15d910ce0ce8093023502f664a8c6b195602f462243dd85c657721c5c56b0ad22bda15ed39110ad05ce3c282bd02e60f7215ed71107fa176a15cc433055341ec2fd429b876e06ba135c55d168d06167e383fd1f950396354802f01ca04a20b3c16707fa10248ad40bfac3e4572016c37f07120e2c59140138e56061413480bf005a004c15e82a90f5e4e2c0cb96d9054506160168609055a02fc1348185046a1bdc38382b905421e0c3ba96010eb21c2a06ec44b01ba0c1487c4185805a182415680bf04d21bdc0c293891de21dd43d58655093e08e415181f901821dfc39f853e830b1bdc01680bf0e560614135829b0c9e1cceafd84512e1d0a6e11993df0efe0a7a135c02d0dee50dc30480bf08b64f0422c84552bf62aec13541858dee1caca66802d017e09a40c28bf70caa0a8c060877f1b520a6c810472b805a182415680bf04d20ae401680bf04d21bdc383c3bb0a1d1bde01680bf04d259bc1da8ef10a1d)))) (q (q (ReplayFast.packedGroup 6 0x239c33581210eb611fc1d2413b8bce17841e4845508a210f43a18985112e0984473875b027526163a185e716aa07240df83b50a42007c031806704be2cdc0b182a70eea50a2473c1c900e61d0244bd4eb092d148609083f0894b09040f3448b82fa239c050423d8f8e55bca8d415fa94608f4305863d0949028658280a115fe1484581898507922bf2050ca450142225c57e40a182be0284b068b028143122c0504897859e2c12050c53d01411e7e0e286dc8a4316cc4d7853701432c144c3893113622c1c52281b92c6622644188b0913662bec3cf8afd0a42225c05045218a4229124d9cb0913622c1c52281b90c5926c67788a45059e2bf24d7c48b160526b624a970e8f4326b43d090aa935b2ef43cd8bbe93570a1c24f451f8f4e22b4332851e90b701ec59e8c2c899348c459e914683e718940f9444ba68648cc92b84c924b50e2e1c5844a8a37182428d48278aee12ac42d85c90ef6209a077d3e527d203bc09443a180e64efa043c087074126a601e81dc91d317ec4748f10934f006401080768197018c06549a58822269207ac19f01e926961fb8fe087971ea42c8866b0795239e4d2954711cd2696864904902a64a42408d5c3052e20443ff448b89162c120e3c1c717e925f61ba838117c907ce14b806103e5217e42f83aa91eb50b43d8870511e91f063868c910da51d1e3d8874704191656463870e86e71654120410b86e6042c57245db804e25f21e3d40911ba1dcc35385db078d166e3e0859a934703e445e83050f3923e63bd877111f116662cc88948fbf1aa439f81288deb421411682250b5d19e6ab786788ceb17f433a422f845e1f7a33ac6f50d75051e08c86751342051c3544991aa8a26424d0c6c91a1a14d46848e2719f903d60d280f50cfd267e5c48b6f05762972155c2ab26b526760098bd4933702746da966e91e723cc5414925813a59bc1dd81cc91e7004ca3d8c2287132d645b58b571a522da21b9c38906e62ba2189c31307a521ce492887290cf23cc43345ad844a498a1c5c38b0b5a2f023efc7df1fed05fe41087c302fd1b9e3a687450cce184437583d30d461b9a37fc35f1ad61bfa189c3130dd50236046873e9333199c28c4997888a1dba481d2d11fd2101c97f418b9206062a4c0c9812da12656a9d830c90570ab441544a78056129a4c9c0a528a11d0e1c894a484b7030412d468f8a065aba2b1c2ad0e85036e0eb80da8977075434741a983ae06a2189c1d70625059e30584ba817f059c05f426b9cde09ac2b14991984230542b38b028d931b245a58b530abe2d124c7c30d131b2e0c993490992120ca2356c01317ae2a1415d8c2481e703cc35688ae93170a94378819f27cd1caeb9288db0e55042e1ba8b588207042c081802e8d931b242b685611a3103c617180f105c12626b478c048a43004c57c82bb16090d3e30a852082a30d3c0a8498795fa2c144c2c2cf148907be04e81ee8a93152453f497b83ee047a457c46b0a2f1ce415143cf85762a82186c30d12f6145c1e790788a2f0c0417f9086861b145c457914d061a41da481c77312050c2e185934706020c148a94983adda2604b77430ba68e0c2c8a149818df21bec981497f83725aa24bec65706c925ee18182fd060a433a4bcc83f08450a2e14593d492ef1e0c34c433f92120c8a19bc33f066e2a621b7d5cb14922a941b78a5492eb1c1c20a84171f9904ee09d809292e71ab4079894e92df0b3c586496d80ce0f5a034d4eb00d124e623b8938929f19fc3b18802869f253c1a7489b913632ec5e248aba2fe4c0418790f690db15f423c475583f21d522eac86d11560b7a1e0c5d5078249aa4b5c67f08f125a6245803092cf03848784963849e251a157c02f0cfe0aba4b0c44302e9257e7d5920307f6482201bc03700e1232e4658b7b178a0aec537495b8a0e252c2614959a8fe5b5a4abc4f328d2251a4aac1f907e1254e16c881c8fc71f8ca8349518c1223f4320494f82aa055c7ff494d8e8a1d340e0494bad8a14424a4c015275d01b6036802e87170e2c225494788d60a7a364c6c91a3d25161668944845f08bc1128f94919b23345c0494596220acc579493f859a0acc62d4433962610ca3f8c17b27b61fc249ec1d503f60a7428c493b818e0842368c8f50da10dae1b58ae8927311d423980c71fa51fae58c87eb11360b345244937854213cc14f87830efa11ac0748dd2921f07b41048229121e46a249ac46b054523c689c83a68a4f148c3c385268b1f104420291fc862f163ca5d420b962a2c6c18b40698412082c034847a91bf12348d048818b3253e233fc0c31101120e2418dd70cfd021e043853b0a5a341a373c2590fd119fe478967282d705ac0b281ae89a30c44a0c43cb8dce1d7a1c2d50d17061aac66b435b835e0d6c1c243b387960ecc33f84e709a119fe1d988df257d112e2258ba48a4f046429387730cfd0f2e98283cb258213249864563969a158c5a040b5887a02d233fc77b0f0619fa499c497086d24be01f901091e323c4b3c49038ef61e0c3c3867e8743021c1d044d189a24aca241c4831206460c186907e925b1d049f649198bbe17a42f58dd70dd51e767fc92e72546101c96146fd8dfa0cec1968c708eff376465e46fd98c60cc464f45ad8ade2bc2230caaf06762b6a197c79d2bda1e7437e428b85160c1c177909e8517) (ReplayFast.packedGroup 6 0x433cab89005077e1a4487c844d21ba103c88246918d22034c55846fb83ea01da37cc6f90cc7198c86e46f98df243e400888c708be084c11b908708b211044b390048df3198c22690dc8cc743a41fb91048c5310eca75461f85d600022e4c23b04b25bc2212c1510141087e0cf819702ed00c6018821e872b15b4486438594fa11ea1afc8cd14b5092e1b2824b0e4e2e0a1abcb2112de292a131c2630ef20664b6742d7ad8e5b24299931c84c7116c6a8826306be3d941ab809508b2004c16b807b10b613843fa435f876a0eec22c807b05ae02541ab8c2d0ef2098c3c0875f00265b1c4ac856916790d5e1dd83b5051e59ba16bc21307760ed4138426384c60a3ca5142a7876e0eec1da8c37265230ca14dc7810ef21e1c1da892484c7569c04a8c2d077221943c581ab0ef2066414d85c9054e11e413142a783321de42e4843f092e1e2c0d5847a8537569c04a8c2d0772219422384530f1606ac3bc96d31006098e55d8e7305d63a6a129c96b086d092e1af94c705b2057e2fd80cb83fe0f4a042c611129902060de80810252020409580850102032c0d2815f037a52f423683b104960e4412982a72cdd097603a864484a702040af83b1037a52f4042846d01960694129801700ea2394152826284a7020412580cb072206940de83572cdd092e15680ab02b1057e0428081037a04a406594bd034a182c1db82ad053654cc0af8d2b013a092a0afc081037a04a41568728810b06f40408129010a032e0de82ad072a46ac05180a90d5102160de8081297a1c349e58129034a032c09580651e6204f41db82ad010a05641cc8d990e522c2c695815f06ae5bc41d6415f802e01d42128262819704f43314085855a02aa040c107020a03fc09e83b7037a0ab40b7801f04a6148404087bb28421b9416c80fd0f8218443864081876e04f41298339019606f407f810502de020499b83950e860ab433f801f0a420214a56810702be09744b282c311e909761db82ad107657742f585f10bc61a8c1d8832084a70214a5681bd076e04f407f810502de0ab499e8385072a079c0af82c311b620ea0afc70d27964f1c41d4085837a0edc09e80ff020a05bc0658107010a022412b825d04a654fc3bb848703ce0e6437d8f310e1a057c69583cc82df0ab416287948197041c08280ff027a06f415681710c520e1437c836310ca1c341d8816f019619fc16b81150c3e11ea0b7c16f02e2041c08280ff027a0edc0de82ad08d6095c4b08794819705c41c2816f020e041409e83b7037a0ab406582d712c21aa412986fba39a0dcc0f340cb922e022406546f9876e1df49e589650e4e1d1a1c2c13d070a0d7a314c10501fe04f41db81bd055a1eec99e87770cfa11ac33f862901fa4f2c66b466385360d9a31bcf310e69187e0eb95ad01221c222f3c78f27b917861658ad88a7f4f2c79887b48827065c0d2812886575bec98e422584660e7a01ac75904f10006000921f044a484c1ff920a8003486c11292130002105c7da4001806a00049024231855a21b201ac2252426102490d4001806a465c000913b042a0894909801108b2110422f903101c24832112c035232e000489d8215002611349028b3d08a2487426d921a806b000489d8035243e08943008231240a113422c92132062110446a920c84630cac01ac413206208c401a8fb4846318ac11a82312831104e209920b07f61004902844f2425104e7da82d3846a0b46033888a8463508423642238dca3bf201ac0012276004c11180cf006a481430e840d0fee484c3ea843d11b2483201ad21b089a105c909400180020a3411891d3240a47dc01f82d11e4e183c9ae85ab04663ed49a690ad232e005c009809d019e00d43e487d1013656bc03e91b9241a198c31b826285a3487c16894b71f690b468e985e0800300048fd91f705fe4ce48564001800208c67189030800300041688fb501a6484c7a8921f089a14fa000c2d11f6a3d4490f91f7045a0b447da8f51243e47ec8fb8001082608c48cb83bf0c3e2044169441385a23ed49de92051ea20cae209921e80030b447da8f51243e09a48fd800b0002026c3e7880f06564ef429fd2050827103c90d432ba3ee08c48cb832b05a70a0c8dc42d1850600cc13491fb2372033cad787cf101e0b4490293bd042647dc1df832b05a6465c119921f0d2214fa168c269237200cc06795af0f9e203c8fd91f70826487c11583bf06560b448cb829504662524a2e45e18826481229fc44d242514461c6838315d512963d59558891706e4a4f42f585ea584485e4355807a388c4d4413baabe125a04bc097079259bc04b81c507921784308813b0c2a178c228866b0b920eac3b995f5131d025e2f0813b08aa185430485df08fa114424b866b087a129411d8067012e53ac10840978bc6182430886150c261be425285e7224e025c02481c3103655c45958dd706aa15f43bb40978e1a144400986ad014214fc24594811312025a37cc6f9224e59ba37cc70d075600b42a08097131d178621e891b092e0b1ea758b54812f0da41d4944d0d92178404b80a114a60b1c5a74097812e2b6c571956715a9025e0d880971832307ca2f8c268bc340f48398305202d0986262826088ff39a437d86f9232509869f283b28277185430484a508a204ecaac81390276179c0de807500e61f6422a817b02ee)) (q (ReplayFast.packedGroup 6 0xed403d8ef10446045c3dd94210dca0ab43d3875904da07c40d096d905b60b64624811d046a0e8c34589931259088e08b87bb28420d4c9a2869504462cfc1d281bd06b60c6a111d4210f5e070c7a3877683e3088c0f883b5875602041d24385aab23124b374371885653aa1b2d4210dca1eb4afd8c57038a52f438588fb05b2140c3d84319802e00941634315802e0c520d1c07b037a068a18ac02512c50c3603d812b00ea039217ec1c50e250b1e3aa8804857b01ec1888259047d05a63bb8168854f10ac23d429b855a22c2115c4e109c6085a10ec21d042650cc115822d2c7108ae1158f9d043258e2115c22b2c71043e03d87730ef61e0c1b2810e851f01ec30487050e0618f4240882104dd092e03d8757088a182c28184510b160ab44a887050e061afc24085fb0ec21fb43158473049623dc095424b9576182c09589a70c8e09167f9859a83fb50bca5180550c3207443518865048a007c08e81fd0f461b9433393ba848b1a8c6eb942f2946015430c81d10f1e092a114c0e90c6507ce3c481f3080a0fdc7e241f3a4ca10447e340e181b220ac13840d389ce085a04dc09b01a6114486240d381a6115c04dc09b0452026c22c8ffb048a43341478f7d019e07cc009847d1576117c22090c30cc601f43c687cd107e562c84982632d9a0a0c10980e0851f11647fd844d0882231c00884b9218a430c109845f01c3038483c4245813611348628415219108a622690c483e7026c226861303e61a447be41f38136113486284172191026e0f9809b275a42fc86580132ab2084c1148f7d296e41e459e84db219107ce85f80130ce242bc06990c508aa10f486182291efa07cc141907904421d1c59e830d098a345a0f9cffb00fa42bc00990930526194472b9089043207cc86040d3a17e1024864409ba196004c04d90c515760914224842b1ff605f406982630ce225a427a839515b9098eb2e8a80848b026c8628abb08be42fc00990c308ba11dc4e990932b16214440687f9116e0a5c84489390426187483c82330815026e85f90cb0026115421e84971ff605f4861845f00fa026c0508245084615842b28a7f183a033c7be82cd00262cf4a5b9078848b430c03e801310a220fc3eb87f9106a1e342fa8f7d042e0b1c30882130c3a2cb483c409ba18601f485f803f08be432c0098671215e098c83c843121260914ac59427078a21443b88193101a1f5c2ab88b701360aec018426380fa004c303822106aa187459e87f30aca25e2122c07d08be004c84994372b165b1c4ac88510ada1f5ca4e42298822432210ac2fd05d20bfc83a41ab80e604920d3c24d12ad06863b08870833311fc7869146830701cc03a878e8283009c126871b06ca0a4c0a081df005e07e44a34175887211ea04ac479002101ee0ba807b034e1de40cc8787030604b40d088c72b3a02520d0c175045207b41dd83b5047609c20c1c3bb076a09c40ba807b0f021de41dc83bb2b2217220bac07b1bba0eec1da807b034e1de40cc8787025a537425c870f2d8e4c7429e87f4812b01ec306822903da06ac11c8011070a5d5a03dc09500f6103c3fa409583060c6414d809504c605d40d08d41057906860ba801300f608a46d795c51bd608542f38b3c82eb05d433887c882eb01ec1db83bb076a571433889590fea10240ba8b1906de0aec4b7837d054d05d61db819903420ee40bd84512a1a4c9204ac29b1c8a025414983151a8205d204ac095048a0c520bac3b7033206841da828f02ea19c41054319ab12060c6a08319057b398c15e8e8886330a6c1148297076e0eec1da82a70ce225641b888e28307060cac443159c7e0af4720430f80e601d401742bd901e08a20c1c30f27be0ee41da83bb2c92060c8e080131a8201ec15e862316790af61148de3062a379a0c1c1831a820af47078f6505f239fa15ec3b7076a36c20c1c0131a8201ec114878b057a1f3c3e88e0f0c421fdc3ea81a7076e06641dd83b503061d6472e83a702960c623e8c07b2382004c3e88b3d1bc608a46f3880f862a0ee41dd83b52c911f4603d862389b61fd2187c30f1a823a0c9ef8e1505d63aa2187c6231c2a37541878f6b1afe0bdc741430f8c4638541878dd48f9f3294131c2632b111f261db819903420ed40ba820a8f6b0c443874747a17e432c86384cf1679198633f84748cbb14ccb8d44df89a6137c31784e92625179e03d84e30fe912e611b88c6888f1df422384b90cb910d63b884348a2f009c2f343c783860f1a1adc78106b50af66e382bc84b7051442e42098d06096a0b4c20f0bd6074c2ef8517041102c602780b102d2098c33041bb837625fa12ac3bb1279075e013825481e7075c0794743855a22ba355c21312891a3e0eb897286b71aac1ad45ef8bde246215ec2bd0d1d1cd6ac188ee8e4f0714a6f43858c1a004421c83848a3f19ac0e083110a3d1c2614194b68a2314445cc838115ed0ca633783288df35cbc12041ffa65a17ec0ff82e28307196c1438b35030502de3d580b6881742fc20590cc8d2334541f246638d0a11ca20cc28d2ae10efe1e28270844b183c11242178cc6113410b86f91f0a43e420b9104842f1a4420c8f85089a43e422090f122160efc843860111aa10647c283bf210e442c109821712da424220cd10b089a106487c469188b240121dfd4b70df2442c85e828d051e) (q (ReplayFast.packedGroup 6 0x4fa4088857b0d9d061e01f844906fa063407b857928e204e47278551030e1dec291437d8a0613f489b8726831b12541324187807e1ac43b585a9031a061c3b285a7197e2c94666837d19090b6e413877305b5112621e826486fb0df4b04443f8e0a1ec448583111041108e27e86a11029108633894a284cb08b41328484868f384403c8dfc845b08b4220822d05f60d1c2268582868f00fcad38347089a03421a3c44d007e004c1a395950aad0d1e01f84c509fe01e42e5422d884208b471582fb1db213dc42487b9013e3b4a116c2fb068e3bbc01f860b08423b6411680cd1a71108621e85ec85b71dc416d440f819e01c2116c01304590d1e77284031da5038e34d80e309510bee6c682fb1aea0fdc6bd42fb889a1612139c43f1db109961fb85468433395c7858e39013f16a42d3966080f301f42d485a52cd6055201fc21900f20d1c01f8449013e099404b82fb04e6180c21085af1b1a36442078d970a96104470c8d2d1e4e3562210c4e12ea509ce13280970b4a168c6ba8db71dca3ba426e84f710a221343fc88870ae615c40ab87311d664f7c6f8860504e617747774273893e19cc72488e504e6084c4d442fb813e11241a3821908a209962c285ed090a180c27085ae84330d1c10c8449013e36042c18ed904ca1144792426589ce179a03cc347043200fc224809f0b4a168c2db807904ca3b6427685ba84cb027c224803f04320d1c03c85cf0bfa16dc2c984eb0b9e17f403c85930b8a16da0aac5a50b465ca203cc5b70b5216942d18d751b0213b4228936b1b2220d441c883f110e5d0c21184210ae6358403c864d02aa09946b7835305f6359a2e7c5b70bca173c6ba8d811b2e1824228936b1b22152e41a8839107e221cba1854b1ac21cc424f45cf8bca16942d185cf1db216ee228936b1e4a16ec41c45e589da13ae27584511dd1173e2e286030b5d17162d285a308a213dcba78ee88b77054cba645b78b0a160c2f686030b2713b42d743478432112404f844d068d15962d285a31a865d446a643478c2616142c1834708ae172a1a3c5a50b4613dc42687bd110e0d1c06884eb2e510d1eacb84fb098a5d142a74219807e112404f843d0b0a086422085ec843316dc2e785650b4a168c2fa84e7043220f441c87370ff2221c1a3857302a603449ef85dd0b2516de32c85b90e6208642b2c4450b9508662d285a30bea139c41b403f8892027c01f844d04d2161422085830432155e2f2822d80fa13dc9b2878c8433184c2d285a307ca115c26284f70b9621343de88872e8a15cc2a7815309f6034201fc449013e155c2b285850bda16ec301803f0b5e160c11685cf0c1216dc1098219073e1712116c5650aae11242c285ed013e180c2d78583007e16ec11685b78c0609a42d285a307c22cf422288390b26172c443828d0ae21cdc1a345af89ee211ca9c45658b6e027c2b28e8f087a3b6427b85af10a115962db855704d2027c2d285a30ac9179e301803f07c220d441f84f71e4217561fb8ef88acb180c01f8451087a0f8441a8839107e221c27b8e971e4a15942b9828d02ae3ae22b2c03f0c0610f41f08835107a20fc3fc84f70aca37f22dbc4491aea35ec1fb8d8c8aaf027c2ab85ed08a2027c2ab8ee909ba3b922d7c2690ff215946f8828d06023aca2b2c605044226a22abc4e109ce3d542708451090911de3d683448893027c23b84488a9716942d18570889316942d184550892116c22c85b70b0617b42e5974309ce213441f8887106a15c49b58e190e6e03442c993df068d11de009845513a60a242d485a5089211dc5fd8e1308b6513204fc54b089a3bd404f8e1b0aae3cb422884551ece367427b883f106a355c26d8f5e8aaf10f42a5409f8a96113477a80130a96114422a843d1ece3674796807d007e13dc42887d7013e30e40a98ecd27be085a28dc1bd055a028c416433f855a11ac127851a821f01dc14982ad1cae5ae4087833e82d70ab400a801f022a05ac04c453f855a041409081a28a3f0ab403a80730345146628c93348a371aa40d745198a32103c4d245198a3210142018fd68a33247c95045138e061ec430587050d3e545c0e644d78a26078c6268a8d091a070cab88013179a135c1c78f2318a230d43f28b0e8a27313c28983c91875144e1678a8c8777144c1dd450f813a0a8cb3744f5889a5162265c5af0996085c17b800089970be426544d1814206cc0d88a7680f701ec3da44ab80f6147a0b7c07b02dd127603d8636810b01ec042408f80f6023a213c07b084d124e03d853e890f01ec28d448180f623a223fc07b0da10dce03d8372811b01ec046445f80f62662221c07b09a1105603d85d482d701ec0b5426f80f609ba205c07b11f1039603d80e487a301ec28743cd80f6124a1ddc07b0a310c8603d8320877301ec33e400780f6001a1dbc07b09390ed603d8486875b01ec24043a580f6110a0e0c07b0381020e03d8082874701ec1e8438580f60f321bdc07b07590d6e03d8840867301ec19c431180f60c42178c07b05e10b1603d82c484bf01ec12f420d80f608320e6c07b039906be03d81ae8637106cb2b42dbaa4e12acb7b426d80f60a74003426b84d6536c1bd8cef0ada33a2069c4e901a5099e1828216844701ec213826683e3237c534848f1779066e03d819a823b04746a4838483430124595411d9de2) (ReplayFast.packedGroup 6 0x295c48d8b650b7e223440f8491037241b43cd8b5502ee1a3433b832f0eda2d74177834b286d04ce08581bf0026080c52b891b16ca16fc446881f092241b45aa809d0ece1b6436d8b6116ae512c0bc8133026e02845b1808316d622cca658b5e82170d04101801302160ddc0f241798406004c0df906d0db62d5c3b386d714ae246c5b285bf111e229c3cd817901062dac35a83770e7505e61a0888d0372042c0bc4203802606fc166906d16aa213caac809d03860d1c542835f01420dac5398203022e09ec1f8973686d7070c0098d2914ea0e441e2435f802606fc1668347150a41b419e891b2d5629fa1a3c9312ab107960418b6a837f004c5b395591de2004c0df8c2303ca0cf41c880a1072630941e496ab18390796ab89558837f004c5f483470142020c61295591de2308c6948be10d6a0cf44b8809d16aa2a0410181bf04f63f0c0f2942d20c109ee290827a837f55640df83c51de205b49dc80df0c9241821a3d5591de2004c8368be91236307429e95590386004c60e938b094a0fac61242fb83ea0f5a153c311054e1cba114c229081a0fd217cd5a70e1502e60c980b885cb0ab43f142d38cd619941dd42bd8f5250d2154c6132ea909ee10980df83864e2c3d58ef12ae20f2415e827b2b0e50b447e93f3043a037c122cb55071e0d1a06fd4f701be269c24b824484f70af4778957107920b94154838f04f60d4c16942a983864e2c3ba82e503ea0af4778957105f209ec15482fb286e09fc32483d710f509ee9a9827a85f3070c15e82f885cb070c9c587732ae22d541c7835f11ba51b4a3085eb134e0b921afd57116aa0e3c0e1938b0f563bc420a82a9068f0d7c24488cb1a52267a17dc3c901be0af40e1938b0eea07d4778957105f60e3c20a864907ae01dc025887a85f74d4c24b80dc85f31054ab842d3a6a650dc24b80130076037215ec1c329790aa615e8ef105510af67a89449110a0872154c6490de909ee265801304f509de314849684e709cc0e1938b0f5655c41b48ef107923c8c1c8801316ca2dac5b4838916b2045c38b887d16be041c094427383864e2c3d58ef1079255c45368a6914de09cc52e87e514863c8c4944273871e0e4452b93e31485099e0db8e0684cb018c23d4037819e00da116c26509ae08b429e83c31935099629d853718b9098e7d5858f12bd08b65558ac684534ac495184011fb107ae0f5839515ae158456e42198606099a107c1c50eed07064b796ea8347068c57583751709068e1c0836a81c7182c188864481670a5405987388107020c07140898e8a1d3422140838ce202243ab87590106528c718817c8107020c04487570eb24cfc99b80b1837a147c09640838346022430887590e8a1d343ab8671055a020c35e811d051e08a42e480ff020a1d0a041c0890eb21d5c0de81a30c221d3433882ad0382045ca6682290106041c07f8105016219fc23f41c181121d643ab81a3295a19c415681c1041e07e410c8229a7f64fe4232851e843302ac1f841c1811218443a2874d03821722107d68928f206941f8846483470224308874d0ce20ab44e98e130cb654cc35184bb090207ec11d400d801a55fa0bcc00d29ad05de006889c811319c4044411b81b6046a044c089275659ba0a6c139157502263388089037a1674156813d295a0e6412b81a302f251043a0408981c6022404e86f103f6083c0de859d01c60ab437882a303f2067c0d280c107e224b40bc80750ea624d41db8277029902260de859d01c60ab432d8e13011254fc349817706721d2c3a9933904820af42338486841f06f42ce80e3055a045ca6695f529ca1ba4376842703461fa459b41a38e4634920c6c263091a123c60e418799aa06f40938177033e147a0aac1050345038e9d586712ab102260448b3681a70ee410740d1a4c2452417c91f4813f18bc26984df01a6440203cc0130141014e009878c807f182c1d185fa801b00340c38546801b003403c84550bda0fdc242400f810a1d14106400d801a00fc30b807900a6113c27c854e801b01e4006800f089e1212007c155030e17b2006c15500f2003426384cd01a2027c071818d089e114c774400d82aa003443087b9001d027e43087b902aa003e03c8459013e38ac03c8405080634e41698eee801b055403c803f0b5216942d396db09461284007800d0bb2175c1f98843109610a406895a704e617b2068c0791b6e113c068415587ee01e40aa84cf090a114c7aa418d80f200fc2de82290b9505560c688350f6e05520c6c5a50b4e063425184a1000a174c1f0418d90c21ee40aac09f07f60fe40aa418788aa01e20aac0791a9638d41698f5880f311240c3822d04ca055403c84e309b6374203cc2fb04ca063427b883f106a21243dc8155030e08b470c83f7082236ec03c8347043215920c6c1550baa08b20aacf2104ca0bec27b884d110e061c11682fb1eaa37342748154830f061c01f84d906f9061e01f837d0d42061c9f4818d089217dc0ce86110846199401382a886fb11240c68187007e099472785510d3e354a132c45104c9061e0c68187089200fc2d385a30a0613f42a885530ef61dc40c9819d2a4e2b3468282cf291106360c3803f0b4a169c2d1894306a233f20c3c03f0b5216942d381c5031a061c4a18cc726ae148c3b986dd29ba1b3a0c3c03f08920df40e281870d42))))) (q (q (q (ReplayFast.packedGroup 6 0x8e412096770c56360c0a48293020a1fb40a08ef111d505060fb801b003200540ff8141057d05260fb82870cb6573416181ff06c605060ce8a0a816702cc3998140816702cc0a0c1a300920154b7440b38346012402a8241002a08e43158211000e013c00d81490586524c0a081090165052602480550346090400a82390c5608440a48abb286e09b40ec89948293006416f81a3009201541208015047218ac108821300ae013c0a48243286e125c10d93cd2c460954067824a84ab0bac7d7421b892e58bc10d8faf05d63eea10dc21b04972504829421ba8fa181c916820785d647fa0a4c04900aa068c1208015047218ac1088057029250dc24b8fa48293068c02480550482005411c862b042209b40ec8d49029107660248055048218fc003823903b204144f241a380ae012400381a300aa3bc4b8f864902121b3c4d1417f8d8605fa0d1c057009200540d196350a31068e13880570092068c15096d90a31068e13880550092015c003821b020a093414381a303e502ce003805500920a1cb3b82410166325a0edc271048208e431582108293001c02a8049009e00541498149049a263c9938271265a08e20a4c055132902ce39980150092015412082390c560844a1b8007009e0a4c31f8207092e02cc48b82a2816702cc0ed81710b3e0e9c0a493c70761076e02b804f002e10dc11e81db020a0e9a103c671000d07661288254800f0424085804900aa08e40ec966f03ee081c18f8a7b002614dc00793510216012402a824103b229ec10382392cde015c1ea849704ee0b6c064800707660444ac942078092015c1ea80190036015c0248055021602740ec8a7b048208e4b3b851d192e027c10684510be211dc13041d9821601540248ef12dd1038e00988f2813f1eb431f820d0359011646389a701b2038c3828045054e038c4638705008a076404f87af0321076607187750f5a125c0228413087611ea022c0e30f5a231c21e804481c70ab406c88e501c657ec103843f038a228c4d3896507620e5c0ec819f058a104a0ecc9a701b20b8c0e282ad11ca57ec21f8f51118e0e940ec4207a9ba038e06c84970496038c10342a782223a32103c2ad07620d141b5839508f5038e125849711ca228c4d388c7055a1b1c07184b10d8a545c172836b08f60a9c21d842b1d561cfc19c835d040e2312125c24b01c61d14289424b91ca0ab430481ac808b012403b8045063a0992022c0d9009201dc03180671576125c7a8845d0f7601141258b83017e05ae0df8910808b11740b591a8807b0e64022803d20a50e66497915c872b10e421d842b12b507363d388ad03990e4e2ef85eb0dc21f020b3c02d075601f20acc2ad02b2125a068c16701a10e2635f876304190c7e0098548831315ac29c971b282e4e1c448818917b2206418f414f855a042439f8101029d0d56aea95fc849311cc33080e911c101f6226844100fa5d04013815186d611d203ec457089a01f480d8aba80fb00441c4826908ae110422c844d2512411c93e807d23920a0c8a988790c020d540a895a7061501f622c844d208e110493e807d08ae4a1c0089289071219a41348613009a009c12186510526395c91191a312120a5c124880b100e150c3fe92830f8e2cbc8fc4389804e0e24220844d0c26231c008847302f20a3c460438988ae113480d845708b211341c495a70a821c34ab88bf687130cdc03cc17d02a201e207ac90708ea1a8435180f48137026c449830305da44aa1bec0a50e810dc60258055025505d624b842f08f5056633f8174813304ac0138159008e02621b5c57d08250d7e30685012b2d0d2e05a847883370e8c0cd4347822e5632197c75d292a11442c8866b0cca19c417f80270ea21d243ab84ab035a0cbc19bc01303190cbe4c08bf685ff114422b83fd001d059e0df89c2826f0c0417f821680df01bc37d82a50092104a037c10b134e158ca7b82ad0f061dd434396d9043a4e24037804d0c26165422684570ca6251c0d38c9d0ce2406c55d818b050e215c44088c90fd618d4944406fadb23cc43ba93892db208743c188dd29ee01bc64e8167026e590c1678b8d083a541c5c841678c9218ea007c337089a0cbc7de800f26de033431d400f868e042c156833708a2496c1098337089a48c41a583470476004c04e84c9098a139c92f828f001e059a1a3c34b228e09a49b78337089a11541af843d08a248c4264903b2492496c225860706aa13a41a3435f842623441cf83ec86970cdc1978fbd1ea2113431d434789ce055c099925f0846489219bd24d066e49741ff923e866f0cbc7de82ad066e48c4ac78011088211cc33181790d0212c41d843418092043219bc3e924990cceb878aba83cb07946c1432f80de3ef4197924d080248fa197c44d124d0b6e1b88496800f0274003850e84f715dc16d422984525b8a139c119293108c62368916840733549f641e596e219220dfc3050c3d04de3c28337026d05e6b14847282ef248c3068011118208c20a7c427126904de5368ab306662a7a099c14f216a113485890b307ee42e2065c2ad0bbe17a40654035851a00d2085d5591de2004c48d906d04062d9429e80130406042c5ac81bf12362d9452b849120da55642598b6b2d1e09cc050410b837e004c1018a5712362d94836810b0ed2122a085c13302160ebc0df80130406) (ReplayFast.packedGroup 6 0x6c0de8a81031a1a940dc95571822223440f809117ea190cab8938918460da41c887730c5a1b645f48be1001a206cafa82d517a60a64b48409181220cec1968c23023a2f8207cc5b3021e049c5fa80f9184604740c6885317c103e607c8bf4824f043c778938918461eac61281b50ada223c45388be821f043c778813c821f2fd409e8091023a0cb45f040f9867602462d983bd024e043c6038091014215842b68c17184a058c0aa81611aca03e41bc96051845058e1de966e8123043c603855b010630942af8c172cde16cc048816182aa304416d944f24760f9c5ff415588fa513c01d410f8ad615a408780a0827b14f461141278b66063485082170706043e0418c24820f0bfc3af4105922205acb10400189960004182818881ff07e414540bd8f861c3a059c01b08d102c62ad95fb0dde3c4c08485350156156c09c8f130162159c5218aeb059e2bca058ca6f17320b3c5e240ab81562e4c5dc82cf14cd02ae13d82c881534efc48b820e814b14ccaa094050cb9024609f82728117006c0de81270a3602a42ac401b81163c8c00d80ff020a024423582708123041408386530162022c057809101fe04e40de80ab014a0cfc127829d027e08e2052c0b1011602bc0528293003606f40b183b902d102ae04580b1015e0244052801b020e06f4055829302c61ddc48740ab850e02aa058c01b020a02c407f894704e102c6048808b01fe041c0828139037a02c419f824f02c204fc0594045808a1922059d4f70ca624ca058c0b1050e022a058c1bd01160244055c2890cb61fc2048c0a50122022c00d80ff020a06f40b2837b0156196c19f8223022a045c0ed40ab8116041c0b880ff2b460a4c052c01b2b6d0246040813d0036041c08281bd01061b3cadb865306f619248308d0b0f39022e00d810a810f544c46e401b8036021c0b69570810f006cab881070cf603fc08281bd02c605bc0b881070272021c19c808f0eb65b52043c0910a31006e00d8091010e1c3408280ff1e620b1ca51823b048204840524087837a024400d8107072602043868e172842016c09c82ad047e01cc09095950e8205543ad817280b70e141d082108037006c08380910482377428c401b820e020c367809101fe041409c81bd055a01cc090837d0e8214fc1f88427011619fc00d950b010e003c009805b133a0d5419d961525c1016e15687d90242043c1b480aa8037048407b80b10a4a126400d822d001d006ea9886fd00b6006c29b821b056e555c448886b0efe1ae42b484ee81631b3c043800f2a621bf402d801b056e086c0dc80bd0d7215a4970931507f213c2052c2ad12a9024605280af0162041407f81bd02de02440bd81bd034a02942138917046e0a4a048c0910162041408395a5016505ee04880a5010602c408381052b4a03fc09c8369073602ac059c33907a902ae156846b0cfe2aec4ac81e32d8e1ae43cb85690a6e4462048c0a50162041407f8139037a0ab424b867f035e1aa44c98287016206f415680ff020a04e424b867f0eee06bc354899301220294057913905be0ce408395a503e6218c1748262814b041c04180a502e216ac2dc88db123a2f2c6a480b2814b16ac04180b1020a03fc0de82ad02f602ac05281af058a11ac0ce8bcb0b71067608e837282f7020c05880ff037a05ec30488db069a0f4424f811d1de20f72058c19f033a02c2125c1bd025908e615680b504a5086e3d28326842f0e041bf80a082ff1e9c0bf41ff837e27820a1c5e30285066e3a6819a835704540d5407b8dc201ea0afc28502bd07e609b82f4828f156c0a341ed83a607fa0ecc0270dfd0756336845e834711f44ba408d83aa02320c4c2ef060e41d2000c21700020bb426541818ce2042a0a4c1eb091e00c20a1c5f10d461baa0a0c47d0b122aea056c42b028617cc3b1894f08e20f8c392845d015a5c92084c109177e0f24b914109829204240a08bc715ea06045c58bc31de629b20c0cb7929265c8a0a0c141029358fc5b44141ae425c7c5cb410982163274244839b1786020c5e3949317161c5c1bb8a6d11022f1c5d48d0b2a1103e6371858081cf24849274055871e55c2027c04f11b64ce402a891d016759bc0858007264e263c074846b13350156080804f26725c9446d966f0216001c235899b09ca2632027c10b2cde01540fb804e80ab0274003880501d2262a027c665267259bc027810b013a001c0138101100a07ec0fc86c10e7e1c6c4ca404f8cca19ac009808309a20284b37810b013a001c07b8027021a2cac53d80e713164f9c0f681fb12fa0c842fd935117ee0f340c483cb063d006e00d833b1861006e61583311885006652e8b85059e2e22003c0070092042402b8f5a800f02cc07c814907be015408480070282013c00d80170032524c1c785ff077e531c0ca83288293042407c83c9000e050405980150032524c1c78fd3077e065c05a401980aa012402b80191346576c40d410981f205040c040f9828201540248057009e05240848649193a418407c88bd0a2a0bac19d863914be033c7d94109829204240a080b3000e01540248057009e19241388191193a1adc0d18e170f39068e16c824d05264ed44d1414981661eeca108141000e006c138820512a6508402a804900ae385c6eb80d9134505060038669000e013c02a8015002e006400d80b30092)) (q (ReplayFast.packedGroup 6 0x19c41e4938903861dbc389877126ee53ccad389830d92039a059c0b1016602f6220844d02f20042059d5710cde372c0588ca3007e0a341c78f230cd219c41e4802b2712070c0af87e30ee20b840398075016600944a580e501de067c2aa826b01a102ce18794f312b60d0400040b1acee3bc405893890f5659dc09581c3122e4efc9c294a10e560dca058d571051a1be2057c08b007e028a040c03b1306038a015cef100560cbc2288080805700ac222845b055a02e4209957103860a1c12f8093061a037a045c7af017900ae22884450056022c28186690cde04bc15680a32ae201549ef8151157604146eb8dcb02e5028e3d781ac811700ac2cb84511de20206b928d8302e500ae228812f00561114197808102e24f5a040c59f2ae2070c1d488db28e203ac0778341272500ae2228671000e3c8c2cf91a9021a4e2401580eb086900fe305808112a21c0c38283ad04de06a401f82ad0fda1a7c051808a8157006c0c340a381464e2415689ab0c7a0e9c12d84a7061d028e1568291135618f400d81bd04ba07244cb8128811702044a887050e060eb415687ed0d3e182c01f81a9010a26ac0459389074d022e9df8366810b006c095403f81022544382863d0e060eb401387ed0d42182c469826f0d6200fc7a88283278a022c14182331ea235241059357122e0a7c39980ae807f02044a887050c7a1c0c1d68027007e1fb434f860b11a609bc6a481a90d620214055809901461a24058836303064efa058c20b015f5b2408389592d8e078c29683430ade2b2a051c49715764c9204cc01b037a028c04c40ab804e1fb43509356810b02043998950810302143388759004e0a3a03fc01b0681008e03f8af3024e02bc1b480ab177201fc5798139177a008c5d38a6b0e2a21f40408108815f008c5d3807f15e604e45de80ab177229ac0578b9501622f1438a80b302120e0c43e40b381622f14040c07f15e602045c48139177a008c5d381f10a6e22ca058c07f027902be0579495178902be0118ba700fe2bcc09c8bbd01562ee42ae8a6b0372352408488cf111e229c791800d0e2a2152055c07f15e604fc0558587016502ae0118ba700fe2bcc09c8bbd003606f40418bc506d202ac5ca810b04e23c3c5c487170c96235c41894bd0c622e02055c36900462e9c03f8af302722ef42b48a6b03720e445c487170d7214dca81407f80462e9c53581b1015e04240588b8901562ef42b588cf111e4e5403f40ab815e04241e48b95067602bc08483c9172a052c058965b01562ec436c8023174e14bc53581b10d6e381a058c0ab176202bc08486d900462e9c2978a6b03621adc05883c9172a0e0419d8e06816302bc0848023174e1adc07d80ab176214bc53581b1177a1e842b588cf2c3622444478b9510d6229c27784b30932126c5e28bb902621cf2057c0cf00462e9c0558bb101622ef42958a6b021e2f143cb838d12021ae40578bb90e9e1264098d4710ed2107c2158859173d043e0678023174e02ac5d880b1177a14ac2b58a6b03620fbc5ca941f00260e044478b67272a09c49d981311b4d033e0118ba701562ec40588bbd0a5615ac5c480fb021e3bc45ca40b187922e54058879f06ca58da058d5fb0ab60f245ca81c500462e9c05886dd178902c635c84bc8157044405583c9172a042419d8a6b036202ac1e48b9501622f140118ba70ade1acc1c3869d0ece14ec70340b18f3e02ae53581b100462e9c5de856b01562f1405881110212233cb0d888f172a4e543d581c329c634d45c440b1977a008c29b8ba681572ef40118ba7015604249ab84990a6e02be0da8869102d02ae0118ba70d720e342b58a6b036214e4565402381562ef401181090a7a02c40c08bc501562ef405780230212070c35a854d17120f141c780ce816302ac5de8023021214f40578181178a2e540558bbd0ada008cb0d81088047042c0aa8b9500462bcc1cd8d22804705545ca810b03022f140558bbd01621f940118b8882ab02ac0f88155015f2bcc08580af0b3105561de8181178a02ac5de827102aa1f945c4415582162574060c15528ce031420980c10e7d055634183b10d0e12c2058c1f101571bbc055960d172902ae5358155178a156c1de813915e6159c05595fb01625bf408441558b16406c24a8b9f02aa2ec42c5951882ab0f9cafd81090a6a4b7209ec08315e5049e0418bc4823b1b7c357410fa83a4e5ca0f410786ae070479d40f9a65630dc15b8aa281ef541c42b40cf80260032048c70d0211005e1b894b4801b003460e83c92cde02446118017021625ec60885350216005c0fb809d054a0694191800d183a0f245fa8a81036e533c3bd86d7299a53940488c23067621146128139042e2cfc13386b1020d02460068c1d02161c8400bcbe1001a30741e48bf5065a003460e83c92cde2a0404880a1002e301c08780cf0b22003460e809107922a04b3780a1002e301c08782bd019f03dc050800d183a0f245fa809d12e230940e3856f2ca620bc3f380f90e32057460b80cf0af21cb47df956f29e607d43f7410f812202840068c1d079259bc00b8c070d963044296800e81f302846128bf50f3206cc1608be8802f003460e83c917ea042c04e897105fa1bbc00b8025184a24d4b29824304ae20a4a9a8be88123003409c8c1c801b03e40508083184a1e5c2d9810b021e) (q (ReplayFast.packedGroup 6 0x569c02b80090c3601640f482331c62000c7f6841b2605000ead380570a02186c02c81e90466002400192ff08363fa2001d5a700b2002427d84c500061cdc0c2400380063f24941904701aa1a5c019805f11721f2c3ea80710016014a02fc6750b424a22001c013060240e492593cd02ae1a5c00187d3114a19d42d0925080b34a1497e803b8602003a018c037008e0164ad3803125fa003c9ef805e806300c437995a7014e260a018c031014e042403680a3277e029c00d95a700ae565cbaa850120360d441ec803b1342051c9c18678814f1834b9640a38c360902036c01b03a6015c0338121024601b4051802b0cf6116422081010e7e19c423588f08147015c04e814f0ca501b6ad381770056052a018d5a7006205dc3864031ae1e006cad381d300ae1c349df860d0c565694baa850101ee23fc1ec81eb1de200c41d383ab05760b3c06082ab187d0166023803700b2569c9ef80618e1a260c11d810880bf0c148be405d801204d202cc057003601641af89230a0a05dc02e89170202406c156860d00da017c97c8061170608f42f88dcb01ee028c1d581eb014e3db2030c60d0f76032c320405f924614140bb8917055a040402b806d05520d441af901b0c1a017c1e987bb078e082416b405f924614140bb8917055a040402b806d003601749df860d05be2e0c1a985f11b9603dc05183ab014e110443a405d80ba017c0938fba80bf017c1778faf080a481a02fcfed080a4b5202ec00f25fa0bbc9074059918e079c143860d00ae008cad3893701bd011e1098037102621cc46388668083001c06d403782e6010401b88c4808348b4020803702e603f411b915d06060c1417590d3256247fc305802910c9010694d8fd1080a4aaa01bc0370082011c0b993b10255011e0209433006d010601b953d052a4a6c02c80130426077c0f08173046608dc8d383151fa2017475688010ffe1f2c40480410502251c14f84f3054203d40cf84468083414c9cd840e806f05cc02f85f9006e4a6c1ea915d0176084c14a82ad00b2004c0238235234e0c5431280610d5221bc0a080410246434a02fc03700be0b44037405f806e4a6c02c8fd1080e4abcb6c82890c120e7c150403780be00dc01ec64902e500de8ae922d007a414c94d817304420a54009803680bf45749168221007a414c14a929b002605cc0788037817607743f987f70ff61f2c75691a7046a3f4402f803681e354f4778915d245a088494d8111004621fc16788ba8177181405d405980b24abc9558403253501660858059046645749168305017700fc95840598216027405d805901e20a940cb81a5018a05068ae922d0606434c0038141040d03c6009800d2cde0f245e892ab1de214f407140bb8f8a042a02cc013046e183c02c94b920a6196c3398083065e028495681532672434a02ccfd10c1e469c04e91cf05420a5c9db80130176414a004c00901e2186c25c805902c2395c0b1814b053e24dc2094163897203c43868ddd1a2a058472b821d02c600240e88abb122a0dac38680d708f1059610581a70865058e0f88983193903c630d8059269e05846d9861b289214148e984b90172104c44f8163031e4f2c35f86710f7603bc078827f086601f2078d1d3051a03c20b1d1d30a0a02e444f81610ce2186c74286cd0d3e03ba0b0c41923a503be077885f06c505761d3820b078103be1d380ee81f303e461983cf01f2320201dc91728b2057438680d708f22aec01d971f0295057612093bf025651640fb953d157605748e9817282bb09046d3950d1eb6055663b933a82971c344c1931c827f04fc017414181d2036c09fc427128d04f655d84970209023e0918049055a023c23780e4826305040a4412fa26a0bbc8c64127882e101491d411b892e114cafd410f843222d2081c32b10c503de1d88965039903d69528ed1234d02be0d180ae818f031c10f80c3020503be105807c81d7013430895a7055a03d2073c22b222d037e01585cc816705f421240b18e3e1c743f68462815f3f24944841b0e0d025e21e84510056042c15886690cde1f0c04b849729d609c204bc7ad2e761c3c0cb8081873e038201dc013010100ae49881c327161dcc05980b1007600ac057809723ba19cc32c8265093e50dc46d8ef11b063c141e48075019e104c061811b29425bc2059c03b00560f240e1938b0eea0d2c0cf808b922e104c003837a8077022c059803a819f1d8c05a88a081675c94ab88ef100aa0a3414388fd0c9250dc24481990166037c09540b38912232c35a88fd0bd6375c2f781bf0b5a0912045c0af2e4900ee1e4810b092e2aec7788649007500ae1e4802b0216125c01583c90cd219bc55d96cd055a022c01dd57127120a343b988670046042407b964e8057004c04b80af00561964339402b9de2360c058802b007602bc13c402b88ae00aa01dc0af079200ec0588f05012e3bc49c4807500e60d3424b81730ee60d844c183e508b2091c60f88952a8a4be204bc0af0c26025c3048172815f19a433780b3055a02ba059c3c901ce125cab8828701ce10f405880cf00560a34059823b00ce3c141488f230ce20f249c488a90ede1dc43ba937706c203ac1b580b481d71b3c13581a101a1039e06780b302e5033e0589571051a02cc7828291050e3c8c33783c90882113422b83e5009a054455d844d0882) (ReplayFast.packedGroup 6 0xab40ea40af855a0c4a056c2ad0a4d029e15682b881470ab4072409b855a20ca04ac2ad0cad024e15686ea81230ab425f408d855a073a00ec2ad00390226156881c810f0ab43f7407d855a1fb203bc2ad096101c615687da80db0ab43e14067855a1e52032c2ad0edd018e156818a80bb0ab439f404b855a1aa201ec6c501ed00d630b8545006a00e2016d17f060643da013c05d1ea23cc43868d99005a012c01e829b0c32395c20982a52ae202e40838027038a39ec3d680310dc2075c1e0837501f1009e01e95711cae00b42098f5100ba3cc415280270e1a3664b64804b0536041cb63853100c61b146ee81e301f6440a031c05d1ea21c346cc802d009600f414d86192ae2395c0b2807d0781009e7a8805d0e1a50cc039803d005a0464013935680bb50cc01e9571005a104c05c804b1cae017430c8d9900ca4c7403186cb023e5b1c195853d001d018e72b804b005a02e4209943300ba18646cc806500c600f4ab882ad0dce00ba032c2ad10560c5435487bf061d018e016804b007a01746cc829b0c3255c405c8f511cae4eec43b81650d3e03bc1e0405d807a00b47a8805d005a104c72b8709053d0176ab8931d0a8204dc00781cb0a7a1b2cb63403d807a012c7a895a90e1900f601e802d0826395c02e82a5051a59ba02ec09d0f0601740ca803d04fe14a472b802d08260a7c3c188dd005d017601680b90096395c156812906f61aa402e809d062a035a02ec02d0252012c72b80b9082600f41ad877702262014017403d809600b42098f510792070c09482ad0d524e2c3ba8e5702ea01740b9402f8656072c007402da7be4ce4016802f2ae2006c0258e571ea2060403981e10e1a0a0c49b8517020e03e498e83750a8100b60179571003600f4793870d005a15045fb403d805e018c7a8870d1cae087408095710246048402582ad00ca00f42a08073027e4c72032ce571ea2087400d804b0a2207840b240639bba55c400d804b1cae3d448d4807703c205941e0402faae2006c090804b1cae1864a5195112b4e1084017810d0da634ac34f82dd02b900bea1780732a22528c091801b00960ab42818101011a04fc0fe81d90646082c4ac810701f2592448287e51a525b1cafd931c804f1f7468b84af004e012c7188431005e02e4209809320f6332a02ac05500c611347e2406387b607ca02ac0551f8a3f242048fca80ab00247e44049a62e0d2a01ec541012100ee4d388a300ca012406d812306f6019c031806d007a0154ab88271128e094401d82e701b205ca01dc66f00750156451804901b6019c0918121134e021c20a403d80aa0d641388699076200f2036c8651c2e0f1c46e835912ee09c2032c06502e61924305839f1de2104c0704065806e039c0b98649022214347788190809b01347f34061a5fa0fdc96a405f800604aa02cc759004e1d143a6803f062220840444057843a088472b85b480a70c9432d8912809b0c6c7ed84031fd5011e3a2825880770ab41e94009801213d43388336801300ec023800900771304029400980a6110423e803b001211f455d82ad0afe11d201dc05307c62aec22082ad08fa184c01d80eb00721a3c23a8249082500ee029861308ae0134220866915760ab423e80ad0afe200c3ba868511a6079437c803a808f011c0c640538c2619ec1f2812a809b1164309804d08ae19ec1f28202809b115c00d82ad0c26016455d847d0882116402b876300a605f414680390d46013202cc47d062d014e22c8441055a11f430991dd08ae014c02b8b3b1575015e063880280a7115c30991dd08b2110423e867b043e200c0a6404d88fa110455d861307c600e4347801b0a15011e309844104d2477423e8473157500e60268047013600043ac8457088200e4226802b0b36014c2e394bb2e96064c1d393c72769014e55d80eb02550136ad38457089a19ec22082ad02a2406c09e4047842a04cc18482f3225100ce22680312b4e0ec40cb83db000600cc002403b83e205241174031889a00c402b804d025500ce22088028063115cafd82ad00621834ad2803b00661e0c3ba877d07620be41c48011025500ce019812b0826025201dc2ad004a00843ef40318ca600ec0188457055a1c347988505025204ac032811300120abc002917f24220bdc87b403b8062115cafd82ad0ca623b43868505025204ac39481310012166a018c03100ae006c595803101d2015c22b95fb0a0a1c341d881590067141402b83db055a000c0bb8abb025a0454157403180621a8c1a381288063113409584130e1a0ec404a400b855a0bf436a94dc800b11f41994003806200dc02395a70616002437b80090016000c002873725f23fa420292d08017000cad3928b2602184c22c975520ca110497b92e9061600247f6803304ea089c8ef40038006569c28089231bba0182002d5a7000a14046ee800312460182002d5a70c2619ec22c9755098a1104005928b2602419497b92e902ae150c2ba8883111220fc2d887d71c52001461c91df04fa089c8c1400b801600ec942400b8c261104baa84590cf6569c005898300a601f40574053898a0c04911924f24a2492c81c92470bfa1a5c0ab85430d7620942ba400b8c261104baa84592b4e05dc00583011f76493c9259039248e00cc13a91bf044e0c2a005c6551f91000ead380031bba0c2a001d5a70616)))) (q (q (ReplayFast.packedGroup 6 0x660028013031a006402b801d0036007c24b802b13062fda00fc005013a01141a580b72cdd0076002809d0335006e00c87a70036015c335866501ce011c06d401b8032001407280b1013a03c200cc005021500460228030800b004400280190cda1e9c33380df007e03aa00cc019003a006ca9e8aba8037004400c801d003e0f54012801b000e004400c801d003e3bc40b98609019a069c0b283a70c9d00960088019003a007c095803b02e5007e0028009006604ac01d805c803b007c00c8011000a3bc4b638959003a002422c8457006602ac016856d020d00760088ef12d8e007c00c8005022205cc05f96c9007e14c4007801d060a123403092b0803f00640088027025600cc1ea401980220014778849708a211542268671015600641468283004e50dcb638959020e10cc2b68055252210449364019892e004400c8f31003e03bc1a5401f80220064002824100e6015c337866900da125c38683930f8203d40228210803300440028497007e0ec400c8917069500660088005007e2594334863d08aa114405586710cde113421e849708fa3bc403a8073019a00a406394f72c925b1c4ac8107037651542b688991062059431880d106da189ca7386b90a0e56fa008c0110c920062008c66f003e015c5e582e5007e00ac6e58213009209a401c8abb092e00940088237007602fc01b8b3d00c2131427084d527d24bd201cd4f7005d007e00f8039008a035c0204039892e00940668027007205ca020c6690ce200ac3d98049014e0114017401f8092007c02b8dcb0082033c5c1841280832aec24b8025170600ea00fc02b0ce219a400f8abb092e0094066807502e60f6c22c84570ca6000c05584130082035c32f871101e61a8c28540418f660bc4053871105ae5b1c4ac81070ada4be2012c0210255007e3348049008a56d400f802500e6080437c93bf012a0a340214025808a2af4020401f803e00940f64041869601042094049807a012400cc04b02e60f6c0048003025600644b6806e8097125c0228018809319bc01e80cb25e619a4338802b01ae1ecc057403d9b06032c32440219576125c00183db07a9007602480050c7a00fc1d880bb1de200f403183190c120084066801100ea01cca7b82a1034e012c00e93fd092e0a1c1b7864e807b00f40428099037a006c03a8073050e0a440488129088a019201ec021009218f401f83b1017625947788063002208dc03a8073011200f402f806701860234020811c80cf4ff424b810712b202fc182836c80bf048c1a583390146051402f403d88260d2c05a93fd0079018e0958917006602d41ea405fa7fa041c4ac87e501f101263048dcb0c922f2c015815f2a6100860108adb009218245e5805f001e00ac230405f8a6a0b9456640498092008456d805700be003c29d85350cd219bc0158ac3159a5b1c0fd806280bf01240108adb00565b1c9798334809329a401580fa8043001402480451576125c02e803f07620c6402f83d5046e00ec0fa80bf008206fc010405f87b6004402f405d8e1a015c0b9804d0c2207ec1f2866900ed015e11d8027047d012677896c6808b1a2406480488043021c02e815b1585006613895710032042c138839b073a0e3c4658021008a291c15a8a50808b001424486b504e2015c15a8aa31a522a7455183c92a162b640228ace80af1ad45448d29150e0f24a858a91151e0116299854c8043001424486b5067a0b3415986ab186e34a461781b105660b3400284890f2609c4a8583c918a624fc2b680a48033042c010827100460e6c00c4021800a042c138839d071e0914465800502121ad44cf802304e20f24a858b751de612dc2a64005800a230a00ccae70576290a00acb91059e2992002c0052796019c06494f7008a006400a953c8033081407a84e4802b0014022806729ee50dc08582510d1200543c880d5135a093412180c91de21ac40348111004207d404793f30bd602e41eb888b134e09dc16d863b076a130c28480570031008609580330a310056249807b0e6a0054010806b00ee04ac125810c80cf1ccc24b806680331fac44d802300320e2c634807c80cf0014798817300660bec0954045800a1c32018c49702e500167788005017a0ec4152819f032e022a002c005113602f4085856300b1001605e800500de245a002c0050c160202002c73100e202f4a7b810b01b200140188197038a0a7c1528497049a40d41d3848280631cc405e87bb00e253dc085831501b2001401880c102760e9c170933a80630364018811103221ae40228f51134e01fc9f2810f1255011601882290236125c022800700cd01c603880bd07620a940d280c5003901c604180bd0c16036407086d3032e06940388128817b18acb664045ae1e0114095407d94860b3c575403b802201f4085803b007a01f420986490c163bc4a10846d01c101f601f803d9ea20372016c02d249d004605e88c70022563c22b8ef1006200cc077803d037a03f403e866902cd01f603e834908f503f631e842d085e01f403b84b501ed03ee2f082cb196500f6156803c81ef0ab418740cf855a033a060c2ad018102c615680b081eb0ab40a140f1855a073204fc2ad013d03be156836a81d70ab40d640e7855a0b4a072c2ad051d014e156805281bf0ab424e40db855a174206ac2ad02fd031e15683608177) (ReplayFast.packedGroup 4 0x1854218800d051a00442f5801305be4efc2ed4013804e03a40954011800a009c5c1812a801b236c1a74005800a003417186a70bc617c42f58ff30f8e000c1e4956b1b06004402b821d16fa0424011800f0a6a02b400a40118006001400682e30bd61a9c7f9956b1b060b7c0e280110482016c07b807504ae24d43ba955c80234fcc9df80d2801b03a4076882300050016001879f0006001447d8c3d002234540088b3b2bf2004c2e0800d0151004e80d8011abf2113421e84510b86542c3f08507015204e4006c117034204a2002c609007a1b943d6956b075a00fc3518059012e1632001c019000a000c2dc865b00565c9430486452cde143c0f79437032e069411a80210249000e006800508aa114400180ab021500360018005021605cc22c84570155000e009800308aa11640b94003800a0634006801911b65c9400d804500221c0424b83db08ae065c001938d075602ca00dc005005659ba006c005031a003405080190036042c02b81f701c61ab4b478bd0803700140c680192e4a042c04e80570036125c0b983db0882184c22b8003016600d400e872b033e026c4c88903004e22aa00ec005021659bc10881c30355006e022893b0695006600c801b1b0618ac00283d1292a0cbc0418013009e007c0f7818d092e01e401d805103c9)) (q (ReplayFast.packedGroup 3 0x1b7c3708088800f00347a88e310c12002c0028009002e0a34141822500064eb407f8007126e014c081800d0c120014718801700160a3407f800705064e7c0018f5112ca0ec404f8659038a0194096400f8022003a004c00b000a00242268154802307fc097400d801600140068027002216d40df863a8023002c0028009089a0412006c51900121134026400b8056002c3ab82bd0005002e308800d002209e43668dcb002611343678003095a18ec017800b16f9004e00180111a2a1b3a008c733000500360028611001a19a4049400d8c22102c13c91dd041a23ec00140058006001401380a9000a005c3388005004e) (q (ReplayFast.packedGroup 1 0x143a002c001000e0034005800507a24c9a000c005001600343048007001207946c18dcb019a0f249938001001e0a1c09084f320f6072a004c00b2ad6) (ReplayFast.packedGroup 0 0x307920034304800b00020014ab586df0dc21b9425d81ef0462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33709 : (runProg 6 (evenMask 217) (s33709,get4 s33709 0) p33709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h72 h76 h88 h90 h92 h99 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z6895,(R u1 Z3 1)⟩,⟨Z953,Z4648,Z7591,Z953⟩,⟨(R u36 Z1825 36),Z5397,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2545 49),Z6206,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z7047,(R u65 Z221 65)⟩,⟨Z1108,(R (R Z4796 u72 72) u120 120),(R Z7707 u108 108),Z1108⟩,⟨(R u36 Z2036 36),(R Z5660 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4008 u72 72),(R Z7163 u108 108),(R u76 Z489 76)⟩,⟨(R u26 Z1301 26),Z5083,Z7829,(R u26 Z1301 26)⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,⟨Z3096,(R Z6576 u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),Z4324,Z7275,(R u15 Z726 15)⟩,⟨(R u26 Z1512 26),(R Z5244 u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2380,Z6071,Z2380,Z2380⟩,⟨(R u127 Z3256 127),Z6742,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6934 u92 92),(R u65 Z25 65)⟩,⟨(R u24 Z981 24),Z4688,(R Z7633 u92 92),(R u24 Z981 24)⟩,⟨(R Z1892 u38 38),Z5414,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2606 49),Z6242,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3773,Z7097,(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),(R Z4838 u72 72),(R Z7738 u99 99),(R Z1177 u88 88)⟩,⟨Z2104,Z5737,Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z6472 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4122,Z7196,(R u76 Z593 76)⟩,⟨Z1382,(R Z5145 u120 120),Z1382,Z1382⟩,⟨Z2214,(R Z5872 u120 120),Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z6611 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4364,(R Z7340 u92 92),(R u79 Z749 79)⟩,⟨Z1546,Z5292,Z1546,Z1546⟩,⟨Z2401,Z6102,Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6783,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z6981 u92 92),(R u1 Z43 1)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4732,(R (R Z7656 u92 92) u99 99),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5461 u120 120),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6302 u92 92),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7119 u99 99),(R u79 Z340 79)⟩,⟨(R u24 Z1195 24),(R Z4884 u72 72),Z7765,(R u24 Z1195 24)⟩,⟨Z2134,Z5818,Z2134,Z2134⟩,⟨Z2997,Z6508,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R Z7230 u92 92),(R u79 Z656 79)⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R Z3202 u54 54),Z6640,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z788 79),Z4470,(R (R Z7429 u92 92) u108 108),(R u79 Z788 79)⟩,⟨(R u24 Z1624 24),Z5309,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2496,Z6142,Z2496,Z2496⟩,⟨Z3326,(R Z6826 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R Z7017 u108 108),(R u1 Z104 1)⟩,⟨Z1071,(R Z4776 u72 72),(R Z7684 u92 92),Z1071⟩,⟨Z1978,(R Z5507 u120 120),Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z6404 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R Z7138 u99 99),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R (R Z4902 u72 72) u120 120),(R (R Z7790 u99 99) u108 108),(R Z1283 u90 90)⟩,⟨Z2150,Z5839,Z2150,Z2150⟩,⟨(R u127 Z3049 127),Z6544,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,Z4254,(R Z7252 u108 108),Z702⟩,⟨Z1495,Z5202,Z1495,Z1495⟩,⟨Z2352,Z6043,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6688 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z903,Z4536,Z7478,Z903⟩,⟨(R Z1737 u38 38),(R Z5349 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2526 113),Z6174,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z6853 u99 99),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R Z6905 u92 92),(R u1 Z7 1)⟩,⟨Z964,Z4657,(R (R Z7600 u99 99) u108 108),Z964⟩,⟨(R u36 Z1829 36),Z5401,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6212,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3749,Z7057,(R u65 Z232 65)⟩,⟨(R u118 Z1112 118),(R Z4801 u72 72),Z7715,(R u118 Z1112 118)⟩,⟨Z2040,Z5689,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6450 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4024 u72 72),Z7169,(R u76 Z500 76)⟩,⟨(R u26 Z1305 26),Z5087,(R Z7836 u108 108),(R u26 Z1305 26)⟩,⟨(R Z2184 u108 108),Z5859,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3119 u92 92),(R (R Z6584 u99 99) u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R Z7283 u108 108),(R u15 Z731 15)⟩,⟨(R u26 Z1517 26),(R Z5255 u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2384,Z6080,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6752 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z6941 u108 108),(R u65 Z30 65)⟩,⟨Z986,(R Z4698 u120 120),(R Z7642 u92 92),Z986⟩,⟨Z1897,Z5431,Z1897,Z1897⟩,⟨(R u113 Z2622 113),Z6254,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z290,Z3826,(R Z7102 u108 108),Z290⟩,⟨(R u24 Z1183 24),(R Z4852 u72 72),Z7747,(R u24 Z1183 24)⟩,⟨Z2109,Z5741,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6482 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4140,(R Z7215 u92 92),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R Z1392 u92 92),Z5168,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5911,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u127 Z3164 127),Z6618,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4426,Z7356,(R u79 Z753 79)⟩,⟨(R Z1551 u90 90),Z5296,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6112,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z6790,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z6987 u108 108),(R u65 Z63 65)⟩,⟨Z1046,(R Z4756 u72 72),(R (R Z7662 u92 92) u108 108),Z1046⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5488,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6311,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7123 u108 108),(R u79 Z346 79)⟩,⟨(R u24 Z1199 24),(R Z4888 u72 72),(R (R Z7771 u99 99) u108 108),(R u24 Z1199 24)⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨Z3008,Z6520,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),Z4194,(R Z7234 u92 92),(R u79 Z660 79)⟩,⟨Z1468,(R Z5187 u120 120),Z1468,Z1468⟩,⟨Z2304,(R Z6010 u108 108),Z2304,Z2304⟩,⟨(R u118 Z3211 118),Z6651,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4492,Z7437,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5315,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2503 u108 108),Z6148,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3353,Z6832,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7026,(R u65 Z126 65)⟩,⟨Z1076,(R Z4780 u72 72),Z7691,Z1076⟩,⟨Z1990,Z5606,Z1990,Z1990⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6410,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3980 u72 72),(R Z7144 u99 99),(R u65 Z440 65)⟩,⟨(R u26 Z1289 26),Z5061,Z7802,(R u26 Z1289 26)⟩,⟨Z2154,Z5843,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6555,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,Z4272,(R Z7258 u99 99),Z708⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨Z2360,Z6052,Z2360,Z2360⟩,⟨(R u63 Z3238 63),Z6700,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4544 u120 120),(R Z7567 u92 92),(R Z914 u90 90)⟩,⟨(R u36 Z1771 36),(R Z5360 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2530 113),(R Z6188 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z6910,(R u1 Z15 1)⟩,⟨Z969,Z4668,Z7614,Z969⟩,⟨(R u36 Z1833 36),(R Z5405 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6219,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7067,(R u65 Z239 65)⟩,⟨(R u118 Z1122 118),(R Z4809 u72 72),(R Z7723 u108 108),(R u118 Z1122 118)⟩,⟨Z2050,(R Z5706 u120 120),Z2050,Z2050⟩,⟨(R u24 Z2878 24),(R Z6456 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4032 u72 72),(R Z7179 u99 99),(R u15 Z531 15)⟩,⟨(R u26 Z1311 26),(R Z5099 u120 120),(R Z7843 u108 108),(R u26 Z1311 26)⟩,⟨(R Z2188 u108 108),Z5864,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6592 u99 99),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,Z7289,(R u15 Z741 15)⟩,⟨Z1529,Z5262,Z1529,Z1529⟩,⟨(R u102 Z2388 102),Z6087,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3264,Z6757,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z6970,Z35⟩,⟨Z999,(R Z4712 u120 120),(R (R Z7647 u92 92) u108 108),Z999⟩,⟨(R u102 Z1906 102),Z5441,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2645 u99 99),Z6262,(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R Z294 u72 72),Z3831,(R Z7108 u92 92),(R Z294 u72 72)⟩,⟨(R u24 Z1187 24),(R (R Z4856 u72 72) u120 120),Z7753,(R u24 Z1187 24)⟩,⟨Z2115,Z5746,Z2115,Z2115⟩,⟨Z2965,Z6494,Z2965,Z2965⟩⟩,⟨⟨Z618,Z4148,Z7220,Z618⟩,⟨(R u26 Z1398 26),Z5174,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u36 Z2247 36),Z5970,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3177,Z6630,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),Z4448,(R Z7383 u108 108),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5300 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6127,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z6813 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z6992 u99 99),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z4765 u72 72) u120 120),(R Z7670 u92 92),Z1053⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5493,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u49 Z2719 49),Z6320,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z3876,(R Z7128 u99 99),Z366⟩,⟨(R u24 Z1203 24),(R Z4894 u72 72),(R Z7778 u99 99),(R u24 Z1203 24)⟩,⟨Z2142,Z5830,Z2142,Z2142⟩,⟨(R Z3015 u90 90),(R Z6534 u99 99),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z688,Z4212,(R Z7239 u99 99),Z688⟩,⟨Z1473,(R Z5191 u120 120),Z1473,Z1473⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨(R u118 Z3217 118),Z6664,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4504 u120 120),(R Z7448 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5323,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6155,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z6841,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,Z7031,(R Z162 u12 12)⟩,⟨Z1081,(R Z4784 u72 72),Z7696,Z1081⟩,⟨Z2019,Z5636,Z2019,Z2019⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6420,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3988 u72 72),Z7151,(R u65 Z449 65)⟩,⟨(R u26 Z1293 26),Z5069,(R Z7811 u108 108),(R u26 Z1293 26)⟩,⟨Z2162,(R Z5847 u120 120),Z2162,Z2162⟩,⟨Z3068,Z6560,Z3068,Z3068⟩⟩,⟨⟨Z716,(R Z4302 u120 120),(R Z7262 u99 99),Z716⟩,⟨Z1504,Z5211,Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z6060,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),(R Z6719 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z939,Z4624,(R Z7572 u92 92),Z939⟩,⟨Z1783,Z5368,Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6195,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z6873,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6914,(R u65 Z21 65)⟩,⟨(R u24 Z975 24),Z4680,(R Z7623 u108 108),(R u24 Z975 24)⟩,⟨(R u36 Z1837 36),Z5410,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2576 113),Z6230,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3764,(R Z7077 u108 108),(R Z269 u38 38)⟩,⟨(R u24 Z1133 24),(R Z4827 u72 72),Z7731,(R u24 Z1133 24)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6464 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4040 u72 72) u120 120),(R Z7190 u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,(R Z5135 u120 120),Z1356,Z1356⟩,⟨Z2193,Z5868,Z2193,Z2193⟩,⟨(R u63 Z3136 63),Z6602,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4356,(R Z7332 u92 92),(R u79 Z745 79)⟩,⟨Z1536,Z5267,Z1536,Z1536⟩,⟨(R u102 Z2392 102),Z6092,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),(R Z6767 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z6975 u92 92),(R u1 Z39 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4722 u120 120),(R (R Z7652 u92 92) u99 99),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u102 Z1951 102),Z5453,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u36 Z2666 36),Z6279,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3848,(R (R Z7113 u92 92) u108 108),(R u15 Z315 15)⟩,⟨(R u24 Z1191 24),(R Z4878 u72 72),Z7758,(R u24 Z1191 24)⟩,⟨Z2128,(R Z5750 u120 120),Z2128,Z2128⟩,⟨(R u26 Z2984 26),Z6503,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,Z7224,(R u79 Z645 79)⟩,⟨(R u26 Z1405 26),Z5178,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2254,Z5991,Z2254,Z2254⟩,⟨(R Z3198 u54 54),(R Z6635 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4460 u120 120),Z7422,(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5304 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2476,Z6132,Z2476,Z2476⟩,⟨Z3320,(R (R Z6820 u92 92) u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7002 u99 99),(R u65 Z71 65)⟩,⟨Z1064,(R Z4769 u72 72),(R Z7677 u92 92),Z1064⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5502,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6330 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z406,Z3880,Z7133,Z406⟩,⟨Z1274,(R (R Z4898 u72 72) u120 120),(R Z7784 u99 99),Z1274⟩,⟨Z2146,Z5834,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6539,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z694,Z4232,Z7247,Z694⟩,⟨Z1490,Z5196,Z1490,Z1490⟩,⟨Z2347,Z6035,Z2347,Z2347⟩,⟨(R u118 Z3221 118),(R Z6679 u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z864,Z4524,(R Z7458 u99 99),Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5341,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6166,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3384,Z6847,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3726,Z7042,Z194⟩,⟨(R u24 Z1088 24),(R Z4791 u72 72),(R (R Z7700 u99 99) u108 108),(R u24 Z1088 24)⟩,⟨(R Z2028 u99 99),Z5643,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u63 Z2815 63),Z6428,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z466,(R Z4000 u72 72),Z7157,Z466⟩,⟨(R u26 Z1297 26),Z5073,(R Z7823 u108 108),(R u26 Z1297 26)⟩,⟨Z2170,(R Z5851 u120 120),Z2170,Z2170⟩,⟨Z3087,(R Z6571 u99 99),Z3087,Z3087⟩⟩,⟨⟨Z720,Z4312,(R Z7267 u108 108),Z720⟩,⟨Z1508,Z5220,Z1508,Z1508⟩,⟨(R u102 Z2376 102),(R Z6066 u99 99),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),(R Z6726 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,Z4636,Z7581,Z949⟩,⟨(R u36 Z1821 36),Z5372,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2538 113),(R Z6200 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z6882,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z6896 u108 108),(R u1 Z4 1)⟩,⟨Z960,Z4652,(R Z7592 u108 108),Z960⟩,⟨(R u36 Z1826 36),Z5398,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2549 49),Z6207,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,(R Z7048 u108 108),(R u65 Z225 65)⟩,⟨(R u118 Z1109 118),(R Z4797 u72 72),Z7712,(R u118 Z1109 118)⟩,⟨(R u36 Z2037 36),Z5662,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),Z6438,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z492,(R Z4018 u72 72),(R Z7164 u108 108),Z492⟩,⟨(R u26 Z1302 26),Z5084,Z7831,(R u26 Z1302 26)⟩,⟨Z2181,Z5856,Z2181,Z2181⟩,⟨Z3099,(R Z6580 u99 99),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),Z4326,Z7277,(R u15 Z727 15)⟩,⟨(R u26 Z1513 26),Z5245,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2381,Z6074,Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R Z6743 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z6935,(R u65 Z27 65)⟩,⟨(R u24 Z982 24),Z4692,(R Z7636 u92 92),(R u24 Z982 24)⟩,⟨(R Z1893 u38 38),(R Z5415 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2608 49),(R Z6246 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z281,Z3774,(R Z7098 u99 99),Z281⟩,⟨(R Z1179 u88 88),(R (R Z4846 u72 72) u120 120),(R Z7740 u99 99),(R Z1179 u88 88)⟩,⟨Z2105,Z5738,Z2105,Z2105⟩,⟨(R u113 Z2947 113),(R (R Z6474 u92 92) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4124,(R Z7197 u108 108),(R u76 Z602 76)⟩,⟨(R Z1388 u92 92),Z5147,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5883,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u127 Z3154 127),(R Z6612 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4366,Z7346,(R u79 Z750 79)⟩,⟨(R Z1547 u90 90),Z5293,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6784 u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z6982,(R u1 Z44 1)⟩,⟨Z1023,(R Z4751 u72 72),(R (R Z7657 u92 92) u99 99),Z1023⟩,⟨(R u102 Z1957 102),Z5462,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2695 u120 120),(R Z6304 u92 92),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,Z7120,(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),(R Z4885 u72 72),Z7767,(R u24 Z1196 24)⟩,⟨Z2135,Z5819,Z2135,Z2135⟩,⟨Z3002,Z6512,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),Z4186,(R Z7231 u92 92),(R u79 Z657 79)⟩,⟨Z1452,(R Z5184 u120 120),Z1452,Z1452⟩,⟨Z2300,Z5999,Z2300,Z2300⟩,⟨(R Z3203 u54 54),Z6642,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4472,(R Z7433 u92 92),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1629,(R Z5310 u120 120),Z1629,Z1629⟩,⟨Z2500,Z6143,Z2500,Z2500⟩,⟨Z3327,(R Z6828 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,Z7018,(R u65 Z115 65)⟩,⟨Z1072,(R Z4777 u72 72),(R Z7686 u92 92),Z1072⟩,⟨Z1980,Z5601,Z1980,Z1980⟩,⟨(R u113 Z2745 113),Z6406,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R Z7139 u99 99),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z4903 u72 72),(R Z7791 u99 99),(R Z1285 u90 90)⟩,⟨Z2151,(R Z5840 u120 120),Z2151,Z2151⟩,⟨(R u127 Z3050 127),Z6548,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z703,Z4256,Z7254,Z703⟩,⟨Z1496,Z5203,Z1496,Z1496⟩,⟨Z2354,Z6044,Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z6692,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z911 u90 90),Z4538,(R Z7479 u108 108),(R Z911 u90 90)⟩,⟨(R u102 Z1756 102),Z5350,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2527 113),Z6182,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z6855 u99 99),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z6906,(R u1 Z8 1)⟩,⟨Z965,Z4658,(R Z7604 u99 99),Z965⟩,⟨(R u36 Z1830 36),Z5402,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2569 113),(R Z6214 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7058,(R u65 Z233 65)⟩,⟨Z1119,(R Z4802 u72 72),Z7717,Z1119⟩,⟨(R u36 Z2047 36),Z5692,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2855 u120 120),(R Z6452 u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z503,(R Z4026 u72 72),Z7171,Z503⟩,⟨(R u26 Z1306 26),Z5090,Z7837,(R u26 Z1306 26)⟩,⟨(R Z2185 u108 108),(R Z5860 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6587 u99 99),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4342,(R Z7284 u108 108),(R u15 Z732 15)⟩,⟨(R u26 Z1518 26),Z5256,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u102 Z2385 102),(R Z6082 u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3261 127),Z6753,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z6943,(R u65 Z31 65)⟩,⟨(R u24 Z987 24),(R Z4700 u120 120),(R (R Z7643 u92 92) u99 99),(R u24 Z987 24)⟩,⟨(R u102 Z1899 102),Z5432,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3828,Z7104,(R u102 Z291 102)⟩,⟨(R u24 Z1184 24),(R Z4853 u72 72),(R Z7749 u108 108),(R u24 Z1184 24)⟩,⟨Z2110,Z5742,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R Z6484 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4142,Z7216,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1393,(R Z5169 u120 120),Z1393,Z1393⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨(R u127 Z3165 127),Z6620,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4428,Z7361,(R u79 Z754 79)⟩,⟨(R Z1552 u90 90),Z5297,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z6808,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,Z6988,(R u65 Z64 65)⟩,⟨Z1048,(R Z4757 u72 72),(R Z7667 u92 92),Z1048⟩,⟨(R u102 Z1961 102),Z5489,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6312,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3873,Z7124,(R Z349 u72 72)⟩,⟨(R u24 Z1200 24),(R Z4889 u72 72),(R Z7775 u99 99),(R u24 Z1200 24)⟩,⟨Z2139,(R Z5825 u120 120),Z2139,Z2139⟩,⟨Z3012,Z6524,Z3012,Z3012⟩⟩,⟨⟨Z671,Z4206,(R Z7235 u92 92),Z671⟩,⟨Z1469,Z5188,Z1469,Z1469⟩,⟨Z2312,(R Z6011 u108 108),Z2312,Z2312⟩,⟨(R u118 Z3212 118),Z6652,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4496,(R Z7439 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,Z5316,Z1659,Z1659⟩,⟨Z2504,(R Z6150 u108 108),Z2504,Z2504⟩,⟨Z3357,(R Z6834 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R Z7027 u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1077 24),(R (R Z4781 u72 72) u120 120),(R Z7692 u108 108),(R u24 Z1077 24)⟩,⟨Z2001,Z5607,Z2001,Z2001⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6412,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3982 u72 72),Z7145,(R u65 Z441 65)⟩,⟨(R u26 Z1290 26),Z5062,(R Z7803 u108 108),(R u26 Z1290 26)⟩,⟨Z2155,(R Z5844 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z710,Z4288,(R Z7259 u99 99),Z710⟩,⟨(R u26 Z1501 26),Z5207,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2361,(R Z6054 u92 92),Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z6706,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z915 u90 90),Z4548,(R Z7568 u92 92),(R Z915 u90 90)⟩,⟨(R u36 Z1772 36),Z5365,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2531 113),Z6190,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z6866,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z6911,(R u1 Z18 1)⟩,⟨Z970,Z4672,Z7617,Z970⟩,⟨(R u36 Z1834 36),Z5406,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6220,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z244,Z3761,Z7071,Z244⟩,⟨(R Z1123 u88 88),(R (R Z4810 u72 72) u120 120),(R Z7724 u108 108),(R Z1123 u88 88)⟩,⟨(R Z2054 u38 38),(R Z5729 u120 120),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2880 u54 54),(R (R Z6458 u92 92) u99 99),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4034 u72 72),Z7181,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,Z5101,(R Z7845 u108 108),Z1341⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨Z3124,(R Z6598 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),Z4350,Z7291,(R u79 Z742 79)⟩,⟨Z1530,Z5263,Z1530,Z1530⟩,⟨(R u102 Z2389 102),Z6088,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),(R Z6759 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z6971 u92 92),(R u1 Z36 1)⟩,⟨Z1000,Z4714,(R Z7648 u92 92),Z1000⟩,⟨(R u102 Z1907 102),Z5443,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2647,Z6267,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3842,(R (R Z7109 u92 92) u99 99),Z300⟩,⟨(R u24 Z1188 24),(R Z4857 u72 72),(R Z7754 u108 108),(R u24 Z1188 24)⟩,⟨Z2116,(R Z5747 u120 120),Z2116,Z2116⟩,⟨Z2977,Z6495,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),Z4160,Z7221,(R u15 Z621 15)⟩,⟨Z1399,(R Z5175 u120 120),Z1399,Z1399⟩,⟨Z2248,(R Z5984 u92 92),Z2248,Z2248⟩,⟨Z3183,Z6631,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z761 15),Z4452,Z7387,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5301,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨(R Z3316 u120 120),Z6815,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z6994,(R u65 Z68 65)⟩,⟨Z1057,(R Z4766 u72 72),(R Z7672 u92 92),Z1057⟩,⟨(R u102 Z1965 102),(R Z5496 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2724 u54 54),Z6322,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u24 Z369 24),Z3877,Z7130,(R u24 Z369 24)⟩,⟨(R u24 Z1208 24),(R (R Z4895 u72 72) u120 120),(R Z7779 u99 99),(R u24 Z1208 24)⟩,⟨Z2143,Z5831,Z2143,Z2143⟩,⟨(R Z3016 u90 90),(R Z6535 u99 99),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z689,Z4224,Z7241,Z689⟩,⟨Z1478,Z5192,Z1478,Z1478⟩,⟨Z2343,Z6030,Z2343,Z2343⟩,⟨(R u118 Z3218 118),Z6672,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4510,Z7450,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5324 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6156,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,Z6842,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3721,Z7033,(R u76 Z175 76)⟩,⟨Z1082,(R Z4786 u72 72),(R Z7697 u99 99),Z1082⟩,⟨(R Z2024 u99 99),Z5637,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R u118 Z2801 118) u120 120),Z6422,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3990 u72 72),Z7152,(R u65 Z452 65)⟩,⟨(R u26 Z1294 26),(R Z5070 u120 120),Z7816,(R u26 Z1294 26)⟩,⟨Z2167,Z5848,Z2167,Z2167⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨Z717,(R Z4304 u120 120),(R Z7264 u99 99),Z717⟩,⟨(R u26 Z1505 26),Z5216,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2370 u38 38),Z6062,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3249 127),Z6720,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z940,Z4628,(R (R Z7573 u92 92) u108 108),Z940⟩,⟨Z1791,Z5369,Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z6196,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z6875 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z6916,(R u65 Z22 65)⟩,⟨(R u24 Z976 24),(R Z4682 u120 120),(R Z7626 u108 108),(R u24 Z976 24)⟩,⟨(R u36 Z1838 36),Z5411,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2577 113),Z6231,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3765,Z7081,(R Z270 u38 38)⟩,⟨Z1167,(R Z4834 u72 72),(R Z7734 u99 99),Z1167⟩,⟨Z2084,Z5734,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6466 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4044 u72 72),Z7191,(R u79 Z550 79)⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨Z2198,(R Z5869 u120 120),Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z6603,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4358 u120 120),(R (R Z7334 u92 92) u99 99),(R u79 Z746 79)⟩,⟨Z1540,Z5286,Z1540,Z1540⟩,⟨Z2393,Z6098,Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R Z6774 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R Z6977 u92 92) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4724 u120 120),(R (R Z7653 u92 92) u99 99),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u102 Z1952 102),Z5457,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u36 Z2667 36),Z6280,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3854,(R Z7115 u92 92),(R u15 Z318 15)⟩,⟨(R u24 Z1192 24),(R Z4879 u72 72),(R Z7759 u108 108),(R u24 Z1192 24)⟩,⟨Z2130,(R Z5751 u120 120),Z2130,Z2130⟩,⟨Z2986,Z6504,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z646 79),Z4176,Z7226,(R u79 Z646 79)⟩,⟨(R u26 Z1407 26),Z5179,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u36 Z2256 36),(R Z5994 u99 99),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3199 u54 54),(R Z6636 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z768 15),Z4464,(R Z7423 u92 92),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5306,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2477,(R Z6135 u99 99),Z2477,Z2477⟩,⟨Z3323,(R Z6822 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R Z7004 u99 99) u108 108),Z88⟩,⟨Z1065,(R Z4771 u72 72),(R (R Z7678 u92 92) u108 108),Z1065⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5503 u120 120),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6332 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7134,(R u1 Z414 1)⟩,⟨Z1277,(R Z4899 u72 72),(R Z7786 u99 99),Z1277⟩,⟨Z2147,(R Z5835 u120 120),Z2147,Z2147⟩,⟨(R u63 Z3025 63),Z6540,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z695,Z4240,(R Z7248 u99 99),Z695⟩,⟨Z1492,Z5197,Z1492,Z1492⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨Z3222,(R Z6680 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u26 Z875 26),Z4528,(R Z7460 u99 99),(R u26 Z875 26)⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u49 Z2522 49),Z6168,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3395,(R Z6849 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3733,Z7043,(R u1 Z200 1)⟩,⟨(R u24 Z1090 24),(R Z4792 u72 72),(R Z7702 u99 99),(R u24 Z1090 24)⟩,⟨(R Z2029 u99 99),Z5646,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z2820 63),(R Z6430 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4002 u72 72),(R Z7158 u108 108),(R u26 Z478 26)⟩,⟨(R u26 Z1298 26),Z5075,(R Z7824 u108 108),(R u26 Z1298 26)⟩,⟨Z2171,Z5852,Z2171,Z2171⟩,⟨Z3091,(R Z6572 u99 99),Z3091,Z3091⟩⟩,⟨⟨Z721,Z4318,Z7272,Z721⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨Z2377,(R Z6067 u99 99),Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z6728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,(R Z4638 u120 120),Z7587,Z950⟩,⟨(R u36 Z1822 36),Z5392,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2540 113),Z6202,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z6890,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z6900,(R u1 Z5 1)⟩,⟨Z961,Z4653,Z7596,Z961⟩,⟨(R u36 Z1827 36),Z5399,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2550 49),Z6208,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,Z7050,(R u65 Z226 65)⟩,⟨Z1110,(R Z4798 u72 72),(R Z7713 u108 108),Z1110⟩,⟨Z2038,Z5681,Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4020 u72 72),(R Z7166 u108 108),(R u76 Z496 76)⟩,⟨(R u26 Z1303 26),(R Z5085 u120 120),(R Z7833 u108 108),(R u26 Z1303 26)⟩,⟨Z2182,(R Z5857 u120 120),Z2182,Z2182⟩,⟨Z3108,(R (R Z6582 u99 99) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z728 15),Z4328,(R Z7278 u108 108),(R u15 Z728 15)⟩,⟨Z1514,Z5247,Z1514,Z1514⟩,⟨(R u102 Z2382 102),Z6075,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6936,(R u65 Z28 65)⟩,⟨(R u24 Z983 24),Z4694,(R (R Z7638 u92 92) u108 108),(R u24 Z983 24)⟩,⟨(R Z1894 u38 38),(R Z5416 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6248 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3808,Z7100,(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),(R Z4848 u72 72),Z7741,(R Z1180 u88 88)⟩,⟨Z2107,Z5739,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R (R Z6476 u92 92) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4128,Z7199,(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5166,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5902,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4368,(R Z7348 u108 108),(R u79 Z751 79)⟩,⟨(R Z1548 u90 90),Z5294,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6106,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z6786,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R Z6983 u99 99),(R u1 Z45 1)⟩,⟨Z1025,(R Z4752 u72 72),(R (R Z7659 u92 92) u99 99),Z1025⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5463,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6306,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7121,(R u79 Z343 79)⟩,⟨(R u24 Z1197 24),(R (R Z4886 u72 72) u120 120),(R Z7769 u99 99),(R u24 Z1197 24)⟩,⟨Z2136,Z5822,Z2136,Z2136⟩,⟨Z3003,(R Z6514 u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z658 79),Z4188,(R Z7232 u92 92),(R u79 Z658 79)⟩,⟨Z1464,Z5185,Z1464,Z1464⟩,⟨Z2301,Z6002,Z2301,Z2301⟩,⟨(R u118 Z3208 118),Z6643,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4484,Z7434,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5311 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2501 u108 108),Z6144,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3328,Z6829,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7021,(R u65 Z116 65)⟩,⟨Z1074,(R Z4778 u72 72),(R Z7688 u99 99),Z1074⟩,⟨Z1981,Z5604,Z1981,Z1981⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6407,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3958,(R (R Z7140 u99 99) u108 108),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),Z5057,(R Z7793 u99 99),(R Z1286 u90 90)⟩,⟨Z2152,Z5841,Z2152,Z2152⟩,⟨(R u127 Z3051 127),(R Z6551 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,Z4268,Z7256,Z704⟩,⟨Z1497,Z5204,Z1497,Z1497⟩,⟨Z2355,Z6050,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z6698,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z912 u90 90),Z4540,(R Z7480 u108 108),(R Z912 u90 90)⟩,⟨(R Z1762 u100 100),Z5352,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2528 113),Z6184,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z6858 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,Z6907,(R u1 Z9 1)⟩,⟨Z966,Z4660,Z7611,Z966⟩,⟨(R u36 Z1831 36),Z5403,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2570 113),(R Z6216 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,Z7062,(R u65 Z237 65)⟩,⟨(R u118 Z1120 118),(R Z4806 u72 72),(R Z7718 u108 108),(R u118 Z1120 118)⟩,⟨(R u36 Z2048 36),Z5693,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u24 Z2866 24),(R Z6454 u92 92),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4028 u72 72),(R Z7176 u92 92),(R Z510 u90 90)⟩,⟨(R u26 Z1307 26),Z5091,Z7839,(R u26 Z1307 26)⟩,⟨(R Z2186 u108 108),Z5862,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z6588 u99 99),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4344,(R Z7286 u108 108),(R u15 Z734 15)⟩,⟨(R u26 Z1519 26),Z5260,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2386,(R Z6083 u108 108),Z2386,Z2386⟩,⟨(R u127 Z3262 127),Z6754,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z6945,(R u65 Z32 65)⟩,⟨(R u24 Z988 24),Z4708,(R Z7645 u92 92),(R u24 Z988 24)⟩,⟨(R u102 Z1900 102),Z5436,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,Z7106,(R u102 Z292 102)⟩,⟨(R u24 Z1185 24),(R Z4854 u72 72),Z7750,(R u24 Z1185 24)⟩,⟨Z2112,Z5743,Z2112,Z2112⟩,⟨(R u113 Z2958 113),(R Z6490 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4144,Z7217,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u26 Z1395 26),Z5172,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u36 Z2244 36),Z5955,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),Z6627,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4440,(R (R Z7365 u99 99) u108 108),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5298,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6124 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6809 u99 99),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,Z6989,(R u65 Z65 65)⟩,⟨Z1051,(R Z4763 u72 72),(R (R Z7668 u92 92) u108 108),Z1051⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5490,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z2700,(R Z6314 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u24 Z356 24),Z3874,Z7125,(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),(R Z4890 u72 72),(R Z7776 u99 99),(R u24 Z1201 24)⟩,⟨Z2140,Z5827,Z2140,Z2140⟩,⟨(R Z3013 u90 90),Z6531,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z680,Z4208,(R Z7237 u92 92),Z680⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2318,Z6015,Z2318,Z2318⟩,⟨(R u118 Z3214 118),(R Z6656 u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4500,(R Z7444 u99 99),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5320,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),(R Z6151 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3372,Z6836,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3716,(R Z7028 u108 108),(R Z139 u99 99)⟩,⟨(R u24 Z1078 24),(R Z4782 u72 72),Z7693,(R u24 Z1078 24)⟩,⟨Z2002,Z5633,Z2002,Z2002⟩,⟨(R u118 Z2797 118),(R Z6414 u99 99),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u72 72),Z7146,(R u65 Z446 65)⟩,⟨(R u26 Z1291 26),Z5066,Z7807,(R u26 Z1291 26)⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6558,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,Z4292,(R (R Z7260 u99 99) u108 108),Z714⟩,⟨Z1502,Z5209,Z1502,Z1502⟩,⟨Z2364,(R Z6056 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6708,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,Z4550,(R (R Z7569 u92 92) u99 99),Z917⟩,⟨(R u36 Z1773 36),Z5366,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2532 113),Z6192,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z6868,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z6912 u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),Z4676,(R Z7618 u108 108),(R u24 Z971 24)⟩,⟨(R u36 Z1835 36),Z5408,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6222,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z247,Z3762,(R Z7073 u99 99),Z247⟩,⟨Z1129,(R Z4811 u72 72),(R Z7726 u108 108),Z1129⟩,⟨(R u102 Z2058 102),Z5731,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,(R (R Z6460 u92 92) u99 99),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4036 u72 72),(R Z7183 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z5127,(R Z7847 u108 108),Z1343⟩,⟨Z2191,(R Z5866 u120 120),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z6599 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4352,Z7321,(R u79 Z743 79)⟩,⟨Z1534,(R Z5265 u120 120),Z1534,Z1534⟩,⟨Z2390,Z6090,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6760,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z6972 u92 92),(R u1 Z37 1)⟩,⟨Z1006,Z4716,(R Z7649 u92 92),Z1006⟩,⟨Z1911,Z5447,Z1911,Z1911⟩,⟨(R u36 Z2664 36),(R Z6275 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R Z7111 u92 92),(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),(R Z4858 u72 72),Z7755,(R u24 Z1189 24)⟩,⟨Z2119,Z5748,Z2119,Z2119⟩,⟨(R u26 Z2978 26),Z6496,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,(R Z7222 u108 108),(R u15 Z622 15)⟩,⟨Z1401,Z5176,Z1401,Z1401⟩,⟨(R u36 Z2250 36),Z5987,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3189,Z6632,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R Z7388 u108 108),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5302,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2465,Z6130,Z2465,Z2465⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R Z6996 u108 108),(R u65 Z69 65)⟩,⟨Z1058,(R Z4767 u72 72),(R (R Z7673 u92 92) u108 108),Z1058⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5499,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6323,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u24 Z372 24),Z3878,Z7131,(R u24 Z372 24)⟩,⟨Z1235,(R Z4896 u72 72),(R Z7781 u99 99),Z1235⟩,⟨Z2144,(R Z5832 u120 120),Z2144,Z2144⟩,⟨(R Z3017 u90 90),(R Z6536 u99 99),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z690,Z4228,(R Z7243 u108 108),Z690⟩,⟨Z1479,Z5193,Z1479,Z1479⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3219,(R Z6675 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4512,(R Z7454 u99 99),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5325,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6158,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z6843 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3722,Z7040,(R u76 Z181 76)⟩,⟨Z1084,(R Z4787 u72 72),(R Z7698 u99 99),Z1084⟩,⟨(R Z2025 u99 99),Z5638,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2806,Z6423,Z2806,Z2806⟩⟩,⟨⟨Z455,(R Z3992 u72 72),(R Z7153 u108 108),Z455⟩,⟨(R u26 Z1295 26),Z5071,(R Z7818 u108 108),(R u26 Z1295 26)⟩,⟨Z2168,Z5849,Z2168,Z2168⟩,⟨Z3085,Z6567,Z3085,Z3085⟩⟩,⟨⟨Z718,Z4306,Z7265,Z718⟩,⟨(R u26 Z1506 26),Z5218,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2373 u38 38),Z6063,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3250 127),Z6721,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z941,Z4632,(R Z7574 u92 92),Z941⟩,⟨(R u36 Z1819 36),(R Z5370 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2536 113),(R Z6197 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R Z6877 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6921,(R u65 Z23 65)⟩,⟨(R u24 Z977 24),(R Z4684 u120 120),Z7629,(R u24 Z977 24)⟩,⟨(R u36 Z1843 36),(R Z5412 u120 120),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2597 49),Z6232,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3769,(R Z7095 u92 92),(R Z271 u38 38)⟩,⟨Z1168,(R (R Z4835 u72 72) u120 120),(R (R Z7736 u99 99) u108 108),Z1168⟩,⟨Z2095,(R Z5735 u120 120),Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R Z6467 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4046 u72 72),(R Z7193 u99 99),(R u79 Z555 79)⟩,⟨Z1364,Z5141,Z1364,Z1364⟩,⟨Z2203,(R Z5870 u120 120),Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z6604,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4360 u120 120),(R Z7336 u92 92),(R u79 Z747 79)⟩,⟨Z1541,Z5288,Z1541,Z1541⟩,⟨(R u102 Z2394 102),Z6099,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),Z6776,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z6978 u92 92),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R Z4726 u120 120),(R (R Z7654 u92 92) u99 99),(R Z1020 u92 92)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5458,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2682,Z6290,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z320 15),Z3858,(R Z7117 u92 92),(R u15 Z320 15)⟩,⟨(R u24 Z1193 24),(R (R Z4880 u72 72) u120 120),(R Z7760 u108 108),(R u24 Z1193 24)⟩,⟨Z2131,Z5752,Z2131,Z2131⟩,⟨Z2992,Z6506,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z647 79),(R Z4178 u120 120),(R Z7227 u92 92),(R u79 Z647 79)⟩,⟨(R u26 Z1409 26),Z5181,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u36 Z2259 36),(R Z5995 u99 99),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3200,Z6638,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4466,(R (R Z7425 u92 92) u99 99),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1606,(R Z5307 u120 120),Z1606,Z1606⟩,⟨Z2478,(R Z6136 u99 99),Z2478,Z2478⟩,⟨Z3324,(R (R Z6824 u92 92) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7006 u99 99),(R u1 Z91 1)⟩,⟨Z1069,(R Z4772 u72 72),(R (R Z7679 u92 92) u108 108),Z1069⟩,⟨(R u102 Z1972 102),Z5504,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2738 113),Z6334,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,Z7136,(R u1 Z415 1)⟩,⟨Z1280,(R Z4900 u72 72),(R (R Z7787 u99 99) u108 108),Z1280⟩,⟨Z2148,(R Z5836 u120 120),Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z6542,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z696,(R Z4242 u120 120),Z7250,Z696⟩,⟨Z1493,Z5200,Z1493,Z1493⟩,⟨Z2349,Z6038,Z2349,Z2349⟩,⟨(R u118 Z3223 118),(R Z6686 u108 108),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z887,Z4530,Z7471,Z887⟩,⟨(R u36 Z1726 36),Z5347,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z6851 u99 99) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R Z7044 u99 99),(R u1 Z201 1)⟩,⟨Z1093,(R Z4793 u72 72),Z7705,Z1093⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨(R u63 Z2823 63),(R Z6432 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4004 u72 72),Z7159,(R Z481 u12 12)⟩,⟨(R u26 Z1299 26),Z5077,(R Z7826 u108 108),(R u26 Z1299 26)⟩,⟨Z2172,Z5853,Z2172,Z2172⟩,⟨Z3092,(R Z6574 u99 99),Z3092,Z3092⟩⟩,⟨⟨Z722,Z4320,(R Z7273 u108 108),Z722⟩,⟨Z1510,Z5236,Z1510,Z1510⟩,⟨Z2378,(R Z6068 u99 99),Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6737,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,(R Z4640 u120 120),(R Z7588 u99 99),Z951⟩,⟨(R u36 Z1823 36),Z5393,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2543 49),Z6203,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z6892 u99 99),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z6902,(R u1 Z6 1)⟩,⟨Z962,Z4656,(R Z7598 u99 99),Z962⟩,⟨(R u36 Z1828 36),(R Z5400 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2551 49),Z6210,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,Z7052,(R u65 Z227 65)⟩,⟨(R u118 Z1111 118),(R Z4800 u72 72),Z7714,(R u118 Z1111 118)⟩,⟨Z2039,Z5688,Z2039,Z2039⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4022 u72 72),Z7167,(R u76 Z498 76)⟩,⟨(R u26 Z1304 26),Z5086,(R Z7834 u108 108),(R u26 Z1304 26)⟩,⟨(R Z2183 u108 108),Z5858,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z6583 u99 99) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4338,Z7282,(R u15 Z730 15)⟩,⟨Z1516,Z5252,Z1516,Z1516⟩,⟨(R u102 Z2383 102),Z6076,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),Z6748,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z6939,(R u65 Z29 65)⟩,⟨Z985,Z4696,(R Z7640 u92 92),Z985⟩,⟨(R Z1896 u38 38),Z5417,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2621 113),Z6250,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3823,Z7101,(R u102 Z283 102)⟩,⟨Z1181,(R Z4851 u72 72),(R Z7743 u108 108),Z1181⟩,⟨Z2108,(R Z5740 u120 120),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6480 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4130,Z7201,(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1390 u92 92),Z5167,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2238 u108 108),Z5910,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4424,Z7355,(R u79 Z752 79)⟩,⟨(R Z1549 u90 90),(R Z5295 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6110,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6788 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z6985,(R u65 Z62 65)⟩,⟨Z1044,(R Z4753 u72 72),(R Z7660 u92 92),Z1044⟩,⟨(R u102 Z1959 102),(R Z5485 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2697 u100 100),Z6310,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7122,(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),(R Z4887 u72 72),(R Z7770 u99 99),(R u24 Z1198 24)⟩,⟨Z2137,Z5823,Z2137,Z2137⟩,⟨Z3005,(R Z6516 u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z659 79),Z4190,(R (R Z7233 u92 92) u108 108),(R u79 Z659 79)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨Z2303,Z6003,Z2303,Z2303⟩,⟨Z3209,Z6644,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z794 79),Z4488,(R Z7435 u99 99),(R u79 Z794 79)⟩,⟨(R Z1656 u88 88),Z5312,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2502 u108 108),Z6146,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3352,(R Z6830 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7022 u108 108),(R u65 Z117 65)⟩,⟨Z1075,(R Z4779 u72 72),Z7690,Z1075⟩,⟨Z1983,(R Z5605 u120 120),Z1983,Z1983⟩,⟨(R u118 Z2788 118),Z6408,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u72 72),(R Z7141 u99 99),(R u65 Z437 65)⟩,⟨Z1287,Z5058,(R Z7795 u99 99),Z1287⟩,⟨Z2153,Z5842,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z6552 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,Z4270,(R Z7257 u99 99),Z705⟩,⟨Z1499,(R Z5205 u120 120),Z1499,Z1499⟩,⟨Z2358,Z6051,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6699,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z913,(R Z4542 u120 120),Z7485,Z913⟩,⟨(R u36 Z1770 36),Z5356,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R Z6186 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z6864 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R Z6908 u99 99),(R u1 Z12 1)⟩,⟨Z967,(R Z4664 u120 120),(R Z7613 u108 108),Z967⟩,⟨(R u36 Z1832 36),Z5404,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2571 113),Z6218,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R Z7063 u108 108),(R u65 Z238 65)⟩,⟨(R u118 Z1121 118),(R Z4807 u72 72),Z7722,(R u118 Z1121 118)⟩,⟨(R u36 Z2049 36),Z5694,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u24 Z2869 24),(R Z6455 u92 92),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z512,(R Z4030 u72 72),Z7177,Z512⟩,⟨(R u26 Z1308 26),Z5095,Z7841,(R u26 Z1308 26)⟩,⟨Z2187,(R Z5863 u120 120),Z2187,Z2187⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6590 u99 99),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4346,Z7287,(R u15 Z735 15)⟩,⟨Z1528,Z5261,Z1528,Z1528⟩,⟨Z2387,(R Z6084 u108 108),Z2387,Z2387⟩,⟨(R u127 Z3263 127),(R Z6755 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z6960,(R u65 Z34 65)⟩,⟨(R u24 Z989 24),(R Z4710 u120 120),(R Z7646 u92 92),(R u24 Z989 24)⟩,⟨(R u102 Z1901 102),(R Z5440 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2635 113),(R Z6260 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R Z7107 u92 92),(R u102 Z293 102)⟩,⟨(R u24 Z1186 24),(R Z4855 u72 72),Z7751,(R u24 Z1186 24)⟩,⟨Z2113,(R Z5744 u120 120),Z2113,Z2113⟩,⟨Z2961,(R Z6492 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4146,(R Z7218 u99 99),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u26 Z1396 26),Z5173,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2245,Z5966,Z2245,Z2245⟩,⟨Z3175,Z6628,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),Z4444,Z7380,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5299,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6126,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),Z6811,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,Z6991,(R u65 Z66 65)⟩,⟨Z1052,(R Z4764 u72 72),(R Z7669 u92 92),Z1052⟩,⟨(R u102 Z1963 102),(R Z5491 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2717 49),Z6318,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3875,Z7127,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R (R Z4891 u72 72) u120 120),(R (R Z7777 u99 99) u108 108),(R u24 Z1202 24)⟩,⟨Z2141,Z5828,Z2141,Z2141⟩,⟨(R Z3014 u90 90),Z6532,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z686,Z4210,Z7238,Z686⟩,⟨Z1471,(R Z5190 u120 120),Z1471,Z1471⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨Z3215,Z6660,Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4502 u120 120),Z7446,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5322,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6152 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z6839 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7030 u108 108),Z141⟩,⟨(R u24 Z1079 24),(R Z4783 u72 72),Z7694,(R u24 Z1079 24)⟩,⟨Z2007,Z5634,Z2007,Z2007⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6416 u99 99),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u72 72),(R Z7147 u108 108),(R u65 Z447 65)⟩,⟨(R u26 Z1292 26),Z5067,(R Z7809 u108 108),(R u26 Z1292 26)⟩,⟨Z2159,Z5846,Z2159,Z2159⟩,⟨(R u127 Z3063 127),Z6559,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,Z4296,(R Z7261 u99 99),Z715⟩,⟨Z1503,Z5210,Z1503,Z1503⟩,⟨Z2367,Z6059,Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6716,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z938,Z4552,(R Z7571 u92 92),Z938⟩,⟨(R u36 Z1774 36),Z5367,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z6869 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6913,(R u65 Z20 65)⟩,⟨Z974,Z4678,Z7622,Z974⟩,⟨(R u36 Z1836 36),(R Z5409 u120 120),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2575 113),Z6224,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z261,Z3763,Z7076,Z261⟩,⟨(R u24 Z1130 24),(R Z4812 u72 72),Z7729,(R u24 Z1130 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5732,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u49 Z2920 49),(R Z6463 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4038 u72 72) u120 120),Z7185,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z5133,Z7850,Z1355⟩,⟨Z2192,(R Z5867 u120 120),Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z6600 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4354,Z7331,(R u79 Z744 79)⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨(R u102 Z2391 102),Z6091,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),Z6761,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R (R Z6973 u92 92) u99 99),(R u1 Z38 1)⟩,⟨Z1012,Z4720,(R Z7651 u92 92),Z1012⟩,⟨Z1923,(R Z5451 u120 120),Z1923,Z1923⟩,⟨Z2665,Z6278,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R Z7112 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),(R Z4877 u72 72),Z7756,(R u24 Z1190 24)⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨(R u26 Z2981 26),(R Z6500 u99 99),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,Z7223,(R u15 Z634 15)⟩,⟨Z1403,Z5177,Z1403,Z1403⟩,⟨(R u36 Z2253 36),Z5990,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3196,(R Z6633 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),(R Z4458 u120 120),Z7412,(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5303,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2475,Z6131,Z2475,Z2475⟩,⟨Z3318,(R Z6819 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z6998,(R u65 Z70 65)⟩,⟨Z1063,(R Z4768 u72 72),(R Z7674 u92 92),Z1063⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5500 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6328,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z375,Z3879,(R Z7132 u108 108),Z375⟩,⟨(R u26 Z1236 26),(R Z4897 u72 72),(R (R Z7782 u99 99) u108 108),(R u26 Z1236 26)⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨Z691,Z4230,Z7245,Z691⟩,⟨Z1481,Z5195,Z1481,Z1481⟩,⟨Z2345,Z6034,Z2345,Z2345⟩,⟨(R u118 Z3220 118),(R Z6676 u108 108),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,(R (R Z7456 u99 99) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5326,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6160,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z6845,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3724,(R Z7041 u92 92),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1087 24),(R Z4788 u72 72),(R Z7699 u99 99),(R u24 Z1087 24)⟩,⟨Z2027,Z5639,Z2027,Z2027⟩,⟨(R u63 Z2814 63),Z6424,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,(R Z3998 u72 72),Z7154,Z459⟩,⟨(R u26 Z1296 26),Z5072,Z7822,(R u26 Z1296 26)⟩,⟨Z2169,(R Z5850 u120 120),Z2169,Z2169⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨Z719,Z4308,Z7266,Z719⟩,⟨(R u26 Z1507 26),(R Z5219 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2375,Z6064,Z2375,Z2375⟩,⟨(R u127 Z3251 127),(R Z6722 u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z948,Z4634,(R Z7577 u92 92),Z948⟩,⟨(R u36 Z1820 36),Z5371,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2537 113),(R Z6198 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z6878,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6927 u108 108),(R u65 Z24 65)⟩,⟨Z978,Z4686,Z7631,Z978⟩,⟨Z1871,Z5413,Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6234,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3771,Z7096,(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4836 u72 72),(R Z7737 u99 99),(R Z1176 u88 88)⟩,⟨Z2096,Z5736,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6468 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4048 u72 72),Z7195,(R u79 Z557 79)⟩,⟨Z1366,Z5143,Z1366,Z1366⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4362,(R (R Z7338 u92 92) u108 108),(R u79 Z748 79)⟩,⟨Z1542,(R Z5289 u120 120),Z1542,Z1542⟩,⟨Z2397,Z6100,Z2397,Z2397⟩,⟨(R u63 Z3271 63),Z6782,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z6979 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4728 u120 120),(R (R (R Z7655 u92 92) u99 99) u108 108),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z1954 102),Z5460,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2688,Z6298,Z2688,Z2688⟩⟩,⟨⟨Z323,Z3860,Z7118,Z323⟩,⟨(R u24 Z1194 24),(R Z4881 u72 72),(R Z7762 u108 108),(R u24 Z1194 24)⟩,⟨Z2133,Z5817,Z2133,Z2133⟩,⟨Z2994,Z6507,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z648 79),(R Z4180 u120 120),(R (R Z7229 u92 92) u99 99),(R u79 Z648 79)⟩,⟨Z1412,Z5182,Z1412,Z1412⟩,⟨(R Z2265 u12 12),(R Z5996 u99 99),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3201 u54 54),Z6639,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z787 79),Z4468,(R Z7427 u92 92),(R u79 Z787 79)⟩,⟨(R u24 Z1617 24),Z5308,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2479,Z6140,Z2479,Z2479⟩,⟨Z3325,(R Z6825 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7008 u99 99),(R u1 Z92 1)⟩,⟨Z1070,(R Z4773 u72 72),(R (R Z7681 u92 92) u108 108),Z1070⟩,⟨Z1977,(R Z5506 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6338,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R Z7137 u99 99),(R u1 Z421 1)⟩,⟨(R Z1282 u90 90),(R (R Z4901 u72 72) u120 120),(R (R Z7788 u99 99) u108 108),(R Z1282 u90 90)⟩,⟨Z2149,Z5838,Z2149,Z2149⟩,⟨(R u127 Z3045 127),Z6543,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z697,Z4250,Z7251,Z697⟩,⟨Z1494,Z5201,Z1494,Z1494⟩,⟨Z2351,Z6042,Z2351,Z2351⟩,⟨Z3226,(R Z6687 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z902,Z4532,Z7473,Z902⟩,⟨(R u36 Z1727 36),Z5348,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2525 113),Z6172,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z6852 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3739,Z7046,(R u1 Z213 1)⟩,⟨Z1107,(R Z4795 u72 72),Z7706,Z1107⟩,⟨(R u36 Z2035 36),Z5649,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),Z6434,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4006 u72 72),Z7162,(R u76 Z486 76)⟩,⟨(R u26 Z1300 26),Z5081,Z7827,(R u26 Z1300 26)⟩,⟨Z2179,(R Z5854 u120 120),Z2179,Z2179⟩,⟨Z3094,(R Z6575 u99 99),Z3094,Z3094⟩⟩,⟨⟨Z723,Z4322,Z7274,Z723⟩,⟨(R u26 Z1511 26),Z5241,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u102 Z2379 102),Z6070,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3255 127),Z6738,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z952,Z4644,Z7590,Z952⟩,⟨(R u36 Z1824 36),(R Z5394 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2544 49),Z6204,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,Z6894,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33709 ok33709)
