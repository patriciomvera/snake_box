import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s12900 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 111055640952868) (lf 155653) (lf 155653)) (lf 33538930286629) (lf 8389615675) (lf 11543429164)) (node (node (lf 5301739535) (lf 1062960569982206012) (lf 5301739535) (lf 5301739535)) (lf 68723570745373) (lf 3326259) (lf 1062926485121916940)) (node (lf 86322065875085) (lf 137453652033738) (lf 3506557) (lf 945857082320945160)) (node (lf 10994520700901422022666) (lf 16040960235) (lf 16912449552) (lf 1098955282677727244))) (node (node (node (lf 1335443) (lf 115454895603748) (lf 1335443) (lf 1335443)) (lf 134152768102578) (lf 114852675792886373586534460) (lf 138550545711156)) (node (node (lf 12013756563) (lf 1098993765584617540) (lf 12013756563) (lf 12013756563)) (lf 98531217821735768159698950) (lf 3293511) (lf 97862910771250)) (node (lf 10335993998) (lf 12839492372788973043740) (lf 13087506460) (lf 111056849027080)) (node (lf 3020201997) (lf 139104127590573) (lf 6641584557038233780252) (lf 828743699860488212))) (node (node (node (lf 4764803079) (lf 1062942977796112426) (lf 4764803079) (lf 4764803079)) (lf 31339772813353) (lf 8658034801) (lf 917580)) (node (node (lf 98966516703364) (lf 1099008059235991644) (lf 98966516703364) (lf 98966516703364)) (lf 59929625468997) (lf 3490135) (lf 129749620613190)) (node (lf 1368103) (lf 1990851) (lf 622659) (lf 909804095509135372)) (node (lf 11409866894) (lf 8255332403) (lf 138548935098396) (lf 81370840334356))) (node (node (node (lf 13624369291) (lf 1098979471933276216) (lf 13624369291) (lf 13624369291)) (lf 67623924949019) (lf 3375389) (lf 138546787516500)) (node (lf 10537361555) (lf 1089990970752647314) (lf 3375473) (lf 81367887151112)) (node (lf 57727112241161) (lf 7047274567) (lf 1134992876326060048) (lf 76971988451340)) (node (lf 133602945163411) (lf 112434676543674628493180980) (lf 11275206696) (lf 93462515236900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 134148203708452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 64325255864357) (lf 16980599003) (lf 94563235102764)) (node (node (lf 1140973577) (lf 6980075580) (lf 1140973577) (lf 1140973577)) (lf 581699) (lf 3359035) (lf 81370236551188)) (node (lf 10537353356) (lf 1126020317460381850) (lf 3408255) (lf 1098979471933243400)) (node (lf 11611234443) (lf 16040943819) (lf 11274616856) (lf 81367887282196))) (node (node (node (lf 1409359877) (lf 134148203970596) (lf 1409359877) (lf 1409359877)) (lf 93696104730989123407855638) (lf 16980590836) (lf 12214796342)) (node (node (lf 29139004497941) (lf 129749620686916) (lf 29139004497941) (lf 29139004497941)) (lf 99739700883462732043010058) (lf 3391821) (lf 6375915580)) (node (lf 303139) (lf 942181) (lf 92369916182568) (lf 1098993765584617480)) (node (lf 7315234829) (lf 138554371817644) (lf 8043537106642709839900) (lf 8707691946493453205524))) (node (node (node (lf 13745036271623) (lf 1062942977796309034) (lf 13745036271623) (lf 13745036271623)) (lf 66524279136297) (lf 3293443) (lf 16912449614)) (node (lf 12282159239) (lf 12249124504285601153036) (lf 3244381) (lf 1062960569982378058)) (node (lf 15503532199) (lf 7315726437) (lf 1597526) (lf 1062926485121433612)) (node (lf 130853293572238) (lf 16443662547) (lf 1134992876326748188) (lf 8707773011286746021908))) (node (node (node (lf 42333143965709) (lf 909828285973217336) (lf 42333143965709) (lf 42333143965709)) (lf 137451504287914) (lf 3440927) (lf 6375899144)) (node (lf 12550627475) (lf 64327135158341) (lf 3277173) (lf 91262015537160)) (node (lf 31338833158153) (lf 16577781927) (lf 11543085072) (lf 945832893065232396)) (node (lf 8929061900174174208146) (lf 138554908754100) (lf 1134999473396219944) (lf 1098971775351734308)))) (node (node (node (node (lf 1335429) (lf 6979878948) (lf 1335429) (lf 1335429)) (lf 64325524299797) (lf 16846250203) (lf 102266661453876)) (node (node (lf 3422773267) (lf 1099008059235991612) (lf 3422773267) (lf 3422773267)) (lf 1728707) (lf 3195205) (lf 111057050353700)) (node (lf 221207) (lf 68725718605901) (lf 1335312) (lf 6979813384)) (node (lf 1417261) (lf 1941613) (lf 12080021528) (lf 81370034765844))) (node (node (node (lf 2483134469) (lf 828753597881057318) (lf 2483134469) (lf 2483134469)) (lf 135802102669479) (lf 974943) (lf 12482936890)) (node (node (lf 83418980840614172431630340) (lf 945866978596896842) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 128656485138570) (lf 3440975) (lf 111057050353732)) (node (lf 1368227) (lf 1990885) (lf 11543085091) (lf 666609714691473420)) (node (lf 11611226252) (lf 1958123) (lf 810733702350274588) (lf 909808493555843092))) (node (node (node (lf 5033271307) (lf 9002839868166017318962) (lf 5033271307) (lf 5033271307)) (lf 66524279119897) (lf 3293449) (lf 16912449620)) (node (lf 10330428900450345598996) (lf 1728595) (lf 3514795) (lf 134148204068959)) (node (lf 1384489) (lf 7852630117) (lf 16913031292) (lf 765688908641288204)) (node (lf 7583637521) (lf 16846315699) (lf 810740297540993064) (lf 81370840530964))) (node (node (node (lf 95118293049483) (lf 9003074058645175894072) (lf 95118293049483) (lf 95118293049483)) (lf 33539064504349) (lf 3195173) (lf 129749620613128)) (node (lf 14698373275) (lf 51132995510293) (lf 3424633) (lf 6979616776)) (node (lf 7046897705) (lf 66528037642281) (lf 12482723856) (lf 1098955282677530636)) (node (lf 31339638579237) (lf 8121147447) (lf 6863008545114027376684) (lf 1098976173398310948)))) (node (node (node (node (lf 1335431) (lf 111056849027108) (lf 1335431) (lf 1335431)) (lf 134702591025331) (lf 68727329366109) (lf 12080300084)) (node (node (lf 12013707411) (lf 111057654333508) (lf 12013707411) (lf 12013707411)) (lf 97926681115943859833552900) (lf 3342661) (lf 129749620613156)) (node (lf 86441664369572614215221262) (lf 51132995575837) (lf 1597464) (lf 6174572552)) (node (lf 7315234859) (lf 62129722466349) (lf 688152) (lf 6789203541226405904404))) (node (node (node (lf 4630814725) (lf 93464662868010) (lf 4630814725) (lf 4630814725)) (lf 1107986675685277846) (lf 2023663) (lf 639052)) (node (node (lf 85771907383428) (lf 1062964968028864594) (lf 85771907383428) (lf 85771907383428)) (lf 42336231399437) (lf 3195219) (lf 129749620613188)) (node (lf 88255274414894044227608610) (lf 1990887) (lf 100066497495094) (lf 765688905285795852)) (node (lf 129753983303820) (lf 7584194665) (lf 10469621788) (lf 1098959680723976212))) (node (node (node (lf 9597722763) (lf 101159633649720) (lf 9597722763) (lf 9597722763)) (lf 12416630952) (lf 3375385) (lf 983152)) (node (lf 6107144219) (lf 102158438020456222074355730) (lf 3211625) (lf 76970377445384)) (node (lf 2751782921) (lf 7852564517) (lf 10939727948) (lf 828739303424589836)) (node (lf 102816619602099) (lf 68727597867061) (lf 11274928168) (lf 9003074038853966594068))) (node (node (node (lf 94567463469188) (lf 6979878972) (lf 94567463469188) (lf 94567463469188)) (lf 68723570860061) (lf 3326245) (lf 76972189859852)) (node (lf 85835946946058649289785356) (lf 1794139) (lf 3187075) (lf 1062940778772611080)) (node (lf 1384614) (lf 7315742763) (lf 704528) (lf 9002920912068589207564)) (node (lf 64325524299827) (lf 13872528070710259515496) (lf 837764096744439852) (lf 1062950674377408548))))) (node (node (node (node (node (lf 90119) (lf 6174507044) (lf 90119) (lf 90119)) (lf 33538930286613) (lf 8255135803) (lf 11543642156)) (node (node (lf 1171595) (lf 1098989367538040892) (lf 1171595) (lf 1171595)) (lf 516155) (lf 3506485) (lf 81370236092436)) (node (lf 86321998758028) (lf 120410617757850) (lf 3539325) (lf 101161244229640)) (node (lf 10994736873683535806474) (lf 16846266603) (lf 5637767184) (lf 765693303332306964))) (node (node (node (lf 7158066364012550996100) (lf 1098993765584617508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134152566751380) (lf 139105067245805) (lf 98963563380788)) (node (node (lf 14161240211) (lf 6980075588) (lf 14161240211) (lf 14161240211)) (lf 1663051) (lf 3342663) (lf 97862910967858)) (node (lf 2214830105) (lf 778331) (lf 837761900606865448) (lf 111057654333448)) (node (lf 7315234853) (lf 138554371817700) (lf 92369446043676) (lf 828743699994705940))) (node (node (node (lf 4765048839) (lf 909820589391822890) (lf 4765048839) (lf 4765048839)) (lf 31339772813337) (lf 3187075) (lf 983116)) (node (lf 3691192343) (lf 51132458639373) (lf 3391835) (lf 134148203995206)) (node (lf 10847144904496058220550) (lf 1990819) (lf 1597516) (lf 945832893064970252)) (node (lf 15973302438) (lf 7718199347) (lf 85767544733724) (lf 1062930883168206868))) (node (node (node (lf 13624500363) (lf 909828284765208632) (lf 13624500363) (lf 13624500363)) (lf 94905178124558541550665754) (lf 3440925) (lf 81370235961352)) (node (lf 10537361547) (lf 51132995625029) (lf 3441009) (lf 81368424022024)) (node (lf 3825541157) (lf 7047274535) (lf 11274616848) (lf 1062926485121630220)) (node (lf 6863008549520194945170) (lf 139104664576181) (lf 11275272232) (lf 909820588183601188)))) (node (node (node (node (lf 1106053) (lf 111055641018404) (lf 1106053) (lf 1106053)) (lf 64325255864341) (lf 16980598971) (lf 94563771973676)) (node (node (lf 1140957193) (lf 129749620588604) (lf 1140957193) (lf 1140957193)) (lf 614467) (lf 3350935) (lf 1062930883168428052)) (node (lf 10537304204) (lf 51133398294605) (lf 3441023) (lf 4563894280)) (node (lf 15772000427) (lf 16846250187) (lf 837764092583575576) (lf 81368424153108))) (node (node (node (lf 2483101701) (lf 129749620686884) (lf 2483101701) (lf 2483101701)) (lf 93696104730989123407757334) (lf 16980590828) (lf 100063611813942)) (node (node (lf 46731190542357) (lf 134148204068932) (lf 46731190542357) (lf 46731190542357)) (lf 99740291233317385788735498) (lf 3490125) (lf 6376095804)) (node (lf 319523) (lf 106994141370981130044981282) (lf 981877088682983464) (lf 6980075528)) (node (lf 33538124849165) (lf 138554371768492) (lf 9297915703657241051164) (lf 9002839851673342902292))) (node (node (node (lf 22541666230281) (lf 1062942977796407338) (lf 22541666230281) (lf 22541666230281)) (lf 66524279136281) (lf 3350935) (lf 14630469716)) (node (lf 100065692762246) (lf 12249124504285601103884) (lf 3277149) (lf 6980100188)) (node (lf 12282290311) (lf 7852597349) (lf 14631329882) (lf 1098955282677268492)) (node (lf 3020234769) (lf 16443662515) (lf 94569274638376) (lf 945837291782946836))) (node (node (node (lf 42334217707533) (lf 8707773031077955321912) (lf 42334217707533) (lf 42334217707533)) (lf 137451504287898) (lf 3490079) (lf 115455096930312)) (node (lf 14698111123) (lf 46734814781461) (lf 3309941) (lf 101158828146696)) (node (lf 57728185999397) (lf 135255904018598) (lf 94563100622864) (lf 76971988516876)) (node (lf 8929061901273685835922) (lf 134706416615604) (lf 1134999473396285480) (lf 828760191729549348)))) (node (node (node (node (lf 1597573) (lf 129749620391972) (lf 1597573) (lf 1597573)) (lf 64324987297813) (lf 16846250171) (lf 12080218164)) (node (node (lf 5570453523) (lf 111055641034820) (lf 5570453523) (lf 5570453523)) (lf 11953940565911115702338) (lf 3227973) (lf 115455096930340)) (node (lf 221199) (lf 51133398229021) (lf 1597456) (lf 129749620326408)) (node (lf 3020251173) (lf 62129722662989) (lf 12214255640) (lf 1062930883167944724))) (node (node (node (lf 4630618117) (lf 1062940778772791334) (lf 4630618117) (lf 4630618117)) (lf 135801968418983) (lf 115457138689183988937637950) (lf 12483166266)) (node (node (lf 99516339626131) (lf 1062960569982353482) (lf 99516339626131) (lf 99516339626131)) (lf 1053962173196812426) (lf 3457359) (lf 115455096930372)) (node (lf 1400995) (lf 1876163) (lf 11544059948) (lf 666609715228344332)) (node (lf 15839109290) (lf 1958119) (lf 100066027552796) (lf 81370034962452))) (node (node (node (lf 2885902347) (lf 1062947375842558002) (lf 2885902347) (lf 2885902347)) (lf 66524279021593) (lf 3326217) (lf 917590)) (node (lf 10330428900450345598984) (lf 50033618231379) (lf 3162467) (lf 666609712007053320)) (node (lf 2751782949) (lf 7315693637) (lf 10939383884) (lf 8707628891700623392780)) (node (lf 1466419) (lf 16309182643) (lf 100066832859176) (lf 1062930883168403476))) (node (node (node (lf 95118293049477) (lf 4698177596) (lf 95118293049477) (lf 95118293049477)) (lf 68723570860085) (lf 3227941) (lf 134148203995144)) (node (lf 1286173) (lf 64327672045589) (lf 3449251) (lf 129749620129800)) (node (lf 7046766601) (lf 13282160193960349040680) (lf 622608) (lf 7748542315054057996300)) (node (lf 64325255864371) (lf 16577880247) (lf 100067101294636) (lf 101159096746020)))) (node (node (node (node (lf 1204363) (lf 111057654333476) (lf 1204363) (lf 1204363)) (lf 134702322573461) (lf 68727329235005) (lf 119858847760436)) (node (node (lf 14161191059) (lf 1062960569982206020) (lf 14161191059) (lf 14161191059)) (lf 56630687948871) (lf 3162439) (lf 134148203995172)) (node (lf 1269911) (lf 68725718556701) (lf 10939367448) (lf 6979878920)) (node (lf 33538124898341) (lf 68726792233005) (lf 917528) (lf 801722101559345172))) (node (node (node (lf 10000375941) (lf 1062942977796046890) (lf 10000375941) (lf 10000375941)) (lf 1107986675685179542) (lf 16779231470) (lf 688204)) (node (node (lf 98966516703378) (lf 1098993765584699474) (lf 98966516703378) (lf 98966516703378)) (lf 59929625469003) (lf 3359063) (lf 115455096930374)) (node (lf 88255274378863047984037892) (lf 1990891) (lf 13087752250) (lf 76969840771084)) (node (lf 15839109260) (lf 8657969257) (lf 10469670940) (lf 909808493555908628))) (node (node (node (lf 10403029131) (lf 945857082320977976) (lf 10403029131) (lf 10403029131)) (lf 12416614568) (lf 3424537) (lf 16912449648)) (node (lf 3959644179) (lf 133055538421954) (lf 3309929) (lf 909804095508938760)) (node (lf 7046766631) (lf 6778560549) (lf 196624) (lf 8707691942095406694412)) (node (lf 100617462112403) (lf 66528306045013) (lf 11274977320) (lf 91263491948580))) (node (node (node (lf 94568470126730) (lf 129749620391996) (lf 94568470126730) (lf 94568470126730)) (lf 33538661785629) (lf 3162407) (lf 909804096918732812)) (node (lf 85837127663781805736280076) (lf 104576584825608357357961242) (lf 3219847) (lf 93465468026888)) (node (lf 12349415590) (lf 8255266891) (lf 14630469648) (lf 945832893736435724)) (node (lf 29140480991253) (lf 13872528070710259515448) (lf 11543347244) (lf 1098979471933243428))))) (node (node (node (node (node (lf 155655) (lf 6979813412) (lf 155655) (lf 155655)) (lf 64325524332597) (lf 16980599027) (lf 11543707692)) (node (node (lf 1171591) (lf 115454895603772) (lf 1171591) (lf 1171591)) (lf 516151) (lf 3359031) (lf 81370236354580)) (node (lf 86321998758028) (lf 137453652033690) (lf 3359103) (lf 101162049536008)) (node (lf 90068884532266470469812234) (lf 15906726091) (lf 756690501989793816) (lf 801722100888141844))) (node (node (node (lf 1089541) (lf 6980075556) (lf 1089541) (lf 1089541)) (lf 134152768102548) (lf 139105000128748) (lf 12214435894)) (node (node (lf 14161436819) (lf 129749620588612) (lf 14161436819) (lf 14161436819)) (lf 50033081294923) (lf 3162443) (lf 101161445670968)) (node (lf 2214830097) (lf 778327) (lf 92369916117032) (lf 1062960569982205960)) (node (lf 4094009357) (lf 1135037413930598572) (lf 756690504405811228) (lf 828743701471100948))) (node (node (node (lf 11208351879) (lf 909820590197129258) (lf 11208351879) (lf 11208351879)) (lf 66524279136309) (lf 3219847) (lf 16912449612)) (node (lf 5838675991) (lf 59928551661581) (lf 3490139) (lf 111057050501194)) (node (lf 12282306727) (lf 8929278100447367282850) (lf 1597518) (lf 76971988254732)) (node (lf 15973302414) (lf 16577896691) (lf 85769423847452) (lf 1098959680724041748))) (node (node (node (lf 1155085) (lf 101161244327992) (lf 1155085) (lf 1155085)) (lf 138001260109995) (lf 3522845) (lf 6375637000)) (node (lf 12550643867) (lf 64327672045651) (lf 3482023) (lf 945837291111350280)) (node (lf 2751766537) (lf 6912794663) (lf 92366493253648) (lf 1098955282677465100)) (node (lf 8929061901273753084066) (lf 139104664461493) (lf 138549740404776) (lf 93464662720548)))) (node (node (node (node (lf 1138821) (lf 115454224400420) (lf 1138821) (lf 1138821)) (lf 33538661720085) (lf 16846315739) (lf 981879282807177260)) (node (node (lf 1812111379) (lf 134148203970620) (lf 1812111379) (lf 1812111379)) (lf 680003) (lf 3547567) (lf 6375899172)) (node (lf 270363) (lf 68725718605909) (lf 3473791) (lf 4698112008)) (node (lf 129205167022219) (lf 16846250155) (lf 11543085080) (lf 909808493555646484))) (node (node (node (lf 4630585349) (lf 134148204068900) (lf 4630585349) (lf 4630585349)) (lf 101717107957927) (lf 16980541676) (lf 12482871354)) (node (node (lf 29138736029701) (lf 111056849027142) (lf 29138736029701) (lf 29138736029701)) (lf 128657491845314) (lf 3359055) (lf 129749620613180)) (node (lf 352291) (lf 1892581) (lf 92369916395560) (lf 134148203970568)) (node (lf 59927477723173) (lf 1957999) (lf 94568469331996) (lf 81368424349716))) (node (node (node (lf 9740061023700435124228) (lf 828760191998033970) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 31339638497305) (lf 3178761) (lf 917588)) (node (lf 31337759285257) (lf 12322920488879339945998) (lf 3342685) (lf 129749620613212)) (node (lf 15503646887) (lf 7047258181) (lf 1335408) (lf 765688906493804556)) (node (lf 7583670313) (lf 16577880243) (lf 774711502401011752) (lf 945837292588253204))) (node (node (node (lf 42334217805837) (lf 1062950674377703480) (lf 42334217805837) (lf 42334217805837)) (lf 137451504222362) (lf 3522847) (lf 6376095752)) (node (lf 12550627467) (lf 64327135158293) (lf 3252619) (lf 4026826760)) (node (lf 57727112224777) (lf 66528037642343) (lf 12080021520) (lf 76972793823244)) (node (lf 1482805) (lf 138554908639412) (lf 1134999473396514856) (lf 97860561813540)))) (node (node (node (node (lf 1138823) (lf 134148203773988) (lf 1138823) (lf 1138823)) (lf 93091568025198314593222676) (lf 16846119099) (lf 12080234548)) (node (node (lf 10134659219) (lf 6174588996) (lf 10134659219) (lf 10134659219)) (lf 11953940561512599404548) (lf 3260741) (lf 6376095780)) (node (lf 516123) (lf 68725718605853) (lf 10939367440) (lf 111055641018376)) (node (lf 4094009387) (lf 68727060930637) (lf 12482723864) (lf 1098959680723779604))) (node (node (node (lf 2483200005) (lf 93463052255274) (lf 2483200005) (lf 2483200005)) (lf 828762948696850582) (lf 2056439) (lf 12483231802)) (node (node (lf 99516339626117) (lf 1062960569982451786) (lf 99516339626117) (lf 99516339626117)) (lf 51132458688581) (lf 3490127) (lf 6376095812)) (node (lf 1466531) (lf 1876131) (lf 11543273516) (lf 7748299120674179547148)) (node (lf 129753983303820) (lf 62129856946281) (lf 102265050841116) (lf 81370840268820))) (node (node (node (lf 5033385995) (lf 1098976173398392882) (lf 5033385995) (lf 5033385995)) (lf 101717107974313) (lf 3244301) (lf 16912449622)) (node (lf 1269787) (lf 102158438020456222141603906) (lf 3342691) (lf 76968229961736)) (node (lf 31338833174565) (lf 7315693605) (lf 119857706909772) (lf 828739301813977100)) (node (lf 32439284441139) (lf 2007157) (lf 102265856147496) (lf 1098959680724238356))) (node (node (node (lf 774704907278172292) (lf 111055641018428) (lf 774704907278172292) (lf 774704907278172292)) (lf 33539064438813) (lf 3260709) (lf 666609717040283660)) (node (lf 51131384569877) (lf 64327135043605) (lf 3506553) (lf 828753594659684360)) (node (lf 57728185999369) (lf 13282196222757368004648) (lf 638992) (lf 909804096717406220)) (node (lf 33538661834789) (lf 16577781943) (lf 102266124582956) (lf 101161244229668)))) (node (node (node (node (lf 1335435) (lf 1062960569982205988) (lf 1335435) (lf 1335435)) (lf 134702591025301) (lf 114852675792889672658419804) (lf 12080513076)) (node (node (lf 12013723795) (lf 115454895603780) (lf 12013723795) (lf 12013723795)) (lf 12027736550504854511682) (lf 3211591) (lf 91265841004582)) (node (lf 1269903) (lf 68725718491165) (lf 13086851096) (lf 129749620391944)) (node (lf 24741897609229) (lf 110016382146554406048989228) (lf 983064) (lf 9002812830075578630164))) (node (node (node (lf 9933258885) (lf 93464662933546) (lf 9933258885) (lf 9933258885)) (lf 1107986125593821334) (lf 8658067577) (lf 704588)) (node (node (lf 98966046916740) (lf 1098993765584797778) (lf 98966046916740) (lf 98966046916740)) (lf 51132458688525) (lf 3408215) (lf 6376095814)) (node (lf 88255274414891845003001860) (lf 1925315) (lf 102265520750650) (lf 76970377641996)) (node (lf 11476983951) (lf 13577380161132323242088) (lf 10469900316) (lf 945837291111743508))) (node (node (node (lf 11476770955) (lf 101161244262456) (lf 11476770955) (lf 11476770955)) (lf 1531963) (lf 3490073) (lf 16912449656)) (node (lf 6107389979) (lf 119860928987282) (lf 3244397) (lf 81366276538376)) (node (lf 31338833174537) (lf 16443613413) (lf 10469212176) (lf 76970377838604)) (node (lf 133602945179827) (lf 66528305913909) (lf 11274993704) (lf 91266444738596))) (node (node (node (lf 94568470126724) (lf 134148203774012) (lf 94568470126724) (lf 94568470126724)) (lf 68723570810925) (lf 3326247) (lf 76972190040076)) (node (lf 85837127663780156267462668) (lf 104576584825608357357895706) (lf 3416479) (lf 1062942977795899400)) (node (lf 12349415590) (lf 8255266859) (lf 917520) (lf 9002956940865608237068)) (node (lf 64324987412517) (lf 13872528070710259417144) (lf 11543363628) (lf 4563894308))))) (node (node (node (node (node (lf 548875) (lf 129749620326436) (lf 548875) (lf 548875)) (lf 31339638464533) (lf 16980599019) (lf 138550008840236)) (node (node (lf 1140973581) (lf 115455700910140) (lf 1140973581) (lf 1140973581)) (lf 565315) (lf 3424567) (lf 81370236370964)) (node (lf 10537353364) (lf 137453651968154) (lf 3383707) (lf 1062950674377408520)) (node (lf 12550774955) (lf 15906726059) (lf 10469212184) (lf 828743699055018004))) (node (node (node (lf 872488965) (lf 129749620588580) (lf 872488965) (lf 872488965)) (lf 93696104730989123407855654) (lf 139105000128748) (lf 12214730806)) (node (node (lf 1220629) (lf 134148203970628) (lf 1220629) (lf 1220629)) (lf 99740291233317385855918146) (lf 3244363) (lf 6375899196)) (node (lf 2214797329) (lf 778319) (lf 92369916166184) (lf 115454895603720)) (node (lf 7315365933) (lf 130307833233580) (lf 756690504942682140) (lf 828743702276407316))) (node (node (node (lf 11208417415) (lf 8707773023381373927466) (lf 11208417415) (lf 11208417415)) (lf 31339772715033) (lf 3227907) (lf 917582)) (node (lf 12282159251) (lf 59929625468941) (lf 3178845) (lf 111057654505546)) (node (lf 11342766215) (lf 1876069) (lf 1597524) (lf 76972793561100)) (node (lf 15973269646) (lf 16846332147) (lf 1134992876326518812) (lf 909808494763917332))) (node (node (node (lf 24740957921293) (lf 1062950674377506872) (lf 24740957921293) (lf 24740957921293)) (lf 138001260109979) (lf 3359007) (lf 101161445556232)) (node (lf 14698127515) (lf 51132995624981) (lf 3506545) (lf 1098959680723648520)) (node (lf 7046766629) (lf 16040911015) (lf 837764092583575568) (lf 909804095509397516)) (node (lf 8929043885775664726162) (lf 138554908754148) (lf 92366493548584) (lf 1062942977795899428)))) (node (node (node (node (lf 1204357) (lf 6174572580) (lf 1204357) (lf 1204357)) (lf 64325524299813) (lf 16846315707) (lf 100067638165556)) (node (node (lf 5570207763) (lf 129749620686908) (lf 5570207763) (lf 5570207763)) (lf 1663171) (lf 3178821) (lf 6375915556)) (node (lf 778273) (lf 51133398294557) (lf 3506559) (lf 6174507016)) (node (lf 8633913990596238000266) (lf 15772246187) (lf 94563100622872) (lf 945837291111481364))) (node (node (node (lf 1409392645) (lf 1099008059235991588) (lf 1409392645) (lf 1409392645)) (lf 101717107859607) (lf 1056863) (lf 12482887738)) (node (node (lf 46732801155093) (lf 129749620588614) (lf 46732801155093) (lf 46732801155093)) (lf 119860392116362) (lf 3408207) (lf 6375915588)) (node (lf 417827) (lf 1925349) (lf 92369916461096) (lf 666609713080860684)) (node (lf 130303739125901) (lf 7584211023) (lf 98966515908636) (lf 81368558567444))) (node (node (node (lf 9740061028098481635332) (lf 828760194145517618) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 66524279119913) (lf 3211529) (lf 983124)) (node (lf 84626873552489231146975240) (lf 12322920488879339913230) (lf 3318163) (lf 129749620686943)) (node (lf 8486322021408760414342) (lf 7047258149) (lf 1597552) (lf 765688907030675468)) (node (lf 7583670289) (lf 16846315731) (lf 98967321215016) (lf 9002956945263654748180))) (node (node (node (lf 80999653353768227677749252) (lf 1098979471933538360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1126002723126591642) (lf 3178789) (lf 6980100104)) (node (lf 14698111115) (lf 64327672045637) (lf 3375481) (lf 6174310408)) (node (lf 3825541129) (lf 66528037642341) (lf 12214255632) (lf 1062926485121695756)) (node (lf 33538930286643) (lf 8121147479) (lf 98967589650476) (lf 1062947375842476068)))) (node (node (node (node (lf 1204359) (lf 129749620408356) (lf 1204359) (lf 1204359)) (lf 101716973740181) (lf 2072701) (lf 12080283700)) (node (node (lf 10403094675) (lf 111056849027140) (lf 10403094675) (lf 10403094675)) (lf 11953940565910645915652) (lf 3293509) (lf 6980100132)) (node (lf 778263) (lf 68725718556749) (lf 92369915805720) (lf 115454224400392)) (node (lf 3020251149) (lf 68727060930605) (lf 622616) (lf 765693305077186580))) (node (node (node (lf 4630683653) (lf 945849385739583530) (lf 4630683653) (lf 4630683653)) (lf 1107986675685277862) (lf 2056431) (lf 138550948364346)) (node (node (lf 810733704834072708) (lf 115455700992082) (lf 810733704834072708) (lf 810733704834072708)) (lf 59928551710789) (lf 3539279) (lf 6980100164)) (node (lf 88253503491431971867082756) (lf 1925351) (lf 13087637548) (lf 9002677717688710758412)) (node (lf 129753983303820) (lf 7584211049) (lf 10469605404) (lf 1062930883168141332))) (node (node (node (lf 5033517067) (lf 909824987438334002) (lf 5033517067) (lf 5033517067)) (lf 12416630964) (lf 3277077) (lf 14630649946)) (node (lf 3959660571) (lf 102157552558725185994768402) (lf 3178857) (lf 828739301008310280)) (node (lf 57727112241189) (lf 7852564549) (lf 10939662412) (lf 7453313345080875483148)) (node (lf 92487031319405306755432466) (lf 68727597867093) (lf 11274911784) (lf 1098959680724336660))) (node (node (node (lf 85771370446980) (lf 6174572604) (lf 85771370446980) (lf 85771370446980)) (lf 68723570860077) (lf 3309861) (lf 76972189843468)) (node (lf 51131384569869) (lf 12618104422856248672278) (lf 3539321) (lf 91266444738568)) (node (lf 12349415590) (lf 7315742795) (lf 688144) (lf 8707773006888699510796)) (node (lf 33538661834773) (lf 135805928259766) (lf 837764093791649836) (lf 101162049536036)))) (node (node (node (node (lf 1597579) (lf 1098989367538040868) (lf 1597579) (lf 1597579)) (lf 101167217918100) (lf 114852675792889672121417788) (lf 12080578612)) (node (node (lf 14161207443) (lf 115455700910148) (lf 14161207443) (lf 14161207443)) (lf 12027664488512300269574) (lf 3227975) (lf 93464864260138)) (node (lf 1237135) (lf 12839492372788973043788) (lf 756694358065217564) (lf 134148203773960)) (node (lf 4094009381) (lf 139104127639725) (lf 16912449560) (lf 828743699323617300))) (node (node (node (lf 2617319431) (lf 93465468239914) (lf 2617319431) (lf 2617319431)) (lf 1515577) (lf 8658067569) (lf 14630469708)) (node (node (lf 810733704834072708) (lf 134148204068956) (lf 810733704834072708) (lf 810733704834072708)) (lf 59928551710733) (lf 3424599) (lf 6980100166)) (node (lf 88255274414894044026257412) (lf 1925283) (lf 622627) (lf 76970511859724)) (node (lf 16040419495) (lf 7852679251) (lf 10469965852) (lf 81370035027988))) (node (node (node (lf 13624254603) (lf 1062950674377441336) (lf 13624254603) (lf 13624254603)) (lf 33539064487979) (lf 3244315) (lf 5772001356)) (node (lf 85232590957988797898440714) (lf 133055068520594) (lf 3285391) (lf 828743699054886920)) (node (lf 57728185999399) (lf 16376496357) (lf 85767544340496) (lf 945832893065166860)) (node (lf 133603213615283) (lf 68727329169461) (lf 119858042454056) (lf 1062940778772611108))) (node (node (node (lf 1171471) (lf 111056849027132) (lf 1171471) (lf 1171471)) (lf 68723570810909) (lf 3162411) (lf 76972794044428)) (node (lf 85837127663781805736230924) (lf 138003407855819) (lf 3441021) (lf 101159633616904)) (node (lf 1507497) (lf 7181262891) (lf 983056) (lf 1062926485121892364)) (node (lf 64324987412501) (lf 8389615707) (lf 11543412780) (lf 4698112036))))))
set_option maxRecDepth 524288 in
private def p12900 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf361e883cc87db008c47983ec838f07140e3818b02920d1227dc04f09f604f2480c0f1082a0c1247fc0c507de0bda47ec31d01f5074e0e983d5044523ee1ad829681f709e407d47f791f605cc0b287f691f71c140b386ea91af017409988d68287092c06183f1028523e61f783fa91d71d9c15f8897058a22ca04fc0a3013e0482287c0e50241118e072826c83c707b40f181ee88c3100c279445f81ca23aa07cc0e50a1d033e0c3826c810b02140a581c6810f035c141812508c203e4043808b08be116c067446188c6118422d84490112033a473c1c1023e08f2471c43507e623b418241e38132078a470c8f3038d2356148828f060512de0728106883f119c25b40fb81ae100420f80fa91a3116c22f48c9838e047c11d48c7888a1242396c0e702111c9e197833b07d5164e24c82968a1f061c473450d81c2038c011450b898612ba284c0e511cd141e21a842a879b0f3421d4413882609b227cc18709f20474473449988f21262282c403054a0bf2281c0c904750c2620a830889cb0ebc27244fd807601da27cc1870389107e20f846588ca140a279c0dd05f913b6073830689d30ebc16644e581020b3217dc3ff05f5134608c84d2805f00ec01744cf8076232215fc2bf0e59131601688d0848f164c123448d850e1c9a155c28711c10a761bf88e281b30c8c06c428b806a231a144c12911a904de0948136830704b40c1422b85160aaa113c2890539050e142822a825704ac0a141d7850a089a09ec129027904e60948138830304b40c0413f825204fa097c12f03ad0a56143829485270a1c1494299850e0a6214fc289053d0a8614482a085ab0a3416a42d9851a0b6216bc28d05ad0bf619182fc859b0c9c1664467891a119a08cc4d1023112ae26884aa896b134425a448b89a2131222ec4d108b911e6245847888a7122c229448189161202004c4cf001112ce27284b2897f13cc25f44c389fa130a254c4fd095111ae283846a8893141c22444bb8a0e12ea256c507095912262838488890b141c24244df89be13a2265c4df0995037e27680de899313b426444a789da129a22ac4ed08a90cae27c832a8867143421944d58a1210ca269c50f086511b6285843288d71414219432b89a60caa234c4d506550466235811888cf11b408c445f88d20462224c4670231037e22f80de801311240044447888e0022131c28304c50bee19182fa85ef0c9417b42cf864e0b3a154c28b05510a9e14582a691e30a44478418586fe061246fc28f11bd236614788d891bb0a3c46e42af851e0aba156c28f05590b6e14882da829f04c40a7418f8266063a0f1c13503c5079e09a81e685bb0a4416e41eb826a07aa0f2c13503c907a609a81e885630a3c15842b3851e0aca170c29105c11b4e14786d288b713cc22d48f7806e0a5a260c4d10981121e279848689d7039408140ef852e125c27540c181de030247ac135081610140f548f3810a020c0114297850e0a5a0e6c1cb039a15f216fc29105bd2276176889c91df0bd4176889e88cb12342324791881609a22e9c791101a1e2c173880e89e313cc27845938b26162412585d28b27094c124859291771f5445382eb11750b7e1e982de848f091c2ce46298c5216fa16fc0a505bd18a64778604848f178c123862891e3026c170436786d20d9c21d48ef84ea18d2476c29101360b7a475c40b04d51e46475878f05c61e42475c2f105d62082474c29105bd114626d84cf08a1239e205826c90af0394084477f83861dbe1d983b106891d9e3b3876f0ed60adc3bf476f8ece215c15a876e91a30d3414b485785761d9e3bb877505821d9a121c24310ae183c125861e90af090c2c8472d857a0ae44524185825a015c0c2472786a60a6224bc4cf092d1c66393872d05d21c62421c85704be210a017c071005e0114011435186a200ac46848e589b211ba471c057030508a61428228889f113c24848e1805a0a520f0c0230192078411c48df80be0aba03ec407080a0d1203dc07b001a01f246ec05f0561236e204842a81b3036417e48d980be0aca46bc03b012a008a46ac34f0279234e02684fb88e2113e27d844e91a304a410781ad027d233e25d850708b123360b6813a9197110c24748c980ea040409044dd89da137223fc8c908fd129625288c989f2123a463c359042604fa22bc47509be115a23ec45d09a213d2060c409060902ee060800f0175025e147838f00c60ac204ac097012a048223dc8c708f500be080807102420254098807700460404017444b889611f2250c4cf0941126e27c84a48887110c24d48c789f2135a26cc4f908fd02fe0f680be888b111426c449d888a12721d5c4f908f50ea61d5832f0751032606480c70045231620480e706090fb60c481c487d30fb419883e88483231431482410bc52316122824f0ba5090e1218251048a164a121c62904861672461c1a30342064c3a948518236042236ec6dd10ca0ae443446dd857a0b0c43146d381c6039c15941f383e61d8c161888a83e70b14160876083e308b412b413b825204ea0f7c1ef0da607cc40481f110a907be36e820503de08043f847eb81ca09aa0f9c1f304121fb2369c6d30dbb1b740fc820f0fd51b763fd81f510a11b4e3f9884d03fa2182017c047024100a6014802f004e00ac397402f80521b7401886d2805300a401780350da9) (ReplayFast.packedGroup 6 0x32a094c8d101a104361b282a081d30adc24640538056120402088d2800f03a4003826d00a503fe069847d07f5014e07481cd000e014c30140db807204f2029c0530286230a029c17f02f205142fd8053072a181c1af83e504ad014e0a88179037e05142f9814102fe04a41a3829d027611bc2b483ad01b6014c045875281b714d42fe808109b20a1411f8327068e04b416684b1095a12cc24384e10c0a11041f883bd0866075c1b6837d07820caa029c6fd037e1be2024c4370855001e00380e90326068c0cf81cd02f206fc41d4009807203fa003c1cd01d2180c0bc8151065e0d1c0df80490772001c37d802b027611dc24b88dd108a114441f400780920ee40a88179028a0cbc1bc88dd0be60d1c1d6858d000e1c8c09684d908de04ec01c871a800f030c1428129005604ec237847709b204b40c186c7000e00242b4404982f206fc197804910961bf42408477092e2374423884910820ad4262404982a205e40a2832f11ba17cc1a383ad0b1a014c0158049027622d41fe846e80a70d1c392812d09b211bc09d80390e3901260618285025200ac240846f08ee136409686c90ad214d4004c12d024e012404485fd083e014c00480db030103fe45884c481fb03f408680fe806b00d409d4483886e24da23dc40109a109b60cf81a303421d8a0e6c1cd04da180a22ec1cf0aed111e32c83ed839e15fa1d5c2530b35056e0cc870502b61bd20ccc17302b220c206fc0df03310d8e02f8078839b0eac0e681cf0ac508561f6881d10260ad441341a98dd2056c37841998fce065c3a4411986c6242c23d837281bf06a40cc8738815b08540578482811b0f64330405587b210f40408327024e0fec27a84ef08ba12d408c890308d6034406982cd011a01541ff80a9015a012406f844687570eac0e685648b1702bc2bb4215815e0f7410a44e3887a0f641fd44d187e2030c2684451856e0aaa227c90309dd097e302825f0be5113604c81e687fb136409640b7812a02da026c451009901d600d807482e30a9445940e981d205c440281a710220cbc1fe8747058a17ea1fec8dd0bf60adc40d43ed87da203c15d880a87db0adc160881884d300b413443ab83961782136c56903a2172a134c04d089e0aaa12fc44107e207961de83fd09e2138a0b8c82b01d303a412f83b903ca069c0cc87f30fc205c40df817704d9097e074825f1026201c3fc819502e21f9c0df87df02ee17840e7803f0de5097e07487f902e205fc2e540e9875603a40f281a70332050c3f041e58772180a074c3ab01d2201c0ca87e7028706fc0bc40e987560d7c0a181e501d205e210cc05d00f107960a18179100e0cc40df87e703ca1fbc12f85f482870f5440382550432180c3f783bb028609a40bc414382f208fc0a081bf0fce097c2fc858b0be2050c1f8848507d90eae1d583b904da056c30181a703321f6c0df87e081d30cc421b81bf01d109b619785cd0bce25340d381990ffa1f8415b895904da20021d5c963100e0d1c2e581950fce06fc3ef836310261bcc485803f0756073c497403f805a00fc485844d009909b621b8935056103a6136826901d224ea4b1c1730de5231e4638294929b25340d381a50e91253639d81a9100d0fb627783fa84d310dc0df8268805f04c4017428d851a25321a0c54907d9071e3b781c683c30d040f049138692244a48ac3531229256e050895a92a70d3c4a948cd869a23da282c0dd0a0913161ad8962890300ac466429d80721202143c287098904b6096829c851704a4145496380720a523fbc7f702c605c43784951869a00e44a8422987e208a24b0c187127d257e02e8059038905be0b787f692bb085c083495b879a07a243fc95b05820adc43f495b90ee0aec43a430f85a60c3c3e542cf81020ebc167495980ba063a4abc437084925560d7807891cb0f2c49d44a182520a2c472829c819b128423b40b191ca0612002c16d069e081c05880050199254e0b6813c92a305ac09e494f82fe053a226c3ab0899079611681e4929b024c1e1812e8cc30f74330490b86c6242a466c34f1199252e1c3818e883f107c166490b807e05840954375869a05b41ba44839216120a4a4c09903d11b661ad86d8928f0ebc04084d0928b026405e4943839e01324a0c385055924fe20a80f104d9165613c8594918f231c1b9491382e6244a2e3c41b0b8d24f61c282b0871f0e3c159493b845a079a49cc2c5052924de1f28426926b0184031826c8db300e409f4481806200ac36c4469803601e2097c12f090211a2077c0ef07c124ce197833b07cd005600a80789263003c00d8076925f135c1b9492d86c20dca495c3c911d124a601c85930275249e0168297089e013248bc039122d249612585f292470d741f3833b0745248604c81ea923f031447c891d88fa034227dc38511b9013e020804e819b00d4066816909f5246e1e488ec9233002c00b80bc922f164c09e491586c211c4222891387720dca315c62b0496190a058c035040e033405848d9870a2362488c01500ed089e1b08226921f0ee42f0490d85ea0a5a485c45d01a1242605283d303d5115e1c283a288ab092c313428988aa11ca058c0b108ae0a22483c09b017924161e488f092070a0c200846a852700e414988b1893204ea2a4c1330262070a2a3c2910a8615142a4854b0a8e0b4c152830b1161)) (q (ReplayFast.packedGroup 6 0x136045804c83ab09140ea83f108020ec424284890451117e07381068823117c0728857020e00ec4a2422b851e0d74115430981e20c22206c40d08220d121f0c35905ca106c10783e086ff102421440b98022008405c408d801a0232115c3850689015e193832300ae0dfc1154511866e0e9a273c2a709ce0aa2282c3510d4d0146193832300a113d617782a98646106418f42a7864e0c8c1bb82a6844f0c9c192822680a30144154408f86460c9404782d689cf126c263438f80820a7a031c063071d11a6007846889c71f4c3e182b50f910cae1eb832a89c3025c04182b089ab0b9440643c785d22082041c08303890f161e383c5087510761ff830d083912d605980b511e5117605580d1119e0bda086c39f0219111e45182e7113d0f4e2ff845d0c990ef61e988aa85fb111c30242cd87160ab2026c04107720d240b9804c82270a941d7843f072a0c441ff83bd09ce122c25a82fd02260b32264c5b90c5e09e432444b18b46179413c85d488fb0d6c23e43c1824e0f020c0c24b030112b6015895289571024276449987122372249c28f0a8d12362eb864304a6165a232c28f08ca0242241c3890559119600e876e83bf077c3b744278992124a176c2ed0ed10f4e45e82eb0fad09b613684650f2909b617482f50f1d08b61a7804107a506a63fe82b910010306060893c83330bbc171872882a709b40a981a882eb207c09687e882d71b641ad80390b2505a61ab882c82bf1b6424c84c482bb0894213822082af0894116822282ab05740aa86f10dd2057c375415582ae05ac0aa86f682af055c382415d833205d40ae81690fb911f61a9834d10550d561a7835506b622a20abc1570de905861d08482807f058401f446b88d61b8c37282e90dcd11ae23582f505d61ca2235c71f05da1c5a232c2eb10450f861df83e088b320343c582ed10290f4e01588d3027902961e980a486fb0df42c644558156247a12fc0ab0246092c12f445184ea18b216ec09f05b911263e582e90f7d00261ad8008884f026405c41df830e077c3c843b3830e06ca1ccc3b3084e0f8c1cc4427886e109c24183e30edd10860c3846284c70fb42c042298452044413142bf8ece23ac15f82c70586226a02ac25107de031402a43ed8aba09e42b843df84e209cc2e043dd80ba06ca1e0c1230ab90ec627784e2874b1e7c42681fb0fe50e661c0810d87420d12052c0a505c1010e021810c872f002c48841038166040a1b7c3e303ba0882165c61d0c6609c42de417186c2244a07ec3950c8502b632d85bd04f218ca048c3890561016e02d80590241023600d80b8800f001c2cd80070122073c2ad4007811a03f432c843901220734003842107ba1dbc1b783b10afa193409382cb0ca603140b881a7034602b41ef861c82e319040b885bd01560c641cb41718c82191c4ab83c9118a195c156817086df094422a836f0c39023607e8647064e196c003809108420f743b781cd0cb210dc1d684390c9a023432983d70afa049c21e83ef072618741b7844908aa0f043194393818a0fbc0ebc2510725023607e864d0cb6001c048842107ba1dbc0e68659087216f4046861d06de11540eb8626872f255c3e983e3017503f604881cf07da001c21083dd0ede15d407e83b10aee0e5c2ae837912ae0f24462857b0ae60ab41cc8171861605c21cbc091039e15dc003842107ba1dbc22081cd086e10e409180ab06f2109c1cb83d5123e15e21cbc251049615b41b7856e81fb10dc04881cf01fa1604003842107ba1dbc1d283970ae50e9613e82770ada11242b84397800e0e9404881cf0b020e5c2bb8317111503f604881cf07da16042ae845d08820f5c07e857283af10f4228408d800e0e940f6809103ae023405d83e90f2a068c3ec4451824602ac1eb825e889f02ac2e8444983be1faa210c54d039e14421eec54f039e144a1edc133026204d4473437b864e1414201837a84bf030c1f8825e8253031409443c1889e23e21d2c38107490e6e0988135046d0dee26184d4859f00ac469848085970e041d3429b87ba1eaa146c1df04d5098621e83d707f502460488602830709fc2d640918b1a17fc21c81cd000e0ecc1d8839b0c0a18041e0836f0be607b42b485fd075a0e9c2fd809107be181a048c3ef06fa060c29882610102049c22083d7072a0c5c1fd809109ea022c26084ab05960bac47f4261850a0fbc0628081024e110419380d1123e11641ed8485095a12ec235844904520b3c16688ff06f6098414d828c86df09541b743c187de03142b4812708820a842f785ff072702bc1ee825e86df05141e0418386de0e4c0c1441f828a05e21fec03b01710f7e1f189568783077411b439b8a6614dc1a2437d924a18121bcc3b1000e0e9a0b7c16f0fed0db607382e086bf02bc2d3432b87be187a0a9c16702a61bda150c58d04a217ba136c17302b205943ee40fd80da0a0405580fc81bf230c06f425f923a0fea07ec39b063a03f4232842083af097c0eb85b084bf02a4055862283cb02ac1eb891e83af02bc2e24177828a05da097c2d305ed034e0a2825502ed02461f880c3050a110419385350a62097c069836d08b21214256844908d608a4166826101220dec1e0812e8303030c11440eb860e0c0407588e8800f06040034183888207920c0c35d0752050e21b8428809b01344964141812a) (ReplayFast.packedGroup 6 0x6561fa83f303c1064e1c5843a82330a042cf405d86d601f2023c369048900fe1c181e08027004c0c881790399004e0238191002600ec003c079000e257a009c01306aa0644023803f00ba04640e781cb032a08640128197034e204c4158817125a136c24b8193052d065e40387fd100a1ffc1b084b5056e025c40041958322011c03d803f08be191c32088df0cae0a9440081950fc50466009811883270bc441341198322011c03d803f08be15cc46f821480bb00fc3c981a70f11004e0c8804700f600441d48379066207344af814900f200ec02e81bd0912004c205842880bb150c0e24047808e069401f894d032e1d1c36a81a50e7a06941c3873f00820d841a6817303220e9c198835d0e9604641b981cf124e0bd402e4119805a136c24b828709060176174872f11da1d0a023c03f032e1cec3fe86ed011620140b987ff069a01041348097035100fe0ff81a3033e011c419888f10f61c4c08c81cf007d011e0d1819f03fe06440d08763032620ec43d81bd111e059c23480470f6e01740fc81ed03f507e628d82f1111501760fc87b6808f01742678047052107ee10381fb10be239442944f190c2084c3cf44d182ce059438841ff832213440ff8489070e0ea41d3840b06ba10a2268c1a1033e1d740cf81a103fe0e1c0c883a706ba1d943b082ef07a507fe0cf81ff09f6064c0c883a9066201ec23484ab05c220e41e9883705c620d225ac34d118d065e0cb8195034a1ce208cc173069a0462245c20b1011109602d8078868301f4212430186820c020fec09d0195029649f80a483a707f40e98788890f040c0e44045808e011409044838696243223ec16d0a3507e644881f905ea146a238c35711ed112600d80bc860b0c1422487cf05de1ef2224c2e305ca1f12182c4490fa90ac615882af07160c1205bc121066a02da232c2410b9d0efe390871505861b6a077c3bf01dd116e23884451259103619c83ea8807006c0c7433186760cc41d34015801600521fdc5950b0d0446280848b09fe12fc08840ef86b600e417480ee87b724fc0f5426b81e2105448082df04d50e6646c82b3071610aa0e9c1d310110dee02e89548027004c23e410d802604321a2c01311c10d0e0098398809b004c02643418026103219ac0130a190c3e00984b4860f004c28142cf80260d020e3c013038d0a4600988d684df004c3b7422d80261dfa017c013005d01f6009807c8193004c06440238026008a0f0c0130689020e04b82af0906020a048c3430121050601c829080df0d6c03741038026004447940b982da0b3a048c3f303c101fe0b6822c80430384081401d823e072200cc40106220a942794011826a008400c801d026204cc0088549038210e41d6843700fe04741ed826f060e02e404884ed0aa614f428a85570a7215540a08559064e0a0c20180dd024e110426840918262007404840b9826200740488549026204cc0e0811d086e02e2183c335026204cc2a48437038204741a18465026a09bc1bd80b881b30a9406c40b986860084098830705c202e40a981790a56149c29485170a3e02ac187437b886e04c4276815302f214ac29385290a5e1494291852d06160fbc1bd41978e76065c3f041ff832606843a641d383fe1fb20c0c13502661e420b0c01302c103461f880c308b6121c27880d103020fec05381d28a8b017c27e4543823a041a29dc2790c4114c632685310aed14862a6859a8a330d5c14b411185a60bdc08882fa8a271b743ac450b90ee0ba444244e9886a10a2249c8a30eda0af444c437b850611041bd446790fe220443d82b511150dee1d7837a873b1dac3bd82e90f01093612682530c3d0dde15c888281b70d6c06d42d9864a0c8c16c429386b60a4a184c377056e0e72148c35b02750a3e1ab82e9125107f60fe8466848b08c40a740d989d2142c06c40fb85d622e200fc88711120b8c43c40138a86144c2a2801f00260a3c148851901f6091429080770612152c20483008613144c034828f054a0c4c3ba42458b62124a07dc5430a8a153c2a88245087e0e542e685430a26007c009828f0522148403b831d00d203ec3bb853b054a0c222e6c54f072a151414785b10a960a9418888b28a33049c28c43098612152a2e2c11b020d16e645b82eb0fa116c607388d48b2703840598106879f0f3c16d41f98f6e201c109889083ef07dc107846683ef07dc3ca81f90f0907de0fb82110fe111f61ae847c8adf0ec42f6438387020e0c21d456984a2173a2b2c35b1251151e2a3861c8a9b16240e8855a8a8f15b40e885ce8a6f0f8c4914535830e06c223ec76f068a0e1c0e24091812211f228ec5730a3a175a23ec09703850d561aa847d10260d2440845338bc619640e8857e8a6307442ed427f84fe18da026c33b009914760e8864087bb0f740dd451b86b6245a244c387035e2562124c2490c1d12161ca8612809b062c3bf4027804e01320fec1fd041e084c3cd446788ce07ec106885488cf1ee40fa879c881f223417a887680a705b402943b18bca07442c0433f8b5e0f7c2da433d879a07aa0efc331074505860b081de851b051412d4289850a030c233427387e608ec11e81dd04b50756207828c82d309cc0ea41418a3a146c011413f82820482037c34d02d100c6018813f051201ba199c33f066a0e8a122c33d06660e8a114c2790c59))) (q (q (ReplayFast.packedGroup 6 0x240018179035e07040e1811f04b2096c139843902f2096411e821703b623a40d185308007067c0ef803100120ccc02683a3068e096c0d88189012e061c012872d00420b8402980f303da0644001853080a7085c05a834508720964124823c804b054c258851d004a14c429983d70add00c60048178804b0ddc43e401f833e248a004c00906ba007c0cf825904620fd2004c01f04b2096c0ab800909de06c2004c01f04b607b412c81570296067c0c881af030e009423f8053012e002420782e9062e0c641d885c8803f051400f8256804b06bc0df8030803f067c49181ed029205140a38151033e0ccc0c8801f036213ec0ef84ef07ee088c1c181fd014a0e8c02d8347004a01cc19a895c804b0b7c498807707b607ac012825d016203d418a844881eb03d418a880f107a225c25088a681eb159414b848f09b205d407b80f50b8d03de3f281851031007e0a381af030e06fc00f81ed032200c4029c26d04d2134413a8582803f06bc0a2814702a2007c111803d0349007e0c48187035e07b4199819103be23b409c893d00130bb414e8009026e11d426f80f710e6007c385845d00a503de0fb8199078e03dc04583ed0ac10026004814108ea137c126840305de0dda126c33f03ef02e4131413983620934010818904ed02c60fb878b0f2e1eec058813883ef159414b878307ce1e320cfc19f03ee096a0b0c16109f107de008839f0742067c12c819503ee08bc26741f784b20044086814d09a9067e0088179028a052412b810d09a902e638c808b073900c627f810a800707dc0cf846b011602e4001803084eb09d422e808b02be1cea27fc0b3016a0b3a279c41f04b5069609981bd028e06240d244f180e201cc01144ef80da0992086c42307c60432132c93107f902e6132846b017207da224c44904d113ae05684b1076207441f644db85de1eb21b4c7b905e221f219fc2c3067909fe1b4827f067d0da61b4833e849b008412643e18c2616dc138862c867b0f1c15a877307c21de204ec09d0679112644287b305d621da060c0c11281006e16d88e9003603aa086c36702190dde1bb8764801b003422444d580220e8403e8428899f00441d084ce89070044214843509051346328831d0b75133e2148483886e01721e7c409079d0f1e3ae877107c21da21acc06f06b20d3c45542ed878e0bb4241440f85d2103c0cc42e98e320f1c0b682e884d309a4401856510ed12d625a831b063217a225ac5ab062e169223fc1df11d9103e23f840f02da120e26a881488ff057c176440f913e0b9445543c790520f1c40742e9917e228c17488b68807142c446419983321c5c172871e877b0af41618874871b103c3d940a5842e02940d142ed85de0b8c41140a5814a2422132c3bd11de1f3417487c083430e3413284030679067e0cf81a105da1dc2228c4510b6d11961ee84fc88bb1c2c045875c80eb003c03a41198232161a0f2c43d03c90c562dd864b062a19421cdc39b0ac5073e0e7838887f7004c2e5437986f21b5a1f3c47f03090b1e1f382c705860b1443642c78eb60b043ac41f383e61d7443d82c710ed0e1e22e83fb05820e1a22ec86710da0ad443543f989de0fe222cc07300e20c1a1fdc8650576218a1f3c86710ca0b1c3aa42538bb61664129864e87370e6c2ad438984422484112406d816600ba035c3fb0b3d019e033806d00d6157a033c5c300ce160a11bc195046d00de01680370dbd0c1627887f283d302740f442798b7e18d413c865c825b04b43a782bd107908be29b822e84db16ec32882790c6108be1ae826f07ce0e7c0d341f784da11620e9c1f703a5069e21181a683070b4c0c141a5813a008a05bc131045e02da0d1c1a3060a0bcc0d242b38dba144c22e82b50ead028600981670ac90276050809d0241064e0c982b282c7004c0b1800883270e240c94245848a16242b485e288bb1b743aa43f587060e8a19dc18b06750eae2f083ab0cb10fce08e81c4810b021416741a986ba06a21efc32d0a210cee0a681e083bf0cec0ef41f983f20f7c40782bd0e790f7e15a82b90e8907e63a0880b05862062088c30d0221060e09183de830307e40c14161830205821a2c54906890d0e0088342809b0cbc02641c78022071a116c01104590f4601c88fa849f0f4412743df818a11721e6c6430c8a0f5c31d439b84a615fa1c5c20d041e1eaa11ac4d10dda05cc40240c984720e6c06441cb839604c411a41a585ce0694450430787360c1a1c3c2b710d10de637f82c50e0d0dce04b81b086d314ec308427f87be09fa0d1c8bb0346227418242a182ca2092148c2a10c090a1e2f781838306181a140c01100f9018603082ae84fb09e42fa427b816609de05a802284eb1bb40af870a84d3200c387816d1111066e0d5819b0ea1099e0fc85ae827f0cd409f424f84ce02840f5419d90721d840ce880281df1d743b2875f01de1cea00dc01b1279093611184eb03d509161268245049e1672122c61f04a61642120c241048909260648258843308642da82770b81091623282490c3d086614082750c6d07fe140862083f70f141e6822283f309ec13e85c0839f0f4411041978b2e065c31541cb832a08e20d4c383074d069e0ca843a829f0d9c0a741a585e20c120d1c30505ea22ea0d0c2eb05ea1df204fc09f11d1067e399873705d21cd20cbc24b0c49) (ReplayFast.packedGroup 6 0x71a07cc4410c8103be24685b70c7602ac1ea864302461904220891f0c7903961f0801f044a11940dd40e382fe05bc2eb40e1802e007a06fc2290b6d034617a847081730d3c22d8034816b1844230861a813b1164428823a812b0f941f181c68053086c4a24023837a06ca00ac0150052004404e88c5004602d4083842d0856141c024811d01ca02e41f2809500f902e600a842b080a00a408380e5023a012428385c512b602e411c828d027903262b6858b0ab502e612b8243070d027600a83cf0855008e00a8011013a032420880290a3a02e4085810700922564070807300460d12064c337065e1c9c1a040b9802a00a4083804907e502760088015005210b41f284b7020e10ac283804900fa047404ac36b029a052404e8259043d017627180f90f7e0aec3dd40158052042c00b81430662041c0728489023a00fc00a80ef017206a410f8233039100a602e8029070a1b4c27d8108805310b401488db120900a602e88c50052231402e81090a0e038c0c94085884e0a6202ec085002e02140688071020200ec02e8095009210b42158507021a0f1420589490192037c022894e81bf05ec0aa8241070e175a068c0850376005c042405d810a005c04281bb010a00440368017009210b4215850707ca017204ac095043a000c216409581a2042401d8003017a02540d9825b037a05e2068c101000606ea042c0d10236053c042810881a3053c08280b902a2053c0068157020a1c9c0c784ab01a20afc0688157047e029c08480df01aa163c2fb860d0ad6182430582830646049c0408128820b04140a8415781a2215a0a7c14f02a305fc0e641438872050c0d48048829f0874082c03f085902d646f8061020900f605a803c827b143c09e414b854a139208ac3ef07fe0b4c47f84bd097e130c236811505f504f60f4823c826f09f4303412d91460ee4452410d865a1032075c40901d5022e1608292804b009404540f985820adc3e340b986ba02e200dc01b018103be1ef83f7035100fe00a835d007e005c05c403f80fe005410e80b704aa0f8c211835d002203bc19b838100220d7401f40ef83c20d9c0bc408588d20212010c1810041034601d8424818f0ac418140b986620faa01fc1fb07ee00fa05bc017039902be22d813a81170a843954017800605fc03f8003002a0e7c1ae8011002e08bc0d3824507d60f241e58237039606fc06381b10116021601d80bc802f005403f801106ba108c0018247010a0fac19c83c901820c041e58017029e056c29885470a3a02bc18585de815f21743fa81f5109d005e1f583cb0792091c0058017017a022e29885470a42174c1d281f5015e1e62042c39f06ba01641f18343045a13840d782b30a3901fe491801480f323741b9406f8dc21ed40b6878880cf03e44a481ee80bf078c07c405982620432026c24b01a100a602f8398803b07740ca823b04de0072010c28704ce07fc143401f88a217ea00ac021039a008400f807b075200a4037837f1282054400a81ed082e0cc40bf808d11e210a410b840b1296004c1e982ed053a04f4237847509b2137c2fd82ed009a0164249812d112601fc1df405985860ae405c84031086159a026c2ed010a0e7200fc011005200540698179061e051c00f4029804207340108059002a09541d4815103da0f7c008842900fa0d1c11183a906fe0cc416d84171282050c21481a30816093c0d088f5020e11a401485ff00ce013422880ee80b3089400ac059002a02ea02cc021039a008407f81d301f207c40bc4015804203fc04581370076008419883a906f614244a481ef007611a403c80590286005412b80b7090d04de01081cd0116008409b81d301fd04de2348331083e079a045c021039a0084045813701fd05060bf841f04ad04de1d484e910a207bc12b81450479022e010810b039a008404540ff802617ba045c331083e1132026c1f9027a11d426f804d010a06ac1de4085867a03ba026c19b03390086001808b026e0134010808b0a6a0e240e7842903bd00860458137004201360d78073044a02cc036804c804304dc0458225036202d40108141031203fc0424141836206fc04240ff88720c1a045c003028203fc04581df026e07bc4a48099089a061c0d88463005e10d422c40ff828203e607c813901fe122c3c440ff840a080c3ca40f9860a0e2c3fd82110f0d022e001813701f20e84045848309aa13a407f814903c6151a045c1370286042c0d78073011505060bf8546827f0f5c2994139840e080410487b8804706240114137827e04dc0018245027104de09b813f0006077c11288ed044a057401d8221032205bc0d88141030e12c43f9885910c20a3c42d414184a6091c25a81d90962100a09fc00302fd04de09f8003026e08941d0839f0022065404684fd06de06c419d84ce826f000c09f80bb0282052c0bb8136829704fc00181770a8d05060018177048904fe09f8003044a088404c88f5085104fe00182430272000c0be814909a904e605d8547026f14842988533015e0a6a07fc4d5029a133a045c95f038a150c03b407f811601fa07bc3b10cb500c60a3803081eb051c16740b185e6136a037c35900de20541a58810814b030c07f4053864e251a026c103038100c60df82ce8047051c011402582e6059c377401f816a04fa004c32701020a0c23d4003803e)) (q (ReplayFast.packedGroup 6 0x241c014402d80021a3c35f80f90d7a0bc423e820d0d51001600086bd00021a9435f80f90d1e00b434382f1000900b6013891b00021afc34780298d760b8c0504001800200a4359869306b602bc3354029805219a406b84a30896127c253802d0d72110c26b81710d6d00b601383c90086038434f812b00ae1a74358813111b208ac17f8366805300b401481ed0072024c2518479006500e6016866f02ca1a5a019c0db0d2d00a6014802707920faa016c029004e0f241f581ed044e128c23c8027006600b4332821d12a2199a019c1ed044e128c23c84ad0006010c34a82c1056a1a6427d8690805b198c01982f10cd900a61a380290126110c24784c505561992014c029004e0d7436782c10d9500a6013835d065e010c014802d11ba1b22016c2b50d9900a616082270886135c24784a308f2114c1b0802706ba10c40878117085e1a5401c83d101ba12b41ba816d03ae013a000c001005a00a4342402d8082023c25c849d000200b2020c00100521a1417386b480530004014808509721274016c0d70cd100a605386a10132010c0138685007602f410d86a08003000417182eb01a219b401680d70082128c221845308f2135c36580290d0605b42408943023500a60218027007600a435140018002123c221809280030c8c19280cd05ae0b540008329052d010e0608327064a197c028804305720b0c36240d1810a033625c849d01250306060800300a2010c16282c30d99014602186af0d6e089c24f84a700a21ac422184d706c219a406089130d710306013835d070a005c1d3405180a20af435a4093844e035c33740438cee000c0218681058219f2042c3c301260b62021c027008619d448d8003010a19ec060802706ba115a042c2b50cf9010e33f867d0cf219dc178803381ea2332013c02701ca038c07c8043010a19dc35c86b505e60b9434286b30d1a00cc23785048067110c24d80330d620aec1534033813600ec1b18545005e1abc019869c810b010c07c80e501c60bbc3668695010a11bc22180d70d7902161a886aa808703e407280e3019a00b407480d1026a010c04280ef0d920ad409940ef80760394071832306c615140c880f30d5a106c107832101de1b62021c0cd01f200b407480d1026a00ec07280e30d9a010c362836303221aac107816a8267038c1ab8299092a132c0728323010a0c7c20d86ac81a3033407c802d01c60344099413581ca038c34a80850d3104ce07280e30d12021434540cd804e039407183230cee1ae435a841902661ac409a846f098e0c84079854500f603343424135888603e406b86ae82670aec273408586ae0212068c0d1026a04cc16086bc826b039436040d181ae232c068413381c60d5c14c849509960aa435e40f981ca19a406e800281d3038c1ab802701ca1a0433e80858582021415440dd8cda0b0433840cd83220a2c3464043819a12940744033864e0c94021402781ca00cc35c86af0d6e009c33440338266038c01980e501ba1b0407c82ef0d99037601982c501ba123c24a84430996089c27a86bc826700cc07286bf0d9e19bc06e88cb01ad03e628c80f59196089a077c479099903860d780e081c719cc36186d10d36089c25184790026120206ec3531271035e1938325071d033615b82a68187004c0b2813a815f004c01c8327064a0594020813b019a0a7a054c3b9015d029621b849909d9022600a83e8810f1574099856c80ff0afc001407d887e23f202ac8dd00b9014e283836b00f9007e10c801e809b24fc46d872d003f04dc2d64003802617ec32180e3047e014c322843d009a007c28e8641000615cc02a862507e20ecc31681690c2606ec2cb8073024e03d4059845f0c760f3431f8261014a0c8c06e84f701120a2202ac04d00a619142a0853f0a3a051406986390386165c30983af030e18b41418054809b190c00f857300a6191421b84210c5a10041418639064e03bc1d6807f0c4a0fc40b4846d0c26165c093804c80ff014c28e801f0ae610dc210862d050618e41d686450a8214fc06985970c26015602a863c80a7005400fc0530b6e021c3098161003e03e40dd83dd09fa04d403740538ae6042c05485b70c4a19042cb80c3050a03bc322864307e201fc1d9862d01ae10040298638826b04d42db40a9883e1472043c08701c6000c1d940878c5a165c09f85730c720c9c0548271010e031431e413f847e038a09ec3e307ca078209ac1350b2d03d607a8344826b02ac31d40a58c86065c052862480df1eb4370878900261ed403781350f6e120448a87ae826b1eb401f81350f3e058c3c44135826a1eb43d982b509f61ec209ac7310f5a0b0c3d940d986260362085c10b0782161a099c2710ae1047626e811c825701041b28159025504a603580ab04d901f60f0807d070610aa091c531027e03da03bc07707ba01ea08ec3530611046e1a6892c803b04d400e411982321632086c1330675042e09181250ab50416279825681f3000c07140ef8c8210fc32240e5802e038601f8150815f00e41a7801302ce02ba04fc3c9013d037e06f835f0b41037e054844e803f165c321801f01c208fc2db80df0c8a236c31d863f0c7a0fbc0c1401f81c203942db864307aa18ec07c825f0c4a03bc0a2801f07c203942db864307aa037c322863b01f2097c31280ef07c60f94283823b023e) (ReplayFast.packedGroup 6 0xe50002004c00780e50022000c15f81f3012e01341568061055e0cdc1978109003d00060088013000e0394002802100120fa4499859311ba24ac000808700060c5c02a80a106aa009401a4001843a0002004c0e5001200bc000c17f000100262a1845f05ba068a002c01101ca001c132807b0366061c00481a3000a0b7c111827e801301ec03b81b3031601e40c3893104ca042c00983e91256021c001803908ce01540bf8179083e002c035800d008e098c13c81bd02420edc1dd80d50b8216d426480090b65003630181870159001e00880e50006003403d80070366025c233400d87a614c40bc80310281001e03d83b304d90006001800700220004006857d0cb6191c32b859b06220a9402580830e4100360038011000214cc07b81d106e215d4089857a800f001c0088001007a042c006844103a20114091802b0a4214c41cd8454801b042c32683ab0b3616f432d81e50ca5001e0e6801101ca0004003826b002e00a400d801907d2003401b80c9002a012c019400d9232003402b801900e6019c048805e8037039c396845f00e202640634017848a0274123400781ce117c0038108800314cc1fd80110bca009c00b80010bbe013c00d40018bb6162400885e50a6617841eb80010bb9006e00c825b048a0f64044886e802f00442f283fb0bc2158c2d185d700fa17544b085df07fe014c2ec401580821fe40168870802300ec02c803b002e008c00a842d0856101c00d83e5002200fc021893104ca087c47a814d0039010e01f81b9007500fe216801b07ca10ac2838049004600ec00a806300fe0624202893109fa087c47a810d1191006e021803b002a006a011c03f085a010c01d81bb0046096a021c03b02fe00fc21681bb0046041201dc03b0856236c00a807b059a01fa01dc01500f600fc0e6803b014500f601e86350cb215fc32180430b7e01f432e80510c52016600b88da80a3010c2df864f00a201bc055859c80a316fc321864f063215fc034808d09fa1d82021c659002a027c32e86430c9e0c5c17e804f01ca010a027c0e70212164c22f807300da02941a2404387d20cac460403d81e2105406782fc8077004c14880d306f900e602184eb009e14c404985208063051c01d4021802a194400a859f0b02049c32d80f70042039432e865508820e4c00c8593036605e401e8030803700e400d40338066167a027c5a3008b16f40e8855c808304e4042882e8077164c058402f800e00ec03b402d842600da014c6ff005203943834029805a1c0c37580a7035a011402786eb014e06b401d870305820b8c01487010082026c01780bf02bd013e00986eb0dfe00dc38182f1008b05bc04540298dfe0114020870305e20b8c01b87010076013c1e4808f120e016c01440458dfe1c24177870280831c140a9817d121d00b61c88379000500a603a8045015d000621e83ef00a20004088841d09760ed41fc40198c2e00a42d780e50c3a006431083e906360cac24288c08033039446d80188053186400a86210082186c135861108020a0c30e843f0b22031430a83af005a0b4402c802905ed00b630e80150c4210fc0738615075e15b418182a309ca12cc016805987de187a020c2f90033184c2b6861d0c36039430a814b095e130c02c805d0c42004c00c85ef0c2201040db405d8ada186c30e86130c2a052c25784c3054a039400a85af062602d41d980fe80b315b430d861d0c2618540a584af098612a415280e500ca016431080150b5e01ec18983b3016901661ca83110591014e04080d8807b01cc01e404781e604a200ec01d0151000621e800080670e542cd4005800a0e3200dc235003500ae2bc81d10ca5006e00b85e100b20ee40538095100e00ac23b8497100e21ec262801b1115008e1f183e5006600fc00a8023072e0f8c1f28053008e10ec140814d04b1008e00a807b004605e2029c04900a500d610a805d006a02e42398895115a04744574011802204f200fc011003d02c600884f080a7004402940af802209ea054c011046d029e02c86ed01ca1c4c38580a90e190276073809d11c6041a04ec109020e164c017809c812b0d3c1a4880680b321e400180590582222202cc0e5111d008e04a80590045028e02b8002814304b41dc80fa813f03f432e405780ae0b1a04cc91b05be0882049c0ab00dd019e0f6806680fb0494034807c804f000c00dc01b002a14c418b80f68037006c25a85a7063a17aa00dc01b0632176a00dc5a7061616a4013840911b60dfc1f1801b01d5009e2c285e30b42037c05d825104b600da003c105002200ec003807100da05e41248026805700ac0614001861a0002047c11f013d021e04387d10f820b8c3e64087888e0bc42dc407d872a01f2042c20b04121e4a007c1b5012e01fa005c00f001609540654027820202cc013407581460db2014c4c1005101ae08c83b300d500de3d080370f52015e0bf80b6806f00dc36f87a700ae124422281710f45015e1a982950f420b043d240218026181a00fc01f004203b40ea81e1031a104a028c0c5025d013e03a83fc8073010c01c82cb03a2021a021c3b3039901060c380fe8073173c2d182710ba900ce008826e8003000408a402d800210ca014c00109a5009e0818120800b02c41b4400180021abc000868f0d7e010c0138005005a1a1c01d821d0d7a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12900 : (runProg 6 (evenMask 217) (s12900,get4 s12900 0) p12900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s12900 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7240 u82 82) u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1299,(R u63 Z3128 63),(R (R (R Z5367 u32 32) u96 96) u107 107)⟩,⟨⟨(R u15 Z309 15),(R Z7710 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1520,Z3561,Z6095⟩,⟨Z702,(R (R Z2342 u110 110) u111 111),Z3878,(R Z6823 u68 68)⟩,⟨(R Z1044 u23 23),(R u113 Z2727 113),(R (R (R Z4858 u32 32) u72 72) u96 96),(R Z7033 u110 110)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7279 u82 82) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1336 u82 82) u94 94),Z3203,(R (R Z5541 u32 32) u96 96)⟩,⟨⟨(R u65 Z449 65),(R Z7758 u98 98),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1791,Z3649,(R Z6411 u98 98)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z2371 u48 48),(R (R Z4148 u32 32) u96 96),(R (R Z6859 u68 68) u110 110)⟩,⟨(R u24 Z1088 24),Z2797,Z5059,(R Z7108 u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7451 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1396,(R u63 Z3269 63),(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z7851 u110 110),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1941,Z3722,(R Z6595 u99 99)⟩,⟨Z917,(R u113 Z2537 113),(R (R (R Z4519 u32 32) u96 96) u102 102),(R Z6909 u82 82)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R u49 Z2930 49),(R (R Z5147 u32 32) u96 96),(R (R Z7134 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7642 u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1466,Z3451,(R (R Z5851 u106 106) u120 120)⟩,⟨(R u79 Z645 79),(R Z2134 u106 106),Z3826,(R (R Z6737 u68 68) u94 94)⟩,⟨Z980,(R u49 Z2597 49),(R Z4767 u72 72),(R (R Z6988 u94 94) u110 110)⟩,⟨Z1277,Z2990,(R (R (R Z5265 u32 32) u96 96) u120 120),(R (R Z7191 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7247 u82 82) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1303,(R u127 Z3153 127),(R (R Z5382 u102 102) u103 103)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z7727 u94 94) u110 110) u116 116),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u49 (R u1 Z1675 1) 49),Z3589,(R Z6155 u110 110)⟩,⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R Z2347 u111 111),Z3882,(R Z6828 u68 68)⟩,⟨(R u87 Z1052 87),(R u113 Z2738 113),(R (R (R Z4926 u32 32) u76 76) u96 96),(R (R Z7042 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7289 u82 82) u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1364,(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨⟨Z471,(R (R Z7766 u98 98) u116 116),Z471,Z471⟩,Z1893,Z3672,(R (R Z6499 u94 94) u99 99)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2511 49),(R Z4230 u107 107),(R Z6873 u68 68)⟩,⟨(R u24 Z1092 24),(R (R Z2803 u102 102) u120 120),Z5068,Z7116⟩⟩,⟨⟨⟨Z146,(R Z7484 u110 110),Z146,Z146⟩,Z1403,Z3325,(R (R (R Z5731 u32 32) u96 96) u103 103)⟩,⟨(R u79 Z555 79),(R Z1948 u40 40),Z3745,Z6623⟩,⟨(R u87 Z950 87),(R u49 Z2542 49),(R (R (R Z4532 u32 32) u96 96) u107 107),(R Z6915 u82 82)⟩,⟨(R (R u87 Z1181 87) u95 95),(R u113 Z2946 113),(R Z5191 u120 120),Z7150⟩⟩,⟨⟨⟨Z262,(R Z7663 u110 110),Z262,Z262⟩,(R (R Z1495 u94 94) u95 95),Z3463,(R (R Z5991 u68 68) u98 98)⟩,⟨(R u79 Z656 79),Z2144,Z3847,(R (R Z6748 u68 68) u82 82)⟩,⟨Z984,(R u113 Z2635 113),(R (R (R Z4788 u32 32) u72 72) u96 96),(R Z6995 u98 98)⟩,⟨Z1286,(R (R Z3014 u106 106) u124 124),(R Z5284 u102 102),(R Z7201 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1307,(R u127 Z3164 127),(R (R Z5521 u32 32) u96 96)⟩,⟨⟨(R u1 Z423 1),(R Z7732 u94 94),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3633,(R Z6203 u82 82)⟩,⟨(R u15 Z731 15),Z2356,(R (R (R Z4006 u32 32) u72 72) u96 96),(R (R (R Z6836 u68 68) u94 94) u116 116)⟩,⟨Z1076,Z2753,(R (R (R Z4968 u32 32) u76 76) u96 96),(R (R Z7049 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7340 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1376,(R u63 Z3242 63),(R (R (R Z5656 u32 32) u96 96) u106 106)⟩,⟨⟨Z483,(R Z7804 u110 110),Z483,Z483⟩,(R (R Z1920 u102 102) u103 103),Z3683,(R Z6539 u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2527 113),(R (R Z4269 u32 32) u96 96),(R Z6890 u94 94)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R u127 (R u87 Z2847 87) 127),(R Z5112 u120 120),(R Z7120 u94 94)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7577,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1410,Z3357,(R (R (R Z5737 u32 32) u96 96) u106 106)⟩,⟨(R Z588 u44 44),Z2083,Z3763,(R Z6707 u116 116)⟩,⟨Z970,(R u49 Z2546 49),(R (R Z4552 u32 32) u96 96),(R Z6942 u110 110)⟩,⟨(R u24 Z1201 24),(R u113 Z2956 113),(R Z5228 u106 106),(R (R Z7167 u110 110) u116 116)⟩⟩,⟨⟨⟨Z281,Z7687,Z281,Z281⟩,Z1506,Z3489,(R Z6023 u68 68)⟩,⟨(R u79 Z660 79),Z2154,Z3860,(R (R (R Z6761 u68 68) u82 82) u116 116)⟩,⟨(R u24 Z988 24),Z2665,(R (R (R Z4838 u32 32) u72 72) u96 96),(R Z7000 u98 98)⟩,⟨Z1290,(R u63 Z3025 63),Z5340,(R Z7226 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7268 u82 82) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1318,Z3194,(R (R (R Z5536 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z7745 u98 98) u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1737,Z3641,(R Z6227 u82 82)⟩,⟨(R u15 Z741 15),Z2366,(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R (R Z6844 u68 68) u98 98) u110 110)⟩,⟨(R u24 Z1080 24),Z2769,(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),Z7095⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7440 u94 94) u110 110),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1390 u95 95),(R u127 Z3257 127),(R (R (R (R Z5717 u32 32) u96 96) u102 102) u103 103)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z7838 u110 110),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1931,Z3699,(R Z6563 u98 98)⟩,⟨Z886,(R u113 Z2531 113),(R Z4434 u102 102),(R Z6902 u82 82)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u24 Z2872 24),(R (R (R Z5140 u32 32) u96 96) u103 103),(R Z7127 u94 94)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7633 u94 94) u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),Z3432,(R (R (R (R Z5750 u32 32) u96 96) u120 120) u124 124)⟩,⟨(R u15 Z622 15),Z2109,Z3794,(R (R Z6721 u68 68) u98 98)⟩,⟨(R u24 Z976 24),(R u49 Z2550 49),(R (R Z4614 u102 102) u124 124),(R Z6978 u110 110)⟩,⟨Z1262,Z2978,(R (R (R Z5260 u32 32) u96 96) u103 103),Z7172⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z7694 u94 94) u98 98) u116 116),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1510,Z3496,(R Z6067 u99 99)⟩,⟨Z692,Z2295,Z3866,(R Z6777 u68 68)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R u49 Z2707 49),(R (R (R (R Z4853 u32 32) u72 72) u96 96) u107 107),Z7015⟩,⟨Z1295,(R Z3092 u44 44),(R Z5361 u124 124),(R Z7236 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1300,(R u63 Z3140 63),(R (R (R Z5370 u32 32) u96 96) u120 120)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z7711 u94 94),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,(R u63 (R u15 Z1569 15) 63),Z3569,(R Z6103 u82 82)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z2343 u110 110) u111 111),Z3879,(R (R Z6825 u68 68) u110 110)⟩,⟨(R Z1046 u23 23),(R u113 Z2731 113),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z7038 u82 82)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7282 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1339 u82 82) u94 94),Z3208,(R (R Z5569 u106 106) u120 120)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7763 u98 98) u110 110) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1871,Z3651,(R Z6435 u110 110)⟩,⟨(R u15 Z759 15),(R u63 (R u15 Z2417 15) 63),Z4206,(R (R Z6860 u68 68) u116 116)⟩,⟨(R u24 Z1089 24),(R (R Z2800 u102 102) u120 120),(R (R Z5062 u32 32) u96 96),(R Z7109 u99 99)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7464 u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1397,Z3318,(R (R (R (R Z5723 u32 32) u96 96) u102 102) u124 124)⟩,⟨(R u15 Z518 15),Z1942,Z3735,(R Z6599 u99 99)⟩,⟨(R Z940 u23 23),(R u113 Z2538 113),(R (R (R Z4520 u32 32) u96 96) u102 102),(R Z6911 u82 82)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R u49 Z2932 49),(R (R Z5158 u102 102) u106 106),(R Z7135 u98 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7644 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1470,Z3454,(R Z5959 u68 68)⟩,⟨(R u79 Z646 79),Z2141,Z3828,(R (R Z6738 u68 68) u98 98)⟩,⟨(R u24 Z981 24),(R u49 Z2598 49),(R (R (R Z4773 u32 32) u72 72) u96 96),(R Z6990 u94 94)⟩,⟨Z1282,Z2998,(R (R (R Z5266 u32 32) u96 96) u124 124),(R Z7194 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7249 u82 82) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1304,(R u127 Z3154 127),(R (R Z5384 u102 102) u107 107)⟩,⟨⟨(R u24 Z365 24),(R (R Z7728 u94 94) u110 110),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u49 (R u1 Z1678 1) 49),Z3613,Z6163⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z2353,Z3883,(R (R (R Z6829 u68 68) u94 94) u98 98)⟩,⟨(R u87 Z1053 87),(R u113 Z2743 113),(R Z4940 u76 76),(R (R Z7043 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7290 u82 82) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1366,(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R Z5623 u102 102) u124 124)⟩,⟨⟨Z472,(R (R Z7767 u98 98) u116 116),Z472,Z472⟩,Z1897,Z3677,(R (R Z6519 u94 94) u110 110)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2524 49),Z4234,(R (R (R Z6878 u68 68) u110 110) u116 116)⟩,⟨Z1093,(R (R Z2805 u102 102) u120 120),Z5072,Z7117⟩⟩,⟨⟨⟨Z158,(R Z7486 u116 116),Z158,Z158⟩,Z1404,Z3328,(R (R (R Z5733 u32 32) u96 96) u106 106)⟩,⟨(R (R Z562 u76 76) u107 107),(R Z1950 u40 40),Z3746,(R (R Z6691 u110 110) u116 116)⟩,⟨(R u87 Z960 87),(R u49 Z2543 49),(R (R Z4536 u32 32) u96 96),(R Z6916 u82 82)⟩,⟨(R u24 Z1194 24),(R u113 Z2947 113),(R (R Z5197 u32 32) u96 96),(R Z7159 u110 110)⟩⟩,⟨⟨⟨Z263,Z7665,Z263,Z263⟩,(R (R Z1496 u94 94) u95 95),Z3465,(R Z6007 u68 68)⟩,⟨(R u79 Z657 79),Z2145,Z3848,(R (R Z6752 u68 68) u82 82)⟩,⟨Z985,(R (R Z2645 u99 99) u116 116),(R (R Z4790 u72 72) u102 102),(R (R Z6997 u98 98) u110 110)⟩,⟨Z1287,(R (R Z3015 u106 106) u124 124),(R Z5297 u106 106),(R Z7215 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7255 u82 82) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1308,(R u127 Z3165 127),(R (R (R Z5533 u32 32) u96 96) u102 102)⟩,⟨⟨(R u1 Z426 1),(R (R Z7733 u98 98) u99 99),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1733 u36 36),Z3635,(R Z6211 u82 82)⟩,⟨(R u15 Z732 15),Z2357,(R (R (R Z4008 u32 32) u72 72) u96 96),(R (R Z6837 u68 68) u94 94)⟩,⟨(R u24 Z1077 24),Z2765,(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z7051 u82 82)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7351 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1382,(R u63 Z3247 63),(R (R (R Z5660 u32 32) u96 96) u120 120)⟩,⟨⟨Z491,(R Z7813 u110 110),Z491,Z491⟩,(R Z1922 u102 102),Z3684,(R Z6547 u98 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2528 113),(R (R Z4270 u32 32) u96 96),(R Z6891 u98 98)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R u127 (R u87 Z2850 87) 127),(R (R Z5116 u32 32) u96 96),(R (R Z7124 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7586 u94 94),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1414,Z3359,(R (R (R (R Z5740 u32 32) u96 96) u107 107) u120 120)⟩,⟨(R Z590 u44 44),Z2084,Z3765,(R Z6713 u68 68)⟩,⟨(R u24 Z971 24),(R u49 Z2547 49),(R (R Z4590 u102 102) u103 103),Z6944⟩,⟨Z1235,(R u113 Z2958 113),(R (R Z5236 u32 32) u96 96),(R Z7168 u110 110)⟩⟩,⟨⟨⟨Z290,(R (R (R Z7688 u94 94) u98 98) u99 99),Z290,Z290⟩,Z1507,Z3491,(R Z6027 u68 68)⟩,⟨Z671,Z2155,Z3861,(R (R Z6762 u68 68) u82 82)⟩,⟨(R u24 Z989 24),(R Z2670 u36 36),(R (R (R (R Z4850 u32 32) u72 72) u96 96) u102 102),Z7010⟩,⟨Z1292,(R u127 Z3057 127),(R (R Z5341 u32 32) u96 96),(R (R Z7227 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7269 u82 82) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1324,Z3196,(R (R Z5537 u32 32) u96 96)⟩,⟨⟨(R u65 Z441 65),(R Z7746 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1782,Z3642,(R Z6231 u82 82)⟩,⟨(R u79 Z747 79),Z2367,(R (R Z4086 u76 76) u102 102),(R (R (R Z6845 u68 68) u98 98) u116 116)⟩,⟨Z1081,Z2773,(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R Z7096 u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7442 u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1392 u95 95),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z7839 u110 110),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1932,Z3716,(R Z6579 u99 99)⟩,⟨Z887,(R u113 Z2534 113),(R (R Z4472 u32 32) u96 96),(R (R Z6906 u82 82) u94 94)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R u24 Z2877 24),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z7129 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7637 u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1446 u76 76) u96 96) u124 124),Z3434,(R (R (R Z5751 u32 32) u96 96) u120 120)⟩,⟨(R u15 Z630 15),(R (R Z2130 u106 106) u107 107),Z3799,(R Z6723 u68 68)⟩,⟨(R u24 Z977 24),(R u49 Z2551 49),(R (R (R (R Z4740 u32 32) u72 72) u76 76) u96 96),Z6980⟩,⟨Z1264,Z2979,(R (R (R Z5261 u32 32) u96 96) u106 106),(R (R Z7177 u82 82) u94 94)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z7695 u94 94) u98 98),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,Z1517,Z3498,Z6071⟩,⟨Z695,Z2318,Z3868,(R (R Z6790 u68 68) u116 116)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R u49 Z2717 49),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z7023 u110 110)⟩,⟨Z1296,(R Z3094 u44 44),(R (R (R Z5364 u32 32) u96 96) u102 102),(R Z7237 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1301,(R u127 Z3151 127),(R (R (R Z5371 u32 32) u96 96) u124 124)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z7719 u94 94) u110 110),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,(R u63 (R u15 Z1572 15) 63),Z3572,(R Z6131 u98 98)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z2344 u110 110) u111 111),Z3880,(R (R Z6826 u68 68) u116 116)⟩,⟨Z1048,(R u113 Z2732 113),(R Z4904 u76 76),(R Z7040 u82 82)⟩⟩,⟨⟨⟨Z35,(R (R (R Z7287 u82 82) u110 110) u116 116),Z35,Z35⟩,(R (R Z1340 u82 82) u94 94),(R (R Z3224 u110 110) u128 128),(R (R (R Z5599 u32 32) u96 96) u102 102)⟩,⟨⟨(R u65 Z452 65),(R (R Z7764 u98 98) u110 110),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1873,Z3661,(R Z6459 u99 99)⟩,⟨(R u15 Z760 15),(R u63 (R u15 Z2420 15) 63),(R Z4222 u103 103),(R Z6861 u68 68)⟩,⟨(R u24 Z1090 24),(R Z2801 u120 120),(R Z5064 u102 102),(R Z7114 u110 110)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7465 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1398,Z3320,(R (R (R Z5724 u32 32) u96 96) u102 102)⟩,⟨(R u15 Z519 15),Z1943,Z3739,(R Z6615 u110 110)⟩,⟨(R u87 Z948 87),(R u113 Z2540 113),(R (R (R Z4524 u32 32) u96 96) u103 103),(R (R Z6913 u82 82) u110 110)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R u113 Z2940 113),(R (R Z5175 u106 106) u120 120),(R Z7136 u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z7648 u98 98) u110 110),Z247,Z247⟩,Z1491,Z3458,(R (R Z5963 u68 68) u82 82)⟩,⟨(R u79 Z647 79),Z2142,Z3830,(R Z6742 u68 68)⟩,⟨(R u24 Z982 24),(R u49 Z2610 49),(R (R Z4781 u72 72) u120 120),(R Z6991 u94 94)⟩,⟨Z1283,Z3009,(R (R Z5267 u32 32) u96 96),(R (R Z7198 u82 82) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7251 u82 82) u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1305,(R u127 Z3162 127),(R Z5385 u102 102)⟩,⟨⟨(R u1 Z411 1),(R (R Z7729 u94 94) u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3620,(R (R Z6195 u82 82) u98 98)⟩,⟨(R u15 Z726 15),Z2354,Z3884,(R (R (R Z6830 u68 68) u94 94) u99 99)⟩,⟨Z1069,(R u113 Z2744 113),(R (R (R Z4941 u32 32) u76 76) u96 96),(R Z7045 u82 82)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7291 u82 82) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1369,(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z5654 u32 32) u96 96) u102 102)⟩,⟨⟨Z473,(R (R Z7772 u99 99) u110 110),Z473,Z473⟩,(R (R Z1918 u102 102) u103 103),Z3680,(R Z6527 u94 94)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2525 113),(R Z4242 u120 120),(R (R Z6880 u68 68) u110 110)⟩,⟨Z1094,Z2806,(R (R Z5077 u32 32) u96 96),(R (R Z7118 u94 94) u98 98)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7567 u94 94),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1408,Z3351,(R (R (R (R Z5735 u32 32) u96 96) u106 106) u120 120)⟩,⟨Z579,(R Z2001 u40 40),Z3749,(R Z6695 u110 110)⟩,⟨(R u87 Z961 87),(R u49 Z2544 49),(R (R (R Z4542 u32 32) u96 96) u120 120),(R Z6935 u94 94)⟩,⟨(R u24 Z1195 24),(R u113 Z2953 113),(R Z5205 u120 120),(R Z7160 u116 116)⟩⟩,⟨⟨⟨Z267,(R Z7683 u110 110),Z267,Z267⟩,(R (R Z1497 u94 94) u95 95),Z3467,(R (R Z6015 u68 68) u110 110)⟩,⟨(R u79 Z658 79),Z2146,Z3854,(R (R (R Z6753 u68 68) u82 82) u94 94)⟩,⟨Z986,Z2652,(R (R (R Z4815 u32 32) u72 72) u96 96),(R (R Z6998 u98 98) u116 116)⟩,⟨Z1288,(R (R Z3017 u106 106) u124 124),(R Z5311 u120 120),(R (R Z7216 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7256 u82 82) u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1314,(R u127 Z3166 127),(R (R (R Z5534 u32 32) u96 96) u103 103)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7737 u98 98) u99 99) u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1735 u36 36),Z3637,(R (R Z6219 u82 82) u110 110)⟩,⟨(R u15 Z733 15),Z2358,(R (R Z4014 u72 72) u102 102),(R (R Z6840 u68 68) u98 98)⟩,⟨(R u24 Z1078 24),Z2767,(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z7052 u82 82)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7434 u94 94) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1388 u95 95),(R u127 Z3253 127),(R (R (R Z5661 u32 32) u96 96) u124 124)⟩,⟨⟨Z502,(R Z7815 u116 116),Z502,Z502⟩,Z1929,Z3686,(R (R Z6555 u98 98) u110 110)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2529 113),(R (R Z4271 u32 32) u96 96),Z6895⟩,⟨(R (R Z1125 u82 82) u88 88),Z2860,(R (R Z5127 u32 32) u96 96),(R (R Z7125 u94 94) u116 116)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7587 u94 94),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1422,Z3375,(R (R (R Z5742 u32 32) u96 96) u107 107)⟩,⟨Z618,Z2104,Z3774,(R (R Z6714 u68 68) u82 82)⟩,⟨Z972,(R u49 Z2548 49),(R Z4602 u102 102),(R Z6972 u98 98)⟩,⟨Z1236,Z2965,(R (R Z5247 u32 32) u96 96),(R Z7169 u110 110)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7689 u94 94) u98 98),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1508,Z3493,Z6031⟩,⟨Z690,Z2156,Z3863,(R Z6767 u68 68)⟩,⟨Z990,(R Z2671 u36 36),(R (R (R (R Z4851 u32 32) u72 72) u96 96) u103 103),(R Z7012 u110 110)⟩,⟨Z1293,(R u127 Z3062 127),(R (R Z5352 u32 32) u96 96),(R (R Z7234 u82 82) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7270 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1330,Z3198,(R (R (R Z5539 u32 32) u96 96) u120 120)⟩,⟨⟨(R u65 Z446 65),(R (R Z7755 u98 98) u110 110),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1786 u36 36),Z3644,(R Z6255 u98 98)⟩,⟨(R u79 Z748 79),Z2368,(R (R Z4088 u76 76) u102 102),(R (R Z6846 u68 68) u98 98)⟩,⟨Z1082,Z2776,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),Z7106⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R (R Z7449 u98 98) u110 110),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,(R Z1393 u95 95),(R u63 Z3265 63),(R (R (R (R Z5719 u32 32) u96 96) u102 102) u107 107)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z7841 u116 116),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1933,Z3718,(R (R Z6587 u99 99) u110 110)⟩,⟨Z888,(R u113 Z2535 113),(R Z4478 u102 102),(R (R Z6907 u82 82) u98 98)⟩,⟨(R u87 Z1167 87),(R Z2880 u40 40),(R (R (R Z5145 u32 32) u96 96) u120 120),(R Z7131 u98 98)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7639 u94 94) u110 110),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1447,Z3437,(R (R (R Z5752 u32 32) u96 96) u124 124)⟩,⟨(R u15 Z634 15),(R (R Z2131 u106 106) u107 107),Z3813,(R (R Z6731 u68 68) u82 82)⟩,⟨Z978,(R u113 Z2572 113),(R (R (R Z4757 u32 32) u72 72) u96 96),(R (R Z6982 u94 94) u98 98)⟩,⟨Z1265,Z2981,(R (R (R Z5262 u32 32) u96 96) u107 107),(R (R Z7185 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z7696 u94 94) u98 98),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,Z1518,Z3506,(R Z6087 u110 110)⟩,⟨Z696,Z2319,Z3875,(R Z6791 u68 68)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R u49 Z2718 49),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),Z7026⟩,⟨Z1297,(R Z3096 u44 44),(R (R (R Z5365 u32 32) u96 96) u103 103),(R (R (R Z7238 u82 82) u94 94) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7246 u82 82) u94 94),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1302,(R u127 Z3152 127),(R (R Z5372 u32 32) u96 96)⟩,⟨⟨(R u24 Z356 24),(R (R Z7720 u94 94) u116 116),(R u24 Z356 24),(R u24 Z356 24)⟩,(R u49 (R u1 Z1669 1) 49),Z3575,(R Z6135 u99 99)⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R (R Z2345 u110 110) u111 111),Z3881,(R Z6827 u68 68)⟩,⟨(R u87 Z1051 87),(R u113 Z2733 113),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z7041 u82 82)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7288 u82 82) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1363,(R (R Z3225 u94 94) u128 128),(R (R (R Z5605 u32 32) u96 96) u120 120)⟩,⟨⟨Z459,(R (R Z7765 u98 98) u110 110),Z459,Z459⟩,Z1892,Z3665,(R (R Z6495 u94 94) u98 98)⟩,⟨(R u15 Z763 15),(R u63 (R u15 Z2421 15) 63),(R Z4226 u106 106),(R (R Z6870 u68 68) u110 110)⟩,⟨(R u24 Z1091 24),(R (R Z2802 u102 102) u120 120),(R Z5066 u106 106),(R Z7115 u116 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7466,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1402,Z3321,(R (R (R (R Z5729 u32 32) u96 96) u103 103) u120 120)⟩,⟨(R u79 Z550 79),Z1944,Z3742,(R Z6619 u116 116)⟩,⟨(R u87 Z949 87),Z2541,(R (R (R Z4528 u32 32) u96 96) u106 106),(R (R Z6914 u82 82) u116 116)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R u113 Z2943 113),(R Z5177 u106 106),(R Z7148 u110 110)⟩⟩,⟨⟨⟨Z261,(R Z7650 u98 98),Z261,Z261⟩,Z1492,Z3460,(R Z5983 u68 68)⟩,⟨(R u79 Z648 79),Z2143,Z3831,(R Z6747 u68 68)⟩,⟨(R u24 Z983 24),(R u113 Z2633 113),(R Z4787 u72 72),(R Z6993 u98 98)⟩,⟨Z1285,(R (R Z3012 u106 106) u124 124),(R (R Z5282 u102 102) u120 120),(R Z7200 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1306,(R u127 Z3163 127),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R u1 Z415 1),(R (R Z7730 u94 94) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3632,(R (R Z6199 u82 82) u99 99)⟩,⟨(R u15 Z730 15),Z2355,Z3885,(R (R (R Z6835 u68 68) u94 94) u110 110)⟩,⟨Z1074,(R u113 Z2745 113),(R (R Z4943 u76 76) u102 102),(R Z7047 u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7292 u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1375,(R u63 Z3235 63),(R (R (R Z5655 u32 32) u96 96) u103 103)⟩,⟨⟨Z475,(R (R Z7792 u99 99) u110 110),Z475,Z475⟩,(R (R Z1919 u102 102) u103 103),Z3682,(R (R Z6535 u98 98) u99 99)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2526 113),(R Z4246 u124 124),(R Z6884 u82 82)⟩,⟨Z1112,(R u63 Z2814 63),(R (R Z5104 u32 32) u96 96),(R (R Z7119 u94 94) u99 99)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z7574 u110 110),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1409,Z3352,(R (R (R (R Z5736 u32 32) u96 96) u106 106) u124 124)⟩,⟨Z586,(R Z2002 u40 40),Z3756,(R Z6703 u116 116)⟩,⟨Z967,(R u49 Z2545 49),(R (R (R Z4544 u32 32) u96 96) u120 120),(R Z6936 u98 98)⟩,⟨(R u24 Z1198 24),(R u113 Z2955 113),(R (R Z5224 u32 32) u96 96),Z7162⟩⟩,⟨⟨⟨Z268,(R Z7684 u110 110),Z268,Z268⟩,(R Z1499 u95 95),Z3488,(R (R Z6019 u68 68) u116 116)⟩,⟨(R u79 Z659 79),Z2153,Z3858,(R (R (R Z6760 u68 68) u82 82) u110 110)⟩,⟨(R u24 Z987 24),Z2658,(R (R (R Z4827 u32 32) u72 72) u96 96),(R Z6999 u98 98)⟩,⟨Z1289,(R u63 Z3024 63),(R (R Z5329 u32 32) u96 96),(R Z7225 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7263 u82 82) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1317,Z3177,(R (R (R Z5535 u32 32) u96 96) u106 106)⟩,⟨⟨(R u65 Z437 65),(R (R Z7744 u98 98) u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1736 u36 36),Z3639,(R (R Z6223 u82 82) u116 116)⟩,⟨(R u15 Z737 15),Z2365,(R Z4054 u76 76),(R (R Z6842 u68 68) u98 98)⟩,⟨(R u24 Z1079 24),Z2768,(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R Z7072 u98 98)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7438 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1389 u95 95),(R u127 Z3254 127),(R (R Z5662 u32 32) u96 96)⟩,⟨⟨(R Z506 u76 76),(R (R Z7837 u110 110) u116 116),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1930,Z3688,(R (R Z6559 u98 98) u116 116)⟩,⟨Z885,(R u113 Z2530 113),(R (R Z4272 u32 32) u96 96),Z6900⟩,⟨(R (R Z1126 u88 88) u94 94),(R u24 Z2866 24),(R (R (R Z5139 u32 32) u96 96) u102 102),(R Z7126 u94 94)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7608 u110 110),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1443 u76 76) u96 96) u124 124),Z3417,(R (R (R Z5744 u32 32) u96 96) u120 120)⟩,⟨(R u15 Z621 15),Z2105,Z3793,(R Z6719 u68 68)⟩,⟨Z974,(R u49 Z2549 49),(R (R Z4610 u102 102) u120 120),Z6974⟩,⟨Z1260,Z2977,(R (R (R Z5259 u32 32) u96 96) u102 102),(R Z7171 u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z7693 u94 94) u98 98) u110 110),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1509,Z3495,(R Z6063 u98 98)⟩,⟨Z691,(R Z2212 u44 44),Z3864,(R (R Z6776 u68 68) u116 116)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R u49 Z2706 49),(R (R (R (R Z4852 u32 32) u72 72) u96 96) u106 106),Z7014⟩,⟨Z1294,(R (R Z3068 u107 107) u124 124),(R Z5354 u102 102),(R (R Z7235 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7271 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1335 u82 82) u94 94),Z3201,(R (R (R Z5540 u32 32) u96 96) u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z7756 u98 98) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1787 u36 36),Z3645,(R Z6311 u98 98)⟩,⟨(R u79 Z751 79),(R Z2369 u48 48),Z4122,(R (R Z6847 u68 68) u98 98)⟩,⟨(R u24 Z1087 24),Z2788,(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z7107 u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7450 u98 98) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1394,(R u63 Z3266 63),(R (R (R Z5720 u32 32) u96 96) u102 102)⟩,⟨⟨(R Z510 u106 106),(R (R Z7850 u110 110) u116 116),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1934,Z3719,(R (R Z6591 u99 99) u116 116)⟩,⟨Z889,(R u113 Z2536 113),(R (R (R Z4517 u32 32) u96 96) u102 102),(R (R Z6908 u82 82) u99 99)⟩,⟨(R u87 Z1168 87),(R u49 Z2920 49),(R (R (R Z5146 u32 32) u96 96) u124 124),(R (R Z7133 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7641 u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1452,Z3445,(R (R (R Z5790 u102 102) u103 103) u107 107)⟩,⟨Z643,(R (R Z2133 u106 106) u107 107),Z3823,(R Z6736 u68 68)⟩,⟨Z979,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R Z4761 u72 72) u106 106),(R Z6986 u94 94)⟩,⟨Z1268,Z2984,(R (R Z5263 u32 32) u96 96),(R Z7186 u82 82)⟩⟩,⟨⟨⟨Z300,(R (R Z7708 u94 94) u110 110),Z300,Z300⟩,Z1519,Z3517,(R Z6091 u116 116)⟩,⟨Z697,Z2338,Z3876,(R (R Z6819 u68 68) u98 98)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R u49 Z2719 49),(R (R (R (R Z4857 u32 32) u72 72) u96 96) u124 124),(R Z7032 u110 110)⟩,⟨Z1298,(R u63 Z3127 63),(R (R (R Z5366 u32 32) u96 96) u106 106),(R (R (R Z7239 u82 82) u94 94) u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12900 ok12900)
