import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 7084369465202851627036) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113813078204559) (lf 1004410478975811604) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007283) (lf 8707709972986590625834) (lf 2007283) (lf 2007283))) (node (node (lf 24740957921293) (lf 981891931620196380) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920815357025861650) (lf 963880277192015916) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 1004418178912763974) (lf 66526963769431) (lf 66526963769431)) (lf 68727329235005)) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 7379562422871689527354) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537184) (lf 891820483057057800) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249050849)) (node (node (lf 86322065875085) (lf 864774695634173976) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576645) (lf 9298239987019668127816) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 11140792358) (lf 15772246187) (lf 15772246187)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096273) (lf 13154902084) (lf 7584096273) (lf 7584096273)) (node (lf 16712130791) (lf 8707755018878469062716) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 138549404860460) (lf 5301985295) (lf 5301985295)) (node (lf 16443220117) (lf 1080981565829988396) (lf 16443220117) (lf 16443220117)) (node (lf 51133398212635) (lf 12818645080) (lf 51133398212635) (lf 51133398212635)) (lf 139104664527069)) (node (node (lf 14429642899) (lf 6715299469142098378768) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 8265123232001670463546) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 101164465455116) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 102264782405656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7896134315035445444742) (lf 138553095848026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 11946098738) (lf 7584211051) (lf 7584211051)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 138548935098396) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832787605) (lf 1826920) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 990907372917162066) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170764) (lf 1116994973108994106) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 123156980039726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 9932275720) (lf 53332555816989) (lf 53332555816989)) (lf 974959)) (node (node (lf 828750302635278484) (lf 7379562399781945344016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532543) (lf 136352327729216) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 8117396131735627300876) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 1826977) (lf 8265042148516679974936) (lf 1826977) (lf 1826977)) (node (lf 48933166948361) (lf 8855446081551400173658) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211049) (lf 115461338054716) (lf 7584211049) (lf 7584211049)) (lf 3178841))) (node (node (node (lf 1138699) (lf 963877532842246168) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 864793387331960876) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 105015709204536) (lf 65426915254343) (lf 65426915254343)) (lf 8389615707)) (node (node (lf 10182728842672787832836) (lf 14362632278) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719513) (lf 8855337975369133785142) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 828755793682972680) (lf 1826911) (lf 1826911)) (lf 1958111)) (node (node (lf 12550627467) (lf 9150512881256066826256) (lf 12550627467) (lf 12550627467)) (node (lf 17248559293) (lf 123158724870216) (lf 17248559293) (lf 17248559293)) (node (lf 13282160193960349040712) (lf 9932963860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359023)) (node (node (lf 2214797329) (lf 9150548914451132366872) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 14965997576) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 14764703832) (lf 16577880243) (lf 16577880243)) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 8855256896282189807644) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 122605479329812) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 846777890921480248) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720907) (lf 1116982328255512604) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824083) (lf 1117002666804314156) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 1062972120894373958) (lf 66526426882073) (lf 66526426882073)) (lf 114852565098911132447113276)) (node (node (lf 1237015) (lf 1008926176385433690) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 9150449853951027707962) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 108858631045128) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018049)) (node (node (lf 88521223348365) (lf 1008889885857513496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 123159127523406) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 103365502009386) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 7600959364060951412764) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972421186) (lf 14966898758) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1062952873400926268) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 134152768077972) (lf 1080987063388209196) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825607806998102042) (lf 134155384815704) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445872513900345131196)) (node (node (lf 7896026202252887867526) (lf 7895891089861657165840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570745373) (lf 109964048269376) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 111060070252556) (lf 1892515) (lf 1892515)) (lf 3227913)) (node (node (lf 270351) (lf 7379562404179991855128) (lf 270351) (lf 270351)) (node (lf 1646665) (lf 136355548954736) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 134152364916786) (lf 7449731119) (lf 7449731119)) (lf 3342667))) (node (node (node (lf 79187223900077411688054791) (lf 1080953530431176720) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11068532865973856059404) (lf 9150548916650155622428) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443482309) (lf 16376127604) (lf 16443482309) (lf 16443482309)) (lf 113643491687329514818043960)) (node (node (lf 5570453523) (lf 981890282822516800) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9150566940944269787182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 11408850952) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2105595)) (node (node (lf 101165808427158) (lf 7896107262643771342864) (lf 101165808427158) (lf 101165808427158)) (node (lf 1581247) (lf 9150512907644345892928) (lf 1581247) (lf 1581247)) (node (lf 134156258156740) (lf 990868890010189836) (lf 134156258156740) (lf 134156258156740)) (lf 3490077)) (node (node (lf 1826971) (lf 113259898847256) (lf 1826971) (lf 1826971)) (node (lf 7047028745) (lf 9150666047623862812768) (lf 7047028745) (lf 7047028745)) (node (lf 17248952557) (lf 129754989428796) (lf 17248952557) (lf 17248952557)) (lf 3490139))) (node (node (node (lf 9597722763) (lf 1116999920173121560) (lf 9597722763) (lf 9597722763)) (node (lf 1581231) (lf 1080966172666970156) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 101162049855544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980599019)) (node (node (lf 1243008891927830532) (lf 15033720928) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12953526425) (lf 123157516910646) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 882806686598234120) (lf 778319) (lf 778319)) (lf 8658067577)) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 9150512912042392404040) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 6936804515414115024916) (lf 1925227) (lf 1925227)) (lf 3522863)) (node (node (lf 6509830161) (lf 8855446045267516456984) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 134155384815624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056519836713138) (lf 14764802140) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 56628003266567) (lf 102265050841116) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583948873) (lf 12819152934) (lf 7583948873) (lf 7583948873)) (node (lf 16980549861) (lf 9002857885863061717048) (lf 16980549861) (lf 16980549861))) (node (node (lf 79174300680324) (lf 102265520603180) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416606357) (lf 14630469676) (lf 12416606357) (lf 12416606357)) (node (lf 66526426767385) (lf 1062972121162809418) (lf 66526426767385) (lf 66526426767385)) (lf 139105067180253)) (node (node (lf 5838675991) (lf 1080987066810892384) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 8265042167208377647162) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827459) (lf 6980042760) (lf 827459) (lf 827459)) (lf 9482761497348356702400)) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 119861129461846) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091621) (lf 120957688315946) (lf 139104396091621) (lf 139104396091621)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022219) (lf 9150485866255372320796) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698602707) (lf 14966997074) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 9003002003250161090620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1135043453861691436) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 134153237332072) (lf 120410684874907) (lf 120410684874907)) (lf 9445872510601273245884)) (node (node (lf 48929945329673) (lf 85771570872336) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 8855337980866691924032) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (lf 3260685)) (node (node (lf 188431) (lf 8265006119719660945432) (lf 188431) (lf 188431)) (node (lf 4899528713) (lf 9150548944137946316878) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 111063023042616) (lf 16175194287) (lf 16175194287)) (lf 3227987))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 9298167905236374257692) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134155184259268) (lf 122606687289382) (lf 134155184259268) (lf 134155184259268)) (lf 141303956283577)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 13153894408) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 6107144219) (lf 9298059812248247402512) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 8707854071681992327180) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 1564815) (lf 131951596797976) (lf 1564815) (lf 1564815)) (node (lf 13490503876) (lf 122605478772744) (lf 13490503876) (lf 13490503876)) (node (lf 7852679219) (lf 129755526299716) (lf 7852679219) (lf 7852679219)) (lf 3408225))) (node (node (node (lf 11476787339) (lf 837759151358033948) (lf 11476787339) (lf 11476787339)) (node (lf 16174669969) (lf 12885426220) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 1004411581708681284) (lf 118211661586583) (lf 118211661586583)) (lf 16846315707)) (node (node (lf 10537312403) (lf 16644333688) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 8855364996966898057270) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 990893079265738760) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 51131384569877) (lf 85772107743256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 8265123239698251857992) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 990873288056700948) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 12953329821) (lf 837755296490553372) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 134156257230956) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 9297996768450533867548) (lf 11745419399) (lf 11745419399)) (node (lf 7583948817) (lf 12819251250) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 882808886963765308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 119857706909740) (lf 1171471) (lf 1171471)) (node (lf 16443138197) (lf 16912449580) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 115455701016658) (lf 1794139) (lf 1794139)) (lf 141304224719037)) (node (node (lf 10268893319) (lf 1117024659922944112) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 123157785346106) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 666609716570521612) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 7600878297068635340824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118210990497927) (lf 138552827412566) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554573168874) (lf 101167015591986) (lf 138554573168874) (lf 138554573168874)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 119857237147676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 14765514844) (lf 14698569875) (lf 14698569875)) (node (lf 66528440295481) (lf 891820484265033796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140957193) (lf 12483584058) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 7600959373956556062766) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 846753699786227720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056863)) (node (node (lf 84628054252200188107210772) (lf 8043564121643404345360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123837) (lf 117660629778496) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 6936741460621285212172) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 1319067) (lf 109961363914776) (lf 1319067) (lf 1319067)) (node (lf 5973286981) (lf 8265123247394833252438) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 129754720993336) (lf 16040911023) (lf 16040911023)) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 900827138058944536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 864791188308672556) (lf 11745452175) (lf 11745452175)) (node (lf 1098999269451923604) (lf 1098983324385181746) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 136905708437688)) (node (node (lf 14161240211) (lf 1117002666804314147) (lf 14161240211) (lf 14161240211)) (node (lf 1515703) (lf 9298023804341949300790) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 14764703752) (lf 15101304989) (lf 15101304989)) (lf 2056383)) (node (node (lf 12550643867) (lf 123154966773776) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 9298276011418640646208) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 103364025614356) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 2214830105) (lf 8855364980474223640600) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 107758515421192) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 129755660517446) (lf 16846332147) (lf 16846332147)) (lf 3162467))) (node (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 1116998268757737516) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951382) (lf 1004423676336767044) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298289549712696230074)) (node (node (lf 10537345173) (lf 1008919577168183374) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 9150566945342316298294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 103359999082504) (lf 53332555800609) (lf 53332555800609)) (lf 8657969217)) (node (node (lf 85837127663781805736280084) (lf 9150287705672744402968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459205866317692932) (lf 8855446071655795523656) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040943819) (lf 103365233573926) (lf 16040943819) (lf 16040943819)) (lf 3326265)) (node (node (lf 15100813465) (lf 1008892084880769052) (lf 15100813465) (lf 15100813465)) (node (lf 5302214671) (lf 1004393986301149204) (lf 5302214671) (lf 5302214671)) (node (lf 16712114419) (lf 6936777505910978658346) (lf 16712114419) (lf 16712114419)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3228021) (lf 155653) (lf 155653)) (node (lf 319523) (lf 7379517370382741323804) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 1004411578487455764) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 882798992432857130) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887580933094851559428) (lf 1008895937198424092) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 981894675969933356) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 108864469663814) (lf 53332287348761) (lf 53332287348761)) (lf 114852675792889672658419804)) (node (node (lf 10537312389) (lf 1117010368419266646) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668572) (lf 107758045659144) (lf 140752589668572) (lf 140752589668572)) (lf 17249050817)) (node (node (lf 121506572230805) (lf 900803493190008856) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495621) (lf 9298276015816687157320) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 11140923430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 9150449837458353291292) (lf 1515687) (lf 1515687)) (node (lf 1513262256589701136) (lf 13154115652) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16712130775) (lf 8707809062073997606972) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 103366442500244) (lf 1117010363385823276) (lf 103366442500244) (lf 103366442500244)) (node (lf 50033349713947) (lf 6980100184) (lf 50033349713947) (lf 50033349713947)) (lf 139104664527037)) (node (node (lf 12282159239) (lf 7084234350616960499728) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 9150566947541339553850) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 103363488743436) (lf 1925351) (lf 1925351)) (lf 3408135)) (node (node (lf 8117414157133615890572) (lf 8043618169236979400728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 131956428636256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 120958225186866) (lf 7584211047) (lf 7584211047)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 8265069172313467502620) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400389) (lf 15839256684) (lf 16443400389) (lf 16443400389)) (node (lf 66527500640313) (lf 120953259130968) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 131953073193006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 846758097832804360) (lf 68725718605853) (lf 68725718605853)) (lf 974943)) (node (node (lf 87971199107220) (lf 105562780467216) (lf 87971199107220) (lf 87971199107220)) (node (lf 516155) (lf 138551351017536) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 846753701665669132) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 1269911) (lf 8855337958876459368472) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 9150593986731289870426) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194665) (lf 12617187388) (lf 7584194665) (lf 7584194665)) (lf 3211609))) (node (node (node (lf 2885787659) (lf 1008895936929988632) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 900822184887795756) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 101161445818424) (lf 48934106488855) (lf 48934106488855)) (lf 8389615675)) (node (node (lf 1243008891927830546) (lf 14362894422) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 882798990016725000) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 14698111115) (lf 9150548910053085855760) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 131954818023496) (lf 17248559289) (lf 17248559289)) (node (lf 13282196222757368004680) (lf 129752305074196) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408175)) (node (node (lf 4362346521) (lf 9298122867041077215256) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 122610311200776) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 852056) (lf 16846315731) (lf 16846315731)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9150404801462079504412) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 1004423673115541524) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114405) (lf 8117414170323392626744) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 1134996726765027356) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308986035) (lf 1135017065582231596) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769417) (lf 1099000917913403462) (lf 66526963769417) (lf 66526963769417)) (lf 114852675792886373586534460)) (node (node (lf 1677910035) (lf 1080983768276009050) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 9298023806540972556346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 1062958370958917640) (lf 140752589668512) (lf 140752589668512)) (lf 17248952545)) (node (node (lf 121506840682645) (lf 1116976278525018136) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883271) (lf 131955220676686) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144620) (lf 107763548586026) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8043681221830785957916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404365078690807826) (lf 13557555274) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 1098981670956761148) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 134153036513428) (lf 1117015860944044076) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 120953259155548) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 7600959383852160712768) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 9395961868) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 778273) (lf 105563317338136) (lf 778273) (lf 778273)) (node (lf 4899528773) (lf 138554572243056) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 103366441533496) (lf 16175194347) (lf 16175194347)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 1134996725959720976) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865949196) (lf 8265123215508996046876) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14832672917) (lf 16375513183) (lf 14832672917) (lf 14832672917)) (lf 113643749955258445145505848)) (node (node (lf 10134659219) (lf 1116999922857476160) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067548) (lf 11945787400) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2105591)) (node (node (lf 101165808427156) (lf 8043681215233716191248) (lf 101165808427156) (lf 101165808427156)) (node (lf 1564859) (lf 9150548936441364922432) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 76972793987084) (lf 7449944167) (lf 7449944167)) (lf 3522845)) (node (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 57730333745161) (lf 9298240000213807661152) (lf 57730333745161) (lf 57730333745161)) (node (lf 140753663541484) (lf 134153036005436) (lf 140753663541484) (lf 140753663541484)) (lf 3277149))) (node (node (node (lf 10403029131) (lf 1134996726496591896) (lf 10403029131) (lf 10403029131)) (node (lf 1433745) (lf 1116994970222805036) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 1098983324787834936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599003)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688377) (lf 131953610063926) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 891813885987192840) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 51129237069845) (lf 6862891440528599253016) (lf 51129237069845) (lf 51129237069845)) (node (lf 614467) (lf 9298086864632337252424) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 8117396136133673811988) (lf 7315742795) (lf 7315742795)) (lf 3162419)) (node (node (lf 6510092321) (lf 9150593950447406153752) (lf 6510092321) (lf 6510092321)) (node (lf 981897982089117834) (lf 12818939916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 129757136912476) (lf 2007157) (lf 2007157)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8264979100320919928860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302198289) (lf 14966636582) (lf 5302198289) (lf 5302198289)) (node (lf 2072821) (lf 891813888269008952) (lf 2072821) (lf 2072821))) (node (node (lf 85771571798154) (lf 105564055535660) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443187379) (lf 15033172012) (lf 16443187379) (lf 16443187379)) (node (lf 12691900407449987498056) (lf 1099000918181838922) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 139105067180221)) (node (node (lf 5838659591) (lf 1117015863829921888) (lf 5838659591) (lf 5838659591)) (node (lf 9224227823600260169882) (lf 8855337977568157040698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 129749620686856) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 121506572181645) (lf 8264925054926368129048) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 123159664394326) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039063399416036) (lf 11409358890) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 9298059818845317169180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309215443) (lf 1564760) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 1062952873401057340) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 1116999922186387510) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 7084369475098456277038) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1099008064269221996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056891)) (node (node (lf 48932092846101) (lf 900799095143497744) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091067) (lf 9150485886046581620800) (lf 16980091067) (lf 16980091067)) (node (lf 8929278100447367282850) (lf 134149814779916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 778263) (lf 8855301930079440338968) (lf 778263) (lf 778263)) (node (lf 57730333745223) (lf 9150593980134220103758) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 12348751928) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 837759151089598488) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 9150666010240467468316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960373522580) (lf 1004423674323501094) (lf 120960373522580) (lf 120960373522580)) (lf 140754200477940)) (node (node (lf 12013723795) (lf 963880284506996808) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 7600923349557583544374) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 13288128520) (lf 14832853149) (lf 14832853149)) (lf 2056439)) (node (node (lf 6107389979) (lf 113259361976336) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 9150593972437638709312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 91269397528596) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 1826959) (lf 136349643374616) (lf 1826959) (lf 1826959)) (node (lf 13490503876) (lf 1564680) (lf 13490503876) (lf 13490503876)) (node (lf 8255332435) (lf 134153572876356) (lf 8255332435) (lf 8255332435)) (lf 3440993))) (node (node (node (lf 13624270987) (lf 864780749122306076) (lf 13624270987) (lf 13624270987)) (node (lf 1581201) (lf 963875879145439276) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 1004413780731969604) (lf 135804116066455) (lf 135804116066455)) (lf 16846250203)) (node (node (lf 1220755) (lf 16644595832) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 9150512902146787754038) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 101162049536008) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 51131384569869) (lf 7895909108658213191704) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 8855419050058031251528) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 93469628776486) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 15100813469) (lf 900805692213264412) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 76972794044428) (lf 1695823) (lf 1695823)) (node (lf 1675405039932162148) (lf 6936741474914936373286) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 7379562406379015110684) (lf 15503581351) (lf 15503581351)) (node (lf 7584096329) (lf 14966734898) (lf 7584096329) (lf 7584096329)) (node (lf 8121147447) (lf 882808888037507132) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 123156241842220) (lf 3154255887) (lf 3154255887)) (node (lf 12685090965) (lf 1008919572671741996) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 1098993770618060882) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 12282175639) (lf 1135039058432458864) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 131953878499386) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 8264961083723387158552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 103366038880306) (lf 138554371817700) (lf 138554371817700)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 864780748316999696) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 123155772080156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 14967079004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440164409) (lf 891820485338775620) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10035172900632860393480) (lf 963872585778118714) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 9298059828740921819182) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 990868890009567240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735)) (node (node (lf 84628054252196339615170568) (lf 7084369458605781860368) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472861) (lf 119859653066816) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 6936777489418304241676) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 1319063) (lf 7600959361861928157208) (lf 1319063) (lf 1319063)) (node (lf 7047028805) (lf 9150566962934502342742) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 134152767569976) (lf 16040714415) (lf 16040714415)) (lf 3424599))) (node (node (node (lf 9740205143286557491204) (lf 10939990040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 12214255660) (lf 16040452267) (lf 16040452267)) (node (lf 134155184144532) (lf 1099000916571226162) (lf 134155184144532) (lf 134155184144532)) (lf 140754200477880)) (node (node (lf 14161436819) (lf 1117002669690388552) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218653) (lf 851976) (lf 139103322218653) (lf 139103322218653)) (lf 2023663)) (node (node (lf 14698127515) (lf 131951059927056) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 113263120072776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959)) (lf 3375405)) (node (node (lf 2214830097) (lf 9150512885654113337368) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 122608700391432) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 13556711498) (lf 16443662547) (lf 16443662547)) (lf 3195235))) (node (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1135012667535654956) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 107764958167108) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 8855446061760190873654) (lf 103916399648939) (lf 103916399648939)) (node (lf 8657838173) (lf 990895278289027080) (lf 8657838173) (lf 8657838173)) (lf 8657838145)) (node (node (lf 85837127663781805736280076) (lf 9297861658262689251352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940559313576148996) (lf 9150593976835685220424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 108862791794726) (lf 16040943787) (lf 16040943787)) (lf 3359035)) (node (node (lf 12953329809) (lf 1080949679992438812) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 1004396185324437524) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114419) (lf 6936804527508742930474) (lf 16712114419) (lf 16712114419)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 352291) (lf 100066027552796) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 1004413777510744084) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 8117414167024857743410) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652990688889487364) (lf 1008913529384468508) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 1008916274136809516) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 122608834773062) (lf 66526426882121) (lf 66526426882121)) (lf 114852675792889672658419772)) (node (node (lf 1286293) (lf 1135024766928781398) (lf 1286293) (lf 1286293)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095008) (lf 107759119400968) (lf 123709958095008) (lf 123709958095008)) (lf 17249018097)) (node (node (lf 103914386186381) (lf 10200907800) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 117661569302606) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1507494) (lf 9298023790048298139676) (lf 1507494) (lf 1507494)) (node (lf 1728595) (lf 14966882372) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 990895278289256508) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 134153036562610) (lf 1135024762163740716) (lf 134153036562610) (lf 134153036562610)) (node (lf 104576584825608357357961242) (lf 14966128728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104127525053)) (node (node (lf 14429642887) (lf 7379382255796850196496) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 9298167921729048674362) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 270363) (lf 8264979098121896673304) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 136354475212896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 11946229810) (lf 7584211023) (lf 7584211023)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 927831143100301328) (lf 4764803079) (lf 4764803079)) (node (lf 1351112876580225036) (lf 8855364982673246896156) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14161584277) (lf 15838576735) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 1062970465587003480) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 136351119769646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 990873288056143880) (lf 68725987057693) (lf 68725987057693)) (lf 909407)) (node (node (lf 828750302635278484) (lf 9150449830861283524624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516151) (lf 8265069192104676802624) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 8707709956493916209164) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 1269903) (lf 9150485864056349065240) (lf 1269903) (lf 1269903)) (node (lf 7047159881) (lf 9298167939321234718810) (lf 7047159881) (lf 7047159881)) (node (lf 13577380161132323242088) (lf 120958896275516) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277145))) (node (node (node (lf 5033271307) (lf 1080953530968047640) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 12482723884) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151174) (lf 122607895248952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8255135803)) (node (node (lf 1243006692703223812) (lf 14631067738) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622839) (lf 9298059833138968330294) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 93465468026888) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 14698373275) (lf 9150593946049359642640) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 136352864600136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044872) (lf 134150351650836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440943)) (node (node (lf 6509830169) (lf 8265123213309972791320) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 12818645000) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 15838576728) (lf 16846315699) (lf 16846315699)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 81370840555540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040053) (lf 846777891995222072) (lf 2040053) (lf 2040053))) (node (node (lf 702640716170477700) (lf 1135014318951071772) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 13825065004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287234073) (lf 122609103208522) (lf 53332287234073) (lf 53332287234073)) (lf 139105067245805)) (node (node (lf 1677910023) (lf 1135026963804553306) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 109963645616186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1062964968028782600) (lf 843877) (lf 843877)) (lf 17248952513)) (node (node (lf 103914654638221) (lf 1134990677302935576) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 136353267253326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 108863060230186) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 8265042150715703230492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512451469747699730) (lf 14966931530) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 990895279094595644) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 134153036562580) (lf 1135030259721961516) (lf 134153036562580) (lf 134153036562580)) (node (lf 138003542139083) (lf 1099000919389798492) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513899808129212)) (node (node (lf 48929945346069) (lf 9150269686876188377104) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557187741) (lf 8043681241621995257920) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (lf 3326217)) (node (node (lf 221199) (lf 7600923333064909127704) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 138555109113976) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 107764488110136) (lf 16175194343) (lf 16175194343)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 734172511369134104) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 16443482261) (lf 16376389748) (lf 16443482261) (lf 16443482261)) (lf 113643749955257345633878072)) (node (node (lf 10403094675) (lf 1135012670153392192) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 9150422830154240180278) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 12348489736) (lf 15101305051) (lf 15101305051)) (lf 2105583)) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 8265123235300205346880) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1062926485121859596) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 1564823) (lf 119856968712216) (lf 1564823) (lf 1564823)) (node (lf 13490503876) (lf 9298276037806919712880) (lf 13490503876) (lf 13490503876)) (node (lf 1990771) (lf 13154058308) (lf 1990771) (lf 1990771)) (lf 3318163))) (node (node (node (lf 11476770955) (lf 89620667007004) (lf 11476770955) (lf 11476770955)) (node (lf 1974447) (lf 1135009369000722476) (lf 1974447) (lf 1974447)) (node (lf 103367511432038389123694614) (lf 1004411581171810364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980598971)) (node (node (lf 10268876947) (lf 16107462768) (lf 10268876947) (lf 10268876947)) (node (lf 1515673) (lf 136351656640566) (lf 1515673) (lf 1515673)) (node (lf 1827035) (lf 909828284765110280) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 33537050976269) (lf 7084252369413516525592) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 846758099712180244) (lf 7315742763) (lf 7315742763)) (lf 3227955)) (node (node (lf 10805813401) (lf 9150666008041444212760) (lf 10805813401) (lf 10805813401)) (node (lf 1053955576127045770) (lf 1004406080392364044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867123) (lf 15838576744) (lf 68727597867123) (lf 68727597867123)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8855274910680699322396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096335) (lf 12819185706) (lf 7584096335) (lf 7584096335)) (node (lf 2007269) (lf 101162049798200) (lf 2007269) (lf 2007269))) (node (node (lf 85771370446980) (lf 1335340) (lf 85771370446980) (lf 85771370446980)) (node (lf 12685041813) (lf 16107044908) (lf 12685041813) (lf 12685041813)) (node (lf 12691792317210438467608) (lf 122609640079442) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 139105067049149)) (node (node (lf 5838921751) (lf 1135030262339436640) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 9150485882748046737466) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 81373255860236) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 121508719730837) (lf 7379517368183718068248) (lf 121508719730837) (lf 121508719730837)) (node (lf 113812943986823) (lf 131955757547606) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416036) (lf 129753781469226) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 89619861700624) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 113260167282716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134419) (lf 778328) (lf 14430134419) (lf 14430134419)) (node (lf 66528440393833) (lf 1098981670956892220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 1135007172595253302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 666609712007053320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056887)) (node (node (lf 48930482233353) (lf 9664036880) (lf 48930482233353) (lf 48930482233353)) (node (lf 139100906021021) (lf 9298059838636526469184) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 778255) (lf 9150449835259330035736) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 9298167932724164952142) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 120958627840056) (lf 16040943791) (lf 16040943791)) (lf 3293523))) (node (node (node (lf 891803995751956615) (lf 878307490654584856) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 9298275991627431346204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134155184259220) (lf 1099000915765919782) (lf 134155184259220) (lf 134155184259220)) (lf 1153058410315284664)) (node (node (lf 14161207443) (lf 1008916278633300040) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695576) (lf 8265006136212335362102) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 139103053766813) (lf 13556596744) (lf 139103053766813) (lf 139103053766813)) (lf 2056431)) (node (node (lf 10537361555) (lf 117657408552976) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 9298167925027583557696) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 93468420816916) (lf 16040911015) (lf 16040911015)) (lf 3326247)) (node (node (lf 8191210140627507527822) (lf 138548666662936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646790) (lf 1826824) (lf 1646790) (lf 1646790)) (node (lf 7718199347) (lf 13288276038) (lf 7718199347) (lf 7718199347)) (lf 3490145))) (node (node (node (lf 11476885643) (lf 10469269532) (lf 11476885643) (lf 11476885643)) (node (lf 1974465) (lf 1008911876090232876) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951430) (lf 107758515585092) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 86321931657349) (lf 16912769148) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064487979) (lf 8855401025763917086774) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321753) (lf 882808885621522440) (lf 6510321753) (lf 6510321753)) (lf 8658034753)) (node (node (lf 85835946946058649289785356) (lf 8264843990133075312664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 9150566955237920948296) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 97867675353126) (lf 15906726091) (lf 15906726091)) (lf 3424567)) (node (node (lf 10805780625) (lf 10469343260) (lf 10805780625) (lf 10805780625)) (node (lf 5302214727) (lf 12819005460) (lf 5302214727) (lf 5302214727)) (node (lf 1675407238955417700) (lf 846767995316830246) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 105563585773596) (lf 12282290311) (lf 12282290311)) (node (lf 6510157841) (lf 12819300408) (lf 6510157841) (lf 6510157841)) (node (lf 7986667575) (lf 8707746011679214305340) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 131952334995500) (lf 5301739535) (lf 5301739535)) (node (lf 16443220153) (lf 1080977167783411756) (lf 16443220153) (lf 16443220153)) (node (lf 67626206978131) (lf 1099000918718709842) (lf 67626206978131) (lf 67626206978131)) (lf 141304224653501)) (node (node (lf 14429659287) (lf 1135043456478969976) (lf 14429659287) (lf 14429659287)) (node (lf 33539064438813) (lf 136351925076026) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 93467883945996) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 8855256894083166552088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554573168868) (lf 107764085456946) (lf 138554573168868) (lf 138554573168868)) (lf 3162439))) (node (node (node (lf 107762072780933) (lf 900799095143424016) (lf 107762072780933) (lf 107762072780933)) (node (lf 33538124898317) (lf 131951865233436) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832787653) (lf 1564776) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077785) (lf 108858631192646) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 1008908582051905594) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 113261375242286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 76972793364488) (lf 1810525) (lf 1810525)) (lf 1007727)) (node (node (lf 84628054252200188107210760) (lf 7379517363785671557136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 801717705391882252) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 1319055) (lf 7896107267041817853976) (lf 1319055) (lf 1319055)) (node (lf 4899512329) (lf 9150593984532266614870) (lf 4899512329) (lf 4899512329)) (node (lf 8855513644349823500462) (lf 107764756545596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490135))) (node (node (node (lf 9740205143287027277830) (lf 13087473688) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419407) (lf 1008906378532012076) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1004413779926663224) (lf 1761367) (lf 1761367)) (lf 140754200461496)) (node (node (lf 7748434236364146507923) (lf 13825761358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 7600959378354602573878) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 15838576648) (lf 16980353181) (lf 16980353181)) (lf 2023647)) (node (node (lf 12550627475) (lf 136349106503696) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 117661166649416) (lf 12953559225) (lf 12953559225)) (node (lf 1108016365720617126) (lf 9932832788) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391789)) (node (node (lf 4362346525) (lf 8043744270026546003992) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 12818513928) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 13556842570) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 13422362668) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 107759119622212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109)) (node (node (lf 10268876933) (lf 1080977171206242382) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648923) (lf 9150593966940080570422) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321697) (lf 103361072824328) (lf 6510321697) (lf 6510321697)) (lf 17249050873)) (node (node (lf 85837127663780156267462668) (lf 819738698689380376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940559313576148996) (lf 9298167929425630068808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 111061815083046) (lf 16846250187) (lf 16846250187)) (lf 3391803)) (node (node (lf 15100813457) (lf 1116978477548273692) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 1004400583371014164) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 828755795830571050) (lf 16980549875) (lf 16980549875)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 417827) (lf 8264961085922410414108) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 1004418175557320724) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 990889780731117618) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652997285959254020) (lf 1080953531236483100) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308953267) (lf 1080973869248479276) (lf 16308953267) (lf 16308953267)) (node (lf 48934106505241) (lf 1004423676470984774) (lf 48934106505241) (lf 48934106505241)) (lf 114852675792889672121417788)) (node (node (lf 1220741) (lf 1008926174237950042) (lf 1220741) (lf 1220741)) (node (lf 138001260109995) (lf 8855301948771138011194) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 108857557303304) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018081)) (node (node (lf 121506572230797) (lf 963853888912719896) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 119860592590926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 101166478721066) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 13289119814) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 103361073053756) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 837769597188259894) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675520901268) (lf 1008926169741606956) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825608357357895706) (lf 134153237332056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 83572547584016) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 9298276008120105762874) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 108861046964236) (lf 1892547) (lf 1892547)) (lf 3211529)) (node (node (lf 270359) (lf 9297996766251510611992) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 138553498501216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 129754318340146) (lf 7584210991) (lf 7584210991)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 1008895936393117712) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865949226) (lf 9150512887853136592924) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443400341) (lf 15839518828) (lf 16443400341) (lf 16443400341)) (lf 113643749955258445950812216)) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8265069182209072152622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305453124927516) (lf 11140382728) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 115457138689183988937637950)) (node (node (lf 101165338640532) (lf 109960827043856) (lf 101165338640532) (lf 101165338640532)) (node (lf 516143) (lf 8855365002464456196160) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 909804097522712588) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 1564827) (lf 9298059816646293913624) (lf 1564827) (lf 1564827)) (node (lf 5973286921) (lf 9298276025712291807322) (lf 5973286921) (lf 5973286921)) (node (lf 16175194349) (lf 12617318460) (lf 16175194349) (lf 16175194349)) (lf 3391835))) (node (node (node (lf 5033517067) (lf 1116982327987077144) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1008908577555300396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 105015709335608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980599027)) (node (node (lf 1243008891726479364) (lf 14631329882) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 117659958689846) (lf 1581241) (lf 1581241)) (node (lf 778327) (lf 846777889042399240) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 702645107706527768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 13282196226605860028488) (lf 6789167512429386874900) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457327)) (node (node (lf 4362346513) (lf 9150566928849641881624) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 6980100104) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 16375513176) (lf 16309182643) (lf 16309182643)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7379535384781250838556) (lf 1368103) (lf 1368103)) (node (lf 6510207049) (lf 1099000914557960212) (lf 6510207049) (lf 6510207049)) (node (lf 16980549861) (lf 8707709980683172020280) (lf 16980549861) (lf 16980549861))) (node (node (lf 702640716170477700) (lf 100066497314860) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685090995) (lf 14362001452) (lf 12685090995) (lf 12685090995)) (node (lf 66526963769369) (lf 1004423676739420234) (lf 66526963769369) (lf 66526963769369)) (lf 139105067245757)) (node (node (lf 3691192343) (lf 1135026965952036954) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 7600959380553625829434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 120952453791752) (lf 942181) (lf 942181)) (lf 17248821441)) (node (node (lf 121506840682637) (lf 7084333434206809341976) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 138552290541646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 11409227818) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 8855337961075482624028) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 14094426194) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 8707854098070271393852) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 981884785264377910) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1117024657037197356) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 129749620686943) (lf 138003407855819) (lf 138003407855819)) (lf 9335178535360133824700)) (node (node (lf 31337759285257) (lf 7084252365015470014480) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 8265042170506912530496) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 9396092940) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 778267) (lf 7896071238244798824472) (lf 778267) (lf 778267)) (node (lf 7047028807) (lf 8265105228598277226574) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 108863999754296) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 11208417415) (lf 89620398571544) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 9150593952646429409308) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443285653) (lf 1004410480183771174) (lf 16443285653) (lf 16443285653)) (lf 136905775554745)) (node (node (lf 12013707411) (lf 13423108168) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 12616957960) (lf 139103322218715) (lf 139103322218715)) (lf 2105567)) (node (node (lf 3959660571) (lf 9150485859658302554128) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 9150566950839874437184) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1098955282677694476) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 1826967) (lf 123155503644696) (lf 1826967) (lf 1826967)) (node (lf 13490503876) (lf 122608700391487) (lf 13490503876) (lf 13490503876)) (node (lf 7852679251) (lf 13154189380) (lf 7852679251) (lf 7852679251)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 16174817455) (lf 900825483422728236) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164807) (lf 1004413780195098684) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739)) (node (node (lf 10537312403) (lf 16107724912) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 8265069186607118663734) (lf 2039993) (lf 2039993)) (node (lf 1827031) (lf 101160975794184) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 51129237020685) (lf 7379400274593406222360) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 9150548940839411433544) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 8707709960891962720276) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 10805813393) (lf 9298275989428408090648) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 1004413776973873164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867109) (lf 16375513192) (lf 68727597867109) (lf 68727597867109)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 9150422815860589019164) (lf 12282355879) (lf 12282355879)) (node (lf 6510206993) (lf 14966669354) (lf 6510206993) (lf 6510206993)) (node (lf 2023543) (lf 8707854095871248138296) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798148) (lf 117658683621420) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443220147) (lf 16643981356) (lf 16443220147) (lf 16443220147)) (node (lf 12691900407449987383320) (lf 1004423677276291154) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 1135030264486920288) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026797) (lf 9298059835337991585850) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 6789068428839538032652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 121508719730829) (lf 100065759117336) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 136353804124246) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957302051044) (lf 134151828045866) (lf 131957302051044) (lf 131957302051044)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 819744752043212816) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 117658213859356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16309248211) (lf 1826904) (lf 16309248211) (lf 16309248211)) (node (lf 66528440295513) (lf 9003074060844199149628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187857) (lf 864793393975787578) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 109962840309806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 9395339272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879)) (node (node (lf 48932092846089) (lf 95667175669776) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 113262583201856) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 747674510937079820) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 86441664369572614215221262) (lf 9298023787849274884120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 9298239990318203011150) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 12348883000) (lf 16040911055) (lf 16040911055)) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 900809545872900120) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 11677319212) (lf 11745452199) (lf 11745452199)) (node (lf 134154513055892) (lf 1098983323848310826) (lf 134154513055892) (lf 134154513055892)) (lf 1153058410315284664)) (node (node (lf 12013756563) (lf 1080973872671359048) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 720904) (lf 16980386013) (lf 16980386013)) (lf 2056415)) (node (node (lf 10537361547) (lf 119856431841296) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 9150666030031676768320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 1318945) (lf 8265069170114444247064) (lf 1318945) (lf 1318945)) (node (lf 1646788) (lf 105015708942344) (lf 1646788) (lf 1646788)) (node (lf 16577896691) (lf 13288407110) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 1080969471201902636) (lf 1974417) (lf 1974417)) (node (lf 999917328870719638) (lf 122608700555332) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846119099)) (node (node (lf 10537345173) (lf 16913031292) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558541550665754) (lf 8265123229802647207990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 891816085010481160) (lf 70925010313305) (lf 70925010313305)) (lf 8657969249)) (node (node (lf 85837127537679366701088780) (lf 8855139800492854706200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259681833026) (lf 9298140907827865796680) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059)) (lf 3506487)) (node (node (lf 12953329817) (lf 963856087935975452) (lf 12953329817) (lf 12953329817)) (node (lf 7449731147) (lf 14966489108) (lf 7449731147) (lf 7449731147)) (node (lf 139104933028083) (lf 8117414160427787976742) (lf 139104933028083) (lf 139104933028083)) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 8265006121918684200988) (lf 15503646887) (lf 15503646887)) (node (lf 7583899665) (lf 12819333180) (lf 7583899665) (lf 7583899665)) (node (lf 16712130803) (lf 891816087292264508) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 136350381572140) (lf 3154239495) (lf 3154239495)) (node (lf 16443187349) (lf 1008923970718318636) (lf 16443187349) (lf 16443187349)) (node (lf 67626206978123) (lf 122610311200856) (lf 67626206978123) (lf 67626206978123)) (lf 141304224522429)) (node (node (lf 12282159251) (lf 5756068777307456864272) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 97865930522636) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 7084387477402337886232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 136354072559706) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 108863597101106) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 1105927) (lf 900799095143686160) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 136349911810076) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482323) (lf 852063) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 1062958370959196230) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 1080966176089964602) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 119858445107246) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1062926485121237000) (lf 68725987057755) (lf 68725987057755)) (lf 1007711)) (node (node (lf 84628054252200188107194376) (lf 9150404794865009737744) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135012671898730652) (lf 131954281152576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 6936804511016068513804) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 1564833) (lf 8043681219631762702360) (lf 1564833) (lf 1564833)) (node (lf 57730333745221) (lf 9150666042126304673878) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 108864268189756) (lf 1974385) (lf 1974385)) (lf 3539287))) (node (node (node (lf 9740205143287027277828) (lf 963859940656201752) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452263) (lf 1116992771199516716) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 1004418177973239864) (lf 48934106587207) (lf 48934106587207)) (lf 2056315)) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 16375513096) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023615)) (node (node (lf 14698111123) (lf 138548129792016) (lf 14698111123) (lf 14698111123)) (node (lf 12953559201) (lf 119860189937736) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642313) (lf 120956211920916) (lf 66528037642313) (lf 66528037642313)) (lf 3457325)) (node (node (lf 6509830173) (lf 8265105198911463276568) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 6376062984) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 129756465823826) (lf 16577880275) (lf 16577880275)) (lf 3260771))) (node (node (node (lf 24740152582155) (lf 981874339434151964) (lf 24740152582155) (lf 24740152582155)) (node (lf 11289920813158002606098) (lf 927851479636181036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348809) (lf 1099000917779185732) (lf 53332287348809) (lf 53332287348809)) (lf 68727329366077)) (node (node (lf 1253525) (lf 1008923975214694486) (lf 1253525) (lf 1253525)) (node (lf 138001394393267) (lf 9150666024534118629430) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288929) (lf 1062952873400696840) (lf 6510288929) (lf 6510288929)) (lf 17249050865)) (node (node (lf 85837127663781805736230924) (lf 837753097467297816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 9150666034429723279432) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 115459861659686) (lf 16846250155) (lf 16846250155)) (lf 3473723)) (node (node (lf 15101075617) (lf 95667980976156) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 860288693830090772) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 8117396148228301717546) (lf 16980549875) (lf 16980549875)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p25010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1292232c4e708c911a6273846888db139c236446789ce119a235c4e708d50f7e1b583de87b70dac1ed442f86da10ba280c4e30a013c360f58f0c99f70d2c67d4e7789da39da285c4eb0a153bc61a48ef09dbb13bc76e4ef386963bca170c6fb05c13b662b78ed89d630dcc75843eb86e60faa75bc5e71d6d3a8e1b98ea29d030d9c7404e9783e63a5a74dc3431d353a961b98ea48fcb0dbc3f24e7b86de39ea750c4ed1d4103361a580cc9cc313547304267869e099a206c4f1081908ce1058232846f082c11b4235841608d21c3c36f070d12ce27684b287e30dcc1f843e986e60fa2203c4f1080d10162788404881713c420542c3869a0b0a163c34d058d0b261a682c886270d2c189430d86960c32185c34b0615088610482208473082c11c4e5b80e2396a21dc37508750e961b883a488fb13bc23e447b89de11ea23cc4ef08f10b061a682c0858b0d34162428d841a0a3211dc20b04750e9e1b883a687470dc41d1439f86e20e7a1d0c37107410fb61b983ec87df0dcc1f7447589de11d223bc4ef08ed0d961a48364897713b425d44b789da12da25ac4ed096912e627684b89cab0dcc72a450589d61412281c4eb0a05142627585089e1f0dc47874dfd841637f273ec4ef1cf93a0e1a68e829e4309fc76480e68e87204c3a14f1f81f2050a3a7c74f036d3c7601a837c9e37031c78147bd8fae1ef23bac8130ee93c6602581d49e2b3c542f94f178be60df478ac799100d3c4e39d88069e23163c2c885329e1f014c2ad83a6815f08343368667051902ae05780ab004d0df61b3837c9e1b138c37d85008a0f135c2834f0b8cd613543554f0983ba0c640a781788e971e3c3a54ef583d63bd267dc66d061933162d685ab0a6532ee1a6811b058132e63e988119026204265accb9197605c40b98cb4997733140b68cba9973330c65c816f19f53c1e12b82349e0b1dac3c84f0386ce00d40728ed506f929ae5358a23142e0c5c4fe4f0189de18ac1cb847a9deb138c37d85011d3a397a535cef514f20c64535430f86960c3a77fc1b91dfb070c0a04efb8382073c0a04ef99d1607b40e1819c9def15642aa86e484ff081c13f4ef5863a0c8c5844ef38cda0c3a74cc6ff1d313bc638183649ddf153402285631ddb016c775c7eb0e571f343954ee981360952188c34b06213b9e1a5866d06213b960ac819e9bfb160403c823896db14ec2b145b58b7216d4299422d840a018c116450b8e16142a4b9c947144e020453e496392e62db44b1849116b92db6244848716c925ce6fe8973090a26e2524c49116d9258e5248aa30102258a771c4890906121c5bd497392e624a404089869bfb25e449680811315359e1e1853b06f933866708d67026237f2770c6d30d92196a76fcb9d175612fc5d14edd823a11e21bfc03306fd3b6e0dc81c302853b66102806704590dfe29f837e8f331f343cc4ed78372070c0a4473b8f9a1cea76ac79b0e7b1e0439e4ed38a36147433c440989d602a42044ed186921c3c0ff83649d9f1c3c2844ecd8b4e0d1c04d825286b31bb41a081eb064a0d62765c6ef06ad0dee1b3853f06f5163629e867f0b193b263b587369d8f3a9c37e86e49d8b0dc427884ef074d3af63878ebc9d8704c40724ec184ce01cc05983ec8ed7206c3b54ebf9526161c5d34ebd89d607fc2854ebb83ea3ae605480c08297374429e8dd2828f051c0dd814a9d6f036c21d42b5868a0ad2393c7270f250b861a082e09d6b00bc1bd4eb386e2013405983a687d701bc1f54eb182b6055c1f54eaf89de0484013815503a93ab6210841512a53aae3c18761905a1d82754c1bf03a203023a3c8230e8d3a9e33486670a65025e2bc85bc8127024c00680969d4b01bc1f64e6f89e202cc7374ea380de0fba750c66f086e12da74fc57d0a653a763c587d58fae1f52170c1eb06b507de08d81f705c2052274dc66502a60bda74cc5ab0dc93a5e27584d90a0d39c6276834b0cee1b923f2c03b070d068e30286aa834306840dc81a28e4f207439347178f261c5c3f28e708cbb19b437246598cba1b2c32c4e95832e0252749c6ff0d4d3a4633e858c9d1f1a942cc437786ce0dda746c36706fd3a2e0f681449d130dec2c68e878f2a1fbe40587ee9d0b19fc2fa47198e3220142fa4e838c5e049c1624e818a8200d41bf4e7f818e039a73ec62f024e11e239cc7f30e7139ee01c83869cf3192c40bc7450fae205a73bc66b096d39d6275850a9ce70dcc2c0807907d939c62898562819b19d418640cb819a032c0ea4e6988e618c23a9ce690ea539be2dd84089cdb13c42dd840c8d6308fc6c846af8d5e1b2435847a380a2009a3aac4f108111c8639087548f3b206c3d147158e2a1e72735c79d1cd3206c3f147798e421de23d9c7190f65399e2a6838c8f4f1c5c3f2471d8e3a1e9a732c81b0ea51d5e40587569cc7153c2b1459d83de022c0cd41218242049401345998b3a146c2cc41198246047c01341178232045c0134e618cd6056c25b4e5f86820d6272ec0810175396e1048261046539664e98ba509062e5a72bc1ed0236052272ac15702b60fba70cce551c320f1470d4e55877a0eec67e4e538c8604dc4e94e518da21b240ac830e9c9f2d8421089469c9b106c2088b889c97012c02781d486f30d9c1bc4e499c92392c0158d149c973304724c02d006232da723c1eb06ad) (q (ReplayFast.packedGroup 6 0x18f4635502d8a460054110502b8aea3a8a814c015011d409e0cb833ea04b18f42f94ab3864229824c7c34d069e0d2455982d1131d408e1a5834d2043036c2f3828c96af15d42c94ad796ae0b4456b501f8ed21b1a53cc34b069e405a52fca79059a297a80ec34b069e3d7280dc0e51e2617ca80cc3c106f9405e0368232a02b0edc2a68045071d404e2ea80c90859404617880ff02893fe62448ff8a01f0d0c33187da9ed717947b5500d8cc61a1a805c5471cf54026365847aa00f06f43aa5005823a050a801c3bf16d91e8e0ea80d50f4540060b28677096d3ffe05180a5004d3c9e26c87071dd1207640e8f2706b53ff60a7866305ed20160ff88049ff71c1c73a4ff9822218642344ff784f617ac1554ff5897e2e7a7f9c119004e0a141624ff1971e10545d54a458836103c5224a2f882a28ba4d1c15113453b8e168810f0c360ada75fcebf17452ef652489eb138212144ef4a499dc629245de49e195562a142488988937b27844de4fef891a122c4bc4d1982e205cc68c49e1891a27827f6c12708f93fae0f2813c937b3fac5b7848f13793fae240848313892786245847f13c13fa630c864681b3123c72c40d581b203540ea4f4182a23d027f3c43108e93f964ea84c512e13f8e0ac833103313f861a5815903a93dfe05885af1efd3f7e0ac83109fbb015c7bb4fdb8dee161c33084bf0d0d3f660f882e71de13f5e10b82669e9f045430e8f4f0f0d3e3611b85b31f193f5620a8b8c9fa716ec059840a9fa30c5c7a1c2291e853f3e17c8fc91cbd3f360f58f2384520c5c33281531e463f2e17c8fc98efa1e127dfcba91f7e2e927e3c06d1f8b15dc11b475b8b4e0c5c11482490eb61d7c3b0878904a606a47954fc39d56094a7bac3351ee93f060f58f2292cb08a418b82490eb61d7c3b0878904a61adc72f496192c225945d9841316f525867e08961081e253a7e0c41d082e2da27dfc41b16c93ef64ae8ba508422ea207ec6651f4903b607680fd004d3eee21884789f73010c10a4fb780ae04f27dac57f04713ece33086868eef1d143bb4fb1824e11ea7d7c4310da612da7d2c2291d9a3e9417c4fad82b206723a0c74102e93eae36486cd1f5312e47d3c1c50ea91d2e3a5817a9f4b1df43b14fa3838a12e23a8c7a70ea13e862188e7c9f3f02147cec7330f353e6e3d387929f3307bc75c4f9783e63d7a7cac1f30a093db61a58f6c9f2707f42824f9186463dea7c7c7430f0e0d6a7c6c5810ea93e2e0fe850a9f131c2c2814f87872a101a7c2c11b02893e0e0fe8f629f0309dc2cc4f7f872a102a7bec2750b313dee72f817b0e921e2a2f0c5e10c613de60458eae82ab05540ab80269eef043c09e4f7582b23b9a7b9c15501e206727b8cf0b088e06727b7c6270dc93db6338830f1ed717843724f698b52094a7b3c67506213d9621884b70da611e27b1c7010a0d3d860a7831902f53cfe1938f3e9ebf1c2c2844f5d8aee08d27adc70b1d2d3d663778f579cbe1a1c7aac7e10f093d4e07a80eb004d3d4611482f89e9f1eec23544db8e02136a7a6c0f9028d3d2e0e581409e9319dc25d4f478c3a04542354f4582360b123a7c037011d1d1e3a3874e8e971d2c4144f4382a63d0633282f89e7f1bbc72f4f3d82b612e279dc55b07493ce60e280c0894f19842534f3783e613642824f3583da03e40cd4ecb8fea1d843bd8ecb04a53cce0b2867709713cc61c884069e5f0e4420586db08f53cb60ee8f2b8df2397a794c1fd1ce93c9e39a878a89b7136c7744f259cbe092c3af87889e471bec72f4f1f80de025278bc66b09711ff63c687fc9e0f07f428447418e8e1d02777c1fd0a0d3ba60f985089d9f1d143c54ecb835a0be2761c5a904a93b063d987969d6b19842524e9983960522748c07100f21d52391c71b0e453a260db87dc9ccf150478b4e5d888239f2723c1ed1e3d359e2d785ca90630e4423d482f86ce3a22416c3b71ddd20ae1b98ec0904700b476148218a7a3a4240ec1db1cb9141e2758506903700bc6b346698cd23a62409c2091e0d202e1a38ee8900b13ac76747fb86823b2a3fcc3671d691f5e1b48e668f9b188432941a38dfa068a1adc34106b5094e1a3825284570814115438f86d20e3a15bc345056d085610182148427080c1094255868e0952127c347049d0f761b583dc84a30d1c1284281840e0a023e4c3411c8d0d5e1a0835686ab0d041aa435386820d4a3c7c03506f110b61b6842c871b0da41c6442986da10a2215c36d0855129e27284a68f1b1e3c3c647698f1e1da20dbc7d7036d1d263eb87488f031f5c3e447358fae1cd23a2c7d70e8900263c080088e671e04399472d8f021cb23b8c7810ee11c6e3e6871a8f6b1f343da47f38ff61fe23b3c7fb0ecd1d7e3fd875e8f77204c3dd47e1904620823e3c8230f8d1df6411877c8ebb208c3ae47db905a1f6a38fc82d0e3d1ee641687b88ef720b43bd4773905a1dca3efc7f310091f2e3f987ca8f8b1fcc3e247ad90161eb23d2c80b0f491cbe405872e8f8720743e1474d90361d32389c81b0e251ebe40d87ae8d8f20c436347dd905e1b1a3edc82b0d8d145e3ef85168fb31f7428b47518fb6145a3a6c7d90a2d1c8e3f08516836f1d440db471f8e9a06da024c7230091002638f80088e371c6c00447138e26002217bc34305ed0be61a182f88953139425444a589ca) (ReplayFast.packedGroup 6 0x3066742816d100e1cec73f47a1885e1e843eb4be58cda1aa25ebc54d076e158a58ac3c90b861582566c73d01c929e630886a894c301dc03c8310949f18bc7f649f187ae0e7a4c7c491149d1ffe79f87f18e3e1e0a3ccc1dd1ef51db606485d5085d1636098805a8adf150c287c5750b35064e3c688188187030c6108beb0f32163460c850f17ea064c2b742f58fbe1fc20c9cc1d053e31242e88541183e064c00180c9185e263c34084411871064e17a85d105021dbc3b6876b0f6a1d5c3ff85f50cf619fc3408c431872064c5308ed9185640ac24c84ab085e30ba287cc1f1832037c15589f102d200d40628c3301ce1cdc39c876b0f2e29e460a82f50502143c1dc837c95971bd432388190f1a0d6a536c6f506b527c660f8a79182a0bd44f8861314c30d2c1a48a6114320c945064a6186960d241918329161527c61a5834913e229843098a59864e29b22c6c0c3183230843cc8c1d06960d2414d829d17ea312406280350ba21634403873b01ce05a452c833e8b1b150401a834b069217d433d858d067d296662485d10a8200d433d898f8bea41244034799983204d41588beb0db2071c3cc850f0a7e15046218c49159a263c52c8bf5088e30bc22680c9187212dc13f902b0ede30ac3da849b085d2966062803501ca3b2413f498fa07e305409a82b106960d341a4812b05a6263c565822914b12b3681f8c1506960d2456682f5183e1a8c19f82a102d22fd406280351e412b361a5834d0c1a2b323cccc190f322fd409a82b117ae312458a8be5185d2c562e881350562032458a4bd7826a0ac42238c2f01922f5a5f2cc4905961b440df834d0dbe110461c85091866195c32084f515f92c5613f876b0ffe2c525ebc447185e30cc2ea83b904fe3c141bb4b158be619046194799983203145eb8f030a230ee461940c386960d342888c2117d6030c62482990bba2fd41468c9b001e00743cc808d026a02dc8218bd29007010c659479997ea00d42c6c16901ce1ce43cb8e8c8adf29e460a40c38a222fac610856f17ca2fd41a5834d051a003c061801d18f600d439c80e702d202522b7d023185e173c1b3852b162a30542c68c43100632c42fa87ff0f5e10bc24c8ea3185615bc3cc4e818e261cda401c58d1886408c8168bf50a5630bc2e78367100617d4658c67b2081200e3ff8037162a305436c81c70f3215bc615806f205612dc0c980948f3304d4101874d0a9e30f22c6c52b162a30542b69023185e173c3cc8bf5052a307c33f823f0bea200c3f7858c8f33408c61785cf0f32201c2fa867b06960d2433f867d183e409c61c47998f323a0263dc7971d01144628885390a8231ea288d02306960d34610853b196217741468299018630bc5fa80350a7e143c288813504060a4c5f58c43183a40fc60a90510e6e1ebc2178499205630ac033871300862f4a828cbd701c9413e007801d0121413600a8090a09705a404950498f323a3264dc0c31935411e007801d01294116352859aa087010c1de8cb29d0b173c74250418a3a14ac2cd4b1586960d3c58a503f86960d3c2bb8b14904315b441043df89360f7a46cc3c90a9a011446c438d808a0e3281ec34f069209e281dc0591dd615821c6c3f5071940de2a68560a0632b3c1688b329937031c1a5834d20460a342ee8c9aa05b03140638c19204630ba659c02f06fa1c9c02c4b6d805e1e6c3c9872d0f4e016c1688b6c99430b441698a5898b3148c2cd4c1186960d341a78751846a40b41194135826a1d4461e853b18411d4609a87511821315e2918592984f1464291859697cb0d2c1a6881b819e0a3240bc81702711d466108c3d1942309c5e9854d008a0eb41b3881b0f221c541c687930f4e1e6c396802f0ea12f76022805a97af04bc5e94b1580da08ea46cc7d70ea3016420c856084fb160403c823a826b04d41c08c11026a14d42a38545069e0d3428c82210696146c00a851d002e0a34619827d17a5141e3a8856284fb32846139037076a1b4436f865306960d3446c8b1515c630f41da836906960d3c11d854d0ac61f8c2838c591966315c13e856d0e99141e1da854d0ac61fa43ef9031183104d6608850718222f7409a8bd681b340e45c980d913952f5e1118be50da20d3436f83490cb62f5c3218ca697bb04d45ee4ae78ade0f7209acc1115ce04d2653c9d317ff2ffc5764c83805a2fd2573cca1039a1b8c0e886d1037e0d3436f834f081639d465387e51cf60e1c0a18ea900160034110852307da2fac61582230cb640e45738c82a073117472c84810912273a789c49b14712ffe16682d116812b9e05c83f512a504d636f8c111942073423d834d15ce0d2459c8507139604d4166822318c104d660881350a0f32840e681bf02860f543f241358dbe304465081cd08f6272c09a8131026e1b7c6088ca1039a11ec5ff89cb0a0e319e1778b968a0f0d3436f8c111942073423d8ae706922ce436881bf0dea3b8c247877317261e0c2838e9706ae2e641938a3697ff1b4436f865b17fe2e5c2278c66904703148188f13104540c629c9030a06f088c633438f871e144c21647a18f661e8281ac483178520b629c863d105940ce27480a1036d248649082cf124540c62e89024a05f04c44e24ca787aa32861a6834f18d7156c029822098cf319c6358ca70c7e3282635c6430c8232c2633cc6118ce))) (q (q (ReplayFast.packedGroup 6 0x10f41ec8c0706da1282103c4ef09da300422b836706fe3adc3c8820717f90bd608980871882311c17a843f180e0db41f88bfb0ada090429b8449180217341bf42f5988e021c6058c410dc21b3c27585cb0b8613d45d14087988e044c1f88c41182e1ce461d8087184a11146188c3705ea113c62642f58a6e18f42e7882105ea17c2043cc370e263134019856d0482018c29b83bf105e0df43c8879b0f5e1ccc14c80871836130c3b6844718611ce61f88c170ada090429b844b184a00cc61b83bf0e7117c633e85f08e730df42e6c5cd0f291c4e1b388211d0e0dfa2f9cf0f191117363f78c388a9b0f0c3fc44f787862db2089c4f70226112c2e68713088230c4620844b0be611347468c4d0f2e173c3ef854c8e27112c61245f38a7630922e6c03300562f6a2a6d025186d14562bb82388a0f304c7878c2889f307ac37d835b1d3a3c32103c2070e9a17542e88c07087e303a27bc07d03a6073c27581c117a230240a180c10172249c3db848312b112862318449181e30242e7863d0a0d118602185cc822701f40e081c9185a044c605819b08c1118e27784f10a9e15345fc8f0f180511866078c410d9e13ac36e8c090ca618f42508427947e13045d243d987962f42089cc2d084e044c1ec8461088a1b3c36e865308c613ac27784a11cb22e9407c84c1147d12862768b9e88c713b464a849b173d11862138c2d02260f642228c4108c218f464a849b00fa074c0e084ed17c2030405c895688c313ac2768ca9193a126c5cd84ef09da12045c843d99882324c23083d90c7a3232230c6cf0dba194a1eccc8d09d613d45d243d38f62020a089c427185a044c6398c4118fe31dc31e8bcf0dba1b3c32984eb09de138427684f117b60f2c1ec8c4f1e1e31c41e98b6916f62dd45b783fd07f613e427b84a1093e118c2308e8887b331dc1e58c7f0c7a14e42a785630fd21f7c2f9845082271b7461686cf0ca6109c620853b00663a343c8871507b2044c31e851517c2010c3ab85cd817232ca28acc410a2a32341c68be082271734089451589de13c46288f0f19090f6662085150a9e15341ec4515988232a41df80330a763a343cd872d0dba1b3c329811308a21454292871307120f3439d8bdd17d11c4e27784f113e2322a2e6c53b0a26153c2a683d900663c5474643d989de13c462a8f0f1915044e019853b06ce13bc2768713192632a474687910f3a044c22883751d6e316c103874d173e13ac27784f107b22ecc5d884c10906291c07c8c1c8a2b13bc2768738822713bc27685150b9a044c39c8c9c8e2700cc29d8e8d0f2e1f7c228853b0be713bc27680d1087617342f94427985a31046478cad00ca14e46638cd5084e31e474687930f4e327c31e9002884f310465685390d9e1b742228c970ca6327c31e842707962f8a213ccc706d613ac27784ed09e2336422f8c871e1e314c5f182030086158c3f187eb0e261cac213903500b533662778b9699ab00ac5f14cc789de13c42a7854d18a63c3c6434c2d97ee111c2278c41184a30ec6188c2d0a7600cc746849b0f221ebc3b6829918351ec63d880588e331c643cb4c598a323162410c24110412b36566879a87e313b427880790b020fc260ec4eb09e23072652c41513a130764eb848113b530667aa8684949313bc2768736948b184c3554a2f939a13044b84a29858a0b1c143821f0a65277e25f89d4933f04140ce48d981423da2070ced501c1201e3e187928fb302842d48fc28f6f13bc4aa84ef09e21edc20b8b848f6f13ac2778b928f6b10545c247b18e5e1ca23b8c6f906a91d5e0e784eb09de07043ab8485091612444ef875981fe050a3abcca507922f8239dc63309d613bc2478a488e73034421d473786ea3ada38ec7930f4e1e6c39687910e2a236238dc4ed09e219762ba83e8827b186408886f505a60d6c3c387430f76204409e846b076e192a28bc67702ca0c4224cc3270642267a217c6ef0cc23d5a216c0531e750f7e1998ef287bb29145178a2887171c1432d43858dfe1972157cf9b0ac108ae0dc8f388013337c004803b1982031c2e78383001a002c1158cdd055e1ed438e842f085a126422e83ef19aa335c60e845f07e63fb2115c22b055f201c2e78cd719b608b629c9024845700ec660838500521cec76c8e7f199e05bc8228cd8809307f47fd4009807600240638cc08013337c00485230ad2173c1c1800b19aa019402487b10f4a3dec1ee421185de1962089c06507bd01261c1800b085a1ce466b40098ad2173c1c1803b0052002c1b685750b02002413d8cc119ba3324063853d048208140318c190e36333c116822b051e333408980490e99044e01d8cc100521cdc072813319ad01261b687af0e2610bc2168113013e08441c58e9b0efa0122004c00b005200ec1c185810aea148c2b485cf06da330466e8cc91996031c29e8241040a018c38d822b049a335c39c842d0f6e1ecc3b880090a2e09fc10882af0442331a39cc45d08be1ce238dc5230ad20db43ac87570f6a1c6c3ec842d08ba0e2c39cc3a519a51cc639c87309fdb0e846694f7b87e60fd41d18cd28edf1ed43b74f218e0a194c782c6db0b953c0e31e84929db305b473f4ec98aee166a742c5770b2d32c612b8fc4993716041f74c7b80ca021261cc5c30b1530be2a7804304253076032856b07b90e362a683b70719) (ReplayFast.packedGroup 6 0x78c0ec892e856f042415b4f198dc61b847f98f190441411626786a69db32ecc4a34c7982363fca4a2c0f71d1524fe1419045061d24ee63c8e74925b108459f4921925a248416982d1127524b64a2892d059a24fa64bc39d00a90346068845093af0e5402a45e9888a17a24e0c6d50db63b624b4c96d059e25a2428c855059e2142465c6e916a922ce46582cd116526ee4eb89bb1381275e20d841113ad244e37186e101a6325a1abc6f906ad236e247849111a9219e46d8913091a219a83bc6f506ad41d650f8b0506422d52839c4c1167541c636a86cd09a22912837c553074d41b605484069cff267416789b295af39fc56b4ff3809e414a71ecbab098a28f2688cd111a0f0f241d78d069a2334441d88e3c95eb186430d8af49c3707ac0ef81e512d933d65b78ff2877f386c1df83cb19e9386e70d83c119f941ae5f089bca0d3154c1cf50618a3241825decf15139d26f64de8bbc8c9b328432650679362076450f50658a7632ca7d8c5dd1f61418e59f8b3d082a2cda830c51b0b79417e2618b9aa0bb183c3ef50538dc61b5437086cd20a5416e37186e120b301ac03481d4809b01341d150578af608da82ac07503a9414e77b82209df30bb477c505183020252824c28307be41160e182c4a0870dd41b7845086db002c1b64fb19f62115a680c6131a0120262bd82348e431c84404503f8f7a1e2a81cc5ff0fbd3f0e2618b3a93c712144f149bb882a26ea455c4d31f85215642a82d1115540d630986a8a06703fc17681468d6b0b6c35a5029829a0c4a813c5250a5616f240bc61b102d303e1868c0f061d40960b082369cef070c73b500382b20cc4141830e9ffb082410682c29fdb1b8c370818302023ffc0ea4fdd8ae2165a417c5b7105d3f66145830e9f8710dc5ed4fb382ca0cfa7b0c55f1ec117ee36686db05de17ec32a4ca186ea0dc423a4a5f9942297a7d8c20d06ea179c2994f91830e02527bdc28705893d861678c388d6b0a1c7a2464d824211ea324c64d0d6a19227abc43308e93cfe0fc850a9e7702d40ea4f3980e208da78acb6109222e9276cc4bb038611f276ac32713f1313e3078c4e98e30bbc6384eb785b23a0274ec4d51e79205e40b86469d370bec11a4abd9582105c55e4e8988262a320ffc1ff0a153a061418e828593049c1644469822a11a25bfc6cd0db6194a171c2e30ca92de65bf8b7909222f2273fc2d3059a2bfa53fc1ef14fd39e6262832718a1398626e86aa9cb30b641564e3b88222a3271cc28307bd375e0e182c89a13043c15a4d058c3211aa681c10f02711d060ec87410271340619e86aa99b304941104cd5819604a25a2c4111689331e246848f166532b630d82d10c9532a61c08c9f8c2a152264ec3910b79325e06b81d49547121c5514a9b8822106c54d4c95824e0b1a63cc1bb08f529e60dd8e748f8f31e4555474b83ba0c9c3fd41a78f8e1e120bfc1510e963eca0bec17d034a05fa09fc6d50d9a29e209dc13f034e04ea649c9b916520b4c5b24c8f86620252645c587168532262c38b66990f059418947278e4e017a617c61b1cf2302a3a9c54f185e1d4c2b04c4f8daa1b346274b7f891a123c5bf4c858c36043c7444c7f801640a24c4c9890902261a63cc48f09122a7a555c98b1556120c5514c7780d6061404a4c73852a3a0a4bec2cf12f931c636686db0c16195262ec02d19a1316e245898298ab065c0494c5389ba024a628cf0d1d3a1f22627c4d70d4d313606a843a988f03fc1564c398c36192a616c7270ff130a640887f684c7098c2de4c1d80da024260dca9914ca0c6c53840e79d02039a60bc3111fbe058404a4c1383de0662140c5d1018a0a02157c2af06f9303e03a8236903b079c40e480b83ce202a58ac537162904f6242813c981707847ee482b869e20aa430c1df10c11db6260876c875b14ec1d6438586960e12604c34720652dbe0918b6e980f0c8c7964c0186423ff25fec3371fb12fee0ee8f3e8f931bec3e44bf989da39822a6c53b0a992fa601c8f1e97c7150480c44ab89560fba5f0c62f1f612f762698bdc856b186c15a4bdd88622f6e0ad84b697a31b6c36a85e919890eae1d583bd076238e21d5cd070756340a5e7c04d03a92ece5d9895908262e225d9c41d081e254a5d8cbb1083a106c4ad4bb192b2107c5d14b6f843a0b1a405c3531d56202a5b6cb6f17622db41d78d0497632ec45b7c3bd16dd2ec65b68d0096f70ec46eb42138a9e084a5b7c3c9076238ea5b6c3bb0756342253fc4f101520752523c1e302712186260850090bf217c430853293e307740f381e3123d27ae31990391726123c4e5473b89021cea417c5b30a65208636a87548fdf077c37d8f908fbf1b3436a86a68f731bf432947b783e20d923d8c60d0cb11db60a881df02f51d5e0ee8f608e9f0b3c16689ea8e771bcc7f443ad875a3c7239cc4ef09da13045c8473389de28da38dc38907a91c4e20a8a7e8be30bec16244638a8615dc23145cd9fd21ee4406458980da095c11945078c0a194a250c4ef09e2141a231c6a30b290fc60c8874e87b31e541bfc7ef0b110db600a809486cf01b411b42f58a8a39ea103c49b18b908160828092822709dc2ca408782261c6c0438c09010e311c0898c410dae1b3c36e82f5181e194c31e820518161a9c33e8bac840b0fc45fd856d040a118c29b8373040e)) (q (ReplayFast.packedGroup 6 0x29724e1c9bb138504f60f1813c959f2b3c5b1406780ce2b9a53bc9a514ed31e60fd83391de1316e11e8cc88e4715147ee4047808e1c8a61cc5411bdd0ae615682b905551ab635484490d5914fe29f853b1bd930a619c8a448c2317442fa45ff8c2217fa09fc6d50d9a1aa409f85ff8bfe33124bcc31912f12f264678b7991d2106c476499d933a2d92489c91319c60eec67249138792244a4ccc2cf13312d4629b8de2829335740978db2812f0ffc04b4117822e0522393c7f9005e1c9a004c0091a192d1e29f814a958b2b1450f497d92fa286c537831d16012d168428b44960b0b4c4e7450794be26020bbc6cd0db6141c0bb4ad3947a104451a4ac5960a0c7453a497d92fa0c8c18c8a6292fb27cc18b8a0e82ef40cc0bb4979829e1e624b4c2d115a521a652f897d13151f3e1998310877f25a44bc4177942a21a4309833d06660c5413b826b04e605dc36a86cd0d4e12f41df84d1167a1f3c4d5848f16811f3e18a8333067a2d1459e8b41167e1bc428087cf0ef629c455a8a1d16062cec1148f40877f1b3436a81770d4e12f4135827704e6134436d83bf0f0642145a88b47158a2c7654b848f13092b165bc848f173e2c747918ac496f327344d08f2313212d1e3bd8b4696a31b6c1df87830ef63bd45a3ca9317362c647e88ac090d305dc4344b459c36419a598c3190646299250ac6cd1e5127ee18e8b02934b26944fd8317142925a616989689657004400f809495fb184c353499b84522362434c6d50d9a40d21dfd085077e1bd472f474f8e9e2bf4169899a90a321444344afb808a4192570c6f906b52b3e20a8b5a932f11ec4de4855859e0b4c4cb485190a20b4c42a4aaf95c2105456e4a1395f60b344f449b384120892489c3bd1c0507d60fa89130836105459549139662103c5a341f596a22d145974177936609dc13585710b2e41840bb81f51d76284c48941778ae209dc2cb8611136605dc3abc33d020a0ab20bbc27702ee09cc3ab85710b2e299c535c54507ad299e59e8b3f08362ca23abca670ae209dc2cb861104d6418436681fd0a123ae4352875694cf15c413b85970a8a31c41359061136605dc13985850b3e0894829800b002a014c04a83d116da3ae44d48b33159e07f41688a66936705dc13b827305de0b6417682cb0ae216142cf85970a8a2abc1eb8b411366299e5348a66936726cc4d4841b136129a62478491165d299e59f8b290de2157c5688c3918521712509c33d03de1b5436685190a3e148430882ad044a1aac15280ef03063fb415d8f1882ef09dc0bb833d0ae2165c30886d50d9a39824fcc7f30b89268e4d18a13062e27e252ec6f90b89294e0988d689453262c2468a8894131be42e287fd1e552696191831914d1268e191831914cd264e16c8ffd145125fe67d90251de525de0dd81cb018105de13b826b0ae2165c830817703ea3aec1768913844a31e40a0905b01f602520bbc57104ee165c2a28c71155e05dc1eb8fbe877f42141df82cb122641245358fc11e562f22489c97915fa3f041918a5f13150efe1a9835b0df2294a0bbc2770ae2165c2a283d702ee2abc13582770ae2165c83080a90a8a18442c286db077e1a944bb82cb05a60b3c489897f058a06ec060497f852a116a4bbcc7112ee25fc5de848b137125fe2478f1492ef18441df845b053636ca1dfc6f504e6421430882770daa1b3436d86ab097a0efc16582d3059e0ab448980df209225dc4bf8e5f0f161d2478489a092ff0c8c18c897e92ef25bc4bb8974877f1b5436686110d5631c41df82d91cb236cc72e89bc877f1bd4139908506b61e243f986d50d9a1aac25e82770b3e264c4d28a0706460efc5b0899d891e26e24c9c78b0faa1e1c40886f50a022d845748f61174505de2b882770b2e15141eb857104ee165c0bb82cb059e0b4c05f8aaf04d6418405485450c22147448987570d4a116c37186d50dc20a5401b80cb1d06025463b845100de12e421d4977883625da489c9951336106c4ce4177817e15c4135836704e62abc84282770b2e418405485450c2231c428e85190b0a05dc352891305b20f5c6d989bd18e6116a489c0bf04d6244c22d44658c321192489c29b006e089463b8f1882ef1d5c1eb81768eaf0b6472c8225054a00dc15d905b012905de36a86cd0d5612f437a835b0f121fcc3c587490faa1e1c40887750e8601f42cf9071122633ec15580df006e025482d8109132626943ab81772106268a4d2c9a50b8a0f14501ca2d091e25ba4d2cb7912ed264e37a8501027229744f489930eb62692489c6d504f6244c188814d1dde280c0bd8323140f27842478c5a94072824501841b140d3bbe37a8501140e2974191817a94bb1bd452e8a851ec22aa2503c9751a12281a557c6cd1ddd294e5298323155d42262af85c4940725bc6848a02941325dc6848a08a10f0dc41b783cea10b386c0f181dd12e92c96592831b064e284a592cb2506322942841c48f09222c42505c0db08ad25e650582cd12f1244e489828c9fab0a341554b279f76137a57ec74f15f922ce7ea8ba890d322cc4344a17964e0c6c1938a16964f295418c8b26993b154c64e508189a21a9a83fc491181504ee2488057027541f608281a0a0f7135c35548cb8dea232a563c09d01362b1a83cc64d13793f0e7e18b42989f135c627903919893fce0c98fe8925f) (ReplayFast.packedGroup 6 0x138c65183d517ce32642158391072a0e4c60688ff0cde112c01d8bdf096e0f8c0af43e78f660dec116837709d2139c2718baf11f223ec6178c4b075210c41c183e7072e19bc6518be7193212cc2158bf2989730bc27484e311f623e42738baf0f660ea41bd822d06ee10c41c183e707320e5c3378ca317ce32642158c0d089612dc03b815f82be009a617c3d70f650f9e2188e9d1fce11dc369862b0386048429983e709752d5e417840508160f840e58ff90a6520860e181cb104212ea3d9c22d19462f9c1e384e316c110060e2840109750dee271837b1f4d10a623b847503961b6c20543b985a230ba1bdd09b09d213945c3909f1d3e11e40dd8e750e161b340e58ca108ea419c1168377189613941c88755213a326421487b30f2e2d5c65790a10a5e0f94090802906f639ec3fe437b845a0ee41bd8c7ca1433a8c3fe509f8d961b6c73a81bd213e1d54850509f9d3e1b2c73a81bb08ee0dc4794862b0c4e1b6c1bb84e500ba15d485083910b96427202ec05d0a653a7e74f909b89ca139c5c850678e02419a74fc4e91d3e425c84d8391213d426e84d8505214b10f41e7509b89d213940dd81bd08f61b6c84d4e9fa12e139474f870b213a07f4282843d07722d7a84dc40b170d0ee611683b89d3f425c84d837506ee139427084e71e5239d484e81bf214216bc2f1875508162e44472846f07363a7c37250a389ca2d7a850c4e9213f13945c3509d96be255c20f8b9c8773328c1dc8c7ca13706f473a870b09ca426c5af84e909ca107c5c380a912ad426e2728b9ca12f138c7d3c4e517353e8e20284070db63d260e5847c986b101420386d51f452f7e25984b50daa3e9a4e0c1651e911fa64e084048cdf19bc33985328f8b16bc3aa47c38152102a3cac4e709c62e4a289c6db07fe11f2047c03900de023a116cbdf189614e461a863d0f2a1f143e187e91002158c289822ca12b02c401350918aea14ca825c5c70dc93c0e26883ee9d833e0c2cc4cab84ee024a1bbc37717be328c1e38be697bf0f141e48bde98eb065c5f44c458b5e30fe38285ca98471c148324377987e0ddc2a28c450b860e0427484e321290136200804c97e7112c606437786ee308a3cac4e709c63c0a29ac0372121131e01b8090892701bc048437798962f642638535186a139c271863d06ee201c24944c798962f6429a84e509c62f9c63a8cab0ff21e543cb80b701721f2c5f9904b098d31d629a8bd9005e31d464c84e709c61104606837d0f2e1f1484b8ca298eb0df476084288f2b13a427184230f2a0dda214c5cf09ca139c2144bd9a13631d41e38bd8a1370ef41dc8bde8857139c2718131092a10ac3d787c0a13301a40378754a12f04c424a442b89ca139c063842aa12b2d8c5ad8b6121271c2c6b3509183223c7a2eac5d504fd3ee632183cb0acd13de2a780430f2213dc7328fb89d2316bc7488fc49db33b645b0841716b5423e404827d0ea942362678804a1170d3431286e4985f12446174cad892232b264dc079193541c60299070a00f401c282508583f21412841c6230ca941d6008801f0121392e7258220a0e3156c1d14ff98c5611ea7dac3031f69178e2f185df0dc91eb62a283868f2b1eb43ca4ff38bb2175c3724ecf83ce1bd47f9835a9d87076c194808102f539ae336831298cb079c630c3251cbd1e860508ec28ba7319463081d4893b1bec0f5835b0f0e204430c864b022239ac2af82d30c321bec0f584e3068210542e084f906b61e1c3c187430f761f6c5238d051ff2174c24e80c7008a1e82735c2d31d9d1f5e3c387bb1a0a105c81b8e6b0fad3e3e310861f0a65302e0f382cd1f1e302a2fbc7051e22187c2fb8654a0d31864244864aa0cf135c28150658c46194a830c62310630e4441881cb0815416e3c382e09d9f3fac76782e09a0b04442448d04a06b0e441ea5025866e1eda7dbc1e11f6d407e1f1840ca0331bf43534fed87223f4a02fc2d305c1017600f83ee8003017c000805c9f9f0cc47ef4fbf8e0e140a1cfc39f20d23dee2ab86e481eb1c1c28440eb81ea03ac1a780ab03aa055c7a94f618412099a7abc1e71cbd3d0627483470b52407c12a4c578a32315a791c23f1b8d3c660ed8329010205fa78ac6d50d92172a784c2e71da106b626b88048353184c35741a58c0a1ee2074c31704521be42d380e904a606a40d68fce81d31d8c3b0877d0f060be40d28f2a81c707e47fd400381d2000c0714b25964a41d2777c02d2031098e2bd8262968f16145a348cb8de6232a3e7c66d0f9d24be0f0892e9d7718a47bd4d0985a2342274ec6271ead2f8e0178be28d6b18a435a48ab8cde22aa730c66b1d3932563178c948f470dc43d14aab85461a8c15449898d4a1a8415647c795561f1c4c44e599cb22ea272ec6f30a0139665d1848f13a1109e2138b9e9c9b380c6e44e1b9a4a09046c54e15951a2a4c20a8a949c0738547014b3194e22cc44fa4e15848608fc68e4e0399ca348a686cd0d1c9a103c5c54be187222f82686ce4d174533a636a86db08fa338e0e184b695a72b4c5134a879a3608f46b94a5d94ba0ee41e38ce8950b338c6f247fd83fa3ae22aac7fd15c1098e2aa82628e272a1c3898a8499df03fc0a34ce58482090c6c44ae795ce32da671cd8f048234aa573c24119912b16088846694bb33bc1e48e149347268c56247fd8ffa)))) (q (q (ReplayFast.packedGroup 6 0x3cea255c5750956150c1bd85fd0b35292e37e865a942b2c7454949ed81b639f24f2c6db0d9a196a1f2c0ad07c914fe29f8dd10a6e373a495cde30c7e379a47fc6cb08f123ee2478c5091ab1c0c5f248c78afe0c3a157c53b0a9e0aba434cdb70c7a36ea1f2c3e50ea921762d7906e842b174410a42c98c5e0b22418c3910f85160633a8312895b156c1118e83044108de2be84ad07dd01e603c8581046d05fe261817e904316bc1ce840a902b08cc056908e901f0b347bb480d889206723fcd02308ad1fa62778f6e8faf3dac14644ab88b612ac22b45cf8b9e031c80d479588e60e9a204c06f142a10223b9cad713d91d9e4e7873b994a2722398c1c3061d1b16377815109861e62361c3191e5a053c7e546bf8ce23f6235cc53b078632ca304c23300e241522fcc8c7118a009a2eac85d10b6009a064c0c90ba9176e2ba83ee8bb333540ea45d78a5e14842cd40839f3a020a2c9c2431a41141e2838a9906362992283c325062e2c7a17bc2f70a0d158e29d8c388a5314bc29085928a2714641d244e994e22a5c169898489cf082c7b044e38e0a0b9432d44b78c4a0b1223ec2850581111e70d8dd08857296c53882cf152d0dde2a7856085ef0d4443442b583c6079c495427f891e10743c388110f761d0c16984210de6341408890690e763fac29c80450fad08562a782b10ac61f8c732876b042a001c13f40e58e620392023c203008d08b67cf87f8836b117c80a41b38d0a1af42e241ab8c1217e4299414585420a740a24193852e3a0a0b1c19309d213945c384e709d2064c0d5816308622e120d7c701099e140a0b1c42b0372133425b86c90a05057e0b1815e835713a42718b890327064c30a822c83270ddc36581ab194206bc29487b3032611f436686c9045a138c2188fbb0802070c1f084b70a66112446a41ab89ce138c5c98193835e0ddc38787010e16139c0d981b5172a2ce45cc84cd045a17ac35f81ab0d72139c8428f95139628dc16983270326306483b41b583660ddc38384e7172d06ce0d788fb06ed06be1bb86cb045a13940d781b3036a426c17b870f05961b2c2ec87b3137e0b4c59641b589c613941bb81af036606d42738bb905961b2c11682b513ca3b742238146856b138c2728b7109ce2ee411682d115ee39f42218bd8836b139427184e70f662ee20d9c37709ca139c27181b5177206cc3d98b70836706d40d7837709ca138c28981b3178a1c0c37f8b4d03262f020d9c513035e175c40c878d101a1dcc0da83770d9213940d581b309c6176c5a682b520ed176e1bb84e509c61c345e08587154d144e0d785d7102a1fcc0da8377045a17ac36286bf09ca06cc35c84e30a2642245e045138dfe1c345e285131699175e11685eb0d861ae432383c50c89144e364880d101e1dcc3f08685056b0c54193831b14962c84728900304f60ad457b41b5a1360ddc38584e5036a144c3d98b728a270ddc365822d05ef2f642218449106211e20c9c22d0bd61b0c0d586b90b86064a0dac37709ca1ecc5af83770e1e06bc11685eb0d8613940d586b90abe191440c878d06b62cea0d7c377212e1c3c28982cb0bae1b2c36286bf09ca06bc0da87070e022f1c5a785d913ce0b3457c8e83192a3a0413d820f042e2c8c564831b05ee1dfc3b382548bb304740fc9085028a110476e451386ee144c2ebc4e509ce138c5dc87071775144e28983770d9a08b427284e3178641843288b7118d20f14631451386ee13943838b9e88fb18041164401880a10043aa44039e92102a1bbc22d185e1e54201847d0bb6175c1bb8fa30722144c41084788a2708b427284e3181a2dc21bbc22d08fa176c3ca84e106ee0ffc214447d845a18543ca847d0bb2100c617822d09c2138c2898431089210a41c888d48bb30dd41b983710fd1144e417852916ae19bc29983e10eaa07445d786e488fb100c3ca8c2f045a1394271843f089210a41c88bd916e1100e2718403185e3e9a201c795080610c45ef44038f2a30bc28981c508063ebc23e451387c21e54617822d09c623fc28986d50bb2102c1c888e906e608b427185330a8e312a289c7950a260e44205843119d1144e270822d0f2a144c47f83e106e63264299854718f932660088521070e31f2289c5db096e070c0e385131fe531f63ca8c2f09c610c425b81c30a26102c1c88c4b97b22d8246acbd911a930d6337853307c212e23cac795185f140c61784cd213530be2818e75037606f46178f2f099a428a617c503045a30362248bd897e7059433b830e97cf150c2e5419386b6064c3224baf8da611bc200447d815207440e584e10dca11f41b8839b072208b427188e90cde150c2e58bb116c111f623e84af080923fe2db839b08150dee1b9854321210dde7f985db0bae073423c422d86f608b41f38377045a0dec47dc6cb11f313347dd8831837614123d9c6cd0d9620c2294c5250a520e6c5ab443783fa10ae266850486ef13a42738b85085608b41bd837709ce133482185030a0a3eac38581b9037a07f41f08ea1081623844aa8b950a66107c1c98b5c885708b41bd86cd07cf1334281422d985e0f9c3d9837b06ee139c271836f045a10ac1c8839511fe10e421b8383004e20bc1f180ad0ea910ae1b784e709c610c447f8439086e0e0c21e882f186a102c1f19094845b0f9c3d98377045a0dec1b783a909ce) (q (ReplayFast.packedGroup 6 0x1fc4419c87f097e220a3f8c68710b20b0e261890685670834105830b029a056417481650b2a0dbc44a82c309ce0d1c00f820900222324454887309ca130c3f8883b011a217c04085271a6a0acc69d47f182260834105830b02b22caa089c595112a1484297820b022639322cac36f112a0b0c106820b064a0ca44798bbb10e50dbe44a82c3041a082c466836f062e0c8c4618bbb11150dbe3f8884b0586233444a85210a5e082c1b782cb05b20bb417788b510d624740f186f520ee1e1c3af88a3122a3e2c2ca8f3711a50dbe10684e7112a0dbc11482a50c1a230c17488b50586233448e82cf1b550dbe16188cd041a08241058df31bf237ec15888b506de32ec48e82d310d51fc627388950586082c46687f111860c5c40bc2291b111fc616188cd03ce139c04d80b7112a0d1c106801f0412082c008816506160ba40ac890d029a22d4046888b09ca0c8c0408d351a760ac415987f106a51e963778f5717f620ca3b2c2ed05450dbe106820905ca2f0a033c7a500cd0bae28584de85d30834104820b061a0c2c3698dd6858709cc273820d0a4214bc10582c105860ba413a88b105d60dbc4538595111e161c18f82291c010bae16182e9058209d44378521003e14bc10580110b2a023444783291c990ba6161820d05ce09d476882eb05d20a8c15280df0bd61d944248865123224440f0810f05a2123c37488168ecb0b9c10682a305d604141748ed104ea0b0c290801f0a5e082c0088595011a22447268329150a23f442342c390960b0445a827512360ba43b242c1841a082416f82c305821b2c450c1bb06c91d9643581e105d62474273809b1202230c3b288a092031bc427385a7068e08341058165061a0c2c486865f029a1394642476590d60bac48e82d103c21bc427382291d9a1d94173875f1da2228c48a4847841a082c194831f117a0dbc44142e9841a0ba2175c20d05d6211a47ec84d091e2222451c86b091e2472422c317106916c6302865889cf228c2d8826b108a139c20b826d1091139e273826d11f916c62d888a304da2444135884491d71bbc63248478c1a0a92422c5b11146139c4758845108d224641a84211135211620a8844910f10ec22a486d90da221c48d86c5121521b637c886d111624340a8879890db161c43686c5113121c6438886d06322242438c317064621c247bc1e715c123ce44988cd063e22da477c08106521b122d8c8a304d621044518209041623ac47685b104ce06f428548eb9146139c473c41911b9139e05985bb09cd238e13b859691bf1484297859691a72cac72648d185ce36aa456c6eb0b0e1a12430c105055505960b28860914b0834105833319f51a2e0fe84bd0a091a2634586b30d11221616b9024910308a42d38ecb0b891dfe36986cb06562ebc187475f8c36043c3a18775102204e4684864701be3fda17cc1530cca0be4124875f0efd21f64598ba48f73181436987b890f70c3c185857f06cd009624180248aa32df451684c316e1038601a80e106f9011e2a8804690c3083410586770625217e0ee81db10752166262868690a31ecc6b348438a820df23ffc7050ca51ede38286548e8f2b9c66e45318daa1aaa296c34102a21ffa293c09b0e8e3b0a28fc32d0f6d11760178bb8881b1b4c35543b98de2157c1dc43ab83c62b821bac5851eb10dce3808f0686e31bcc430436f865a2eea012c111148d006e1988fac80270eac1b7837106e60dd400d8013149e328423b8b9f16ae1b2c36981bb0a1212cc2288453081a184c150829f110221446da401380260dd400d836f01fe114a009c01b122e006c012801312022014442852d0a4e147c298885f06de0dd443e845108a624244818613053e0a841698905064e36aa206c01b122d00961b78371081a0f34012440d8a62147c296852708fe123442f402591a6120c42c4021864e1b1200dc01b081a11745f2401ba10e103400988d1090a038c4794013a10e009400d80210026234424385d4881b238c5cf8b57081a21ec012801b0042004c47585d4881b0dc4650837306ea11dc0e186d3097605a460084df16ae009400d80210026175445681d906e2328436d837306ea11dc0e5840d03861b4c25d834503761b2c5cf88f311ce237c47b84e502a21ba4330850b1e5223bc42188a5013a3212600c4d716ae009400d8021002617545cf88eb91d6123c47942e981fe0ba41514be591d60dbc1b888e308fe0f3c468487b89b221ea456c37106ea293c4564851859621425efc6ef06a905e60ee815102f12f667e48c00978f02043cc4bc583921b925e1c62505852eee0ac830a90a30d9442843ab86de0dc41d58bba97830fcc033473185060b0c16086d30e6113de27b854c9777421c4684b4f8a7615347cd903689c7189427148a58b4e16944528b4f11bd2ee6616805a911b1b4c35448858036004c01280210bf12206440888511192ebe0dc8364922f0dbc1ba810508a5243e0f8833b1de12216442891692130dbc1ba860d08a12216260890e9103220426184c51211220644284bf11012e7e3118ca096e70a0c1524b5786e20dd408e8476969f16ec1b88373016610325a6c1c303760672358c6b11bd52c8e2d78404964302cc7364b1f850612da58ec1f1066e067257cc5430b2d2bde34d86910dc9182e305865895931a4c62c45718ae215cc3724aa7a0b2) (ReplayFast.packedGroup 6 0x2216295851d0b2d21062cc84ed097a13bc0e081c90a861a8c2cb819d0a4614ac823836d08763b1425e81c10392067427684f107d621044428c0318da32040b88f12910b12f40e081c9033a0fd4441c4eb09da13c45c38b89098228d2420c1c9097a07040ce84eb09e2301463781710f8328ec51a841514791ebe2a285968eff0cf40ce473980164132076c04501d9175e39c873286eb0dd42e544e7813a3da224cc4cf1e0d12565438d7888d312644b5831b12d9064e14e819288bf187423442d785ae1dfc49f82c50d9222821c7c5c9209503b622f8131018e12543e087150f5e0e3a046c0ad016203b2011c28d052e145a008c84101c6008c19e8877112a008c45288b90102038c011833d003e004404684e7041608a468e4023804623d22eac2530d7a3d42011c0231081059617787b08047038c18a84e7112a008c13a832b066e23b445c88770cc6053c7d24023912a19ec2eb907502ca139c12680230032007c105801104f216bc2e587050e1623c447490330baa123c542487f874a2db23ecc2411be11df60f68f3501f23bf23b1c44907ad17e61ae8278834f130c0d341af837a39d20b2c88501c60594452833d11ba007c00880230032225445c85f91082105c0f380e3062a139c3ec82290d6623643b1877d1ea23f440a7887f035e220a0b2c88501c6059419888f511ba21040118019003e00442fc88b9112a079c37787d882cb21dc47a88851082038c0118019003e00442fc833f02ca23944778894910b221413a88ec8fb3038c18a84e704521f6472f488591ce2102439c43108ed21c621c80f108a521be0288bce90db130c78c44d58e0630a219dc1f10e060cec0ad8bf909aa3dc2435c0b1004d21960458c128e9710c47dd84d11ced069e0a88eb5034e1d2a430ce6f20e1217e0378039012215142ba88e28acf01ac82845658db61b3432a450d8ace14342b2458d805a16320d5c5531ef5004e00981aa80bb004c02e4859802630d2337c0130cdd057e009815e90a7004c7bc4155802605522fbc0130bed213e0098f8e81d7004c07541178026045a2ffc0130bfd04fe009813e909b004c4c9484b8026313a424c01319e920be009882e908f004c5e8484580263ffa41dc0131ea503b600980ec8b6b004c2da483980263c4241bc013198920d60098ec69067004c757482980263a9a08cc013023104860098120804f004c0134533802614ca410cf550d11205e5bd8cda8fe3346c1208d728fdf13043f7437980660de23d2c1c717891e663198a0685d314741744795864a2f7a256c05309591d9633590808ebf2ecc76c46c585ba2c7a2cac5570f2911f60588820856b07ac15a43e5823e11f21dfc06d1f690dbe2d983e48157004c12684e701550ba62928fb085930d441df42c385a241fa07ec0b113ad038e44a80e30416139c40b82e881ef054c07e40e3841a082c0718cfb112a03dc18b88b881ef231413980f6858323a420a88dc856302a43aa40f786de1b142ca8317056213940a981e709ce026c1a3820d041203dc161884f113e1bd4169835b0f1606dc0878111111e0b2444b42b186de165418b80e305821bfc15888990c263c2a2cac59511891b162ca836f108a20ea1b7c20d0416038c67d836f058623021b7c20d0416038c67d836f01ee214a2cac27505810dbe158820d0416038c67d85950de60dba2cac75f041a082c0718cfb10720b043628595114d1d7e158820d0416038c67d82cb05a6243c45b4595841a082c0718cfb04120b2445d85950dfe0ac444288b71d9e17ac43046c58b2a083410580e319f620e40f082c105a209d445b835b0ebe1e1a2cac2b1041a082c0718cfb091e0dbe26d88bc8583038c1588bfd05810b0e071820d0c0e0bbc15242b385a21d7c3e940f78562083407b8764856321dc1598841112a038c59582b1041a082c67d85210a5e0b0c45b887111c63932158c35104e60acc106820b01c633ec273801f002220d441c808d05610ace1598f09041a082c0718cfb11720dbc44a80b7003e004404681db09ce026c10580811c0625921b7c0b7041a082c0718cfb116e139c00f8011011a224c158c22905610ace44a82b309ce08a4174c20d0416038c67d88b885670ba4159827304ea20d444d842111390ba6159820d0416038c67d82e911250b06273824d04f10ace106820b01c633ec15988bd058222dc174c8711b110b06106820b01c633ec1398839084209d445f42b385820acc59582c384160c7413b85210a5e165c72642c18566038c160831710e60b9c63c42c184163622159c01f00220234159887705630834104820b063a37cc6fc8d39010220ec160883705622342159c011003e0234106820b01c633ec4388d3910ee020442040e389ce225407182290b2a082c2eb8e4d1c020acc83a40e381c622e2159c89506de161c089c27711d9038e2ca836f112a0834105816506160ba40ac82b301c622bc43781dd09861b14672842e81c71e94106820b061a1b24185815902ca0dbc07184bd1e0e20cc26282c281c70834105830b02b2044c03e87a505660dbc377814d061a197c0b285950f32038c13b886c81c71bbc7ac868703d6078c4148883109a1e340718355059e2222089c1130f4b2254159836f0dde0834105830b03720c34364865f02b205942ca801f002202343d28e030f0a1f8434384bd0a12))) (q (q (ReplayFast.packedGroup 6 0x363238ac4c5097e28aa0aec16102ba009a387c07707dd1b96282850303764022370c2cd05a62bb236ec845018105060de8f4a823b0d3408d81d481d704740f680eb02811b5e16d894485af0a0c19582d6815702ac13346cf84ae01e2310c04f009607521d6c1c51d6239542d9840a836b35bc7108cff0c421cb43cd81b5075a38720dac6210e4a1c54016812f1c5206d44168e23088638da310c045076e1882334c5391cc51886097802d00b50c1618281d48c13150478e45f7908213e22f9c70f1e510b8e31282e28bc729f46448b628bb30b6442445d78c46196a2e9c6db0aae0ac41d141498292174c09b81311aad174e6668133198105260a48cd6810f021c43741ab810e06aa1c7c087071d173e0438aa68ae3021c2b844f1810e2bda277c0870bb113b6043860889d7021c3eb40eb810e03aa270c08720b112a604385e2893b021c7f9439f810e0e7a24dc0871c9511b6043908a870b021c1c24467810e3daa1fec0870f450fee0438fe081ab021c06a43f7810e3db21a1c0870cd10be60438ef685e3021c41a40cb810e032a138c0870dc9075604381d4840f021c2f18c4c83a71bfc3038a4b0da618842fb86a8839f021c43783a283930b4c24e41c1971a257420b8ba4810f30dc5ea8087038213ac27780d88383073c0e0875882a704c42e74087878e1b3c36e865302a604c40438c3b087e31042248c251862054c29d8f1a82eb007411c4153810e30ec2268bf6828b1e5c1bc4139806a2b343c7411584d63f1a043c4bd0dae073c27581c103921b74276817502722e6c04384251492081c18a811507be126c26a861305f22c6451d8b3d028a0b2c1fe82c5174a2ba480882cd139d05160ee84eb09da2e6c33283430d9e1b740a28ba50caa13ac2768b9b09e22e242778b9309c20bc44e7811104e2074c1a9414583ba13ac2768b9b0cca0d0c2788b8909de2e4c27086190dea41dc3c587830f021f6c1fb84a8822b04e42758207062a021c524842509da2e6c2788b89152613bc5c98175039e07042708893174e041419b83310cc22cf458c86ef02a6051423389cf20222e9430c83fd1df60b6c5748795022a1e1c3c587830f761e04807846d07f612a21fec1cf09d61b7416582cf07f9119e1a084eb09da2e6c33084f1171213bc5c981cf09c21b74088827103c6074c3fd82cb059a0ff61628ae883a71e1c3c587bb0f0206dc23383fd0951051652481d3039e13ac27781c103921b74306829d174a0b140a289eb10aa174a103c4bd03820724103899f1125081e36b86cf1489021e25e86d70d9e081c5228207027213ac2768b9b09de2e4c0ba81cf0dba0c5417c833d067228ec59e86130bae037c07f829b052a021c4e782c5022209c43a082cd15d1175e10384bd07d7184c22a4207827213ac2768b9b097a073c0e081c90dba13c44498105163a06740cd8b3d07d6115414b860d053a2e941628ae9059e081c62f449f84522c6217cc15102a628ec19a8b1884e304ac27784eb0dba1ffc06c4139893e175c27682f9145e04442418893110605d425e86d70d9e13ac26a8613168a1aac18a86e10be61f243c3878b082e1d0c09c888b1472255c0b58c0904e22afa445c49f11061b5c44986cf097a184c35584ed09aa1b840ba8417066613044fa8a1112623f3413889fe8dc341cc50e45f38596224c36786d7097a184c35385910b1e0b3416981cf0dba1edc4268aec893f0be40ba86cf0dba13b437082cb11161284812849f05a60e2c2f9488b897a126a370c17504ea05d425e86e10d9e07040e484ed020a126c0cd819d1116127c03e83150f921e143ae85cb0b0a092a444c27712691cce4af84bf12ad126e36b86cf1a010be624d82f902ea1ccc44185a904da27fa24dc49b0e67073c72346b584ee1d7a2f9cff51759127e59d84bf1685126e17c8175097a1b5c0e786cf0dba224c43b849b147e127c1658275143a0b3c50286130d6a0b1c353821f1071127e17c8175093e145613a8a1c893f224c25e86d70d9e127c18a8a44893f0d043998893093628fc30c86f3090213b451c86e10d9e138427887c90f06172c3ed865d093e323224dc6dd0c0a1ffa17cc17502d2130444184ed082e09dc4ab417585f203fc24d82f901be13ac276851515262e6c5d189cf02a207642f98b3d180e0c8c3c58749010e05d22f9c49b02d222444494515893605a42f9449b8936041417c44a193be273224dc4eb09da220c4448a3a85f312f40e081c909da0be40cd8883111212f40e481c105f2066c4498bf711061b840e984eb09de13b42788a9317362e8c51d817102de2fb444a865d110a2fbc24d849f17e2292421d801d06720f7c59e8515163203a456083f504ce083c2504895897a07240e082f90336225c449c4eb09da223e4208ba71736130c51d48419132290425f8a388be713b444a42f9908213b427883eb00fa12f437081d309d613bc0e081c9112e3b7c4478ebf174e2a4c5c48b9b1922130c3308a3b033a0c5458e801b167a2c6407482f91582089c13383f50be5223e27584ed097a210444b8edf09da13c444784bf1125223e278888e913313042628ba0912f1b5c3678afc912b22244414893882a2e1a448c6d7097a1352447c415171d222e54884bf1531210625e86d70d9e166442086ab067a221442084bd09de13b482388869113105451e84c11739) (ReplayFast.packedGroup 6 0x2fcc13e4a4d952e26142448a8e8f1f2b3c5b043dd87ba28b43c78a4c9497292c62b4bcb905e102a5e3cbad16820c9c51f41a797562cfc0d38b9c978b05dc4604baf952a24d42108a92878306ec0cc40e1878203820e9c2ef03a513960ee84e4920b155c734487184c22412011c5dd00451b5e269887085d314ac17446718ce22eba08dc11b0dad1266380849890af16442c78277002214ca17cc20f05f1149e0ed8526845b00bc116452d90ae41e2272c4e50a592f0e1918bc6839312240e4413f81c604fa5dccfb3159129ce20b89c893ef27dc20b8b8d091e27224fbc927091e25724ebc94311ca2cf246dc9f714e522a613b801113ad219e22b845b09a610ea431c2c51ffa046225cc4bb087a12e242bc86711b6218c24588568e9f1d3c45440d781ae07525d7c28b06192e860718844973f13145b34a0d890e2e4a4f6c12108f1275e41b89d69353331c4f689a8907307944d5447f907211fc24689ca907328344dc47e98b221bfc41c88290fd128ae37f820f026a082451548e991d209c215bc61b056d2a9642781a494eb2a9453a4b7f85520ccc1464b7b8112022c013496792ce2602558ca9314e22a6473c89f4955b07741ad49fd93fa0c9c5584a5986322962521c66d14852a9676a8aac93ef27dc1938aa4931b03bc080802692cf2634193896696ef2a2c19389f296e333e41e48e2696af1bd41aa4b538072228a534c5cb145316ac2d6801293c3055453447998f3228a44f04b49a0ba2d2217cc13505f12d2681c8836968f06144244a83951629bc4f9802115052c7e14e845a9617172c466c5ad11991c5629c88928aa3154438a8a3309822dda583c1fd01812c0e0af84b486f334b411e8d90810700cc0418378862f0c5c1918a1096030a0c1854afd9b8634ac11e8d8e814302847a04af78456241a579c33f11df0a0c4774af18dea25e2576c62b0ab92b9e29988e78c56239a571c07b02aa058419f4add8c0a4062356c6ff0b961b543564ad98da21b8c2e54ad787922a9a56ac6cb1e092b3629183a695930cfc1418312957f332411f8cce954f3c8c6c94a91830a0bf419f4a879c9a34c411e8d9494d3057419f4a5394a638fc1e48d0a94a70ebc1d88d12948b0e640134595817e21240438594944b0cfc147890c943335cc11f8d78941b120c5ae4369948a2864506831f1449011e1b48046949f34bc1208d92860b0d3409383051d0529266dc8d210482361a4c9c2350466146c4c94a19862e0c9450c4a4788d225ea283c50716060c7c5a14a4586460ca418e8b0a9457087c51549bf937e2cd418f8b0094871bfc35449bf864a0c5c58b4995937e27144ca82cf135128be24e8467055517962f282a49457163c2c888291201288634985730b35281e5af8ab716c22ca47e68b0c937f40c416682d315c526c6107813504422b24445496f936229a45a94855938e26a44b78021137d1b8665386e110aa26aa370c6e117fd27b624589b493bf0bb415446798ae619e24ebc5830a65245648a833e8c971bc4325499f8a822d1c6f848e3862619c44714567806e159a4c9c00d070d25ae141833e91eb1b5418988f4928b01b46479016927b0a3c14d80dc923b27b4741491b81e6009a3b7c76f2025246633883129187230c2764917909e194a313c6ff0c4e09c248ac28f0625244636f81cd132e30ca429c08910a5243e03c82b0860715fc181490d8cee321a328c18d0ca1242e2708094919b16ac46648c5802a2312313c1ab074a189c41c4303860608d2171c70905c5242604383a4920f07bc0cd469f8d2a1a7a482cc11037a3ce4291849a9207163c37f85910d262406314827091fb1b4c17f82c491eb05dc19f48f38a32073a469c00b11a523c631282dd149511b637e846c91df0b6c7a248ed8ae619c429948e98fd218ac29948af915e2d62473c3970ab9239620b8b3691532b544548b5291c719d4299469f8d3e09c2370c6e105a22b4246ec0d5032e1152469c1ab074518a631686290a6523460af84b8919b004c5bf4651a09e024409484e08afb15f4138464f8c9e194413848c98aee14ca462c01d0251230e18081d491831a4c34e827091530b444d84133865226da05ac133026e22a2038c071016922e6510831d160d1f9e45c87e71c6a190471347e78c7e190c71546678b36199c299437f86fe1f9a45fc8c1117e33f2460c8bf0762387a0dac1b51c1d22fe1d783c919ed22f63aa88bba0e22db245cce111c1a18f470442158c7e14e410a48b78d561b4c2ae8828916b15c4278859a914322843698a4a916301b443d8232915f2b6416889b68267330c0998cf8915304bc6b648a799ce294c70448a5841e04d423382bd0ae214ca451c06b1f2106d60da8e329143181c44fc6fd0d5122760e2819d837a06721dec3bd19a20f246e743bd87760ef466d48959136225450d489b864a0c8c51940e182623bbc070879b000e1cb42c648978072024244ac3291669224e021854f20752246270809089c71c1477084e311170be41104883871619642a1884e90df033c0134849817e02f40ea48359a6214dc69747d788361f5a416c66f09651ffe06981288ee72b5c73f87728ff72d241668af28faf103c57847a3824211da3cac411081e2f2a3c7c41114851d6649e841715b908ee184823a81cb00c40728c7a8e8334846da816f1aad1c966938dd90482)) (q (ReplayFast.packedGroup 6 0x54571489b875222f2293c3470a4d1d3610688a48b2b1b7c2ca45a391362dda2d0c5a10b461d32573c43315cd328e05c8cce91db23b47ef48af85ee0b2645782c892d30b4c4b44ca1872a1cf20efc1df1cb90de61bc8dc49863070c0e58c3082e332240b981711a2d316e62d8cce993b088c61a8278991335a4705816f1a7d31e62cc90671912221400883d70a8a00ec2cb80f30aea31e2598c317166132662bb897f1eb932262cc8c89184e00441eb8545105132261eb85451d0a32220bac17504e124b6496894299130ab41738279044630d43c748c5991209e22edcb7f118a176a0efc1e503bd325e1078224842f085c13c426584ca3ce25bfc70f16fe176a531c217192918a63658a628abb1f3c14640fd843a048c07e421f8c5214cc417821f07261572648c8ed06212136314884c991f31ac1124c8d993a11d2645d05f174d32161cb847496e332145b84c899d663c3c1334bf797ee2cfa643c00f00763f52537cfc314391b8e537828c83a307443718754990b0f141e38cfc99030e4c2db840498fb06ac1ea4c7b82be137a63cc78f14f321ac4fdc82f0ea9173620284070096414a235c4890c3204442e6846a8dcb11dc21e86e488ef11d423b86cb14f120a6380882920f5247e8388e6f18c9158e2b18dd30a72373a39ec86b0815057e0af89fa89172ef4245848d13a517862ab85e081a31144068843a80071cf400143ad8312247a068c0d108b5067620583ad033931be6598dbc93d327a44744a7794ee0f42636c63d19bd31a60178035198131962168e7d18d524a624884851251318e6e38c5f9b8618f46e54b7d97022df420a8b6a8fbb169c3ee45bd8b7a09c2435c0ad10d52efe025840a97632ec45df4c4f881602b42ed47b5972a1ed45c945318d9a14c2206c6cb08192efe7278b6295ff05b46b04af595ea2bfc30e8bbe95db0e6c576418b94c611e20c1c18b030607522dec2f90b7930c603d8120983720a435549e98daa27a2606c0b91a452fb681f8d0496ab1b2c5aa45b582b612d2185c0e30ce20c2c2da8c0c96ab1b4c36d88e894eb18f46974a6fa04e28ba531c6d30db61b7c47445118a223082387c5750e1d29460d58532907726ac2508ef48b9f20ec745458b831222420c7c18f030e173a18ecc1b0b150c1e18e8329162d05d62bf830702ea13aa4fdc66f09750c5e18b89fb143926de021854f136d287e05c8892938329d44e08b550652287a4e0c32506462942167c8290d51050656d8b29059e2d92046c08d02810fde1fb8c30937f3ce4461497b921a01e44e04133826625ec4b64133864604ca1cfc39f16d90c6e4df8a6f14c60c6c5454895912a2fb2626c2771eb6024a534c277002229a252dc0930ca3024400a865094471d545c680b1074927ce53882cd14b525ee192897a864327cc1908a6294032afc66e45e5824a2802234c5e508d128060588c9685930b24500896d05a2288a617c275192530965498935083a29f260dce8706f922be1948323115d2dfe03981d4960b2cf45828ba4964b2a4c54684171269141e2838c1a923f03c40c08087004d10e621c8bda83bf07a40ef891e961300bc6664a479b7230946d54a1796fe0ab24dbceed0ac1269e2fe860f0a65206e22b8471185d11a6152881b05590c665928319091e285a18cc469148e26dc18c89a6942f285c5844c4b9d2e024a620c6a10b3130ee3808598814f029c58341178076045a61cc361060609c261bc1bd1d3101561cc8054986b16ec61a4c019802379261ac0b304cd30c67b38532985f115c22d846f164d26764ce8b60985b09dc1024c2984e206ac31847d99a661f646cb4c25847e361a60cc9d10b0e27522c9c5931b7130466458b3e981b07141334c0986c20d7c18187511012396c13882bf11853016069828c8b27164c6d5486d8b0e1bac436491b820e246a601c25b20ad30066c7823f1b852ffe41782b097a3113c1eb476d81021db24d4c1fb0e120d924b7c9a912dd11fe506847e971b20bc2024b599a6205b46b14b0997a22c241908b58941b0ea45064b85970a2e344e4813d166d2a8620d8aa097fb2d8427c8b2897f302bc35544ff89fe10ba4e1cde5138634aa54ec2b515392fde4a18419166d2af655e8936950f2a1c5d14bef967226ac2448b4089cb04442724a8789061ed45ca49c38486370a42ece03150d15e642e85ca80bb15e402e839313850ba614882e897a3285c5114aa98b7641ba551c29308b505fe374817e8783070c1e04a9d86b613e43c1876112b22b042738b8894ef39bc787440f9552103c54e487390e626f24d2c15f0975194e36f86d10ca5035e0c6818503a9034e06980d69173269445c8a7693d3239c41449d98b5a15724c5c6250ca5241e0ad8906930f2fbc009490789a6241a4c1c983130e2a8c4c54987890a12444c349c38af20fa22bec6fd0ca915e62bc857c8f1f1e3c5e849bb938626ec4ec840f13d12fc641787c28f1f3ab44ad84171715180e686878e88ff11fc5b042f18c060bc2505c0cf14152fbe2bf857b0c9d2a2649389d1150310844e7434d869a18942b849839502260c2448a8897ab2f5403c4bed96ee29ba480c34d12012f966a4816d1ae12f7e0bb84f0941b11fc50689ce97ab3f4c739496b855a25ac1544bd192b22e2420c8ba2979f1b540bb8914959f1b4c3648652834f069c51e427d9936) (ReplayFast.packedGroup 6 0x23ca46ec8e71af2010c6374199845606623ffc36d03fa09dc2cc9033118e2db401c890b0dca1ffa459cdcd1b02200c66b469f99b604c46b040978aa6025a0d8ca3116662dd40108b8280130aac17782d9036200241de83d7074a05dc34f8f830d2b2c0c3e185df08ad0e9681982770b32178c6b18de519ba37b4630902e808f14ac7514009836212f4111826b05560c5417382ef05b20b2c00486a5067a0ccc0bb869f0d2a3e0c1d280470a5a228c3e1881519ca40cc550899c914740cc5a284bd04ee1d9c83188b306a61e0c3bd84d111b914b681982770f32385481a87c6808f08ac8198f83168a12f413b852d008e2a142ef8079102a12ec3b3906311660d4c7e488dc8a5b3e0c25e899e874b40cc13b80bd18ea0db482383a50eaa04a423983d50c050026155852d045625dc13b8599097a0aac18a82cb087a24f400488a303de3f8c7cc8ca709da0f5447d8aa1150923ee13b8e1491470cfc4bd84de839f09dc2cc8ce8801310f4115897704ee166427981fd1e523cdc3fe8b070d920cfc189820b137e21142918383039e17dc0238c190bc600245d08dd88bef09dc5e5452da06602f405f80391146065c595836d208e0e944a2812919a627c43648f28874b00e44518848836309ac17382ef05b20b2c29685f703620e9235cc8fb152d06c61eb82ab067a1ae41b982ab06660cf418a903304ee11542ef8bc50362246440a8de90ece22cc6f585c31745246648c8aa1a06609dc06c8aa107222a3e459873a836308ac8198373168a09dc547822700f2205478b876720c621f41a9878b0f061f543b080c5091e08ec0d84a8f951e13d4550d03304ee2e945498e59149e170c6304a8f84ee2a1454b8e15072223ee819827715262a544c28a7103922a3a35cd033017a02fc1b680390d72242a1d2c45b074a17dc15583330a5a09ac17382ef05b2264c47d4a9f9526106c54a48fb92ee40cc19e8373168a0ccc1c48315059609dc22a84250bbe2f1453383530f0e1e2c3c187bb0faa1dec47d89190f3233944ce4919950a267a47dd03311f629f45428a071f7626f247dd03304ee23ec672879891f72a1447d8a971f7611945508a9e91f7283c21388dd083606c246ecb1917362b047a18a928bef14b413582ab05ce0bbc16c85f711ba24641eb48b3916623ec831491984ee3e4c3888af7067e08ac2cc82cb0702115421285df034e0cfc03c8a251232017246ec8dd07ad2d46028812891bb02fc05e82ab206600e463b8849010e1ae646e8ce708a917de15582e7074a2bdc19f852d05de0b641658f9304ee299c30187110b32115421285df034e0ffc738888f1bd640cc13b85e31d7e106c72c85f6834f09dc799888f1bd237ac2e181a6874b0aac296845b017e00e473d8c770a3221240438b51074914b629683d50d712f3e2e188928d730dcc0bb87c3160514b617382ef07aa0aac13b852d04562bdc7c986030f8641b45ea8bce8013002465f452d8d7209dc2cc903300723e4c30187c320da1b6c037852d19d3379468885e28d7309dc2cc80b716da178c35c8dd099cf11c40944ce5949e0f2c3a34b5188e21152062cb8911b22b02023ce491bca2a145a880791a5636046d08de71aba37546ed85d1018a01942b58046983309dc5298c19092233565d685871751306681982771831237646e904699a7214c090806d12292e866ef80ed1ac51ae66f68dd919ba011435c4ab38262358a53dcab314f5177e23785570bbe18c20c1c1951742060a664c6cd0daa1aa2663c6bb0c89231e13b85e3112a37222bfcf39118e13b211dcde30b8637920d5c1ab074901d603a87a50afe08ea628c55f0c91267e5498a71166231420a5c99f029508567058e051bee38c410a8e2c998b0824029802695af2b5c1e48e328bf717ec638882e9923038c6484cc38486333a660c20f026a3e1477f849a8b7b083c09a85710d3a1a4c460825f0b7932ee3a384470786293a471c29711c5283e5038a7c80033bac000432192fa3bcc44a42c18582044a183c321060e28cc18f8a0e86430c845454acd8f72227a119c233046a005456647198a821c62174c61305560ba422d4caf84d601e2653ceb9160709dc30143b7949e1d1c1db872494ab10b411249fd93fa0c941918a548a7b19cc6f6853d1bdd19ce29c85371be112ce5f4836d160508e68008dfd047219cc2594aef88222bba60dc599184e306a652cc5f154e38ca645c2431a5d15762cc88851d0a1572527ca4f1bd932162a28e848767341c1e583b319a531866f2863d1be12f2e53e8b779c762a52568c5991d7e270471741b1947a0dc45ce40dd8396037443540bb836202ea55fc8ab10b127b64a184f912b1239e55f8cfe8b5b16b44734435803a10d44f64a7587222e32376ca751a650ace27c8b4313562d0437681e509f2397456882b3135529461928f588b17024c01b858a941715c452842e988ae13441748a0b08752bb62548c2893e3289426f49ad8016005c650496d93e225b24ccc99913592b8e262895e8e670be411042618e662562038c26100e125a61c98bca8ff725a43fd48999132322a2e6cb210b99074e07181d28c5702c47c345b78c563212269c5b715d910e626984388baf1c1c2eb48d78dde318246ac32f11a921c60e2887084cb15ec132486f841a21ba464c20b1191044e0898010917b004413b88d6914b))))) (q (q (q (ReplayFast.packedGroup 6 0x21a432186411bdd174e3fc82aa8af7066c14d819e8acf1b4436c86aa807b040401e45138342144c4fa431d8b860eec18e427f87921d4a0d7c27f035d0bc6107813504120bc2277c97d09733b9c44a41af87221ecc0d7840a84ff0e4436686db1275017e13f805e896715d457c43099d52002203ac4ed061201d42bd8c0e88eb2f645fd41eb83d62cf40f189ce83d707ac41c4473a06609dc4dd81f5059a11cc3eb8aae88e740cc13b89bb059a284c5778ade87f71bbc3434117828e07e408b43f7880a102c0e58b7e87bf253c0408a30874331ac5df822086db2d8c4a3841916b50c865fc82aa86330b0c3bb8d0881bb071406e431789a61fa2183c2ab145e0a341fb8ee718b109f662d8cb68333280c518400985de00220c1cdcb029718f46e3409581c62632004c009012a0a6c4bb822b012e060c13582911f020f7c07182e701e6041c4228b070296112c26883d7077a283a0a5c0f30536038c0838845160e09ac1488f81193208ac1ef822312ee0b9c05b840d033209f42b183bd029509f622284790a3a2bf20ccc0f30536038c0838845160e06641eb82770565066613b888501c615142cb857517fe23ea0c1c0950012060c14d885d04d608ac071829101e6041c4228b070332112c25c83d7101211d20ccc0f30536038c0838845160e09ac148885d04fa08ac13b81990a920fec07188150d7e29e20ccc29b0d5e03cc0718107108a2c1c135829110ba09f4115903304ee11144e184b5111e37a46f585c31cb1060e04a80090536038c13b80f3020e2114583818308960f5c159418381e60a6c0718107108a2c1c17382cb20661abc50a8ab082970c5c0cc409783de067c0778101030502560048105001200dc16c809701960a442e9856704ee166477981770b0a0b9c03e903306da02540349099160602fc42484ef07ae0f541c084730b2e15c43738b3120662d1413b88fb02533c9483140cb84ee3b0204bc009020a002405f80bd0196159c2e9829104d621ec458884902960b9c16c80e3006e0b2c819827706da0254094806f012e3cc41eb83a10896111425986af111e0c645478ad0812f002401b809505b240cc05f80bd0196159c424836d0252174c135814b05ce09dc04b8cc92132180a04bc567052221ec13b88c708e2025c1de83070bc6372204bd0330ace21ec45880e3006e112c259888f1bc21e6418c8097140d052e004856705ce0a4416c85d303fa02f442480cb020a159c13588b1044607f403e9033016e0db47948f6302521b2c47c8f9308960f5c0a583bd0642237454145d385360022289c5131a322f92289cd6d1a8605bc71244b99de62fcc26f43a589f2299a167c5970aea2ffa106ca3d01b7106c51d40af83de329a02ec513070d006e0368f8c801309dc16c8009051e017405781ef09ba3dcc00d86af110a0a32057c05d00120a3c17382ef05b20b2c057826b041a0b3c1eb85451f0608ac0bb82770b2e3a142ae85751ece036c15883a508a90b3e7c1822b02ee09dc167845b0d2a2f7a167c545070e003c2ae420d851e08347c1826b12ee05dc17382ef08ea0f5c25c86af195210f4167851da0660362167cf0111fe0b3a25ccf8312ee270c47d80a91e5e1ae223ac2ef206609dc23a879910ba243c301447584ee270c159ca9f14f902be02e817700120a3c16c82771f060acc8238885015e0a341358fc70622305c28b870f00720ac41fdc3d70c050ace173805d1f0605dc004828f05de0b6416586af208e02bc15983d717d22d4c01c82b1012a01b4188826b074b2cc445143a1980223ea159c05d00120a3c16c9047015e1aa436586af20663e0c0bb82ef044602fc15989bd07420ef44ce43a191ce10f423a42b3816e0acc2b183bd11650ace13b8be90bed073e1919062834f106c45c41999b7a12544018cce812f2b5c500405d80120a3c10682e705de0b6413b826b07421c4402e81ef02ea02f40698b7b012e0f54043839502b21b8a04bc097074905d60f78198812f07bc1069033017a39ec069851d16f60a341fd812500a226f40e7405d87420b2c16c82ef05ce0024147826b0ba60f5c1ea82770e2216641069033195217944bb822b00ba12f426f809702ea1b4c25c807910ba14b20bac4df164e1f1c42e807902ea1b5425c4097a066370c15989c080bb0f5413b871108aa109481085e70bbe017473880971e65017613b87110b3201740d345e5870640cc05f836d208e2fa44858b5108e216dc63d84548ba7002414782d905de09ac1d083a50ffe0bbc17388c7044609dc2cc82cb206625dc47989bd0f3221743018079132617942e98b2708f210940d348f384ee16641738dc313862a7c44a48c784ee166481981cf118e30643cc47ff841a09dc1b6904700722fa473d80270a3a01b41468c170daa17de158860287433cdc16c82ef05ce0024147826b1e521b2c7c981fd04ee166410690330ffe25dc3fe83a107aa0f5c1c1843d0dba11e4144823311e6217452643a19f262c1c3fe80a512ee3ca436582770b3224f41de843d08f217dc1d08c19138524f613b8599118d246621e84788fff3e4c79486c900fa1ffc1eb838316a6025403683110a0e23cc7c984bd04ee16648198919140235640988ca513a5246654b89f514e22bc453248f38a0e370a3ffcf290d9a3e4c0fe87ff11ce0e961de83a491cf2fa473d8b530562) (q (ReplayFast.packedGroup 6 0x9b4369822505f20e821cfc2a70dfe163c2c88145072e09dc00884590da61b7c314839e88b31bfc2e38277070a11641c788c108d31a342344459837e14245d943978b8e13220a2c069054e05142c7859108b2171c13a8397099328ac112445984ee004442786050f6d0e5e4ca80ff0c260aa41568459066640820a2ca5d1b5a29f413b89470b0a09b413a8ab71652026c0f3839709b62d8417087830ec21dec2648144872f09dc4b98d20828b05a47ba8397161a1f2c0a2896489932adc1138e9111b22d6a1cbc67b1eea2c341148fd1099237fa153c3d7040f0a9c13685c707aa081c11242a7854e112c7c4858f04ee00442c88aa5088a113c03486ff2066088c148829b108e16f42b386ab116e27a41c9866d04da3d7406c8afd16490a9e1cb8277054e419c16c858f0022164455286132066171c1118ae707aa177c1c2902105561494460439784ee0a9c83382d90b1e00442c88aa50c2640cc37f84550d4a1a442e3818b07aa0aac2f0852509e10a9e81985610b22171c833858f04ee004455286ff0b6e14cc153839707a90a9e8338011154a40cc29285330c26179c39b82a70d2631f22f3c5330cd631f22dbc6ff095210cc29245618c2640cc22a86a5054e1a44833858f04ee00442c88aa50dfe171c0c5890107aa17841c7852581b230ca21dc0b90e290fae29c85f510021e9c2b090370a9e35ea103ca2b18d501a613b809309ba01a40e381bf185a1dfa0c4c3a707a901a62e382770126137403482f5185a184c22d406987ae09dc04984dd0dfe225c42f803900d239840c488910876081c1f580f91df21a8c22a443b89ba16442c7827700221fa45aa85b7118211145a643eb84ee00e40c48891012613742f382051699062613b809310be39842c7859109ba413c37f81bb031206342de85251e0210ec1f545e784ee024c00889030ca116f613b8011134e1c421efc3df036114c633787a51d411476741874d192913fe0d089f4834f268c0d3897c895b113c2f44435886a01f40614435837e1b4473a8c33086a073436f844508f2147221ac65300fa113c061442795b240f21d6cba706cb10bc5cd42cf92be256427f895684cb10141328406858f095c112428d8386071c46142158e060d920d1c129045601ee03d843f0612159c0d1840d01c604a413b8a6b184e221460d85971d0a20a416787030aea3d9c78b800920fa0f541d48f0f074e25dc59882c7002e1f9c146821480f710fc1848531081a038c094827710621d2c535865d1d0a0f5c1c18c31086a211423d807b14890c2609482770d261a7418489b31d5209ac53583d5110a282c1d6862f191d0eb65358309136609dc44282cf0bce0f52184c30902530f5c13b83ad110a15142cb852f059e0e0c63b869d02520a6c11285bd0b2a0f52094c3ad07ae0cf4349843f09aa1a747949033168a09dc44285450b2e14bc1678585084e194c18a807d04ee418c09486f510f9109e1d68bc507ae0cf4823843f070631dc13b84871e2e2214213862f0012285a213d04704ee221444343ad887e1b9405f86ed087e159c05e853101c609dc364826b1f8e109c44283ad07ae0f541c184ad182e1a1a1d6c0e30f461f0c1589099055a00dc1d68f1e8f473c3c1ea44278dda0892094c1291c29085621382148ddb10fc2b380088dcb038c13b8a6b1835068e56781a28d0f034c60286870576138234dd03304ee1d9c83182d310f9157611080150f450b3e13b82ce887f0f5c1c185450dda0f5402984dd09ae1a9434d855d06ca16c40718277110a121c7428bff087e2cc437246ed8aba0892372c7e710f9062e0c581cd11d10d960fd83648abb1a9426e8009038e0b6413b8ea907ae411c2a2844b0aba0aaa31cc6ed1a55121e2ba87ae890b170c6db44578546113c152443f82ba3b9a18fc1630b0e1bc42d3831f0cc610fc31c8880887f198c378900f0fea207c2e2863f0d09075e3858277002212140eb85910d42163c48b41d78e163a5c2428e750372075c75e84bd0b0a115c266843f0fae1fe437244578e163af474b8e75037206fc243865904ee024c0eb84bd099a1f5c2a287f908ae25cc44a829b1a451f5e32c898b159e316482085851192245464887d7190e0e1a3ebc3bd0dc9121e62c904104ee00442a18667106e193c3d84485890a1c2c73a81bf04ee004424385910b1e1a442e388e8890f1c2c74b84cd1d7a121c73a81d7097a1614372c8950fad05fe59a8b2d02fe286a243c485090e1fe462c870b1cea06fc0de82770022166c33385750f8a0ef41c388d30dc91fe62a283bc890f12143858e75037e09dc00885910b1e1a445aa838e890b1c2c73a81d71d2e3cfc75e84bd04ee161483384cd1306258c3fc84850266124424389fd169512162428491090e2e5a242c7ff090a10bc4f189ee890b26bc24289b48fff277424289e68ff306c442a848916b91f5e5b38b5f085e2ca20c7c739031e024a3e3c4510fca11523d9cc4f0cb91dde2ba87e5070e166c0068f0308a91c4633386ab0b35199e2b986668dcf12b421646e384f20d7411244b784460aa216ec2dd096d1b6605c8bce8d7309b47e246a98dfe172a34ac64d086a2912343c027043a0a320cec19d1d49190e365888c8c83250c20f8b3e84cf086c13345f7843209e20abc27904ba089204ac19f02ae0252289cafd0a25179e78782248bcb) (ReplayFast.packedGroup 6 0x142b844ed800a13b2275c00509d5138600284e089530014254449d800a127224dc00509350ff600283fc81ab001406a4343800a0d0a2a7c005106509c6002827083ab00140ea44d182a21fba252cfbb0862338a1b4c3690949129e0f1880e894b27d452c8a7a89171ad4301446783b2340a21ac92713a206b4540435786ae1f245d1442783ba40cc4d543fb883e10444a940098dfa181400286230012195a1e1c48b13390e160aa880c86d731ac73e8f0e8697238c19f4265875221fa121cfd300f20992101c0390925073631e8d64837f14746354179800a0022072cd331b96090c6f840bb80ae1d1439a80bb1f6d031e261866102a207743c587850e921e043f0817902f6129c25283fb018e161c072419f84f640a20a1c9cd13a225c4493886d13a904d6233868481870d1c3ee40598bca24ac6d94029923a3312002c34b0052001402c844f039a1b440df86df0892110c28484791866050c17789bc805330f45e98029079210d45fa8c3d026a31242888c3280532fac6248c3d026a00a45e980c3188600ac10140c380b21eb40024029800a04d40148039018616fc5f58bd3189212fc61e40c38186067a101c5c3097d067e002803900b206fc6538bb0833306647f7898f12e90216225819e80b301642138005010a10d45e98c83026a010c5fa902d0406217c44b8093185601840b4836b01cd01660428bd3026a30f42a784351906010c1d480b700b21cb43f68b1518860e147c043a18ff626644ed43858c2604a2042c08517d50d3e81986e0810b3aa481e8135041e08945e980b9005604d402183a900b21ca43978ea9084e16fc042423d80d20ba2042d01d017200ac09a8c3d182a10ec0318c49010a0a7411e8c1e863b0e84497896c81871b440df8e74800b2f4c09a8043184200bc002820f187a0f0c06180b700b21cb43cd822505360a745fa86091891030e6108005187a030c09a820f069e1b8a061c135005e16fc2684005863a40745e980c318420e1405c800518790d2e64b8134863b0c740618c430486307a18ec0c318860d2c1a7831d0ad215b411a8c14863b30840198c3d0a760c72298c6f91559149631f8bd6847f358c11f8d5488ef11dc6e845118086149431e85108a4b0f2c2c645119dd619a2287c67d175513c62408e5c89a30f0c157428184520a02264c719108512fe1e4843a896309dc49944779b1608fc6de43af875e2c4a234ccb7198633720c0c0890302046442444678d66331a1f6ce1504ee2c92039c07310d60fb221fc06d1d290a360e2828c87ef1a8421f43b5886a162a00cc01907ed03b61da80ec87d71c041f54071815a407a025c04b00e1045613b811488b30034452440f905e288a1a4c349187110060f7885287ef002c65041338266259a1f5c66b20890ece330894a875f2c3c20a8b10874307640ed81dd12450e7e1d98816872f0e5c70983b119e50e5e1d783c919d505c61918daa822b15dc2cc8c27022a08ac1cb822504d632c440980151c7208820b6c171191235040b68d6a872f0e5c80e8008872f150c74240f781ee09cc13a82e7072d0cbe5b384bf16bd03de1398f7d14fa251c18a832f161a09a413a8ab716c6108407b8b61211a2d7a1cbced117610e1660f80c3047a30521b2c545090e2ffa190c77308361d3a18bcd2f1b2608f46e343079536103a17ccb7d0f2a2edc20d8bb485d3151428742cf8e0a15e2153c70b0af108b61988b0c83633b844f28582800b0f0c29d800483172f04838417f9d422162002ccb3000a08b20a2c14505de0b9c17680690b0a062c26684d9077a09dc44a897303622a0c42a892f02fe1bd4792418b8596062a0e8c9731a45062e25e83bd133a2ff20a2c5c704da15141c3800f001a002c224844b087a0bbc17382d904ee0bb416584bd00d21614008859b18b21ddc7e285730b9205141d181d10eaa10040e281bd060e245473a83151f9e062c507896f059e10745de418b941e07ac4f6841d174e0d9459e41458a8a3164224843d0eee41042028145116a18c423b875e828b06fc73a891080d309dc00886ff0b1e164415381450fca0e1c00585c704ea01a421e869109ae13742688aa5031626241768201137a30cc31383f70ebd01a61538591028a0e1c13685c7001e002c3f286ff00d208941078a2b026a222c4d8868d064101a611182a70b2205141c3800d0b8e003c03487e50dfe19ec13b85bf0c260bb416c82ef06421a4c147833d1f121d7c17482f90f8e30cc5768d1112e6352c6a78d3d0ba20faa17cc5910b1e1bfc13b80110c5223a426981d110ae14c41f742e98b2226f43e384d30866215a0e9c95d124e250c09e8954828b051435281d309a2137426b86910d420a9c2c8858f0dfe09dc00885c704ea240417482ad188e0a9422080f3020e08040c589bd1866119c2ed8a790ebd0ba613a85c704da051435286910d420a9c03485910b1e1bfc13b801105f20ba42e988e885f3137414883bd12fe071e4b9897d1a4505160348145067a41f20a2cf8904ee0a9c30985c70b2205140e2875f0eaa1c3c25887c6828b09dc03482a7028a071c17782ed044609d413683bd0c26171c13b89730ebe3a4417c87cf137a25f422d829b1a85071e0e381bf0af6030c1de897285f309dc0088316828b05141cb85c7073e0be41c283a10d2611a21d0c511071d0be637f83970b8e))) (q (q (ReplayFast.packedGroup 6 0xf5c22485048287050c4c243ef83da03e480243b98dfa1d92120c6f50dde2f3211cc2411ac508de1f78237095e08e441543a7931a066a1d1c3a316b626e40188b5f1652251c5ae8b67013a13921d1c1d308262e121c6c1c113ae232c30f8a9c868b121c3918404863f022408c80d6863b163c0c685da86332d7c51384c316cd0b460348596858725545ae841d1725054e0bc8224829709dc73d85210a3200e439c904f04060e8c43587c481970b0c03483d514d60f5c1618f890a1606f42e3870b0ada09b417487c5051208941ea80cb1d7a29ac1eb82c31f12142c0de85c70e1615b413682e90f8a0a248208ec90aae1b4c0f98093037606e422585bf122a392464883691ab20b441d3844908de0c646e5814b02a50b461eb844b1ab239242df83d500aa112421e82d10c660c646e581539b8e14e466781531b810c667158df51c4e350c25f8cf885a31b4c16c85d285870b441618e8f1876140a168c5990e021a8428142c3819631e2144cf0f08de0daa138c59918821a9463c412984ee04a42cc40c98ede0322137c7051615094e833859884631a5c1384067871a0fd4033879e806700cc0178cb682c30da40b086bf0a6608c47b341e183ce07844c0421184ee00443008615106d08361658658827f171c09f4187830e022c04481190acd06ce2c7811f16f502560f78f7301c62dec04a81a0835b0b2c309875683530cf426e80690351053e4f58be1078504ee0a782290ba9008e33d85bf0b3226142c3803113562fec3c2875d065204ec49380930286020420c82491a8a272413c8227067e02cc2dd8a25121a29247eb828900461964370413b930a161c018842713560ca409d8f590d7a28245fd87850fc21a242f5878b0faa06b44e78f0d0c7a08444e941ad930a161c018842713560ca409d8f59085e27343778bfb0f0a1f8480689a10cbe19ec2df8599099a07f47178f330a1209ac03c8707177228943708e16827712f42628f93139d04362668f8882173aac47540e780d22d2406dc0690d5102ee13b8275128501fe0348602806302ec50e8501063a1bd403f8031146e078c09e835b144e1e1c3dd871b1a0902ee4fa826f05860b9c18e8031146e186437884a91da209a419589ff1422169c04d822904a61da419c83470ca2198c520407f863a01fc50e80db140a02ec51e826905ae27fc50889f5063e290413981ad0d25036e18e82d10a0102ee28a807f863a0b4c280403181b6289c0188a3b083a083413b8930806306cc13b893101b6289c18e8319143a40cc4b882d30dea078c1ad878b092202ec3c38743027600c47db810d021621d443c89f500fe039a0d9c319143a0c74819897105a61bd40f1835b0f0e204406d8a27092206cc502862f10ee28f420f8c5112622b4c2f581fd015205e45838e8316de102406980270072297218cc0db144e3af451d841b058709d451e41b381b61404513831d05a206cc51e84910c36157c32588190f1a0eac50e83b904df09cc49841b3863a043c1a2827712620b0c0f083190e7e09ec3b081b30d6e1bd43748a1d148209bc4ff89f50136094c3298227045205347358a1083670c7413b89310922302c28a40db81b624c40d98a3b082e40d451a41b3a0ce06ca06dc27701b61b3441887c11f0606ce52081b313e9036e18e8277147a1bc481989711e521f044188273143a05dc06d4501a06625c21bac44907790c7651f82ef0f6228fa0ffc58714a106ce0d98a3d04ee3cfc0ff850b1f121c2c498831d143a06ec25e84cd11d60d04377832514721e0c33085010c9e167c1ba45018c2e10a623c81c9887a0f5a0d9c1af146a072450e9033036625c20e4c1af146a17cc20c89308367161c0f18325083224c47c984bd099a10bc51c40db83c60b4c570878b0faa28ec06d848f082a140442081c9144e28d451b8391086210a209ac6eb0366204409a8645104e1b044fc41b38dd61fdc41281b28d2724c4254c4211475114613b80111199034622884a901a106ae369862303551a4606b847108a51a3e14e84548d0f26f48358cd9132d13ae154833109d51a1620e832e857f24c4571895883f30afc0ea411d83f20472334c5411d19197650c8d848caf08ac1884307860e1c4a200c0bd0801096e13b8011106d058e12d88088187058c061452782c6149a0dbc163036d194e0b1871e8ca3058c363464f82c61f6a314c6990d1e09c2313c86f10c5187e58289d703820b4c5398926831318340c442f587aa122a0c4c70504ee004430f82f5112e1f348328739119a42640c4461f959e171c13b838f0c3e188c049904f0c4e4264048803710cd189e04983d71e4e1d7a11ec23d090d18862a088430e2e399a094c12905e9182605484011f3115662ac8a4a8c073c5474945b983de263443282ab01a6009a12fc25f04f105b62c9816d13e9090668a82411aa9099e13c85b904cd06066978aff1b8d001600281808beb001460245e9800a29fa0c7c005031d01d600280748bcf00146044097800a025a0d5c005035515fe002857e8bcb00144c345e1800a296a2edc0051121174e0028c2881a700140694401800a100206bc00501ad16f60028bde8b6f00144604591800a28ba2c7c005168d162e00289088b0700144854577800a193a271c00509c515c600286208adb001445a4567800a2122043c005010d0e3e002838e8ac3) (ReplayFast.packedGroup 6 0x424c065805b1392060c849405b84ee249c2098277124e26ac0f3818f13a6064c06682cb14da1e0c3b0800b013a0fcc37a85bf130a09b47ad899102d600c404987a1044e293c42e8081103a010c41a83770fd61cac14d8e4900b5064e0c983d71371064e13b8413124d063e0c7885b03061c2c585418f90b6032c13741839372002c1de415f8646020412441138b0e2612066c7b1019a044c819815f07aa0f0a0b5c9271322139c4e4415f9b6640cc13a80cd0f620f546888c928297359c35a411384ee1c2c6258f3f00161c2c13a826d0b7e044c3d8816b02be060c37085cb1e2a3d6c0a5884b159206e4285418382d6057c136800b1492052e38585cb0b563a6c108814b055105ae005909304ea09b42df87b1130a2a5c54684ff14e2295c0f0809d05a629b42d487830ec2325c12a415f8e1609d43d8800b0b262174370815f02c6172a0afcb730506113c151414b88963e22066ccef019a09b41128c6b04ea09dc3d8800b02be122c1e1814b085a36cc7408b051926205420e8a851269057e0058f1515aa09b41128c6b0b7e044c1c083830bb2057c1b7821f0c020a1c25682a882bf0334136822504ee1ec41b581c108860162066c00b04da08948498f89087a0daa03dc747149204bc11c400b80161ec4177800b857a0b2c03d826d04ea057c13b800b0b7e044c2e485c70a8a081c1c1823d1d92166c820819302d6032c2b985610c2e060c2f582ed05b20a4c0f585d3019a29d42838b250382275c55e8b5715961e0c4fb87611712266c58c41838b3615842b980cb18b2410476482d90ba6177c4828a750732115459281c1134a063c26f8afd11da141c0c142bd80f609b40af800b0b92171c2a282bd089e081c62c816b05460894029874d04410af603d826d02be002c2e48545040e166c2b0816b044a31ac15e82a482d70f54005415f82ca002c065838300f609dc0b58c592082151413a85bf022604b4510838f05a2057c318903305b203646d9861f07ca29e20afc00b019601ec13b816b208215142cd8ec904da09d42df811314420e3c168831514ea18bc59281c11196057c8198abd068e275c0e086e103d60d546d987870f161e0c4fb87750ec22e244ac89cf15d22b1c4cd810f1a122c640db827b029a16020afc16b0016032c03d827504ee41042a282d10b7e044c53a81c11196275c5928a21071e18bc1c18c591d9209b418a85850596064c14e835507aa1e2c2ef8399120a1f540af8455097a137c72381eb1f9e0d744fb83ac86bb275c55e8f0d093e0e320b5c06900f504b613b854514420e3c2e3827504da01a42a28ec907aa15142cd82d1144231ac1448053057a0dbc3aa8897038a06f4564898d074e112425b412986ba2892005c12900f616fc08985450fca051c1c3800b0b92171c13b827504da036c11e82252082316427182210e9a1474373840f0b3e3cdc7c484cd074504a62a28e7b0fca01ec094812d028a05ac2898f8914fa0de45b0416b8aae0f1c289412d8a8a0e1c00686b900f504a62a28a2100f60e3c034829d18b24104168816505b2051431887c708de2c8c0a28f89091501ee2a2807b1fba121c0b58129019601ec0088545090e22141f8812c87f3032c4428545090e00441f8ca750f1d04b61f88c8500f6166461385451fba1a8c2db812d110a18c41ea83f9067209e21fcceb31fad0fc62cc807b0c2631e20b5c59900f61402096c6590c460b9c28a83d482530db48038bb080f715142438fdd05623e041358273206632147c181eb07e20d3c03d90630ece0fb41a081291b66355c670812d026233b467884f517122e8c56083f915c208a43c58b19036e3dd40b58030825316c41fd407b889e01ec094822a80f7151403d87e487e33e041b9c61302f1090600e806d0155039e13b801101cd064e225850882a70d3c1b9413b9cbe3cac1204033806633440158d2480ef21ac01380770ea903562a385dd04b5013e3b0877b027501360cb818d0322064c1f8804d0072080c73d900b063a02f4290845502a6013c06a8b7a87e3065c7ca8273176101368198197031a06140c883f1009a1a442c543f1832e06445b683f10c1a116a1f8cf95132a2c7c1c5c3c31b65064e13b8c551f12080c03783f1095614d41de8ad504ea169c0a38225071609b42de89bd0d0e064c63545bd95aa0e2c6498db28b4f0a7429ac27718aa080c03783f108b512ae037853510be169c13b80690022316425545a78aea165c2908c2710be14d403784aa85a315d4168859a80ef01dc0ea4029992a00a432643fba06609dc3b3887d05a609cc831436d86da0fec5c5841312b5167e5d88b230ebd13fe4448a9485e332141eb41ab8dfa10b40d582f1210505be06f84bd02de13fa1bcc4f506f1163e6008c1d138515b66e3855f991637b2288c3cb0a2108c634682308aaf068465a80308a2b327446245098a1200441eb854505d23164222882d0b323e24082888f04ea166c764829b1b8a0da414880cc8a130a7c0bc45018d4a1a8463c84d717610d3e3508659069d13965ff848a869f139435282150d4216f41a782a5057a0892272c5010d4219646d984e52066135c4ce45018d4201a435283f718f1139626b83a909ca297421e8487044a247c1cb44e58752130e24585af01b512be81989b8895300ac29b83c90db110be7c08613025100d601a8c5c87eb)) (q (ReplayFast.packedGroup 6 0x179a05dc00d048102c601c843e813318141dc409783b2109a00cc1b90519005e00b801880eb06e403a401f803e1162043c27706c901c6351830880bf15fc0ea405d805612fa026c0971825009610585e4801313cc026805f04ee40cc038866b001212bc1398a67004a0b34649808715b5009602f827709e612f4026807100120174513827314ce2d8c257848b09ea14c43c387bb02ee184c3e18389004a037c22a842508622b145ae4025809a13cc02f84f500ba00242578277144e09cc5338b630a621e1c3a1802508ce2d747d08ada812b12146dc400989e6017c13b80e900be40cc13b841b13a201c4026809515d60b3482d805f04ee106c0268071012a2bac81989d109f613d43a187bb1022129c819827713a20f241d88cad1e8e2ea40048b94812b106c3358277012a3e845ca4095a06609dc20d89d1027a2ea4043c17708d901c602e805f04ee01c420d8e3c80e301745cf8a2680bb017c13b808709e6122c02684f5097a056c2f4805d0f861b545ed8bdd087210940388123056602c420d8b9515d6117c3df878d012a02645d540b189e6122c02f805d0f8612f4026815b0daa10e413b8087056617a4038812317b610945ee84f515b62d7422f87bf0f1a02545b3809986b203a204ac4f3067606b41708a66810f13cc5e4405d89e6122c25e804d00be02a405883ff03de056c043809507c20f8c13b809908362de44c6860900e2241c2ce842d00ba10e41df8677056608dc58d8ac30452244a04cc4bd09e6122c026805f015202c427d84f5119e0262058c7550daa3cf204cc27716c607bc0ad80870712122c2f483e307c20ffc3048071085a2d7421c811f0cbe2b6c11b8f470c3a2adc3de80c280e32dec7cc405f89e612f45d880e709e6122c5d88011009a13ec27e84f5097a02ec20e8b67098a00c406382c301e201c41c4827505962ca41ad87870f763d1c56d82db0046017c1728b6480e303c424580111762056c2d78fd30816167c0388ab7013206f4058898d113a066c03e820314fa044c2c280f716522594116411395aa327c11189d902fd03c624580111762031c07885af0226102c03881cb0162173c081c149004503c62d780f10206295439e40bb809a13cc15f8bb10022122c25e80c70176033400880c7128e29545b6411380222954063c15b0b5e11f42188bdd096a1b4c36483e3080626341cd866f17ce115205dc4f3176202ec4a382ed05de074a05dc35101750136279804d018e1a1413b8260809b044c139811304ee013420d8b9d098200c40f784f3091602a425e8a6704d60acc5618fcd16363dd419a801b1dc9044e27984bd0225013627984f5097a2d7c2608031009a044e0738bb0809b233c02640e984e6299a026c1ad091602a40268db30eaa101c2a985b3134e05e2063c4f3065e106c76f404d993607bc13b80c120563a8c04585230a5e0acc600831f009901ce66a8a968047016c4e8807313aa050c01180c7139e016c4e8841500e6275402d89d10226031c02d89c91512031c4e7814f044e050c4d581ef01d202a47e087850eba030403e82491309053e0a781ef02d6031c4e7805b13a2105475c89c882d7016c4e8807313aa044c03e80c7028607ac4d589cf00e6275402d89d102d626444c283250eb6235c4d087850fc23f6c4e683310a2d05ae135814f80b6031c5444143818e016c1398a88818f3cdc01880c700e6016c2cc8927029e27444ea89850286024c2c38081099a35420a7c07313aa3cdc25e880500b6008c4e840c79e6e00c403989d51d7a26ac1938bfb00b6274405b8f93018e13344e640e980e605ac4ea407380b6274403989b901d2107c7c1892681d301cc4dc805b13a2106c4e74073a0ce016c54480730c26016c07480d903061d9a074c07313a603a401889cf130a053c4d5805b13a2301c3c587d506460dc477a89cd097a064c39d4183830620c45358fdc832719ac4c2814f1356016c4e880e90062301c3c387bb00e6274c309885b02ee3ea441889ad0f860f8c4e58389123611942128454830720c47f683910db61f7c2d990a51919053e02d8273086903a630984db10b60cf40bb80a103de02a475c89ad011602240aa85b88143016c3b3407381d2028403989a081d3181407481790cb103a603989a10cda00c437e805b13a2249c30280e901960fac35388d5139a12f44d5898502a21be45e140e980b62a22050c66d066a18140c7889e80e701cc26e87b9031e2b72039c605031e0ee44e6866500e62b34018805b13a20ce44c289ab01d21b0c4c88767044e30d4111865880e71bf4065860509ae1ee4353405b84ea26ac02d89cf0df601cc165819313a61b840c180d90c76053c7d08e8114c632544e489cd1342264410786650141060e039819300b609dc0c180690dfe359c30f4183930a2754039818303261b8416580cd00b6273c4d58277124e216c20b832513923bd441d8be1097a3f940ad88ab0dae0f340828867072618540bf419385961ec2039c05b139e09dc4938417139216bc06d885b0306016c4e789ab032613e425e8277124e105c4e48fe509420f5c0ad8ea11efe002c1c183811e2a234455f843907c201cc4b4419380b6273c0c18277032603644fb88510722002c1e6419390b6233438281830b96063e00583d68307016c4e78277124e10744dc416b864a261202dc05b1392) (ReplayFast.packedGroup 6 0x69a11fc6150a92033e15f8519206609dc07185450a8e0b0c30582ad054a033c01d86dd03fa111415989c304d608fa161c54702f10afe0388ca8857b35dc2308dac8573170c286853706fd0aae81982770ee6050406e84110ffa0e8208cc1510af9001601b80050232160a076c3bd14f903a61bd8bfe81bb40cc13b8321040d023e00083d71b8a370c27a8b6120ce3efc8428f950a0a2d940118319037206ec2448f6516b900066678dc30002372400780291b5604dc1e380dd00e212ba000cdc3199e0f1c15584491b8a00041558dc70a6e113c6ac8547011e37042c28dc3199e170c27a80ed1b7e0ae46328e7b04ae03a469142b9999e00b46e38dc3030635e2155cdc71b9600042c28c5f0b860ae42258dc50d5e19f45c182af1701023e04784451ab1023e06f8443057100060478dc70a6e0ea46e18ccf181a170c1558dab026e00047dc42ab9b8e023c6918ccf09520aaa047c08f0892112c15c408f9b8e170c2c28dc3199e371415e84f5011e09dc7c98ba2811f113c2218d590262008c8428ef91db62e8c0478031096a1ab444c42bd9b8a371c2e185851b96318c357867d175a3c8428742b99b96371c6e18ccf1ab20ab428882ab844635e2074c85d01d1001e003845c851304c46ac423580520372108c211046908f60148c3e84230d0c19f41db862a0da4099893f0592297a0a5c0290295071e23d81c683af00a46b341c79b6629244c141ab84ee004442541938022234479e8c7e83070f2c09889b682e700a42cc408d850e2d8203bc54300521a8c2318c57069500a603b802907a901de0078277002205cc0c188830b8e00a424580770326344404641938816072c0c98872811b05cc24580290b8e102c13b8011001e02340078db304ee00440b98183110630ba0c1c02904ee00440c1848a82e705cc7c4802903ae34420b9c5c904ee3a5c0498f8904ee075c4b98d2a825b076c0f38a1a813b0ecc4a84077805216bc3d98b22807b026c04e8ab88053002c1eb800f14aa00a400782248053003c13685c90b8e04b413a82770022014c0b9907118d631942a28543024e247415c84410a0600a41da800d00ee40cc83e820080530ef415c862f04ee004401484c71d0200f40e3412d84da04b40078225085a06ac632412d87ae003c1128277002204b20dfc26d18d506ae83885af08de16dc1368173071e31ac37382ff1f423b4a0b9c55b001e171c2e4826d037d03762cc9067176216648338545090e1e3c2cb8e6f0ae609c426a827880d3003c154817304da171c2e4849d035601c40088545001e110c1c18069047a03742cd856107aa0a2411241ab82e611247c481ab0d460ba413b800f044a08b42cf41ab801e0a8a0b9c00f1556166207bcda50556003c6cc80f700e216640d58d1f042200c40b98da90c7e16c48338fbc82e71a843518da302e6366a108c00f035a36620d5c2ab00e2166400782111b3103de0058d9d077614ec155800f1b3203dc2cc8c27199600bc27b854d0e3a35d46cf9071085a1b9c0298e830b7606ac0a042ab801636742df800f1b3214ec665854d0f261e9c7dc8da0851b2db4155828d055f16fc61f8f21117a28a2155c00f0f610a36245804906d90a1e0048ef484fb09dc5bb426f937a36ca130c48d09f1095614e817884a7208c6f842419ab2270c0988468847f31944de906b0ab9054e13b81530b3108de819898284631fc46c240d5987e0354790422da0e239bc3734229869e3e0206ec0dd13f5068613b85e300e612440d0421f9b66291c3cc4211835a024a105cd570262008a0d0d033004505b60d0816c840f40cc64941e18e8e2a1409b8a4883a3300480b89c2839f038c01c8384833b08fc6ac4035806a356a0a2c3331485003e0e7800b07ae0514005819d08b60a74007419d8536003e0e88105039e002c1eb8145039e171c2e4859103c20744005826d03423f1c0ce800f0cf22a8c5dd400f83c2073c0e8819d0ae609b40d08fc70a2e003c2da82070556150c2cd400f839e171c2e4859105b2078413b84930ade003c7ea419d83a2068416c82ef039e171c1c7820b1e7a2f6c2ba85df0339082e0e781d103420e3c2e48e9705b20bbc00583d704ee40ac22985df0b3d07460e7806900160ef40e7800b07ae09b413a8277112a082c7e381d08417073c13a800b07ae225413b8093001600cc1eb8223039e16fc691820b194612c2105c317092a0abc6de420785b240820f0c069039d074e6c08cd71bc610ec6f341cf83c2074c1eb81cf0a8a004412982f10f1e221461387230cce0d1464e836305e60b7c2e941e183a60f5c0e783f882930e440a441d384a62ec40e7c07104a605e42a188df110a12cc27241c58eb22b7a0dec1f507ba0c9c17c41a384fa0f2418b41438e12050a0cdc07b0045064e046840a814b07bc0e280a3014a0e9a0c4c1e317da29b20c1c51b0a5615d45c6417f92421dcc20c83a0816b02d4453416f96020da20b5c6130b31056e1f681cf0f8101c67c0861302b63e041fb80710819056e7c081770462068a0a8c40d069e190a0a7c35f04f1052620287230799050e427865a827b0544293411d9dae30dc08e41258ce626da058cb5301622452091c895026612445e3411f8e0a06245348f20822712047f48cb909e103c654a8935083e29f2074c07d02dd01560928054818f14e429240c384ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2a402f801b1801011601987b104e6012434d403f84e6012413b815b04e60da40199033007e01140ed86db056222bc135828300f20c32022c27306d21b5433a867705623a8c02f403f9dc209cc1b48033007e01141589033026601246578517061a0c44141822b205627cc26f888f0d61011607186d507fe16cc2dd8c71181e0a2c5ff403f84e60da40719033007e1f0c12186db0daa19c40ed8c7117e100fe01f8273009209dc1e781bc807f09cc1b4804904ee056c83687c304862fa436a865680671ec4022822504d633343d88033009240cc6d983d501b231ac639820a80671ec4019800b007e01160249033071500fe13580492066089401f80bf017a36cc1ea852d01b231ac5238127060a13b201fc0490b2614b46d9403384e629746d6803f00c601140698033022a01c405b8b09199a361c6dd84ab0cd215046d8879110061e740c58d76807f00fc6d54063807e36ac0698049006612ac83682f4808b034c52e89b3044a09ac022403f81a60c540718a5d044a09ac01f8045808a02dc6d68ccd1b6e2bec6d740458a8601c483886e70ab61774074403f81a629741358225045201c40248277016e158c6d68ccd1b7636d4584866919661a043cb80450f9636bc05186e7019e0a0c0d3403380660c5402f403381a601c40248a5d015e36ac69080d3022a36b40198ccd04d608ac4bb8277016e0ccc2948c5700ee36ec2a08cb3057a00fc11088fd159100ce01980d3022a02dc19f867b0d460d3c6dd8d211b0e018c04184c90e82174414a80f681a729741eb8277012a2d8a051c1690012132a04fc2770f69014e309815080930894104826b04e6027c0518c6b0092014c7c98f83030e112c224896a80a7089404f81fd04d60ef405e80a318d6014c139820907ae41c452a86e7040e1024304801b024e034c2b3815301da291c54882fd0932059a051cf9304523e0c0fe8ffb04e60f540518a5303423442051c277040e178c6dc409f809208943fe827304d63e4c04f80a307aa0e7c103409f9e521b2c7c98153044a2c1c3fe826b013e028e83881c906d5027e6d9897720660f5423d81c7046e396c43885f10b25023e1d4808e813700845b1408d885e08d2043c273017e081c1ea8cc5019e0aec270406781ce09dc629405b805a060a027c9250912252201ec24f04a2026c04f854b20750086033802114fa00a4136803d011a028c1a88207009e016a033c03d014629f4192808d06a2081c0338dab007a29f4043802080cf00f453e802104da065c03e808d01460d4410386ef064a0d543c2875d04ee16fc1258245010e08946da8ccd1b6e19f46dd82970dce36bc09680671b5a080c6d8408785da016e05185bf010e016a010c03d0042089c04680a306a2081c3778a7d064a0d543c2875d048a09dc4b94021821e088c014802104ee028c81982b5011a0d44103803d0dde29f419283550f161d243ea8f150cf616fc655885d149e1d1c118829d0536046c3398e49143d046e094891507be15440a6817b145a06640ef410f811a028c1a8820714fa00a413b810f01262922087ca7d044a02340518351040e0084819826f04ee080401e86ef064a0d543c3877504da19ec03c8dab041e0cfc18082fb1d6e08b4438824303aa258415b81c480431c2c051803d04ee25cc018802107ce2d7a027c2ed01f207b408d822514923f8c3a8403d82da00f401486a90b7e22f4425403d82da05bc014826d212602340518351040e0d0413b85a312a22a2c5c18a3315762dac5ab81e7007a16a43c3878b0f06202c3ba8761009e083c2738b171e2a089411382d905da2b944e3810f1a12067c0db416f89b62d9a0b6c4c316cd04b66668b4f1b5d029e0f4812d1e6e2cba051c2751651023601482ae810f2d8c043870502963c9c043cb63064a04ac7ad83c30119017e0438225009b25dc115804d206609dc00780a310ba029c139826b02f20a7c149805f03fa1d9c0ad8240814f003c051885d045609ac0bc881500f20a4c18786d50561028e4bb822b009a27d413b8a95001e05e414f80a316b2170c0c040a3801e371c2e18dc8810f029c06782d912ee029c0678ebb0ab6038c0438071195214cc13587b104e6014c1eb838302de028c1b7836b088a10f40b68b070d3505be071802712360a14151408784d61ec44bb80a7019e3aec1158273009a40cc13b80e30dce41c414187fd102a069c0b78087043e05c65b8820682df38641038daa819f09ac63540a787aa033c053822312ee08ac026827701c605bc4d481a3060e0f740fa847302e1068e2fd87c282df25dc115804d02de3ae412181fb01ba08fa0b7c277060e068c1ee40cf814e088c06789770456013413b80e31d762fc41ea830707ba05bc0d1c1a306520c8c17c821503e9068e6d588bf04e6081a0b7c27707ba26a416e88f10d8a07d413d81bd05f222fc23a83ae814f088c067822b12ee038c0fe80a7051a21340d183d502dd068e02f828309d905be3fe8ed112ee08ac0268277047e05bc10381a304f905be76882dd0e0e23c4312834d0caa05bc42e82991b8e06d42e18a94851b07f41118ed1045615c40538b0712ee013413b822110e20f5411f828d0556156442e428d9da20124215423f9b560e5c27740cf8446033c15f89770456013413b823f022a150c5b6815304e60a942b287c305190a961038dab0972) (ReplayFast.packedGroup 6 0xa462285af001a007405680d70f8a0e4453083e31662223c17580d91c4902c60aa85af002e075c37f870d01620a6c36486cb04da08941ea8c6b0c4e02b43e28079020a2b220aac5af002e0034067403598d200d20a6c0dd206a02f205dc15507ae0554027814d044603240438197020a00e4057831d01760f5455484710d1d055602780dd010e065c0c68504809f003c78a8087032e041416c804f07aa057401c831d053a00e4094815508aa11c439b89df01d505761eb804f810e065c0c68f5f0042122c2d79099015e0ef2002c005009d056e0028c24813b001404e4157800a099a0aac005032500260048694828700240a14153800a19020a8c00502fd053e002814e829b00142fc40f1800a03c2099c0050b3d04b6002858e825300141014127800a09c2090c00902c1046e002825e823300241c24117800a0db208ac00902b9044e0028216821f00141024101800a055a07ec0090ccd03d600285f681df002408b40ed800a3272075c0050bc103a60028bae8097001402540e7800a24b2071c00518f1037e0028bf681bb00145d840d780121cf2069c0051251033e004891a8193001439c40c1800a2af205fc005038102f6002878e816f00144fb40b5800a275a058c00913c102be00288968153002407540138012004a052c0051839028e0048154813f00148274099801217fa049c00518a902460028fbc811700242a74089800a0242043c0050125020e002827880fb00141004077800a20fa038c0051079009e004802680c7001449c405f800a24da028c00512810126002894c808b00144a9403f800a2562019c00512b900b6002894e803700144a14011800a24d2004c011000b002479b801b001207bc002802d1f3203041608045014900b6139802d0582002405e8089011640cc011801b000a0b2c13b81eb20c60f541c48033062a035c18f803f06ae04845438b951e9e2baa019c01b001207bc01683d50712017c13b9063000a04148198023059600cc0e78399013e0624306887c807f006c1ea802d0012022c160808903de02f406b8121013e06140cb83152066008c00282cb07561e143f083ed020a09dc1c4859500a20ff40c4906f08aa21f42bb85eb0c52197c4568b8f082a2e9a016c00903de0014082801b07aa017c1ca8033053a073a00dc00903de329c02f8005201605e2004c273001200140bc8049001e09dc12a861313823afc6e44009a066008c0168005007e018c004903518cd00260248005059609dc139801b001209845334063890600fc0028179059609cc0188077168239e43098bac807f00c424786f303ca00b400281790bd60124165827700c6397408987d30fa220443f086490c8e00fc81a8273074900fe319803f0d761bcc00281790bd601c42e18683173101c6002827705b22bd2031c02d000a05e42f582cb0012131426083d507260e441c4807117322e44470860f0bfa14cc1f08bfe805b00140bc802d0c26018a016c005059605e42f58049206609dc3b382f5071201dc43e8071091e017c221844f08921f040ec8d0d001e02dc6b88e431c8a343c7208e5d005a170c29b87d311261dd477182930192381a03bc2ef000901c6379846a80c7012413b87c1098a3fc202fc3d7077a006a026c131196d01267c1827300923e4a00dc27700362d8a024c04904aa0012024c277009a017c0248b6280bf00141ba8178809b017c0268b4300622dc41948a7080bf01340188b7106460c9c54c404d8036012600280458ec605e2019c1790009006e00d84370065006e02486f90682011401981fd000a0b2c819801b16ce01340118b5f16b6078c1d586610b4a1e0c3c285550c9e1f8453e832503fe22b425e863501ea2d92026c04504ee178a00dc04504ee01342f1801a809b01145b3401b80661a2c0548033000a09cc3fe8049008a0b2c0bc826b0bd6006c029804d1129014e4108770809b0c5418d8293177501261398b28808b3e0c019c033091500fe1b98004806700cc0028255009900ce13b8bc9000a09cc165903316c200fc045808900122ff41e1803308fd00fe139827714ce2d8437b807d000a09cc00782cb206609dc170878b0e92008c004803117fa25e41e1847f161a188c30682b3064613440be8b5f01be04c433b80991fce333c25280b1103500ce2008623073a1932002c7b104e6001418a8033009240cc13b8b05007e299c1e18286807f40cc019827309d2012434d826b007e008c002807100a6017c14a82830089017e024803304e61a6c029897700e240cc274826b007e008c16286db056201e40f04053800a08944d9803f009200cc139869b01fa0ea4054826b003606cc82383d700722fa463b808711ea0ac2022c81500f500fe1399033007e00ca002c033000a40cc139803f8f621b82002c033206600fc0d6827301c6008c0028175011602242ec86d32006141c05a400583de040407786dd0112001201fc03f008a014c8248b6f00c601c4450817704e6038c019804920661a6c0118b31199e04bc02f8d592132246a029c053007d018e022803f04e600cc024827711e2081c03181a720921cc41418e810c5a087422b826480c700cc139803f008a23c40b84045807e09cc0198049008a03743038118808b01c401f8273006640cc45086e0807f011401f8ccf04e600cc819826b02e61ec46e384e91ca6)) (q (ReplayFast.packedGroup 6 0x2008c05d001100366018015123203f2004c03107aa0f5c010812504da002400683ef002200041b488ef18d6005a008caf305da323a006c00900620f540068f0f0021005e004801185da0892004c03107aa0f5c00683a904da01141118009002208cc015801d006a00f406c80290b7e0a6c00b403d847a038c00a8c02806b049c09280291386036438280d500ea0c3a015c0e707ad00460158011010d00ae004803100520074542816501b1007600683ec80230024022803107aa0f5c006826d0072049c01480c907da013c07180a3062203640e84009808a088c01883d507ae00d40068021024e049400880290b7e0e640048479038606ec1f6802b007a00740278039020a04b432e8119033a19cc02d401d824e008401e822300620f5c01a83a900522a140b3857b032a392411c81310892007201ec915010e059a015c031024a002423c81c307aa0e6402282230b5a0f5c01a8021024e09b403c84bb01ce00ac44784df1bc2008c0988d5f0536023c067838101fd00ae092800908f2072c0dd803107aa0e641eb802b0706022a015c169006200341f68125001211e40dd81c3008a07ac01f83d700c200ac04283c08057049423c81c3024e09b403c84bb044e042411182cb068200c401a83a9062a0d4c3c587830f0a1d843ae8245017200ac0208043036e093c6be8d7f0946018a012c63d01c90026018800d005209b406083ed008a088c2d682cb03d600fc1eb80350752049c09280110b7e0e041c18445088610cc004867302c202fc53687830ec200f4069806f004900f6113806d1c9200f444980b90c7101160888030807f00c400680b4806b00c40068045016a00840188045006a059400683ed007e40cc05b8cd6807f00a4136800d0e8e089c5d3803f0216031201ac03501ce0114018800d0052019450083ec80cb00d405d80cc808b05940108031006a1c2c0aa8c4d1e7e049c0148f5b1cea06e4022805d0e8e24542748ccc80bb1c2c73a81bb1f1200c41ea803502aa04946018015123205aa022cccf06d21afc1c0825a806b0f5c018c0110b7e026c1e483c519ad008601086ff01b605740a540258fb218f4542402187521bfc0eb80db00ce004401485bf013204fc0a2867302c60084111828f053600943ec82310e8e08e41bb827f00ba1f8c68e8d1f0ed60a02010c3a90dfe075c0108025a0ce0fb2010c0db013205140b1807f035204940d286ff03ae0d0c033867b002200a452487d90c7e034405f84cf07d234a40b68d30802300840088087008a0092010c021002202ec0148031007202945538dec8063373c00880290a7e021c0108105017600d4012826d04ea0ea46f68dc70b7e2a9c1b3856900360df419283d8802300440128031008b00347ad83ec806334bc0108153044600940068e73002205a41d48cdb1bba360c0328043017200ae01583d2802300c40088d2f0172336a018c2750062025c00d802104460494014826d004a00341d482cb149e15b42af822700f208441a9878b0f061e143a487610eba0114040815f197a351c69b856b0086047c0628f3f0046378c7c483d708961a7a08fc081082e1db45c383db1e661ea425e872d09f216340be40258042009402bc2ed0045009602b812b0049015e08f803104ea006c0ee808704da00842df809b059600a40a4813d0646293c1a982270f061d840ad8023008a020402b8cbc808b017c46c804482b70bb4010413d829216fc0b8809a823f056c01082ed1f2e00962458021044616fc04d8de3027a0f0c506811f09a6308c012815282b700841768de309b20bbc1e141538052293a010c0210752054c0b8814902b505c6744801082a700841d48225019a054c0a488ba82a709d401083a9044a0334014848b0b5e29740928b6d047a036c0df81530046395c0438af30ad9054e00d812b05a62c1420e8032827b2a4c20e801080430084088c0cd07ad04366d981311999039e01c80a481bf18f45f18807092d006e00d906701cd006e0b8815301ce09b455a80df16723cfc0118a71022204340188b4300362cec537813c82e3039c7ad815382e2054c018417182e605a40b880df003629c40438c11010235348198bee82e305c40418451047905c61368b3f14e2039c38385031e4e00c4073801b20ce13345a1886d1675054e79b80e681bf037c59f80e702922cdc00d8413024a2ca42858f89037610a206fc0e70b7e037c0a981af1651039e59e801b01ce006c59e841d1651039e472800d01cd02ce2dd80b3058e3f5a0abc10102ad05be163808282db15ac15c4075838601d20b5c0290af1034e01488a8800b034c0024167801e21720b0c0291e41029e0f380a6828b00a40a2415d805206aa07bc0f71b4d055601485ca829300a4849412780523c52092c02915a9048627582ac81ff0c540904075803201d207ec029054d038e01482ce81af1bc42e2400b801605ca068c031152e0204019400b8052002c53580dc801700a4613800b0162165c7ee80fd0aea037405e80e3024e05247d4869d01a102c6014816a815f21f4169876680fb00046de401d805216fc3a38a4f024a08c2006d03307ae0334014909310a2311406c83d7001a0ea411180290b5e16fc00b9099015d005e7248d2b19ae02e400889c3053a074a006c00d0b5e005c067400d83ae1c3438580ff020a01f405886ff0d92) (ReplayFast.packedGroup 6 0x1a7c147829d003e337466f863d00c9007e34f802100ca007a00ec02b05de0074014807508d2016a00ec69f051e0a7400e80d1004231b201ac0050f3100ce34f83c50136170c5598074805b004c6c08de31bca335c2548d2a8057013468a40198032370a014c0291b02378c2548de480531a7c0988d630952354a00ec01d196d008634f81310399007e6f280f704a6358a00ecd151a66347c69788231a55006e0b2879880330a24667400b8002002a00ac5c30a6e09fa009c3d501b20e440144011802e004475e8ac08023017c2108014801b017400280168017010417b40078596001c00b40098a6e170c3a9400780da02cc3704005800a001c66b83c91bc5001e0028007078e336a003c3c5000b09a4002801b064a001a002c0050035001e0048b66800b001c002809b0c66081c47b87850eba002c20c8001048e089c61a8b5a800b002c0038633040e026c028807700e20034024906716ce0c945ab87890fe6004400280d7026a16942f685ef0b421eac211400596ae1e348338b670682026c37886370b8218f43288053013a12f42818505210a1b2c0dd8fbb0009004604d809104750036279802a8017020c004d0670055001e000800705de0892003c011000e107c01940078002089401590670106024466e82ef012600b4015906716ce020c04d8b33014e0c9402784190f0a2da43ae8035044e02e41244003844a0006003906702e600840018223000e419c2798001001a21743a3800b0752002400b825d149e007c54281e101be111c0778223000617ac0048659002e00040068e6f0039002e0008097000617ac1118007149e18fc32c8a8503c233944e2811d1d7a0502001c0010446008400c80130016000411180030032001c83380831a61004e00980a2801700040108019001600341d48861076d002e01b800680070004001801900161f64150885c8027001c01080cb002500860038257006d004e0008bd10fb1000e0058001000602443ec400380060a5c005800720ce00040b9885c8017001c12b800b1da2005a001c2a30026002c0018019811e001a001c53f000208e465d874700f6000c223401380d200040a38009002e095c0cd40099d7a001e00480070017095c00b832b0185001e003800d005239bc00b8c6b03ee088c000800b008d0026005800110ba00a4003825718d6005c16b8814800f001c1218028800f001c005800110b9001e000800d000e00a40998b210b9a101c2028c810c56088c03080ad0db602641e8803b0c4d001e12b82430606006400b806100420d8400483488003000401c83d6800301bc0588223000e095c0008085202d001e111806f001a001c0d8860b0026050c0394007807a088c01c806f054201140038d57077a081a003c223008a00fc02580390a7e003444d8207199a36b46d98131000e04e2022c081007b088c01e80850b1200f4768800b021e06745238a01025e027a01ec03900de003400b803d0162011404380a91e6e39bc53b848a808b005c12b800d148e28040228e6f014204dc6004045802e095c52380410072003473780630bae29dc022403980de00340468449011200e4111806b002e010412b8147148e3004737808b1f7e018a01cc223007201bc043900b031a01ac0208f4d01d60fd4033406b80de022401c844900d50226227806f844601bc08782ac80df088c037808680d70224043806b163900de75e8016803b01040318096801b007404886cf001a021c01b82230542028e03d809f828e008a04cc09100f6330401140939d7a00aa006c03704460034037c191028e040a006c00d04460244367877d008f0784011400d806e088c00e80910d9e065c0ca807b001a008a01bc0910d9e280442e806f0112021c094803702d214fc23b819d01c2300200ec223003a01bc0448037010e027c36782ad0126063404c804b008200fc09086c91f9e0aa481085f517b6011a04cc01d00de022401b82ad01030cdc043401d81321b3c048885d0146025c020803d0fb2293c31f8081014a007483380af032a3ba2057c0650122034469840a58d9e024410680968103024452782cb0cb21b24048885d052a1f6431f801d20ce1b8407d80f901020cfa051c6cf01221f6404b8a4f0c7e217419b833901460b8c06880651a61028e36782690122293c3a38c6b0e4a1f6404b80c7059618fc1a887ed0ef2078416a409981221b3c527809705961d1c5428659028e394a04bc22314910246005808fa0ce05ca045c19d140204c40504085810a0cb4043408585ce0b5c04381590a3e1b24188826906ce148c0f8849b0449020608a831280073c743cd87270102000a041cb670b0e026a036c06d016901fe126801680f31844390821280eb336c2e18cdc800300040b740738002055a036c001015d019e000814c80cb0004039406380020542030c001029d017600080f080b7000454a404f800204ea025c00102350116000811680830004089403f8002040201ec00101e900d600080ec80630004074402b80020372014c001017900860008262803b000404840178002020a00ac001158500460008ba8801b11340a3400184ea0002004c04b0ae207e4399400184da0494093802100620f5c1ea80090e163d6c7c48e7502aa06e40dd8001001a24545648c8e800300c41eb80091eb61c2c73a81b90042049c008831106d2))) (q (q (ReplayFast.packedGroup 3 0x62002c0050036419c08281228033088c00b801904b20a6c14f82ef05da004c8338023020a0da45e3810701e608bc244802700aa236c012856c8033088c00b829f05360a44082810701e6006466480aa80330da4654830a802b2dc46e3807d199e318c6e5802f0c41002600b8223049a00246c08de31bca005466b400980ae00cc00c82ed05de004c02b869f05de088c0048cdd20ce021c03281f30c7a0fd466f400987521a7c00b824d0262358c0048d528033015c111801d00320bb41778017006a006417682ef044600b200cc0570446006400eccd7005234aa00cd06705de088c00e81f31fc6007c2838018803f) (ReplayFast.packedGroup 2 0x563d884e880230864008401384360042005c0131b6500260868d56800300143d88009054200141128001028e016c00580948013001402c822500022a5a002c2e700120a4414d829f0a7a005c111824d000a378c6f28cd71b42370c6f38d810cfe010c03c400585da0bbc00b8009053e0a6c00a8005021e)) (q (ReplayFast.packedGroup 1 0x40cc000800f00090006001800d00fe001c0c78001002a063c83382251b5600440098023001232a4067810501fd001e00680070f62002a003c7b1000d) (ReplayFast.packedGroup 0 0x82e700023af400180308003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25010 : (runProg 6 (evenMask 217) (s25010,get4 s25010 0) p25010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h18 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z5116,Z810,Z810⟩,⟨Z2016,Z6132,Z2016,Z2016⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7442,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z261,Z4172,Z261,Z261⟩,⟨(R Z1260 u26 26),(R Z5376 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,Z6580,Z2248,Z2248⟩,Z3196⟩,⟨⟨(R u90 Z502 90),Z4680,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1481,Z5653,Z1481,Z1481⟩,⟨Z2477,(R Z6839 u68 68),Z2477,Z2477⟩,(R u127 Z3293 127)⟩,⟨⟨Z702,(R Z4941 u86 86),Z702,Z702⟩,⟨(R u106 Z1752 106),Z5787,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5145,Z969,Z969⟩,⟨(R u40 Z2050 40),(R (R Z6194 u18 18) u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3049 127),Z7703,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4310 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),(R Z5405 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2304,(R (R Z6678 u108 108) u116 116),Z2304,Z2304⟩,Z3220⟩,⟨⟨(R u79 Z551 79),Z4738,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5698,Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3328⟩,⟨⟨Z722,(R (R Z4993 u38 38) u102 102),Z722,Z722⟩,⟨Z1813,(R (R Z5810 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u63 Z2808 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4014 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1086,(R (R Z5164 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u106 Z2169 106),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,(R Z7833 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4506,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1388,(R (R Z5477 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2352,(R (R (R Z6731 u18 18) u68 68) u82 82),Z2352,Z2352⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z612 u68 68),Z4849,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5723 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6978,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3433⟩,⟨⟨(R u79 Z746 79),Z5017,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1833,Z5863,Z1833,Z1833⟩,⟨(R u40 Z2865 40),(R (R Z7242 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3725⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1167,(R Z5352 u86 86),Z1167,Z1167⟩,⟨Z2197,(R Z6474 u108 108),Z2197,Z2197⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z481 u42 42),(R (R Z4598 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1426,Z5614,Z1426,Z1426⟩,⟨Z2401,(R Z6781 u68 68),Z2401,Z2401⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),Z4881,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R (R Z5757 u38 38) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2670 u20 20),(R (R (R Z7050 u18 18) u82 82) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),Z5045,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R (R Z6012 u68 68) u108 108),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5124,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6152 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3005 106),(R Z7638 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z275,Z4182,Z275,Z275⟩,⟨(R u90 Z1267 90),(R Z5380 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2252,Z6596,Z2252,Z2252⟩,Z3202⟩,⟨⟨Z512,Z4696,Z512,Z512⟩,⟨Z1493,Z5661,Z1493,Z1493⟩,⟨(R Z2504 u104 104),(R (R Z6853 u68 68) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3297 127)⟩,⟨⟨Z708,(R Z4948 u86 86),Z708,Z708⟩,⟨Z1765,(R (R Z5792 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z7191 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1025,Z5149,Z1025,Z1025⟩,⟨(R Z2104 u42 42),(R (R Z6200 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7725 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4426,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5412 u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2321,(R Z6688 u108 108),Z2321,Z2321⟩,Z3225⟩,⟨⟨Z562,Z4745,Z562,Z562⟩,⟨Z1520,(R (R Z5708 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2533 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3353⟩,⟨⟨(R u15 Z728 15),Z5002,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,(R (R Z5814 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R (R Z7226 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3670⟩⟩,⟨⟨⟨Z113,Z4038,Z113,Z113⟩,⟨(R Z1100 u24 24),Z5181,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2179 106),(R (R Z6230 u18 18) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3095⟩,⟨⟨(R u1 Z426 1),Z4534,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6749 u18 18) u68 68) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4862,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5730,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7027 u108 108),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3456⟩,⟨⟨(R u79 Z750 79),(R (R Z5021 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1837 40),Z5869,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u88 Z2900 88),(R (R Z7246 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5360 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2212,(R Z6483 u116 116),Z2212,Z2212⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4606 u38 38) u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1432 90),(R (R Z5621 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6819 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5766,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3543⟩,⟨⟨(R u15 Z767 15),Z5051,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z6028 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2961,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2961,Z2961⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z5129 u38 38) u102 102),Z936,Z936⟩,⟨(R u40 Z2036 40),(R (R Z6170 u18 18) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u90 Z3009 90),Z7642,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4266 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2262,Z6624,Z2262,Z2262⟩,Z3211⟩,⟨⟨(R u15 Z519 15),Z4710,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z5668,Z1497,Z1497⟩,⟨(R u49 Z2512 49),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3316⟩,⟨⟨Z714,(R (R Z4957 u38 38) u102 102),Z714,Z714⟩,⟨Z1796,(R (R Z5802 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2790,(R (R Z7198 u18 18) u82 82),Z2790,Z2790⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1069,Z5155,Z1069,Z1069⟩,⟨(R u106 Z2110 106),(R (R Z6212 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z7729,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4458,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5417 u86 86),Z1343,Z1343⟩,⟨Z2339,(R Z6706 u116 116),Z2339,Z2339⟩,Z3229⟩,⟨⟨Z580,(R (R Z4759 u38 38) u102 102),Z580,Z580⟩,⟨(R u90 Z1532 90),Z5714,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩,⟨⟨(R u15 Z735 15),Z5008,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1825 40),Z5826,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2841 127),(R (R Z7230 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z5189,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6276 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3110⟩,⟨⟨(R u65 Z441 65),(R (R Z4556 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5599 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u106 Z2380 106),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z622 15),Z4867,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5747,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z7032,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),(R (R Z5026 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5960 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2921 49),(R (R Z7255 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,(R u127 Z3163 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z4614 u38 38) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1436 90),Z5629,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6825 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z690,(R (R Z4912 u38 38) u102 102),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5779,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z7163 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R u79 Z787 79),(R Z5076 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨(R Z2986 u42 42),(R (R Z7292 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z949 84),Z5137,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z2040 40),(R (R Z6182 u18 18) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),(R Z7692 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,(R Z4294 u86 86),Z300,Z300⟩,⟨(R u90 Z1324 90),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z6663 u116 116),Z2295,Z2295⟩,Z3216⟩,⟨⟨(R u79 Z543 79),Z4722,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,(R (R Z5676 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z6896 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨Z718,Z4983,Z718,Z718⟩,⟨Z1800,(R (R Z5806 u38 38) u102 102),Z1800,Z1800⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7215 u18 18) u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R (R Z5160 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2116 106),(R (R Z6218 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3080,(R Z7736 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4478 u38 38) u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,Z5465,Z1369,Z1369⟩,⟨Z2345,(R Z6720 u68 68),Z2345,Z2345⟩,(R u63 Z3235 63)⟩,⟨⟨Z588,Z4808,Z588,Z588⟩,⟨(R u90 Z1539 90),(R (R Z5719 u38 38) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2543 49),Z6935,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u79 Z742 79),(R (R Z5012 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1829 40),Z5853,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2850 127),(R (R Z7236 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3716⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4084,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),(R Z5341 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2187 106),Z6446,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u65 Z450 65),Z4581,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5607,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u106 Z2387 106),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4872 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5752,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R u15 Z759 15),Z5033,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,(R Z5991 u68 68),Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R (R Z7263 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4155 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5371 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2238 u108 108),Z6556,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3175⟩,⟨⟨(R u106 Z498 106),Z4634,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1471,Z5645,Z1471,Z1471⟩,⟨Z2467,(R (R Z6834 u68 68) u108 108),Z2467,Z2467⟩,(R u63 Z3273 63)⟩,⟨⟨Z694,Z4919,Z694,Z694⟩,⟨(R (R Z1734 u38 38) u42 42),Z5783,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3587⟩,⟨⟨(R u79 Z791 79),(R Z5084 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1981 40),Z6108,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u106 Z2994 106),Z7412,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3845,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5117,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z6136,Z2019,Z2019⟩,⟨Z3002,(R Z7450 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R Z269 u38 38),Z4174,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1262 90),(R Z5377 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2249,(R Z6582 u108 108),Z2249,Z2249⟩,Z3198⟩,⟨⟨(R u106 Z503 106),Z4688,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1482,(R (R Z5654 u38 38) u102 102),Z1482,Z1482⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6843 u68 68) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3294 127)⟩,⟨⟨Z704,(R Z4942 u86 86),Z704,Z704⟩,⟨(R u106 Z1753 106),Z5788,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2750,(R (R (R Z7185 u18 18) u82 82) u116 116),Z2750,Z2750⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5146,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z6195 u18 18) u82 82),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u127 Z3050 127),Z7721,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4334 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5406 u86 86),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2313,(R (R Z6679 u108 108) u116 116),Z2313,Z2313⟩,Z3221⟩,⟨⟨(R u79 Z555 79),Z4740,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,Z5700,Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3342⟩,⟨⟨Z723,Z4997,Z723,Z723⟩,⟨Z1814,(R (R Z5811 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R (R Z7223 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4016 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5168,Z1096,Z1096⟩,⟨(R u106 Z2170 106),(R (R Z6226 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3091,(R (R Z7843 u108 108) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1389,(R (R Z5478 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2358,(R Z6737 u68 68),Z2358,Z2358⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4850 u38 38) u102 102),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5724 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6987 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u79 Z747 79),Z5018,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,Z5864,Z1834,Z1834⟩,⟨(R u40 Z2871 40),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4106,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z5353 u86 86),Z1168,Z1168⟩,⟨Z2198,(R Z6475 u108 108),Z2198,Z2198⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4600 u38 38) u102 102),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),Z4892,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),(R (R Z5758 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2671 u20 20),(R (R Z7051 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3538⟩,⟨⟨(R u15 Z764 15),Z5046,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z6016 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7284 u18 18) u82 82) u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5125,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),Z6156,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3006 90),Z7639,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z284,Z4186,Z284,Z284⟩,⟨(R u90 Z1268 90),(R Z5381 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2259,Z6600,Z2259,Z2259⟩,Z3203⟩,⟨⟨(R u15 Z513 15),Z4698,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,Z5662,Z1494,Z1494⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6854 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3298 127)⟩,⟨⟨Z710,(R Z4950 u86 86),Z710,Z710⟩,⟨Z1785,(R (R Z5793 u38 38) u102 102),Z1785,Z1785⟩,⟨(R Z2776 u38 38),(R (R Z7192 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5152,Z1046,Z1046⟩,⟨(R Z2105 u42 42),(R (R Z6202 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7726 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5413 u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2326,(R Z6691 u116 116),Z2326,Z2326⟩,Z3226⟩,⟨⟨Z565,Z4747,Z565,Z565⟩,⟨(R u90 Z1527 90),Z5709,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2534 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨(R u15 Z730 15),(R (R Z5003 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1819 40),(R (R Z5815 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2834 127),(R (R Z7227 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5183,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u106 Z2180 106),(R (R Z6231 u18 18) u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3096⟩,⟨⟨(R u65 Z434 65),Z4548,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R (R Z6751 u18 18) u68 68) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4863,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5741,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z7028 u108 108) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3458⟩,⟨⟨(R u79 Z751 79),(R (R Z5023 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1838,Z5870,Z1838,Z1838⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7247 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5361 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2214,Z6490,Z2214,Z2214⟩,(R u127 Z3153 127)⟩,⟨⟨Z486,(R (R Z4608 u38 38) u102 102),Z486,Z486⟩,⟨(R u90 Z1433 90),(R (R Z5622 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6820 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨Z678,Z4909,Z678,Z678⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5767,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z7114,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3553⟩,⟨⟨(R u15 Z768 15),Z5052,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R (R Z6034 u18 18) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R (R Z7288 u18 18) u82 82),Z2965,Z2965⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5134,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2037 40),(R (R Z6172 u18 18) u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7657 u116 116),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4270 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2263 u42 42),Z6628,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3212⟩,⟨⟨(R u15 Z530 15),Z4714,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1499,Z5669,Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨Z715,Z4962,Z715,Z715⟩,⟨Z1797,(R (R Z5803 u38 38) u102 102),Z1797,Z1797⟩,⟨(R Z2800 u102 102),(R (R (R Z7199 u18 18) u82 82) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),Z5156,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2112 106),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,(R Z7730 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),Z4464,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨Z2342,Z6710,Z2342,Z2342⟩,(R u63 Z3232 63)⟩,⟨⟨Z581,(R Z4789 u86 86),Z581,Z581⟩,⟨(R u90 Z1533 90),Z5715,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2540 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨(R u15 Z737 15),Z5009,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1826,Z5833,Z1826,Z1826⟩,⟨(R u127 Z2846 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z5190,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6280,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5600,Z1413,Z1413⟩,⟨(R u106 Z2381 106),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4868 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z5748,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u79 Z755 79),(R (R Z5027 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z5962 u18 18) u68 68) u82 82),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2929 49),(R (R Z7256 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5367 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2235,Z6540,Z2235,Z2235⟩,(R u127 Z3164 127)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z4616 u38 38) u102 102),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u84 Z1438 84),Z5630,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,(R (R Z6826 u68 68) u116 116),Z2454,Z2454⟩,(R u63 Z3270 63)⟩,⟨⟨Z691,Z4915,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5780,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩,⟨⟨(R u79 Z788 79),(R Z5078 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z6091 u116 116),Z1977,Z1977⟩,⟨(R (R Z2989 u26 26) u42 42),Z7296,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5138,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2047 40),(R (R Z6184 u18 18) u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3025 63),(R Z7694 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4298 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1326 90),(R Z5393 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,Z6670,Z2300,Z2300⟩,Z3217⟩,⟨⟨(R u79 Z544 79),Z4726,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1504,(R (R Z5677 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨Z719,Z4987,Z719,Z719⟩,⟨Z1808,(R (R Z5807 u38 38) u102 102),Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7216 u18 18) u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R Z5161 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2135,(R (R Z6220 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3081,(R Z7738 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R Z374 u24 24),Z4490,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,Z5472,Z1381,Z1381⟩,⟨Z2347,(R Z6727 u68 68),Z2347,Z2347⟩,(R u63 Z3237 63)⟩,⟨⟨Z589,Z4827,Z589,Z589⟩,⟨Z1542,(R (R Z5720 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6960,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨(R u79 Z743 79),Z5013,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1830 40),Z5855,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2852 127),(R (R Z7237 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4086 u38 38) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6448,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R u65 Z452 65),Z4582,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1423 90),(R (R Z5608 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2390,(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),Z2390,Z2390⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4873 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R (R Z5753 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3527⟩,⟨⟨(R u15 Z760 15),Z5034,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R Z5992 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3767⟩⟩,⟨⟨⟨Z244,(R (R Z4156 u38 38) u102 102),Z244,Z244⟩,⟨Z1235,(R Z5372 u86 86),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R Z6558 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3177⟩,⟨⟨(R u90 Z499 90),Z4636,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1478,Z5647,Z1478,Z1478⟩,⟨(R u40 Z2468 40),(R Z6835 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,(R u63 Z3274 63)⟩,⟨⟨Z695,Z4920,Z695,Z695⟩,⟨(R Z1735 u38 38),Z5784,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),(R Z5085 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,Z6112,Z1989,Z1989⟩,⟨(R u90 Z2995 90),Z7423,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5118 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z6140,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3003 106),Z7584,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z270 u38 38),Z4176,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1264 90),(R Z5378 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2250,(R Z6584 u108 108),Z2250,Z2250⟩,Z3199⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4692,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1490,Z5659,Z1490,Z1490⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6845 u68 68) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3295 127)⟩,⟨⟨Z705,(R (R (R Z4943 u38 38) u86 86) u102 102),Z705,Z705⟩,⟨(R u106 Z1758 106),(R (R Z5790 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2753,(R (R Z7186 u18 18) u82 82),Z2753,Z2753⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5147,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z2083,(R (R Z6196 u18 18) u82 82),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z7723 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4336 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5407 u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2318,(R (R Z6680 u108 108) u116 116),Z2318,Z2318⟩,Z3223⟩,⟨⟨(R u79 Z556 79),Z4741,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,Z5704,Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3351⟩,⟨⟨(R u15 Z726 15),Z4998,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R (R Z5812 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5169,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2171 106),(R (R Z6227 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,(R Z7844 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4518 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R Z5479 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2364,(R Z6744 u68 68),Z2364,Z2364⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z614 u108 108),Z4857,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5728,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6990,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3437⟩,⟨⟨(R u79 Z748 79),Z5019,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1835 40),Z5865,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2881 u24 24),(R (R Z7244 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4110,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1171,Z1171⟩,⟨Z2210,(R Z6476 u108 108),Z2210,Z2210⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4602 u38 38) u102 102),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u84 Z1429 84),Z5616,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6790 u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z660 79),Z4899,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R (R Z5759 u38 38) u102 102),Z1655,Z1655⟩,⟨(R Z2672 u20 20),(R (R Z7052 u18 18) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3539⟩,⟨⟨(R u15 Z765 15),Z5047,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,(R (R Z6018 u68 68) u116 116),Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5127,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z6159 u116 116),Z2029,Z2029⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7640 u116 116),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4188,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1287,Z1287⟩,⟨Z2260,(R Z6612 u108 108),Z2260,Z2260⟩,Z3208⟩,⟨⟨(R u15 Z517 15),Z4706,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R (R Z5663 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R Z6872 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z711,(R Z4951 u86 86),Z711,Z711⟩,⟨Z1788,(R (R Z5794 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2778 u38 38),(R (R Z7193 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,Z5153,Z1048,Z1048⟩,⟨(R Z2107 u42 42),(R (R Z6204 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7727 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4436 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5414 u86 86),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2329,Z6700,Z2329,Z2329⟩,Z3227⟩,⟨⟨Z569,Z4749,Z569,Z569⟩,⟨Z1529,Z5712,Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),Z5004,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R (R Z5816 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R (R Z7228 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z5187,Z1129,Z1129⟩,⟨(R u106 Z2181 106),(R (R Z6232 u18 18) u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3097⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5596,Z1400,Z1400⟩,⟨(R u106 Z2375 106),(R (R (R Z6752 u18 18) u68 68) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z618,Z4864,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5743,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7029 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),(R (R Z5024 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5872,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2912,(R (R (R Z7252 u18 18) u82 82) u108 108),Z2912,Z2912⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4126 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5362 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2215,Z6500,Z2215,Z2215⟩,(R u127 Z3154 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z4610 u38 38) u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5623 u38 38) u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6821 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z688,Z4910,Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5775,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7123 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3557⟩,⟨⟨(R u79 Z785 79),Z5054,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1920 u102 102),Z6060,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2966,(R (R (R Z7290 u18 18) u82 82) u116 116),Z2966,Z2966⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z5135,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2038 40),(R (R Z6174 u18 18) u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7679 u108 108) u116 116),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4278 u38 38) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1320 90),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2264 u42 42),(R Z6656 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3213⟩,⟨⟨(R u15 Z531 15),Z4718,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z5670,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨Z716,Z4981,Z716,Z716⟩,⟨Z1798,(R (R Z5804 u38 38) u102 102),Z1798,Z1798⟩,⟨(R Z2801 u86 86),(R (R Z7200 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z5157 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2113 106),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3073,(R Z7731 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z349,Z4466,Z349,Z349⟩,⟨Z1364,(R (R Z5455 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2343,(R Z6713 u68 68),Z2343,Z2343⟩,(R u63 Z3233 63)⟩,⟨⟨Z583,(R (R (R Z4790 u38 38) u86 86) u102 102),Z583,Z583⟩,⟨Z1536,Z5716,Z1536,Z1536⟩,⟨Z2541,Z6921,Z2541,Z2541⟩,Z3397⟩,⟨⟨(R u15 Z739 15),Z5010,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,Z5834,Z1827,Z1827⟩,⟨(R u127 Z2847 127),(R (R Z7234 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4080,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),Z5192,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6292,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4574,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5604,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2384,(R (R (R Z6756 u18 18) u68 68) u82 82),Z2384,Z2384⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4870 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5749,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3506⟩,⟨⟨(R u79 Z757 79),(R (R Z5028 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R Z5964 u18 18) u68 68) u82 82),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4153 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5369 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2236 u108 108),(R Z6551 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨Z496,(R (R Z4618 u38 38) u102 102),Z496,Z496⟩,⟨Z1452,Z5640,Z1452,Z1452⟩,⟨(R u40 Z2465 40),(R Z6829 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u63 Z3271 63)⟩,⟨⟨Z692,Z4917,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5781,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1978 40),(R (R Z6102 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7348 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R (R Z5139 u38 38) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2048 40),(R (R Z6186 u18 18) u82 82),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z3037 63),Z7695,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4302 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1327 90),(R Z5394 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2301,Z6672,Z2301,Z2301⟩,Z3218⟩,⟨⟨(R u79 Z545 79),Z4730,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1508,(R (R Z5678 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2527 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨Z720,Z4988,Z720,Z720⟩,⟨Z1809,(R (R Z5808 u38 38) u102 102),Z1809,Z1809⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7217 u18 18) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4009,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1084,(R (R Z5162 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u106 Z2167 106),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3085,(R (R Z7788 u108 108) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),Z4498,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,(R (R Z5473 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2348,(R (R Z6728 u68 68) u116 116),Z2348,Z2348⟩,(R u63 Z3238 63)⟩,⟨⟨Z590,Z4828,Z590,Z590⟩,⟨(R u90 Z1545 90),(R (R Z5721 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2546 49),(R Z6966 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨(R u79 Z744 79),Z5015,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1831 40),Z5858,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2855,(R (R Z7238 u18 18) u82 82),Z2855,Z2855⟩,Z3722⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4088 u38 38) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1161 88),(R Z5348 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,Z6464,Z2189,Z2189⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z455,(R (R Z4590 u38 38) u102 102),Z455,Z455⟩,⟨(R u90 Z1424 90),Z5609,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u106 Z2393 106),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z4874 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1643 88),(R (R Z5755 u38 38) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2645 u116 116),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3528⟩,⟨⟨(R u15 Z761 15),Z5042,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R (R Z6010 u68 68) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨Z247,Z4168,Z247,Z247⟩,⟨Z1248,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1248,Z1248⟩,⟨Z2241,(R Z6559 u116 116),Z2241,Z2241⟩,Z3194⟩,⟨⟨(R u106 Z500 106),Z4638,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1479,Z5648,Z1479,Z1479⟩,⟨(R u40 Z2469 40),(R (R Z6836 u68 68) u116 116),(R u40 Z2469 40),(R u40 Z2469 40)⟩,(R u127 Z3291 127)⟩,⟨⟨Z696,(R Z4939 u86 86),Z696,Z696⟩,⟨(R Z1736 u42 42),Z5785,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩,⟨⟨(R u79 Z793 79),(R Z5086 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R Z7429 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5123,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),Z6148,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3004 90),(R Z7623 u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z272 u38 38),Z4178,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1265 90),(R Z5379 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2251,Z6588,Z2251,Z2251⟩,Z3201⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4694,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1491,Z5660,Z1491,Z1491⟩,⟨(R Z2503 u108 108),(R (R Z6851 u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3296 127)⟩,⟨⟨Z706,(R Z4946 u86 86),Z706,Z706⟩,⟨(R Z1761 u102 102),(R (R Z5791 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2768,(R (R Z7190 u18 18) u82 82),Z2768,Z2768⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5148 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2096,(R (R Z6198 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z7724 u108 108) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4422,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1337 90),(R Z5408 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2319,(R Z6686 u108 108),Z2319,Z2319⟩,Z3224⟩,⟨⟨(R u79 Z557 79),(R (R Z4742 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5707,Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3352⟩,⟨⟨(R u15 Z727 15),Z5001,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R (R Z5813 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z7225 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5170,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2172 106),(R (R Z6228 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3094⟩,⟨⟨(R u1 Z415 1),(R (R Z4520 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5484,Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z6748 u18 18) u68 68) u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4859 u38 38) u102 102),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7013 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨(R u79 Z749 79),Z5020,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1836 40),Z5868,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u88 Z2889 88),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z5359 u86 86),Z1181,Z1181⟩,⟨Z2211,(R Z6482 u116 116),Z2211,Z2211⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4604 u38 38) u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5619 u38 38) u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6818 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨Z669,(R Z4905 u86 86),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5760 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u20 20),Z7070,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3540⟩,⟨⟨(R u15 Z766 15),Z5049,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,(R (R Z6019 u68 68) u116 116),Z1917,Z1917⟩,⟨(R u113 Z2958 113),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5128,Z917,Z917⟩,⟨(R u40 Z2035 40),Z6168,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z3008 106),Z7641,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4262 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1315 90),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2261,Z6616,Z2261,Z2261⟩,Z3210⟩,⟨⟨(R u15 Z518 15),Z4708,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z5664,Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R (R Z6874 u68 68) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z712,Z4955,Z712,Z712⟩,⟨Z1789,(R (R Z5795 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2781,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2781,Z2781⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5154,Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R (R Z6210 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z7728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4450,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5415 u86 86),Z1341,Z1341⟩,⟨Z2338,(R Z6703 u116 116),Z2338,Z2338⟩,Z3228⟩,⟨⟨Z579,Z4757,Z579,Z579⟩,⟨Z1530,Z5713,Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3375⟩,⟨⟨(R u15 Z734 15),Z5006,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1824 40),Z5824,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2840 127),(R (R Z7229 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z5188,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2182 106),Z6256,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3101⟩,⟨⟨(R u65 Z440 65),(R (R Z4554 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5598,Z1401,Z1401⟩,⟨Z2377,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2377,Z2377⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z621 15),Z4866,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5745,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7030 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3462⟩,⟨⟨(R u79 Z753 79),(R (R Z5025 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5914,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4138,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1217 88),(R Z5363 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2229,Z6504,Z2229,Z2229⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z491 90),(R (R Z4612 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5628,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6824 u68 68) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z689,Z4911,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5777,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z7126,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u79 Z786 79),Z5056,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),Z6072,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2976,(R (R (R Z7291 u18 18) u82 82) u116 116),Z2976,Z2976⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z5136,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2039 40),(R (R Z6176 u18 18) u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3018,Z7683,Z3018,Z3018⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4290 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1321 90),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2268 u42 42),Z6660,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3214⟩,⟨⟨(R u79 Z539 79),Z4720,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1502,Z5671,Z1502,Z1502⟩,⟨(R u49 Z2524 49),Z6889,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨Z717,(R (R Z4982 u38 38) u102 102),Z717,Z717⟩,⟨Z1799,(R (R Z5805 u38 38) u102 102),Z1799,Z1799⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7201 u18 18) u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R Z5159 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2115 106),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3079,Z7732,Z3079,Z3079⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨Z1366,(R (R Z5464 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2344,(R (R (R Z6714 u18 18) u68 68) u82 82),Z2344,Z2344⟩,(R u63 Z3234 63)⟩,⟨⟨Z585,(R (R Z4804 u38 38) u102 102),Z585,Z585⟩,⟨(R u90 Z1538 90),(R (R Z5717 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2542 49),(R Z6929 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u15 Z741 15),Z5011,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z5836,Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,⟨(R u88 Z1156 88),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6346,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z449 65),Z4578,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1421 90),Z5605,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u106 Z2386 106),(R (R (R (R Z6759 u18 18) u68 68) u82 82) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4871 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5750,Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩,⟨⟨Z758,Z5032,Z758,Z758⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5982 u68 68),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4154 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5370 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6552 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u90 Z497 90),(R (R Z4620 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1470,Z5643,Z1470,Z1470⟩,⟨Z2466,(R Z6830 u68 68),Z2466,Z2466⟩,(R u63 Z3272 63)⟩,⟨⟨Z693,Z4918,Z693,Z693⟩,⟨(R (R Z1733 u38 38) u42 42),Z5782,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3578⟩,⟨⟨(R u79 Z790 79),(R Z5082 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1980 40),(R (R Z6104 u18 18) u82 82),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2992,Z7349,Z2992,Z2992⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),Z5144,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2049 40),(R (R Z6190 u18 18) u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3045 127),(R Z7702 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4306 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1330 90),(R Z5404 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2303,(R Z6676 u108 108),Z2303,Z2303⟩,Z3219⟩,⟨⟨(R u79 Z550 79),Z4733,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R (R Z5679 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2528 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3327⟩,⟨⟨Z721,Z4991,Z721,Z721⟩,⟨Z1812,(R (R Z5809 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2806,(R (R Z7218 u18 18) u82 82),Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,⟨Z1085,(R (R Z5163 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u106 Z2168 106),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,(R Z7794 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),Z4502,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1387,(R (R Z5476 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2351,(R Z6729 u68 68),Z2351,Z2351⟩,(R u63 Z3239 63)⟩,⟨⟨Z591,Z4836,Z591,Z591⟩,⟨(R Z1550 u86 86),(R (R Z5722 u38 38) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2547 49),Z6971,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨(R u79 Z745 79),Z5016,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1832,Z5860,Z1832,Z1832⟩,⟨Z2859,(R (R Z7239 u18 18) u82 82),Z2859,Z2859⟩,Z3724⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4098,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1162 88),(R Z5350 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,Z6472,Z2191,Z2191⟩,Z3124⟩,⟨⟨Z459,(R (R Z4592 u38 38) u102 102),Z459,Z459⟩,⟨(R u84 Z1425 84),Z5613,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2398 u102 102),(R (R (R Z6763 u18 18) u68 68) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z4875 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1646 88),(R (R Z5756 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2664,(R (R Z7049 u18 18) u82 82),Z2664,Z2664⟩,Z3531⟩,⟨⟨(R u15 Z762 15),Z5043,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R (R Z6011 u68 68) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7281 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩,⟨⟨⟨Z250,Z4170,Z250,Z250⟩,⟨(R Z1259 u26 26),(R Z5374 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2247,Z6568,Z2247,Z2247⟩,Z3195⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4678,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1480,Z5650,Z1480,Z1480⟩,⟨(R u40 Z2472 40),(R Z6837 u68 68),(R u40 Z2472 40),(R u40 Z2472 40)⟩,(R u127 Z3292 127)⟩,⟨⟨Z697,(R Z4940 u86 86),Z697,Z697⟩,⟨(R (R Z1737 u38 38) u42 42),Z5786,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3594⟩,⟨⟨(R u79 Z794 79),(R (R Z5093 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z6122,Z2015,Z2015⟩,⟨(R u90 Z2998 90),Z7430,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25010 ok25010)
