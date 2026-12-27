import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s25554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939651116) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 1015880) (lf 1319055) (lf 1319055)) (node (lf 7047094345) (lf 8560199058696801173524) (lf 7047094345) (lf 7047094345)) (node (lf 62129856946225) (lf 9003056054142271029322) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5033385995) (lf 6420241635954756255760) (lf 5033385995) (lf 5033385995)) (node (lf 3288670245) (lf 936825693676232716) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 9003056033251550101540) (lf 62128917192777) (lf 62128917192777)) (lf 3187075)) (node (node (lf 1204243) (lf 981868289972715544) (lf 1204243) (lf 1204243)) (node (lf 26941189349415) (lf 114354578554943) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 846777889042399280) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 10805780629) (lf 927833889731887144) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 7674647252368028483596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 8560280143281303289912) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 1335435) (lf 1597536) (lf 1335435) (lf 1335435)) (node (lf 1319065) (lf 983152) (lf 1319065) (lf 1319065)) (node (lf 7315529803) (lf 7674593222366639472676) (lf 7315529803) (lf 7315529803)) (lf 16443662547)) (node (node (lf 3020038157) (lf 9664692240) (lf 3020038157) (lf 3020038157)) (node (lf 127555698237606) (lf 990873288258060308) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410953392339) (lf 8560090982201348735014) (lf 120410953392339) (lf 120410953392339)) (lf 3326229)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695672361) (lf 990902975072010314) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332555816989) (lf 120952453627952) (lf 53332555816989) (lf 53332555816989)) (lf 3342663)) (node (node (lf 14698127515) (lf 11543707692) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114732) (lf 936825693676273676) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7449944167) (lf 909830486070214716) (lf 7449944167) (lf 7449944167)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 107214866972730) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 8322285640) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315431437) (lf 1044925280483147812) (lf 7315431437) (lf 7315431437)) (lf 16443539668)) (node (node (lf 1140973579) (lf 6346436649659320827928) (lf 1140973579) (lf 1140973579)) (node (lf 8633859947400709554314) (lf 945847187588923430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 846770192460939306) (lf 46734814781461) (lf 46734814781461)) (lf 3309861)) (node (node (lf 702645114753925252) (lf 94569274638376) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1089973376418857106) (lf 127550597431391) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733455517) (lf 990907372917112880) (lf 121510733455517) (lf 121510733455517)) (lf 3293523)) (node (node (lf 85837127663781805736230924) (lf 94566322405420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 1098955282677858316) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 945870276460675140) (lf 66527500509225) (lf 66527500509225)) (lf 9663963152))) (node (node (node (lf 1677860869) (lf 13087244384) (lf 1677860869) (lf 1677860869)) (node (lf 127005875314855) (lf 117655261151318) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813011087502) (lf 990882084149559332) (lf 113813011087502) (lf 113813011087502)) (lf 8255135803)) (node (node (lf 7600842263877932630150) (lf 102264782405656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538393350157) (lf 936846585403932722) (lf 33538393350157) (lf 33538393350157)) (node (lf 1098999269653364884) (lf 891806189405896746) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244337)) (node (node (lf 14429659287) (lf 117659019165736) (lf 14429659287) (lf 14429659287)) (node (lf 101167352037526) (lf 6936723446222775697420) (lf 101167352037526) (lf 101167352037526)) (node (lf 942183) (lf 891810590002561074) (lf 942183) (lf 942183)) (lf 3440993)) (node (node (lf 6936696433977169445004) (lf 12214730806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 828743699860488212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501035) (lf 8560226107782356140102) (lf 8389501035) (lf 8389501035)) (lf 837761900606865448)))) (node (node (node (node (lf 155659) (lf 13087653934) (lf 155659) (lf 155659)) (node (lf 87971266216078) (lf 14227865684) (lf 87971266216078) (lf 87971266216078)) (node (lf 7181295691) (lf 936830093601931284) (lf 7181295691) (lf 7181295691)) (node (lf 62129722499121) (lf 9002956978249003581520) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 95667175669776) (lf 11476770955) (lf 11476770955)) (node (lf 7046766629) (lf 76973062479884) (lf 7046766629) (lf 7046766629)) (node (lf 14027440272) (lf 8560054953404329705510) (lf 14027440272) (lf 14027440272)) (lf 3293443)) (node (node (lf 10134659219) (lf 6346436651858344083484) (lf 10134659219) (lf 10134659219)) (node (lf 96218744414351) (lf 127550328922180) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1044936275599491120) (lf 121510733439179) (lf 121510733439179)) (lf 3547567)) (node (node (lf 1269787) (lf 92367299149864) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 7453313345080875483148) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 1098979471933669432) (lf 7047258149) (lf 7047258149)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 1597552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 963870383332311094) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 6936741473815424745508) (lf 5033730061) (lf 5033730061)) (lf 2007157)) (node (node (lf 95118293049483) (lf 927820695592353808) (lf 95118293049483) (lf 95118293049483)) (node (lf 58827831861259) (lf 891802892548751396) (lf 58827831861259) (lf 58827831861259)) (node (lf 120410953375891) (lf 8560136018197622521894) (lf 120410953375891) (lf 120410953375891)) (lf 3375389)) (node (node (lf 83418980732527781374738436) (lf 10469965852) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126824) (lf 945870277333106768) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718605853) (lf 936857579513495600) (lf 68725718605853) (lf 68725718605853)) (lf 3244363)) (node (node (lf 14698111115) (lf 94565516771372) (lf 14698111115) (lf 14698111115)) (node (lf 12684992669) (lf 7674737324360576057356) (lf 12684992669) (lf 12684992669)) (node (lf 15638257863) (lf 945859283089244220) (lf 15638257863) (lf 15638257863)) (lf 3375485))) (node (node (node (lf 1105927) (lf 10939531336) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 8043744299713359953998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285802430476) (lf 7674674287159932289060) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 8121147447)) (node (node (lf 5301723147) (lf 756688308603781144) (lf 5301723147) (lf 5301723147)) (node (lf 26941055131685) (lf 945849386612178986) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045589) (lf 936842186350526506) (lf 64327672045589) (lf 64327672045589)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 774711502401011752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772796951) (lf 666609715228344332) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510666338460) (lf 1044956066809086000) (lf 121510666338460) (lf 121510666338460)) (lf 3424599)) (node (node (lf 103914386186381) (lf 116559910174766) (lf 103914386186381) (lf 103914386186381)) (node (lf 5704851525) (lf 738671709997269012) (lf 5704851525) (lf 5704851525)) (node (lf 15638249700) (lf 1098992666072973380) (lf 15638249700) (lf 15638249700)) (lf 878296495538143256))) (node (node (node (lf 4899282969) (lf 6198808649475800924176) (lf 4899282969) (lf 4899282969)) (node (lf 8486322024707362447522) (lf 119855089909850) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 7674737337554715590692) (lf 7583965263) (lf 7583965263)) (lf 68727329235005)) (node (node (lf 3288473613) (lf 119856968712216) (lf 3288473613) (lf 3288473613)) (node (lf 59927477723173) (lf 936849883938816056) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672278) (lf 8560181056392919564330) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326259)) (node (node (lf 14429642887) (lf 11275272232) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 765688905688498188) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 846777892263657528) (lf 1925349) (lf 1925349)) (lf 3539297)) (node (node (lf 8117414157133615890572) (lf 116560715481146) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 846758101054357524) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194605) (lf 990900776921169990) (lf 7584194605) (lf 7584194605)) (lf 981891932425502760)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 14362280022) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 9002956945263654748180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510795824) (lf 9003056057440805912656) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (node (lf 101716168335525) (lf 765693306889125908) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 846767993437683750) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 11745411214) (lf 936857580520210502) (lf 11745411214) (lf 11745411214)) (node (lf 120960977617098) (lf 936852081955274800) (lf 120960977617098) (lf 120960977617098)) (lf 3260741)) (node (node (lf 6107144219) (lf 100067101294636) (lf 6107144219) (lf 6107144219)) (node (lf 103366643826842) (lf 9002839847275296391180) (lf 103366643826842) (lf 103366643826842)) (node (lf 7852564549) (lf 990895278289092668) (lf 7852564549) (lf 7852564549)) (lf 3178869))) (node (node (node (lf 303109) (lf 1597560) (lf 303109) (lf 303109)) (node (lf 1400995) (lf 963886874261880904) (lf 1400995) (lf 1400995)) (node (lf 6241787973) (lf 765702103854563364) (lf 6241787973) (lf 6241787973)) (lf 13724918087124272316500)) (node (node (lf 95118293049477) (lf 79173159485456) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664843) (lf 990882084351082532) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 1044926379994939430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3359007)) (node (node (lf 10182981046451145187332) (lf 85769423749148) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289920815357227327522) (lf 1098992666073096272) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8389402717) (lf 990902974870536240) (lf 8389402717) (lf 8389402717)) (lf 3457359)) (node (node (lf 33537051025421) (lf 927836088755142700) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 909804097791148044) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1098981670956924988) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 117660831416406) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 113257751511118) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 7305757420083579682852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1693419988264583272)) (node (node (lf 9731956871) (lf 774702707113295896) (lf 9731956871) (lf 9731956871)) (node (lf 33538124898341) (lf 6375899184) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416787) (lf 828755794488393770) (lf 16443416787) (lf 16443416787)) (lf 3162411)) (node (node (lf 1677910023) (lf 783718698971414568) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730988573316399126) (lf 6272631652368769122316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778327) (lf 1099005860212703280) (lf 778327) (lf 778327)) (lf 3490139)) (node (node (lf 121506840682645) (lf 11677958190) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 846758097833033748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249640) (lf 1044956066809086020) (lf 15638249640) (lf 15638249640)) (lf 10940022812))) (node (node (node (lf 9740205152083657146372) (lf 702640714223419408) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1384489) (lf 738667311078342668) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 8117477209723059650596) (lf 53331750412305) (lf 53331750412305)) (lf 14020088513050138345532)) (node (node (lf 82209907429036952849072140) (lf 10201563160) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 95119232770189) (lf 103360468910140) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036119) (lf 936842188229836842) (lf 14430036119) (lf 14430036119)) (lf 3522871)) (node (node (lf 1677910037) (lf 927833887450136616) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 828739301008605196) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 1044936275599589432) (lf 1925351) (lf 1925351)) (lf 3309923)) (node (node (lf 778273) (lf 12483264570) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 945837291111743508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 8560226109981379395658) (lf 7584211047) (lf 7584211047)) (lf 107213658914856)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 10805813401) (lf 14630748250) (lf 10805813401) (lf 10805813401)) (node (lf 1053955576127045770) (lf 9003056024455457079316) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679251) (lf 9003056058540317540434) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 119856431841296) (lf 15944059559947) (lf 15944059559947)) (node (lf 101166412513444) (lf 891794096455729172) (lf 101166412513444) (lf 101166412513444)) (node (lf 102157552558725185994768402) (lf 945847186716229670) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3178773)) (node (node (lf 14161436819) (lf 100066027552796) (lf 14161436819) (lf 14161436819)) (node (lf 26941189333009) (lf 108858899685446) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410617757850) (lf 108856349327408) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 6107389979) (lf 116559775957036) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 7674692288364302270476) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 8560181066288524214332) (lf 15638241445) (lf 15638241445)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 107214598537270) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923201055662114) (lf 116556286296136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6241787917) (lf 891802890870849572) (lf 6241787917) (lf 6241787917)) (lf 16443654372)) (node (node (lf 774704907479523466) (lf 8043483061248158040088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816082649227) (lf 765703202493775910) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 9003001991155533185062) (lf 51132995625029) (lf 51132995625029)) (lf 3178789)) (node (node (lf 86321931657349) (lf 981870487116922908) (lf 86321931657349) (lf 86321931657349)) (node (lf 133603213631667) (lf 1098993765584724050) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820701) (lf 990906273405468720) (lf 6241820701) (lf 6241820701)) (lf 3162451)) (node (node (lf 85835946946058649289785356) (lf 981879283209945132) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 936825695555420172) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 936859778536783940) (lf 66527500738633) (lf 66527500738633)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 7516979235) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 981901275321548884) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 846766897147379748) (lf 113813078204559) (lf 113813078204559)) (lf 8389615731)) (node (node (lf 13892706443) (lf 783709904489005080) (lf 13892706443) (lf 13892706443)) (node (lf 59926403964941) (lf 127550328922160) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443482325) (lf 9002839863767970807850) (lf 16443482325) (lf 16443482325)) (lf 3326251)) (node (node (lf 5838921751) (lf 102265856147496) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 7674584201973245181964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 990889780730953778) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342685)) (node (node (lf 103914386137229) (lf 12214403126) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 990873288056373268) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742763) (lf 1099005860212703300) (lf 7315742763) (lf 7315742763)) (lf 11274616867))) (node (node (node (lf 2885787659) (lf 7600815242275805528080) (lf 2885787659) (lf 2885787659)) (node (lf 3825541159) (lf 846753702135431180) (lf 3825541159) (lf 3825541159)) (node (lf 5436416017) (lf 8560226089090658467876) (lf 5436416017) (lf 5436416017)) (lf 974959)) (node (node (lf 936836693155233932) (lf 83570400493592) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 95119165653132) (lf 990895278490615868) (lf 95119165653132) (lf 95119165653132)) (node (lf 14363033752) (lf 97861098684464) (lf 14363033752) (lf 14363033752)) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 92366493515816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717040758936) (lf 936825693676109836) (lf 101717040758936) (lf 101717040758936)) (node (lf 1990891) (lf 909828287046959160) (lf 1990891) (lf 1990891)) (lf 3309929)) (node (node (lf 778255) (lf 14630469704) (lf 778255) (lf 778255)) (node (lf 5436416071) (lf 1098959680724041748) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 8560280153176907939914) (lf 7449927759) (lf 7449927759)) (lf 11544059948))))) (node (node (node (node (node (lf 155653) (lf 107213927350316) (lf 155653) (lf 155653)) (node (lf 1269911) (lf 13825212494) (lf 1269911) (lf 1269911)) (node (lf 12101532530700077023300) (lf 909808495837659156) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129856913457) (lf 1098989367538319434) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5033517067) (lf 94567664025616) (lf 5033517067) (lf 5033517067)) (node (lf 57727649128485) (lf 936825694683004940) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 1098968476817391652) (lf 62128917192721) (lf 62128917192721)) (lf 3219847)) (node (node (lf 3422724115) (lf 83570400690200) (lf 3422724115) (lf 3422724115)) (node (lf 61026049777679) (lf 114355585286212) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 101159633616944) (lf 51133398278219) (lf 51133398278219)) (lf 3277117)) (node (node (lf 12416393365) (lf 954855487496159272) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 6936804511016068513804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 990893080339775544) (lf 7315726437) (lf 7315726437)) (lf 3375473))) (node (node (node (lf 1597579) (lf 917539) (lf 1597579) (lf 1597579)) (node (lf 1319057) (lf 1015920) (lf 1319057) (lf 1319057)) (node (lf 5436432397) (lf 8560036937906308562980) (lf 5436432397) (lf 5436432397)) (lf 16443662515)) (node (node (lf 3020136461) (lf 954842291477479440) (lf 3020136461) (lf 3020136461)) (node (lf 127555698237604) (lf 1044916484390510612) (lf 127555698237604) (lf 127555698237604)) (node (lf 118211795902611) (lf 8560118003799113007142) (lf 118211795902611) (lf 118211795902611)) (lf 3424537)) (node (node (lf 15944596496389) (lf 119857237147676) (lf 15944596496389) (lf 15944596496389)) (node (lf 62125695672337) (lf 1044946171204460618) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241869909) (lf 127550328700976) (lf 6241869909) (lf 6241869909)) (lf 3424585)) (node (node (lf 12550627475) (lf 11543740460) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064000028) (lf 990868890010025996) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 7047274567) (lf 8117504244514963456060) (lf 7047274567) (lf 7047274567)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 113262784528456) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 8053981256) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628045) (lf 90167201628196) (lf 7315628045) (lf 7315628045)) (lf 8121147507)) (node (node (lf 1140973575) (lf 92369177608216) (lf 1140973575) (lf 1140973575)) (node (lf 8633913990596238000266) (lf 1044926379995160614) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 93463052156970) (lf 64327135158293) (lf 64327135158293)) (lf 3326245)) (node (node (lf 7822122132367603810436) (lf 774711499716657192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8929061901273685835922) (lf 1099005860212703327) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832845012) (lf 1044950569250865200) (lf 14832845012) (lf 14832845012)) (lf 3342675)) (node (node (lf 86322065875085) (lf 100067235512366) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 6272631656766815633428) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 990906273405468740) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 10939924496))) (node (node (node (lf 2751668241) (lf 13087244400) (lf 2751668241) (lf 2751668241)) (node (lf 100617059360903) (lf 117656066457686) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 1044925280483311652) (lf 1712209) (lf 1712209)) (lf 68727732084845)) (node (node (lf 1187857) (lf 10201137176) (lf 1187857) (lf 1187857)) (node (lf 59927477755949) (lf 990889780932476978) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761367) (lf 936842186350690346) (lf 1761367) (lf 1761367)) (lf 3162419)) (node (node (lf 12282159251) (lf 119858042454056) (lf 12282159251) (lf 12282159251)) (node (lf 100617260679318) (lf 7674593209172499939340) (lf 100617260679318) (lf 100617260679318)) (node (lf 942187) (lf 8560199075189475590194) (lf 942187) (lf 942187)) (lf 3473761)) (node (node (lf 8117414157133615939732) (lf 12214796342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 7748461254658811691028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930661) (lf 936857581392625734) (lf 68727060930661) (lf 68727060930661)) (lf 878304193193394216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255651) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 14227996756) (lf 1318945) (lf 1318945)) (node (lf 7181393995) (lf 9002947938064399990804) (lf 7181393995) (lf 7181393995)) (node (lf 62129454063665) (lf 990906274479308880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 783705507516235792) (lf 13624254603) (lf 13624254603)) (node (lf 3825606697) (lf 1098955282677751820) (lf 3825606697) (lf 3825606697)) (node (lf 14027440272) (lf 765703203366191142) (lf 14027440272) (lf 14027440272)) (lf 3350935)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (node (lf 96218677297294) (lf 7248535620) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733439131) (lf 101162317971504) (lf 121510733439131) (lf 121510733439131)) (lf 3178821)) (node (node (lf 1946378259) (lf 95669054717996) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 7674674273965792755724) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 891816085010546748) (lf 7852630117) (lf 7852630117)) (lf 3482023))) (node (node (node (lf 1089541) (lf 983075) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 981886979791339578) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 7305676355290286866468) (lf 7315628107) (lf 7315628107)) (lf 66528306159701)) (node (node (lf 86321394720901) (lf 981863890047156240) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 909817291058266148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 846767996659007526) (lf 133605092909203) (lf 133605092909203)) (lf 3391773)) (node (node (lf 10182981046451145187346) (lf 10469998620) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 91882494582086001678942224) (lf 990906273606893648) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510321749) (lf 1044943972181000240) (lf 6510321749) (lf 6510321749)) (lf 3391821)) (node (node (lf 14698373275) (lf 94566053642284) (lf 14698373275) (lf 14698373275)) (node (lf 103916332482716) (lf 7674755338759085572108) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257831) (lf 8560280145480326545468) (lf 15638257831) (lf 15638257831)) (lf 3391869))) (node (node (node (lf 122887) (lf 113262784675918) (lf 122887) (lf 122887)) (node (lf 1026913085091496068) (lf 963883576398102606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 8560118002699601379364) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 5301723143) (lf 94568200896536) (lf 5301723143) (lf 5301723143)) (node (lf 33538393350187) (lf 1044928579018416170) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 990885382684278826) (lf 64327135043605) (lf 64327135043605)) (lf 3260711)) (node (node (lf 954848893111279748) (lf 774711502937882664) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 93696104730989123407855654) (lf 7453151215494289850380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832795804) (lf 120953527566384) (lf 14832795804) (lf 14832795804)) (lf 3473751)) (node (node (lf 121506572230797) (lf 11677728814) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512325) (lf 747678905225494548) (lf 4899512325) (lf 4899512325)) (node (lf 128108541542568) (lf 990907372917112900) (lf 128108541542568) (lf 128108541542568)) (lf 10201096216))) (node (node (node (lf 9740061028098951397380) (lf 6346382602065745772560) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 8486285992611741450374) (lf 8322416736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 8560181053094384680996) (lf 5436465169) (lf 5436465169)) (lf 68726792364093)) (node (node (lf 5435957261) (lf 10201333784) (lf 5435957261) (lf 5435957261)) (node (lf 59926403915789) (lf 990893079467360312) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 891806191956049962) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359031)) (node (node (lf 14429905047) (lf 11275305000) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 6936741460621285212172) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 909828284765208632) (lf 1990885) (lf 1990885)) (lf 3162467)) (node (node (lf 270359) (lf 12483035194) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 891794094777991188) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501029) (lf 9003002008747719229510) (lf 8389501029) (lf 8389501029)) (lf 92369916264488)))) (node (node (node (node (lf 1335429) (lf 589859) (lf 1335429) (lf 1335429)) (node (lf 2214797329) (lf 14630518874) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 8560280123490093989908) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488242360368) (lf 1098992666073202768) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624369291) (lf 9664266256) (lf 13624369291) (lf 13624369291)) (node (lf 128104447402149) (lf 81370236190740) (lf 128104447402149) (lf 128104447402149)) (node (lf 63228026216531) (lf 91264028901414) (lf 63228026216531) (lf 63228026216531)) (lf 3326217)) (node (node (lf 14161207443) (lf 774704905331245084) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 945864779774967878) (lf 26941189365801) (lf 26941189365801)) (node (lf 990912328639266970) (lf 990895278289027120) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293509)) (node (node (lf 3959644179) (lf 102266124582956) (lf 3959644179) (lf 3959644179)) (node (lf 103366643761306) (lf 846753700323491852) (lf 103366643761306) (lf 103366643761306)) (node (lf 7852564517) (lf 1044938474622844988) (lf 7852564517) (lf 7852564517)) (lf 3277173))) (node (node (node (lf 565253) (lf 1335420) (lf 565253) (lf 565253)) (node (lf 1466531) (lf 981901273039798344) (lf 1466531) (lf 1466531)) (node (lf 7315529797) (lf 828752495148138532) (lf 7315529797) (lf 7315529797)) (lf 13724936101522781798484)) (node (node (lf 6346382602072256233604) (lf 79173159616528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1044925280483532836) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 7674737338654227218470) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3473695)) (node (node (lf 86321931657363) (lf 927827291588378652) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920813158002606098) (lf 990907373118521426) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321693) (lf 1044946171204288560) (lf 6510321693) (lf 6510321693)) (lf 3539279)) (node (node (lf 33537050976269) (lf 7896161321232462676012) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548473) (lf 7748569336651822268428) (lf 1548473) (lf 1548473)) (node (lf 66528037642343) (lf 936857579513495620) (lf 66528037642343) (lf 66528037642343)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 119853210615843) (lf 11208351879) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 113258019946574) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300615) (lf 7453331372673524531236) (lf 114912858300615) (lf 114912858300615)) (lf 1693419988264583224)) (node (node (lf 11745239183) (lf 95667712540696) (lf 11745239183) (lf 11745239183)) (node (lf 24741897609229) (lf 114354578513968) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 7305739408983605051434) (lf 14295916693) (lf 14295916693)) (lf 3244331)) (node (node (lf 3691192343) (lf 783718701655769128) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 738667307924226060) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 134148204101680) (lf 778319) (lf 778319)) (lf 3178845)) (node (node (lf 103914654638221) (lf 95665028399150) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 81368424251412) (lf 1630279) (lf 1630279)) (node (lf 15638233256) (lf 120953527566404) (lf 15638233256) (lf 15638233256)) (lf 13087506460))) (node (node (node (lf 9740205152083657228294) (lf 6420223621556246741008) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 2751782949) (lf 765688908842614796) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 8560199067492894195748) (lf 62127843434513) (lf 62127843434513)) (lf 14020088509751603462204)) (node (node (lf 114908697059469) (lf 837753101091291160) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915460059277) (lf 891816086688284732) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211594469526) (lf 9003001993354556440618) (lf 118211594469526) (lf 118211594469526)) (lf 3178809)) (node (node (lf 3825410071) (lf 954855485617012776) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 846753699786522636) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 101162318069816) (lf 1990887) (lf 1990887)) (lf 3342691)) (node (node (lf 221207) (lf 13825065032) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 990873288056537108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 936859780415881290) (lf 7584211023) (lf 7584211023)) (lf 107213658980392)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 917600) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 1098959680724369428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679219) (lf 1044956067077619804) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 9664462864) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044936279962468516) (lf 909808494965243924) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438002440724053245970) (lf 1044926379994775590) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 1098987168514957382) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 111055641018416) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 10537361555) (lf 117659287601196) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 8560136003903971360780) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 891816087560699964) (lf 16443547813) (lf 16443547813)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 963877535123947578) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 117654187327560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315529741) (lf 909817289648767012) (lf 7315529741) (lf 7315529741)) (lf 16443654356)) (node (node (lf 774704907278172292) (lf 702645111196188696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129205167055019) (lf 801731999512805414) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 1044926380263669798) (lf 64327672045651) (lf 64327672045651)) (lf 3195173)) (node (node (lf 117108525703317) (lf 981870488995971100) (lf 117108525703317) (lf 117108525703317)) (node (lf 837769598262853778) (lf 1044956066809110620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 1044949469739221040) (lf 68725718556701) (lf 68725718556701)) (lf 3195219)) (node (node (lf 85837127537679366701088780) (lf 94565516967980) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 9002947933666353479692) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 990902974870536260) (lf 66528037642313) (lf 66528037642313)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 10939662432) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 116556554829908) (lf 96218610196615) (lf 96218610196615)) (node (lf 114363102478534) (lf 891802890871013412) (lf 114363102478534) (lf 114363102478534)) (lf 8389615723)) (node (node (lf 11745222791) (lf 783709905562746904) (lf 11745222791) (lf 11745222791)) (node (lf 33538393350181) (lf 7248535600) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 846770192997908522) (lf 14832803989) (lf 14832803989)) (lf 3359023)) (node (node (lf 10268893331) (lf 11274879016) (lf 10268893331) (lf 10268893331)) (node (lf 828762948696850582) (lf 738667311950757900) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12986944728738600452128) (lf 1044932977064706098) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3318163)) (node (node (lf 121506572181645) (lf 116560447045686) (lf 121506572181645) (lf 121506572181645)) (node (lf 47833655336967) (lf 1044916484390125588) (lf 47833655336967) (lf 47833655336967)) (node (lf 7181262891) (lf 134148204101700) (lf 7181262891) (lf 7181262891)) (lf 11275624488))) (node (node (node (lf 5033271307) (lf 756683908678221840) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999399) (lf 76972189843468) (lf 57728185999399) (lf 57728185999399)) (node (lf 7584096337) (lf 936838889694953508) (lf 7584096337) (lf 7584096337)) (lf 909407)) (node (node (lf 936836693155233932) (lf 927825092565123096) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103365704237196) (lf 103361341546556) (lf 103365704237196) (lf 103365704237196)) (node (lf 14363033752) (lf 936846584397054000) (lf 14363033752) (lf 14363033752)) (lf 3391803)) (node (node (lf 101715094462613) (lf 92367298822184) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 990868890009862156) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 8560226100085774745656) (lf 1925315) (lf 1925315)) (lf 3244397)) (node (node (lf 86441664369572614215221262) (lf 786504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 8560181044298291658772) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 990902975944425546) (lf 7449731119) (lf 7449731119)) (lf 13087637548))))) (node (node (node (node (node (lf 90119) (lf 107213927448620) (lf 90119) (lf 90119)) (node (lf 1269903) (lf 13825409102) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9002920916466635718676) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 8117513262709334491216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 774698305577123856) (lf 9597722763) (lf 9597722763)) (node (lf 3825541157) (lf 945832893937762316) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461298454544) (lf 765703199339659302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260675)) (node (node (lf 5570207763) (lf 83571205996568) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122169870) (lf 115455096930372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 936849882931986480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326269)) (node (node (lf 12416458905) (lf 954855488033030184) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 828739301813977100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852597349) (lf 9003002001051137835064) (lf 7852597349) (lf 7852597349)) (lf 3408241))) (node (node (node (lf 1335443) (lf 1335408) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 1015928) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 765702099828031524) (lf 6241738821) (lf 6241738821)) (lf 16309182643)) (node (node (lf 86321394720907) (lf 79172353982480) (lf 86321394720907) (lf 86321394720907)) (node (lf 1400875) (lf 81371108990996) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 846767993974652966) (lf 120410819158163) (lf 120410819158163)) (lf 3473689)) (node (node (lf 46731190542357) (lf 10469769244) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695639569) (lf 111057922941002) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389369947) (lf 7248314416) (lf 8389369947) (lf 8389369947)) (lf 3457353)) (node (node (lf 14698111123) (lf 819749695013699628) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 1044912086343778316) (lf 12685107373) (lf 12685107373)) (node (lf 7047274535) (lf 8560226102284798001212) (lf 7047274535) (lf 7047274535)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 116559171977288) (lf 11074183301) (lf 11074183301)) (node (lf 774711505958748292) (lf 8322416712) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124504285802479684) (lf 1098968476816900132) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 8121147495)) (node (node (lf 3154255887) (lf 756688305114120216) (lf 3154255887) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 1098969576328912934) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 891806189405732906) (lf 64327672045637) (lf 64327672045637)) (lf 3162407)) (node (node (lf 954848893111279762) (lf 7822194198753371848744) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 134148204101727) (lf 1499191) (lf 1499191)) (node (lf 121510666338460) (lf 115455969345584) (lf 121510666338460) (lf 121510666338460)) (lf 3424597)) (node (node (lf 103914386186389) (lf 102266258800686) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 738671705970737172) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1044949469739221060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9664225296))) (node (node (node (lf 4899151889) (lf 6198790635077291409424) (lf 4899151889) (lf 4899151889)) (node (lf 127005875364007) (lf 119854284406874) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465225) (lf 90167201792036) (lf 5436465225) (lf 5436465225)) (lf 68727329366109)) (node (node (lf 26939175854093) (lf 113259898847256) (lf 26939175854093) (lf 26939175854093)) (node (lf 59926672416781) (lf 101161445654584) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834326425623) (lf 1044928579018194986) (lf 47834326425623) (lf 47834326425623)) (lf 3277107)) (node (node (lf 14429642899) (lf 11275075624) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 8560036924712169029644) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 8117504239017405317170) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145)) (node (node (lf 8117414157133615939724) (lf 12214829110) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 9002839851673342902292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 8117513257211776352326) (lf 8389533805) (lf 8389533805)) (lf 927848736896958504)))) (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 14228095060) (lf 2214830105) (lf 2214830105)) (node (lf 6107521035) (lf 8117513229723985657876) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992464) (lf 9003002014245277368400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476787339) (lf 783705508321542160) (lf 11476787339) (lf 11476787339)) (node (lf 7046832169) (lf 738671709124853780) (lf 7046832169) (lf 7046832169)) (node (lf 14027440272) (lf 801731996492890150) (lf 14027440272) (lf 14027440272)) (lf 3178761)) (node (node (lf 12013707411) (lf 756690504137375772) (lf 12013707411) (lf 12013707411)) (node (lf 11745444006) (lf 134148203995204) (lf 11745444006) (lf 11745444006)) (node (lf 121510733373595) (lf 1098979471933243440) (lf 121510733373595) (lf 121510733373595)) (lf 3195205)) (node (node (lf 1946378251) (lf 783720897994670124) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 8560117989505461846028) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 909830483788464188) (lf 7315693637) (lf 7315693637)) (lf 3506545))) (node (node (node (lf 106501) (lf 1335416) (lf 106501) (lf 106501)) (node (lf 1351843) (lf 954876376337989704) (lf 1351843) (lf 1351843)) (node (lf 6241738765) (lf 7674611236765148987428) (lf 6241738765) (lf 6241738765)) (lf 68727597867109)) (node (node (lf 95117487743109) (lf 981863891926204432) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884532266470469812234) (lf 936838888822538276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 936839987327434790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3490077)) (node (node (lf 10182981044251920580612) (lf 927827290380369948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 1044949469739343952) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 108858899480624) (lf 68725987057749) (lf 68725987057749)) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 94566322077740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 8117477196528920117260) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 990895279363031100) (lf 15503777959) (lf 15503777959)) (lf 3416479))) (node (node (node (lf 319495) (lf 113262784806990) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 981897974907617358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523139655) (lf 828752498637864996) (lf 44535523139655) (lf 44535523139655)) (lf 66528440393833)) (node (node (lf 5301985295) (lf 774702703623634968) (lf 5301985295) (lf 5301985295)) (node (lf 26941055131661) (lf 93465736896554) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509879364) (lf 1044928579018031146) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3309863)) (node (node (lf 1237015) (lf 774711503206318120) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 7674512144379207122956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1098999263142838320) (lf 794719) (lf 794719)) (lf 3359067)) (node (node (lf 121508719730843) (lf 11677859886) (lf 121508719730843) (lf 121508719730843)) (node (lf 6778691653) (lf 8560036929110215540756) (lf 6778691653) (lf 6778691653)) (node (lf 128108541542568) (lf 1044950569250865220) (lf 128108541542568) (lf 128108541542568)) (lf 13087473688))) (node (node (node (lf 9740205143287027253252) (lf 6420169578360718196752) (lf 9740205143287027253252) (lf 9740205143287027253252)) (node (lf 8486322021408760414342) (lf 8322482272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523123217) (lf 891802893421166628) (lf 44535523123217) (lf 44535523123217)) (lf 14020088513050675347548)) (node (node (lf 3288604689) (lf 10201464856) (lf 3288604689) (lf 3288604689)) (node (lf 59927477723149) (lf 1044936275599810616) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134471) (lf 8117504234619358806058) (lf 14430134471) (lf 14430134471)) (lf 3424567)) (node (node (lf 7896026202252887867526) (lf 7896026211044618059816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405154423445192728) (lf 7674611223571009454092) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1876163) (lf 936849882932084792) (lf 1876163) (lf 1876163)) (lf 3195235)) (node (node (lf 270351) (lf 12483166266) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 909808493555908628) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389500973) (lf 1044943972449714246) (lf 8389500973) (lf 8389500973)) (lf 107213658783784)))) (node (node (node (node (lf 1597573) (lf 1597512) (lf 1597573) (lf 1597573)) (node (lf 6509830169) (lf 14630649946) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 9003001981259928535060) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577312604388730732592) (lf 990907373990936658) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 128105521160359) (lf 801722103908155412) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618214931) (lf 909818389160394790) (lf 50033618214931) (lf 50033618214931)) (lf 3457297)) (node (node (lf 12013756563) (lf 95667980976156) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365777) (lf 990900776048754758) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960977617050) (lf 1044938474622779440) (lf 120960977617050) (lf 120960977617050)) (lf 3342661)) (node (node (lf 3959644171) (lf 11543314476) (lf 3959644171) (lf 3959644171)) (node (lf 102816283967642) (lf 7305757406889440149516) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778560549) (lf 103361341325372) (lf 6778560549) (lf 6778560549)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 1597564) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 116554675683400) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 846766893926055972) (lf 5436383245) (lf 5436383245)) (lf 13724936103172250566740)) (node (node (lf 702640716170477700) (lf 6420169582758764707864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102815948431499) (lf 90167202013220) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 8560226090190170095654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490079)) (node (node (lf 117108257235091) (lf 8043735265026314502172) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920815357025861650) (lf 1044950569250971730) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 111057922768944) (lf 68725987057693) (lf 68725987057693)) (lf 3211601)) (node (node (lf 51131384569877) (lf 8043735273822407524396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548449) (lf 8117504218126684389388) (lf 1548449) (lf 1548449)) (node (lf 62129454243913) (lf 1044943972181000260) (lf 62129454243913) (lf 62129454243913)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 119859854573658) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 963886874932985940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 7674692301558441803812) (lf 114912858300559) (lf 114912858300559)) (lf 1693419988264484920)) (node (node (lf 13892722831) (lf 6862972505321892069400) (lf 13892722831) (lf 13892722831)) (node (lf 59926403964965) (lf 115455096930352) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785941) (lf 8560118005998136262698) (lf 121510330785941) (lf 121510330785941)) (lf 3260715)) (node (node (lf 5838675991) (lf 783718702461075496) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 6789140486433576091660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348688) (lf 8560136024794692288562) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244381)) (node (node (lf 121506840682637) (lf 95665834033198) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 936830091722620948) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 1098999263142838340) (lf 1925227) (lf 1925227)) (lf 89620667432988))) (node (node (node (lf 9740205152083657228292) (lf 92368640737296) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 3288670247) (lf 801717705861644300) (lf 3288670247) (lf 3288670247)) (node (lf 6510223433) (lf 909817291930681380) (lf 6510223433) (lf 6510223433)) (lf 1007735)) (node (node (lf 114909770817677) (lf 954846689523990552) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915460010125) (lf 909830485197799484) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150809) (lf 1044928579286925354) (lf 14430150809) (lf 14430150809)) (lf 3211577)) (node (node (lf 3825410069) (lf 963862685005971496) (lf 3825410069) (lf 3825410069)) (node (lf 101717107875993) (lf 76970377740300) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 1098979471933341752) (lf 1892547) (lf 1892547)) (lf 3178857)) (node (node (lf 221199) (lf 14227767368) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 1044916484390289428) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 9002947967751213940810) (lf 7584210991) (lf 7584210991)) (lf 92369916493864)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (node (lf 1319069) (lf 983136) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 747687701318516772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 9003056064037875679324) (lf 8255332435) (lf 8255332435))) (node (node (lf 24740957921293) (lf 9664593936) (lf 24740957921293) (lf 24740957921293)) (node (lf 127554691580068) (lf 936830092729516052) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020455122562727954) (lf 91266713255974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3277077)) (node (node (lf 1220629) (lf 10469572636) (lf 1220629) (lf 1220629)) (node (lf 62125695688721) (lf 936859779543466058) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321755) (lf 114354578554928) (lf 6510321755) (lf 6510321755)) (lf 3260743)) (node (node (lf 10537361547) (lf 11543511084) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 846753703007846412) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155989721252) (lf 8117477222917199183932) (lf 134155989721252) (lf 134155989721252)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 102265520914490) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 119853210615880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315628101) (lf 936838887815643172) (lf 7315628101) (lf 7315628101)) (lf 134706416615636)) (node (node (lf 774704907479523460) (lf 702645112269930520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6862972516324592599178) (lf 846767995786592294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995624981) (lf 9003056034351061729318) (lf 51132995624981) (lf 51132995624981)) (lf 3227941)) (node (node (lf 117108257235077) (lf 85769423945756) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322978) (lf 120953527591004) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369885) (lf 114356457701424) (lf 8389369885) (lf 8389369885)) (lf 3227987)) (node (node (lf 85837127663781805736280084) (lf 94566322274348) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 990868891083964428) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 1044946171204288580) (lf 66528037642281) (lf 66528037642281)) (lf 3539327))) (node (node (node (lf 891803995751956615) (lf 13087146080) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127005338443943) (lf 116556286525524) (lf 127005338443943) (lf 127005338443943)) (node (lf 114363102478478) (lf 909817289648930852) (lf 114363102478478) (lf 114363102478478)) (lf 8389615707)) (node (node (lf 13892706439) (lf 783709906368053272) (lf 13892706439) (lf 13892706439)) (node (lf 26941055082509) (lf 134148203995184) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416725) (lf 8560136020396645777450) (lf 16443416725) (lf 16443416725)) (lf 3506479)) (node (node (lf 10268893319) (lf 113260972589096) (lf 10268893319) (lf 10268893319)) (node (lf 101167352135846) (lf 9002749775282748817420) (lf 101167352135846) (lf 101167352135846)) (node (lf 1585320401457250336) (lf 97863783186482) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457)) (node (node (lf 121508719730837) (lf 119858981978166) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 81371108605972) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 7674755370644922777670) (lf 15772246187) (lf 15772246187)) (lf 11274838056))) (node (node (node (lf 2885804043) (lf 756683909751963664) (lf 2885804043) (lf 2885804043)) (node (lf 7046766631) (lf 891789698409218060) (lf 7046766631) (lf 7046766631)) (node (lf 6510223377) (lf 990882085223497764) (lf 6510223377) (lf 6510223377)) (lf 14093861976347205419070)) (node (node (lf 114359947894926) (lf 927825093638864920) (lf 114359947894926) (lf 114359947894926)) (node (lf 103365704188044) (lf 108858027065412) (lf 103365704188044) (lf 103365704188044)) (node (lf 1753240) (lf 990889780730806320) (lf 1753240) (lf 1753240)) (lf 3440955)) (node (node (lf 10268893333) (lf 7822347321140702724136) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 1044912086343614476) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 936849884811231288) (lf 1990851) (lf 1990851)) (lf 3342701)) (node (node (lf 1319067) (lf 917576) (lf 1319067) (lf 1319067)) (node (lf 5436416069) (lf 891794097328144404) (lf 5436416069) (lf 5436416069)) (node (lf 110620845065368920025317422) (lf 9003002010946742485066) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 878301994438541356))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 13825441870) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 8560226080294565445652) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 8560235120479169036368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 774698309066784784) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999397) (lf 990868890211549196) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712334) (lf 6936741474914936373286) (lf 1712334) (lf 1712334)) (lf 3285391)) (node (node (lf 5570453523) (lf 83571206127640) (lf 5570453523) (lf 5570453523)) (node (lf 91277957943850287122137102) (lf 120952655151172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 990893079265738800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935)) (node (node (lf 828750302635278484) (lf 92366493712424) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399648939) (lf 7305739392490930634764) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 1044936275868319800) (lf 7047258181) (lf 7047258181)) (lf 3441009))) (node (node (node (lf 1597587) (lf 917571) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 100063074910262) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 6789167521225479897124) (lf 7315480645) (lf 7315480645)) (lf 134156727763122)) (node (node (lf 95117487743115) (lf 927820694518611984) (lf 95117487743115) (lf 95117487743115)) (node (lf 32438747504683) (lf 90166329376804) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 7674692302657953431590) (lf 133605361377491) (lf 133605361377491)) (lf 3490073)) (node (node (lf 10182728842672787832836) (lf 10469900316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215841098488869093392) (lf 1098989367538212938) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869853) (lf 134148203774000) (lf 6241869853) (lf 6241869853)) (lf 3162443)) (node (node (lf 12550627467) (lf 94564443029548) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 76973062258700) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 936852083834486844) (lf 6912794663) (lf 6912794663)) (lf 3219847))) (node (node (node (lf 90169886736517) (lf 119859854393416) (lf 90169886736517) (lf 90169886736517)) (node (lf 1026915284316102818) (lf 954876377143345230) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12249124504285802479628) (lf 6936804524210208047140) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 8121147479)) (node (node (lf 5301739535) (lf 756688307798474776) (lf 5301739535) (lf 5301739535)) (node (lf 1417261) (lf 93464864260138) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 909820588183650346) (lf 51132995510293) (lf 51132995510293)) (lf 3211559)) (node (node (lf 954846693886673028) (lf 774711501327269928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 6936642381429482881036) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832844956) (lf 1098993765584617520) (lf 14832844956) (lf 14832844956)) (lf 3359063)) (node (node (lf 121506572230805) (lf 11677532206) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 6936714443421567451156) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 114356457701444) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 13087408144))) (node (node (node (lf 4899282961) (lf 83572547584016) (lf 4899282961) (lf 4899282961)) (node (lf 6715398561535624495238) (lf 119855089713242) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 1098968476817063972) (lf 6510223439) (lf 6510223439)) (lf 68727329366077)) (node (node (lf 3288473615) (lf 117657945423896) (lf 3288473615) (lf 3288473615)) (node (lf 33538124849165) (lf 891813887665029176) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672326) (lf 93465736675370) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309875)) (node (node (lf 12282159239) (lf 11275206696) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 747674511205515276) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 9003001997752602951730) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 12482838586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 8560136008302017871892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 8560280150977884684358) (lf 68727060930605) (lf 68727060930605)) (lf 963877533915988008)))) (node (node (node (node (lf 1138821) (lf 13087719478) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 14362083414) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 8560235087493820203028) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577312605488510992432) (lf 1044949470007853136) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (node (lf 7046897705) (lf 747678908379611156) (lf 7046897705) (lf 7046897705)) (node (lf 1712272) (lf 828753594659766310) (lf 1712272) (lf 1712272)) (lf 3211529)) (node (node (lf 14161191059) (lf 756690506821730332) (lf 14161191059) (lf 14161191059)) (node (lf 11745443982) (lf 909835982755938374) (lf 11745443982) (lf 11745443982)) (node (lf 120410684874907) (lf 103358656905264) (lf 120410684874907) (lf 120410684874907)) (lf 3227973)) (node (node (lf 3959660571) (lf 783720901484331052) (lf 3959660571) (lf 3959660571)) (node (lf 103366643826858) (lf 828739304498331660) (lf 103366643826858) (lf 103366643826858)) (node (lf 7315693605) (lf 936852081955340348) (lf 7315693605) (lf 7315693605)) (lf 3539313))) (node (node (node (lf 172037) (lf 983107) (lf 172037) (lf 172037)) (node (lf 1368227) (lf 113256140750920) (lf 1368227) (lf 1368227)) (node (lf 7315480589) (lf 8560054952304818077732) (lf 7315480589) (lf 7315480589)) (lf 68727597867093)) (node (node (lf 95118293082253) (lf 79172354179088) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 945846088077295652) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 990883183661187110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522845)) (node (node (lf 10182981046450943836164) (lf 85768350007324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 114356457824336) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 936859778536783920) (lf 53332555767837) (lf 53332555767837)) (lf 3440975)) (node (node (lf 1286173) (lf 927836087681400876) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 8560199054298754662412) (lf 516151) (lf 516151)) (node (lf 127558852591782) (lf 1044938474891575356) (lf 127558852591782) (lf 127558852591782)) (lf 3506557))) (node (node (node (lf 581639) (lf 113262784905294) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 113257214640206) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 846766894463025188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528306077753)) (node (node (lf 9731956875) (lf 774702706307989528) (lf 9731956875) (lf 9731956875)) (node (lf 59926672416811) (lf 1098971775352168490) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832804051) (lf 93465736511530) (lf 14832804051) (lf 14832804051)) (lf 3326247)) (node (node (lf 1677910035) (lf 95668786282536) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 666609717912698892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 127550597431344) (lf 778331) (lf 778331)) (lf 3391835)) (node (node (lf 88521223348365) (lf 11677925422) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704818693) (lf 765693307761541140) (lf 5704818693) (lf 5704818693)) (node (lf 128108541542568) (lf 1098993765584617540) (lf 128108541542568) (lf 128108541542568)) (lf 756694358065217564))) (node (node (node (lf 9740205152083120275460) (lf 85771570872336) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 8486322024707295297670) (lf 666609717040283660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 7674755351953225105444) (lf 62128917192783) (lf 62128917192783)) (lf 14020088513050675216444)) (node (node (lf 5436219409) (lf 10201530392) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 1098979471933562936) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134423) (lf 8560226092389193351210) (lf 14430134423) (lf 14430134423)) (lf 3506487)) (node (node (lf 1253401) (lf 837761894499958824) (lf 1253401) (lf 1253401)) (node (lf 1405189058262794264) (lf 765688909715030028) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1876131) (lf 945857082321043512) (lf 1876131) (lf 1876131)) (lf 3260771)) (node (node (lf 516129) (lf 12483231802) (lf 516129) (lf 516129)) (node (lf 1035941177349128326) (lf 936830091722784788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630956) (lf 8117504252211544850506) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 92369916395560)))) (node (node (node (node (lf 1138823) (lf 13826023502) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 14630715482) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 1044916484659019796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 9003002015344788996178) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 81370236354580) (lf 128105521160357) (lf 128105521160357)) (node (lf 102158438020456222141603906) (lf 936839987327270950) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3522833)) (node (node (lf 14161240211) (lf 783712104586002460) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 1044943972181205062) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960977551514) (lf 103361341259824) (lf 120960977551514) (lf 120960977551514)) (lf 3162439)) (node (node (lf 6107127819) (lf 113261241024556) (lf 6107127819) (lf 6107127819)) (node (lf 1548349) (lf 7453331359479384997900) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 7674737350748855124028) (lf 16443580645) (lf 16443580645)) (lf 3342709))) (node (node (node (lf 2483134469) (lf 878304194132918326) (lf 2483134469) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 116555749425224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315628113) (lf 90164517273636) (lf 7315628113) (lf 7315628113)) (lf 134706416615636)) (node (node (lf 774698310208405636) (lf 85772107743256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167038635) (lf 1098968476817285156) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 8560280133385698639910) (lf 1744981) (lf 1744981)) (lf 3522847)) (node (node (lf 117108525670547) (lf 954848889352650780) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816619585683) (lf 115455969452114) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369941) (lf 945870276460675120) (lf 8389369941) (lf 8389369941)) (lf 3244369)) (node (node (lf 51131384569869) (lf 963864884700430380) (lf 51131384569869) (lf 51131384569869)) (node (lf 12617973920) (lf 8560226075896518934540) (lf 12617973920) (lf 12617973920)) (node (lf 66528037642341) (lf 108858899480644) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 119859854671962) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 981901273442500692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858267791) (lf 8560136017098110894116) (lf 114912858267791) (lf 114912858267791)) (lf 1693419988130267192)) (node (node (lf 11745222795) (lf 7822203197156533583896) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723179) (lf 120952655151152) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470319253) (lf 828755797172748330) (lf 134704470319253) (lf 134704470319253)) (lf 3309867)) (node (node (lf 5838659591) (lf 100066832859176) (lf 5838659591) (lf 5838659591)) (node (lf 101717107859607) (lf 6936714439023520940044) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600452128) (lf 936846584397201458) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293533)) (node (node (lf 121508719763613) (lf 102266795671606) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630151028807) (lf 945837291111579668) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976939) (lf 127550597431364) (lf 7449976939) (lf 7449976939)) (lf 878296496611885096))) (node (node (node (lf 1138699) (lf 756683907067609104) (lf 1138699) (lf 1138699)) (node (lf 57727649128487) (lf 828739303625916428) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965257) (lf 8117504231320823922724) (lf 7583965257) (lf 7583965257)) (lf 1007727)) (node (node (lf 87970662170764) (lf 83569326751768) (lf 87970662170764) (lf 87970662170764)) (node (lf 103365704237220) (lf 936852082962071612) (lf 103365704237220) (lf 103365704237220)) (node (lf 1753300) (lf 846774590507466800) (lf 1753300) (lf 1753300)) (lf 3277113)) (node (node (lf 3825475609) (lf 92365419773992) (lf 3825475609) (lf 3825475609)) (node (lf 12416524441) (lf 909804095509233676) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 891813888537444408) (lf 1892515) (lf 1892515)) (lf 3211625)) (node (node (lf 516119) (lf 14362001480) (lf 516119) (lf 516119)) (node (lf 4899528773) (lf 81371108769812) (lf 4899528773) (lf 4899528773)) (node (lf 7449960527) (lf 8560235117180634153034) (lf 7449960527) (lf 7449960527)) (lf 107213659013160)))) (node (node (node (node (lf 1204363) (lf 14631329882) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 1015904) (lf 10805780625) (lf 10805780625)) (node (lf 5436432453) (lf 6789149506826970382372) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 1098999263142969436) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 9664659472) (lf 1946296333) (lf 1946296333)) (node (lf 1044936279962468516) (lf 945837291984273428) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020456222074355730) (lf 1098969576328527910) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3293461)) (node (node (lf 15944596496403) (lf 113260167282716) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941055115281) (lf 945866978798223434) (lf 26941055115281) (lf 26941055115281)) (node (lf 68725987057755) (lf 115454224400432) (lf 68725987057755) (lf 68725987057755)) (lf 3293511)) (node (node (lf 12550643867) (lf 11543642156) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 909804095509397516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8560199080687033729084) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 107214866743354) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7516979272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241689613) (lf 990882084149395492) (lf 6241689613) (lf 6241689613)) (lf 134706416615636)) (node (node (lf 1171471) (lf 702645113075236888) (lf 1171471) (lf 1171471)) (node (lf 8633913991695816810658) (lf 91265841004582) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 828755793683021866) (lf 64327135158341) (lf 64327135158341)) (lf 3260709)) (node (node (lf 117108525670533) (lf 85769960816668) (lf 117108525670533) (lf 117108525670533)) (node (lf 1089971177395601554) (lf 1098999263142862940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 105181121531399715726983196) (lf 1098992666072973360) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3277139)) (node (node (lf 85837127663781805736280076) (lf 94566053969964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1044912086612508684) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 111057922768964) (lf 62129453998121) (lf 62129453998121)) (lf 878294295977984016))) (node (node (node (lf 1677860871) (lf 10939760736) (lf 1677860871) (lf 1677860871)) (node (lf 100616656707719) (lf 981902372954128470) (lf 100616656707719) (lf 100616656707719)) (node (lf 114363102445710) (lf 936838887815807012) (lf 114363102445710) (lf 114363102445710)) (lf 8389615675)) (node (node (lf 13892968591) (lf 100065759117336) (lf 13892968591) (lf 13892968591)) (node (lf 59926672416805) (lf 97862910771250) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206549) (lf 846770195682263082) (lf 134705007206549) (lf 134705007206549)) (lf 3178801)) (node (node (lf 12282175639) (lf 116559507521576) (lf 12282175639) (lf 12282175639)) (node (lf 101167352135830) (lf 747674507178983436) (lf 101167352135830) (lf 101167352135830)) (node (lf 942181) (lf 8117459203021131530290) (lf 942181) (lf 942181)) (lf 3408225)) (node (node (lf 121508719730829) (lf 12214599734) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 1098959680723877908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772237994) (lf 8117504250012521594950) (lf 15772237994) (lf 15772237994)) (lf 13087604776))) (node (node (node (lf 2885902347) (lf 756683910557270032) (lf 2885902347) (lf 2885902347)) (node (lf 31339370061861) (lf 909804096918732812) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965201) (lf 1044925280752042020) (lf 7583965201) (lf 7583965201)) (lf 3162371)) (node (node (lf 114359947894924) (lf 981868288093667352) (lf 114359947894924) (lf 114359947894924)) (node (lf 1433647) (lf 111057050353732) (lf 1433647) (lf 1433647)) (node (lf 1736856) (lf 1044932977064558640) (lf 1736856) (lf 1736856)) (lf 3506491)) (node (node (lf 12416393367) (lf 927833888658145320) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949019) (lf 76973062094860) (lf 67623924949019) (lf 67623924949019)) (node (lf 8929278100447367282850) (lf 9002956965054864048184) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211631)) (node (node (lf 1319063) (lf 983112) (lf 1319063) (lf 1319063)) (node (lf 7047028805) (lf 9002902902068126203924) (lf 7047028805) (lf 7047028805)) (node (lf 62129856946281) (lf 1044946171472969802) (lf 62129856946281) (lf 62129856946281)) (lf 94568939520044))))))
set_option maxRecDepth 524288 in
private def p25554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0e1d683828a0b153c28244e78aa2139a274c55109d113ae2a884ea88a3154c228449d87821272797c54d0ab115562a685548aaf15342ab4ef384623bca776c3c71dd93ad62d68eb49d9f08b47674ed3845a3b4a2adc2170ab53ac61e28eb09d2f0f1474b4e6f8b1e39ba0a5c22d02953a961e28ea49d0b0ef4742424b845a092a122c22d0489091e1168246857b08c415e42c184620b0215fc231057d10761e2841c882f0f1420b4e3d846638f2256c3c7095909b6117826c84d308bc134426f845e09ba161c23105850cee119833a867f08cc19f44b5878e12d2257c3c7095d099e117826687e30f0c1f84f2d81ae19021a1c23306850cf6119833c868308cc1a042c584620b121f9c3c307e50fbe1e183ee87d70f0c1f543ed87860fb220cc3c50831106e1e2841a89670f1c2594d79878a35e2784c3c31e112dbe1188b6e9e57166c75e4e8d84663a32794c3a513dd3c9e2cb86389e4b03f4029826a9e4705e4790c7610d471e7c3514f1f807a0f4278ececb07a13c6e26e863a9e3315cc31c46ed8f3e1bb278bc21f01f93c561338269001a159c1254f138c623c461e887130f293c3e0818ef49e1b136c0a24f0b8d3e1e52784c05b0b5a0fca719c0db01ae00a21e8c3bb07a1069e0d38e3289630f1c2584f07831e06f2782c4c31b953c0e26584c31b993c061088769037a1abe38486ae9dff087c0c3455d8a9a157277ec15f06b53bee3b0879d8f3e1e7277cc5ab0b953bde60a8dd50982385a77ac3bb007a04b476583d0896318942584d479a4e2f7c2608d46896304642584ef3878a17742bf4ef183fa080c0c34eef8bb201e42b282ab0ee61b6638386d89ddb043c259433384560cca5a9c219030d0bb617182ed16a53bae1e3810f09613ba61e384b09c47168c02785c700e21de63bc86918eb61a42393c3c30b520fba36dc7270db50c1e062830696e7067c0f24b6f8bba02541614b6b843a0eda126c22d0b3609325b4cb6916de2dac1678b9c96df388c1658b6e96d32da45b982d716fd38ee1708e3a9dc7161c2e34bad975a3b8c5d1842717793b8e5d68ee3084a2e9a773c3ff0b0e0f42772c22d05220d7c1374ee388562eb65d88bad087a2e7a075c0ef01d62dc2770c04502812d96146827516c9324e649827d1a453b7e21684291ba53b76311838e9db708b417a8ece8e271d6c3894ed98b3618e276bc1050076130c7328ed58f4204b234fc75b0d3d3b4e02182449da308cc0ae811104da15cc19f4ecf80860932766c4d90c753b2e38a86a18e0e1a82720c5ad1c813b262fa83b1063a03141824ec78f561eb43c24ec58bea179c308455b8a9a120c2ad4e2b815e02a4715805300513b0e2c580311cf53b0637186989d7f020c15546e38f4a1b8a75ec22d008a092a75dc0d501f1384e75d8dc70b22384a75dc58b0b1a37221a6c3af06993ae6347870c817b166405e4eb78786015406f83f29d6b0d4c7204eb3808602f2758c08b082d3abe723802903360822756c7b50db53aae3af86ab8f5a1aaa754c2231d4f034c07e4249987a09cc64b40bd845a092205cc0b9001e02f2135c22f04d53a9604584189c8308bc7204ea39a7a109c6974e9f9d46371c74f8db89d473a8c214842717713a8e6f9844117553a861e1822301fa015406a83f281ff088c07f4e9f885e109c5d04e9d8bea0c6c3094e9b8bea09441834e9981be117274bc08b08353a5674a8dc7087e2ee274ac43d08862e82749cbb51c1611046e147658ece1d92748c22301f93a3e0208e3700513a363128119067d3a2e06981e9844603da0f3c1e703fa07a2744c4cb020604ba743c58904793a162d3805107c93a0e1398e81847639fe0378e7d8d761a3e3d3868e9cf7089473cc2e9047d39de0ef80ba9ceb0a2411d4e738d021c2a738c665099218ca737c225006e0bac11f4e6d8166070c0e782088ef71e643bd4e6b8cce18ca343c6870f2618ca734c16b06bd399e2618105025d39962c9823e9cc70f0430c81050939398609787a18d7e1a763c0869c8d4f1a9c3b387a09cbf13740a24e5d84020c4272dc3af02a619241a786550dd61ed43cd414b8b32091a0a2c14b0022051272cc089016539561e285dd012a106271bc10b02120822362ce550d8938ae0e181cf01520824084822f016a00a40e181cf1c551b3e1198e368d171a2c367471f8eb61c7a393c7b50f051c5e3d287268d031a0438b4e578e2e39563d287748da31e943684e5382c2082239fc6870e7d39462d183e28eef171c341c6830eed1b9634386e48e331a0c38c46c78f4e1b1a727c7a50d891b4e3cc86d29c9b08b41264e4b821e134c0a44e498ec61a563c586949c8f05940b480289c8b059c0b180289c8705740ad80289c83016c1364e3f8df21ed43d44e3d821a0cfa320c2b1061d18ee320856b0c75320e6228b6905d6333a622c2df05ba0b245b74c2596a6310c16c8c2496bb320c62282e516b938ee17282cd19bd38e630586091b0d38de0868623067d35e60ce81a1083535ae71b8d79088235aa71bc42f085235ca71ac201040a079211dc22504750ce61178573067209ba719c2b5072538c60cf8390914f38bc4538a3f08fa2292453c47508f211944534e2f88ee28be23d8469145d38b60298e2b80ae0822714c29105f9389e0d585149c4b01040a44e2385da0b8c16b8b689c430b5c17182e91849) (q (ReplayFast.packedGroup 6 0x289429885570eba1be40f789cf01a63d3c18789ef08930a94105c18f1ec507be0c5848f144a14c42ab87630f121d7c395875d0bca088c1db83650a9a0ec418d85f512d218341bb837111de278c0a981b10d1202fc07b89ff012e0ffc22441b193c61d7c3c9872b0ec21bb40c581890322063c50b89ef07220cb4746834d0a3219d420286710362111a0f6ca1d0c2a085447782111252082c0f781ed1442123c0c58b6b06e60ddc51289e312d2179436d89cf01a60c443d989a11a2e0e6c4f7819f1c621e7c10447b3815e3a2a36dc5f50f661b6c30846159442185450e4a05833606740144615891e3d34494818b16d6289429885e50aae1d843b186ed0f12184430a86790be617d450289cf01aa0c447b989fe9e9b14cc2ab875f0ec61e4c3c48a250bca184433b85f30bea19c450289cf073a0e7c06a8f4c9eff062c1118a25076e0c8418b839f0bce25a44e7867101a619d47b883109ec70e747b14f7d834207927bdc359067d1ace34a86b29ef3066c09b81e29eef2dec5ba842516ed17ee20385fb089d2dce10e8b729eeb01147264f738b7e25a47b8c365049e09641bb89e311de054c1a74d31842e2872216cd31087e10b468d4d319a4210a46984f6f8eba3ab476482a505f53db606285f50d2d3dae1078f691eb30e747ac4f4d93423d344f74f698a6a155a7b3c2af072608147a64f65831e3d8e32f83829ec33a341c84f51985a332416e8b6c9dbf04e40998028837b1d24275418b944228740de8a25143a28842f2853103160e5c1d389ef0cbe19c43d787650aa920be127829c90573d444774785831e1bce0df86ab0ebe155a32cc6c30e2916d610f8f5706df081c0c34351815a03fa0face4506c1062e5128929143a3b7c4d083ab1442062c0dec48113fd062e1cb853503ea227c11185e706f608442ab87610ebe1d8c37686ab0f261e2433886730cea19dc32d865d0cb218443068a17062e06ac4e780d3041205344ff8585042220bc41585b50ed6159437986e506221e141388397049e09644f18351069e0cd41b7811f031606f20fac21109060c8c04e855b1d8a1d8c0fa869501e13b7e76f8a209ebf02b405380289ebb146428b84a10a953d6e325815909d53d660c7853504221d7c355809f037d3b7e4948a251dbe28727abc21f01ed3b7e29a8211072e11ec2f285570ebe1e4c76f86709e7317cc79c4f55808202d27a9c0d101f93d4603289fe9e9f034c7a6c2af061d1c1e2f2853d0322197420386710e0e141a357c6710d5e1ec27a5c0d501f93d261758b6c9e8f06642834ebf9d7e155a7a2c5ab04d53cfe2d683f09e53197428347078e0e1eba789c47713fd3b161088f3e8f073ca430843058cbe3b142fa82a70f063ab437c8f1306091ea60d585168f0b25a451089ff0b7e11dc1cb8a250bca1ea430a878d0f0a1d943c98f451252287429886710cbe0e9c4f74f459442289423b853d143a3d0e10885568f5317941cb832506420c6c44f89a1139e034c1d483a5125227bc29e818f0cbe19c43d486f907060a941874f4181a60c3a79fc55b1e7b3aac0df4f3b8eca1b7279cc0c7089d3cde2cb85ce9e6b063c0df4f33811602ea798c43316e93ca6777855c9e2707d41c14eef8eca1e32773c5a90b9d3b9617a8ed29dbf197c7944ed78e7e1c42768c65d0a093afe3388e9b8f261d7a74ac27d18813a4e38986b49d1316641254e878ede1d72741c00b0d691e3e0fd87728d2f03c430886970f1d39c62c88f129cdb14d47974e65897e2f4a380c7010ed1396e08c862506813946337858b0ce138ae0208e2a9c47010473647bd84523bba3ddcee504d51ee61fd8e228f6f00c474147b58b1639c23d9c31b1d351eb61b48e5a8f573a5474947a7885e3b7a3d2c0331dcd0bb617482ec860f0ec4183479f82be3b423ccc2251dad1e2e2ed8ebe8ecf0ef4728475b807639923a8c2251d0d1c2601e8e88846f089411b430587620c12156c22905590aae11482aa88230efc20843df877a0f7a1f2c3bd07c90d3e1d7834e84af089c12b4255844e0952129c22704a50d461d7835086970ebc1a5423d844a08f211cc225047108fe112823e866b08ac19a433184560cc224dc3c109350f861de83e087c70ef41f143e7877a0f9a24bc3c1092d127e1e0849e89330f0424c45078a9e141a227c553089d1ac638486b08e031c2438046f18e121bc234bc7090d2d07ee3b381fa8d5b1d9c35647078ece1d42382c7070e091b0e38386c28d271c1c34946e98e0e1ba2005c75b00151d5e3ad87568e831d6c3a047898f161e22398c78b0e611c963c587248e8b1e7c3a247498f3e1d22391c79f0e451e4e3d687aa8e9f1eb43a7472b8f5a1caa37dc7ad0df51dbe3da876e8d131ed4344474d8f6a1d323a3c7b50e8d1cb63da872c8df31ed437c46eb8f6a1baa3c0c7810f251c0e3c087028def1e0437b47558f321d5239bc7990e6d1ca63cc87288dc31e6437045fd8f4e17f239ac7a70e691bd63d386f48ed71e943b5467f8f4a19fa39cc7a50e7119f63de867c8eff1edc33e47738f7619f23b8c7b90cf91dbe3d9867c8bfb1dfc2fe45658ede15923b6c76d0ac91dae3b585648d6f1dcc2b246b58ee215920fdc6b503f51ace35981fa8d631adc0fd46898d6207ea005c68900151a16342800a8cff19fc0054e79844a162c73c4385875a0e121c0c3ad0701) (ReplayFast.packedGroup 6 0x3fd282fc5a307f6013c1f150218b460fec810505d86a609b282dc5a51e9d41662d183fb0b8d415e1a9833ea0ab08943a187390d861e443ad85ed0c65414e27184faa0a3005c20c504f807e08fa826c25506561b84364504b80820524824c01f0175411e19a8709073a18ca822c01f016d410e2c9861b047a0ccc37186b8a083165c7f0503f820e187c24e503d80120cd281dc31d04a91ade19a86e90d6d273e26d89ce9d83040c01e812d1d820cca81cc68b0e2940de2b08332a06b19fc34c503182ea40c2819ce4f04a940c61ff8ef4a05f005c05b502d8022007c05a502b84e608f2814c04d02ea01aa735c4c30c3239aa813c301065140962298488a043013c810502380de1de42e25021889a0f8a80fc5a30b8922a622688a8a03b1884774501b820a04b280cc1d90175405e2bc82c4a02b038c05a4eb99d720f42809c03307a23ae4037501189a23ba2771c28f00661c5438686930d0601c41b48ee2a01f159c7674fe7857e3f9c15e474b8d22401a398c7310e951a9e3538178a01b138c0c184faa0171424256500989963c3a803c04f00e13ea601d8175050a3ea2802c5790c71400e310810f09ae3ba2800c82b04793ffe027817500e13ff619e833b0ae600641374ffb81120b127fcc5dd012a0b127fbc6070b893fd601887509fe70a4475e4ff19cfa01c27f7ce7d04753fb63a086c09fd7002c3604fe98b5a016c1374fd5807605d47ea4fe78ae2005c1374fe588a639521efc5a307bd3f8e2848e969fc3188431b4fdf8a1215227eec37d06693f6e2cb863c9fb3076c7124fd781120af27eac12d0f421d427e9c3fb0b460f9602783e49fa300ec09687a104793f3e2768eea9f9b13b42d483f09f97187c083849a9f93043c0a34fc7847e18c47e2c7810d7d3f0e3108eec9f83166c1254a258bea28927dfc3ad0cbe1dba7dec91d14020e744f346598cb208ea7ddc57307de12aa7dcc231045e0c32255c4ab09e519c632f86708c8300a471986409f6f00ec11b4fb5813e083c0df4fb3861e0c44159825d0afd3ec632386509f5f191c0aa84ea9f5b08841db4fab80620a142c98fa980e23e9e73e823c9f4b033c06880288703063c32f83809f47147c2ab4fa18a3a101c2338dee9ecb192c0ac834e854f0e7c1538f649f3f14d40df4f9d82aa191c2744f9b98b20a0468b4f998a7a1aba695cd2b07ee348a7cbcd4f050231fa7cac28518813e4e2ca83d09d373a6c33946af873a1aba7c8cf9118960a046844f91851a0a246194f8f8ec21d8c3ce87890caa19e43064f8d8aba3e24378c6f10ed13e2e00680ba9d1f02241188e8e9e7b022405d4191842206442908f3d1e5d3e261b481530c920d3a5aacf8916e20b7c5aa4f8985d60b946194f87971e0b746264f85875a197c2f9876e9bf705ac27948bf8a3e22fa6ddc6470ca5045e5d687a71b7611046fd4113822e044c104493b894213f2468c5310a66147449d48cf91a217944674f838bda17a44834f818a6214cc45f4f7f88c2121a7bdc00d002e02ea7b9c19f04113dc60cf83929edf0ce47bd4f6d81be117a7b3c6611e8d1b6e311863c8ba7083c04f86da8ba317442b385d29c93392407846ef82b2192c0fd86ef06993d8e06d826306213d8609a813d00511ace35980f09e9f013412b4f4d842211ec7b44f138cba19c2512c31d0c2124fe298853d127d0d6e2968a2482c7058c1ad4ec58a5a08545104ea3821a0cea698c52d0cbe28963378e9b0ab528867978e9b0cdd2876188825b04c60de250bce33062128461e383c50a2527fe06f831093df3a645b788308e5f00640a041bd837a1cba4f1c6b10e6524a61b889288d5f063c32f86af037d273e0c18144934301040594969875a1be43448381029a0cb41af492984b20c44103836091df06ac7b08e26913f0e947b3483181be0c3a351c00b0dad0ade12785b1054102fe05f8a20836f0adc1c941b19d363cba0a8c20501f902fe78986a3036e054405f8a2113420c5c75489ce817f02fc0db80af02a203fa0c5cea31a3902fe49481510316289405f89a1073e17b46d340bf9252289444f88310a7a06dc0a8818b13fe0e744f78223076e3d9c50e8a2106ca273c2a685570bca0ec418d875d12d20dc41bb89e311de054c0d88e91017e1a224ffc9ff144907b615a81ec93ff05440c58a210bca369a44fc831036e28747a68a209063084450e482d824a06ea3a7c74f0ebd20ae32c83d08f3f34f41748c3c8db717947b641b7913e06dc0c58a2116d61a8c192896906ee20aa351ca21144a0544342c5e51a7906de5108929113e05440db89a1013a0c8c05c8b78836f24a40db89cf031628747b389ef031e027c2998ec5073a28920dbc18b143a34c40a880c5063a06dc04b80f10d2a1d8c7b48a24836f0c746888b791ede06dc2ad46158e8e1d742ae41ed866e00a20a8c1ed143a2884247818b04460edc0a88211042a24a4477837712d20c6c19089cf0f6626820a8ca1d0316123c0f68a250a62088c1db8a21106220b42ab87610ebe1bb43c9815113420c8418b8f7f12d2273c494837101a60c444f18f7104b6192c07b8a11014a07be0558eae82a3288450e848f03da07bc49480af0c2a3a2c4e7414f82a2053c19986e50d0918560c58a250a62155c3b086a304460edc1b2831b12d20ddc1b888ef13c6054c07b820503c204740bc41ef891e))) (q (q (ReplayFast.packedGroup 6 0xd828acc23b06531af43708328a1fb136c87e5157807e08f2819d0330d7137b66eb83f71bd9455667a83ff19cd454e6e383f71bc5454619f8390a29f1bac1a74389822a0e228a6c48701fd33ae67583fb19e9451e8a39144a2970b6c16f82dd173945268a29147228a0c841928882a28b45144b341c18a6a3da475581c0a28f267c18f889ca28b2504191887490ef250c191887690d7013c2d3825490d321a4190886a90d321a419189089d6f3c2475b830aa28744f4191913aa283138c27e513f89fe13f426784f2984f0b3c613513d817e219c1b4888ea27702fc4f0836911d93b06265834710fb186c760487990fa21e489cc46f10f538e671c8d7d0c0e35ea89bc28d04ea328a887d10f18fd44c66c383ff1ae50b3689882cca237021c88d488b811602da439c88b06460c5c1908872a26b31ec1728b5893a7271c18b89fc862744cc4bc831313a544ce18b832112a1440606a8e9098bb06ac1ca4a458bda2912617cc5d18ea31942128c7c9857016c1354b5ba2020b3c61783fb18550b3661882cd16b51b162d2907b0d8a1712898c2e5059e2d42897cc7b059e30b2634cc6918bd44b6324855892a706ac0d083aa9117254c43e83131115254e18a831f12a544ae02c84f107e10e261c48340a25325e418f88a4a24f227418a89cca247181c6e35121a2464482892cbf518263062891c60b0c12305a890cc090c0e301a3c7c64902a61e3a88fc2150ab9447681c81b2a237072405951199282445e18d898aa22b1b3438f8e84a22716ec05f511187ee318a4d6c5e51359443e1ff8c64a213443c3049108a21f31fc3058c7aa21b016c1f7510b810e072405d5101a20231fa884c60718f1441e4a18325110931a61fb8c68a20b013c809510387160b0a880c3fb18d943fe2f289a2a1fb07740a250fb842243aa87ccf230ab943de0ec8144a1eb38dc0a050f3840e03da878c3fb07fe36da3bcc77900dd43be4c5831d110543b60ef80b8a1d73c2c2ae50e984b20d82435c32510d5439e26c84fe98e3192432a4c5d98e231842158c5c98e3109c21e8c70a1cb3bec2ae4cbd84ea32f2306c6490c1a19543c3c79d0f0d438e069830aa1c31d8c3c4860ca1bf25244a585bb12852e5e5cb842717254376069821b01f9435686a8d94a1b7022405b5035a06a04ba86cc1fd040a03da86bc0e9110543565ce84291b41434e01983ff009a41ec846806ea1a3186c081833496af2d5c17182e116b52d5e5ab82e518b1433e0228244a19b086c07b50a582063e7279fc04d0e161c543868e4f0d261a0c79f5031863626a2715c22f1c55399e2618e66a053161c81846419f721902377c5510ddd287606d8a1c8f7b0b643de4ff784f240a27eac5831fed3e7e1478fd49edf015c7b745d384223e7a1cdc47f0ba50c161cd83049c93085c72445fb807608f20d9c587214900d601a81b2819b03342fd4f15845a3c52863c2d9218d432e0b390b29ceb00c473a505b84fa416a1c0c39d07013f3e2698fce9ed308447b447a587761e923c5c2290f151d6e112875a9f87135c7e150c999de0c0465a50c780f2176415550c58a12106a861c3110579052602281dd0291430671b8148869b19241a650bf8532166415050bd811202141874e9b8bca3a6c7a650bb803e004407a81d5016942e62ba856d0b9142de02c83ec9f7700640b28fbaa16b015410448af88ea11e423b88aea167097c1b04f9585160a3c7ca4de1843603441044c13898a132c6094db5a16637841fd8db4a16737846da8de1080236ca6dacdb51b8937861fe8de0a163169412a4de187fe0fdc6f04db588020fe46da4d9d81aa08226c6cd8d087a109c6ce4d8d9b2210ac6c64e49863a03142418e490ab542be06384730be61142856c0930a1a106a855c089058516d610c85b501560294854ce43030d3e8e10b84711f45429e10881be9f3b186c1994615842a18547ce50a587ea3c7a730c03b1cc208f27ffc03d07a21c543498ffea14736ec3a3c7470f3542862cd82910495427e0ed8e5ea13b15ac125509b8b3618f284cc71f0d81425e0178ffea12b04340a45093851216247ea80071f5142460ec89a0a11f00f41e8870b0dc6040c1998f891de93f167e2823ca11b393c3465001807e4002845c22905960c043c5508981120b02843c1d91c4942163498720a1070d4c19e4a698a3a29a2826c30120991ede02687b6a10304340a0507f806e162416e82830475113622683e2a0fb07742a2507b8b4a013413e82549ceb162473a50798b1208ea771c3ff1dc5278e1e084bf0f4912564f1844e87bb12541ee867e9ddf0a243a846119dde184283bc62320eb04341a0504f8b2a413a1f1c0510b4e0f8a733c6191172399a839c2151e5e3c2e77d8654920b186c319490185ea23fa343c6870e2123f6024867e819711ec47e40c98192032c33f48ff8b363b3a45ccf0b0c65148645c852111fe14d448045218a4214a4482424d808a0932838d06f0aad04a67658128a0df3bbc309506d81c61232835c30104a940ee0868ee09eef043c2574f3f8b8a40ec03748bf83560e4a216c42d1eed0a6e117822d053522ee02d8f3e8ab31534296862f0ab23bec32948b9917222fc45d5011822640427fbc28d1fed06ce0d98e66a0d30b04833c57104d541962ee841a830b06140bf8208a0c7150c0d0854aa0c3068428c4ff58512) (ReplayFast.packedGroup 6 0x54c0a74b719a16340c2208b70973f3a7c5d88433087610845cf42d3984a482c64182d316fd30b66168f5117720b4c63d4bb19762108c21a8dbe97632e9c20f8bb0a40325e423d89769e2330f44158d1c9c3311dc4c3446588ee11d42328a4e8a4f149c2998a569a8f38642608c188c6b164401e84cb1e2218d25ebd20117ae351a907c43f1a3948369068bdf098a2f4a906c4c9098e349a8d7d0f306c1443606980f69d2b443474a4f4981fe436487991ae9a13342413e8c8e985b30b416a8f48985b2d6416c8c2ca417309416a8c829e4708440928f22a4130ffc5c24ca39a120ffc6814a5d8b8216fc52e4c819c863bfa5f2ce7d046d20ae8278595007e20aa5f1c59119012f865f08be5097e2f8a625c10509823bd2611cc4b051e09e41428c229897328c60f827d1895328e14482731945481e2c6858718fd434e2c4858f0b2a375a637cc7b084e31ba741cd5309962f726bfc0331ce135d613e90d29adf35bc26584c11afd35be6ba84c31add0146028822701063a0a902c2d50f3147b613991eca407010426a91c29d2b480c74a8c1ca4070a241398c9a987330e48828c36a403351c26184cb1a3d41260089048a3ff186431951e9a3d247fc68e51e9a3d247fe1fc83fd1a3147f669e82d5199147ee29986f384221bca8fccdfb09f947de8fb8d3b07fe34728fbc40107fa348a8facefb02a203f46ce91a49a5734ac1fd83ff1a3147ce27f84f702c213ca42dc47508ee216a8f8cd6d07fe35ea8f7c3fd17e930868f7827d051230828f7cc7904e632d28f6c04d1cff00c473f823ca3d700f42658e70a2bf18948af4cb3809e013465951e987ee34a28f1c21123c544d669283f71a59333e89a82df17720b7489a42eb987a0bac5bc4cc1999e33028f3cc41199a0b546a751e5884210cc68d4e2199860b5461b4cc598720b546624ccf9c42333c1688c429983330468b82d518691e161088784a32b46540c351e388f617a43c151e18aba16ec83751df8b76184a606cc0d097e2fca732c4f309f90d2e324834a97af39945eb46118c22155a416c20d105947760ff820701f1476e32384e6a3b313fc25184fca3af111c8dcc72b0ebd1c067b4870104152eb60d291b88f4f18bc2968a20822f2eb408b87a7088610fc6df51d589de05b28e9c0651239474672d8dfaa39f014412b51cd89b613fa224c6f9089138fe71f820aa397085c2ae51c98f2619b28e3c9cb063a286a8e2d02d2321457e08c84b29fdf01448af405d87d20172536cfef00e123ee0ff836091ef182c3d640cb819623dc23288fa94d30fd480f41b18a6a06c249fca69127e29b2534c93f14d1470e0878142a383179470f51bf88522fda8dcd1b90a3146f62f28ebea377188c19f51b98a2e12942a551b781a201728dac5a31fa946ce0278e8180623a028d8c4b70a9528a63238649145146be6ce8486a35b086c05780f6a1e707fc879460d8bca183277dc1ff1df546ae118822d05f146a62f28d6a838308440e051a7a25a24626f3c5bb1bce0fdc6e85129810e0214104487790ee44a28d2c05507dd33ae048820896b72d6c16482df19d50d3e324834ea347070c05d415183fa05428d0c10f02810e663178920854f14d415391a10dfe0b943568398a3430e7c1538e3f9c7e19c2791c52f1e45467e03289c6a33b14c4797519b86d2270a5e1cbc3059e2f228b7c53522de174a8a3c0db062145161b4860ca14f04944af4f878086396271dc2cf18512da671d8b6896ab2d547c34bcf85be0b245e7434f8422155c3b0875f0dda1aac1a781f3214d3c2e39c868c98d70da463549898aba191c78547bf8f7e0c8c3f8490fa28a0c848a3486990d2243a43fc98906420c8c43f51998502308200dc01b07dd465e117822d0531059e1af835d02ce09aa77dc20701f931ae10a855d1df631aa8cac16109ed464e10a8558a32301040a0518f845e08cc1ae518d9df6195a8c5c015004602ea888c25b00b931ae7c682b718e118560aa86151b76130c87c46618cc20664282446da22231aa0dec46d018e06f28c4c5bb0b8225228c3c6470ca944be1458f9099e333c489751858a6215528c1c4f512c1460604682c099e30b7c678517f842a054c79141bd82b206f2678ccf1059231ea8bec62f12bd032e23380ca87ab36d44ad41b1836219c20dec3d50c9606f2250c4fd094213fa8bdc99500d2232a250c4a11bf5443614682750502308a6edcdb5221a0a72622c59b1bb50afe15f82cd988a0b32762c2150ab218bc33a8ec48d4f1a9c3295179919601944ca4f239e46155a8bbc16b06c545d628c9173899e152a489c15909d1243e489890e9313262418f88b29e033c042ab5171862e0c8c444491392260c7c438516f9d563cba8b6c04f1fa64214037460d8b761832883cbb707fe2e8243bd107064221da88ad11510d545ae240916a88a30c8c44941bd837a11428b5c2151ad545a61408c62a2cf0a348b34f3582a60d321ccc21107323cd28b3c28118f13e3610a8f8ca2cb16ec3d64c5b87fe0fec62d516398be0ffc63c4fa79f4e01aa777c04f0ef2407a4fcc03107f6013c037868f0d763bba383c70713f1438632483690ca935ae870855c971335ac5c78b85084e2e228b0c6630edd24ee49d84fea15315bc2b690a8a2bf169c1f350f186021e2a6f6d0f11bd945760188e7507f6013c73f515b82d6)) (q (ReplayFast.packedGroup 6 0x153442c8a4d147a117406a87369407081c27948598aa21534507802508c6216442d49338356146242dc54d0aa6280a42cc45b08ba13b4424c2050a31009601287358862497238dc593097619a48ff4025804a1ad692d8b068c57035422f45eb8b223b5a012c0250aa2153451d847714c11216049841a804b1534012854f1425048e2788459041100962f5812309b600942198aa4804b17ac91d80250b2200f41fe8ed6804b048c27a80250a12121480a8463166a17242d4862a824748ec2f58509024612fc2198b36824717ac1fe854d1469009609185eb1d4a10cc21a8a888027004c01281428bd71c6c91d9015090a14242f58b0509862a5c584854d082a212435a87349093216c4244735878a391c8f084f28d6b010435a471b8aa615347178a4e8d6b493453d45eb8a9a17ac5208a3f0bca2c2a2f5d23b0a122c1492787410c320f042428b09202a153423b85c910b229ac2cf8b0b0bd6178435a462ba43644fa091c5c30a12104c315871b247610ec219858b090a154c2a68a4709b613d42a08b0914f62c1454b80cb1266294c917924f0246199c2f682710e862bc44d786c305ea08f4553471ba476154c2a68a510c5e294a315d23b166e2c2c2c883fd24b1170e2e1854f0a9a11dc51e45c38a9e15345324485a476153c2a68eed0c0a10cc2e1862b084210ec57f8a7b011612b458284850e361cd44538413147a1cde23c88aa8e6b13c40458ea51d2e1164286820903aa02e405a82c700862a9c200923d15a11c6e2a8854d14c112b627684cf0a1243142bc84ac890b10cc30280e30aa6153438d873b0e6a1004242471b8c32153c2a8924f093e12dc26181011fb22a5a315ceed08662c1c21b8eec8b873bb4219926308023bb42198afd1dda1814210923b086616142a9854d077a168c1ef871d0e361a0438c87810e7e1cdc3ba84850b8610ec071862b160a2bfc53d808b24c118ae2c284cf15fe29ec2848fe322be49542ea8adf0c5608ac3b65253808602ca928cff5156149267fa8ab49ddb2c2c21a8401161648ec2c28eed097e3b5c01e8aa515b610c43058b3d09b628da776ceed083e2c92776c431080a2cdc59e92510a1215e47769257154910462a9854f0106176c208524789da2c7a91ec5530a9a03bc91e8e74a48b00640a1501b821a051a80ac5692476154c2a6924724a6497c585843b084229ec57f808b1fc63a9474b8b050a1a49243a1873b0e721a8436187350f2240545848599154e406c9228484a4973b0c5785015a476494c92f8b0b087629ec2b4842115fe3f8c582808b1d4a3a5c28692490e721e44925873b0e6a491c2a9854d0b6218142ce848500864052930d24b249e02d42619260a037038c2b4858101163f8c582924b016a02e4015901b058e018c11d5263886e2c1a930c041152d497e9298b0724bb10dc585525b88662cf292cc0331dad494e91d9247086616040198ed724a5495e26584cf24ab153c5194eed89aa3bb2929c43124a53b5e25f8ed6a4a710d420f92529daf0f4476b924ea4a715a4928cb3d15122c947f18b36a49f153c2a88619092d491e1fe924708022c22926c43b1615491e2b483fd161610ec21b842114f62c1c57f808b1fc63a9474b8b050a1a492439c8791248e492e0ed81df152e340c5785247811615a47528fe3160a3a5c28692490e861b0c3508b0b0b322a9c92592470eb63c3454b524b82de492c80d80b5043e367280dc02b0082406c54b524b82de15bc2b6817d1c862a5c015901b8986406a924c6190ade15b42a78551093e125c0808105096e2a5c02081db005202d40a1815d03023672923c2df15a149163048ad0a47748ec58643df8aa615441ef4287850e17ea91fc5530aa248fa921ced72483153c2a88105093148fe02783e0a47b121439b86bca47710cc5a2407f8da201fc15681930cfd48e630f83329dc71694026870b1dc6393c7a752378cce162c2f75065812a41922d6c05b0b59411600890448043004c01080b699c338b41374c5b99c20fec672446d98b611b291ac87500ca230a2d6c5ad07dd48ce034806710cd48c61e384a31c6548be2b885690b9d48b6500922713e93f1e2c98fc6a45720d4913881aa4530c3c06d826ca44f18bc05f522580ca23c2911c1d9022d0ca616e907f05060ca2910c2970295487e2d5826ca43b0a5477c51df826e04fc71947878f0e477a90dc20708bd486624180750ec21d8c3ce87890ca219e43094075842e120c2ae407380ea000403948b98b221c2430d88b8930b26144b95217a4161742686cd071a161994686521591760c420cec139026638cc104819d1dbd484e2dd8966a423057c0c347a1807608f43d08126a41b347469c84c717a9482e14c85ab0b91481e2b985c8a40747a48f0c5a90b9141c62dd86549a8f351c6ec401b8aee006a5ecd20d1a4235342658bd89fef17cc0de4985930a16ec4c14feb9a86348c2608bda9edf12048f04be58b2a13040828fd0826303a416e8be500d504ae0988003025508de7f582369ea30a542e84f35809e181c2c1828d0b460fec8114e9f842241c249eca6514d614a449e4e6b899620aa6dfc02f1fed340e2c58e6a990704447b7439b863a0e6a182c31706090b4e16682d2985716549034c2583b6480a5d8c3691e6912ae2d68c2a82cb059425544958aa612521eec3bd07b91ade11586b6829f) (ReplayFast.packedGroup 6 0x1e6c88f84010ca91f261e183c70c8e19243e4480386d602fa3fec21523391fee06992388fef150450847f3873a3c1a04ec64901391fc68e4875e8fdb121c24787e981aa11823f3c2fd05f20e9416247e5813e39223f1c3b10faf005440447c9901e37ec40e47c78b2a455a3dfc5510a9e127a3d8c3af06d919f601885a70d6918e6149826c8bf3165411d431f8b4e473a07dc3f71751027641c8dfb10a1005604e801501a6088c18f889f1e820a943e98835102220841ce80fa88fb0dcc2168387076d0c7e8c58e8a802b02742b68015063e24a4125847d0a0702bc935447d863e24a410d80d3003a008c2bd857506223d0416183a702b241741db431f8afa009c011857b067e1ecc0ac82c31e81027618f809d0f8e20a493c881708e6146c41a80bf0c9211f43fd83230bce123469e447da4f2205c2f98553113e20444108fbf0eba156a0acc3a71c61027604e831f02b21f4c23e880f06e61f3223ed1230ada0054726857d004e008c2bd8b6b03be0e9c161834105a61ff421687c882b311f43e3409d863e1f1c0ac809d08fb203c49480630fbd02760ac809d113e1f1c93c88351022054c1d7820f0a36063c1ce88170aa6031c34486a91f6905663e3927902b2031c40b4159813a227c3e3851b02b21f342be80270682203c216c37302be0d7a0acd279085a227c0ac818f102110b62a685531095056644f820f24f210b43b48503029a056423e881720de2082281c3af0d1207ec35486ff102220d43d883af24f20bfc1dc865f073a06fc1058381065e205c05f864924f6394433e85f90f7910b61d7820f0d6205340ac842c88fb0f0c1e384f310a110b61e183c709e6207204ec7fb0f8e06bc011801501660274414832316fe179c41a431f8f8e49d493c8a11063e24a4940927d078e15f42b6863909c210b4013833f1c6215d41e2847d0a061efc24588212172376c4238fa110851efe1788ff31c6a0c42281c2f71fe60c3223ec56d004615ec00a8e4d05861fec93f8cc0885b0f14911431f942249e41e183c7063e227c21687e50fe21fdc3f487e30fda1fcc2a980c70be63e8c32e83ad0332085c3ae87650ee61a24323814d09e61f9a216ca11078a122c216847d10aa21347d0885c88fb0c9423e8684885b0f1442788571f42218218fc31f100a218c43f85e90f7d0c7e5088503078a1f5c401831f24e210b23ebca110a060c942f287bf878a34d46a584251a49140e1e283c70fe21fdc3f487d70f7e179c69a8d450a06352a940d27d043a0edc2be856d078a0f1c31c922309c149fe1918828a4fb206c5089279078a122c23e92771c16370c6f7c4271bdd49d60118015016a49d223ec47d08d6212a93dc39d0ce149e61e183c524e528460d08a10a4ef14dc2918856a4eb0f1408b527381be1182938c023002a02da308c47b0bca1842378c2151cda1bc45d8526f9c8227fa7b9c2191ee549b62e1830e915f22bc9004e3f873a38fa935c3a905f949a625b84fe83d719240f549358a3a14cc29589349ebb3d742a34ebf8a6a084475f46598b2a1962932c95f064a225a802c9ff24c926062b4900488e326042388986a4cf080418752659caa0c32615d0d3185631942c18c62a2470ea45b54659807e1962305ca1b08fa2272304c6090c16448a32cc65907a118266e286091bad35f662482df1af942c64ff8e54800b0b3c18085d92162001415550f1a1e2338a931c433084236f25d6cbad0a8d498606a80cf0831497e30d8334a4bb42f405d525b85e2422281ec37d207a0ab2800c59520011cc60698310889f191c0aa84730be6031c227873109d13b1e23f8a248c1f3b1c307427b8c3609ea78ecf1d02550bb61cb82ed05b62d5a176c2ed18860b9c5bf52598a12457a5c8c22124210b666c482d917210ace159830ca0cf114c85b4e2f88364954833402d805a38ba92bc4530b5949568328831082d023e0478455082d49362b9856b0b9148f624891f28e971d2c360523b8a1212ca91cc259062141c63239070a4370ddc7d644498a7a06fc354844905ed06fe0c7839d037d47468e88e68a2bb0a248ae517d860241ea7e1c5091f85453e17a8f328d5b15e425945cf8ae615ac2e740fb8416063c38086ff08c61ab407d80970ba5431610d81e28e9f0ebc0a986b08bc718b42f1866c8a0f155c3a78506a0df11c47b450339da63a2a80cc04d202b161c7e2c3ff20250b6616c8cd89adf0af4675c08d19d5323e1428c8e80eb0c742fa8075090641ba5f0cd6f17c13ede8be896a887310e421b8ba69ddb041c91c456f8aee15bc2e44251886609425f1c58717c5172e2bb856f0b953b5e2b88bbd8ad217220a0c01f001e0502128c7ab086a10c45de41eb8b820d9c1288c7121d61e6c0f5914e84f716941a3827b0b8e1dd472786e304ae001c1994ed5845201e433f4e2f81d23cd2535c47b135d280e2c98fc523fd216e02090188e6f0414261861909391ad6819823a8b8712ac06f85ac835314d41088a20834b16a41f5412383520692012c85b004a048c26c86b48247170c23186b520c61cdc28484f70246280a528c223076d293e2cb85c88247048c2a54a039406117a091c123043213fa526c4d914ad291e7db803b02063b5242cc1ab07211cd659b84c116151ad639a86b48e6f1cdc592841f16151cde210843315fd06960d28028804b118c01285530a9e)))) (q (q (ReplayFast.packedGroup 6 0x2fe2606cc0d182929162de836b0cad06a632f839d035126b652289ad135129162f48a449d3f145420b4e9b81ea2c42749c3ff1a493a3e5be83ff16e918de90386369cdb02ac0528aad0432034c1048a0504b60c42723c1c321e939166ed83ee92ff120c4bf4e438d7638ee341901e9c6b16448044e338b223bd2718c2f1211215a47674e2b81d2227270bc2f11da538562b9863c9bd709dc6f546ef832e1bba6fed11d063d37ae1ff8f3f0f49220607488808c7f136431f472f801a1cba647c1dd139d30b6006826a924700c41428a028a3f125429a851f124530762cc82931d7918e62d5863894270d4c1bc4913807a3c72482c59312091f963b186950fc9217e24a8a1e90670034817464b8c96244a412c599191d204630d858b0cce176431987910da21b8c81e48099fa60a3c40847f9820a130424d47d19d1a24ca3e1c5310a4a284a24ac53d12490c166428c1d05aa3272010c8330f860c143e88021045a08c424a847f185a1fe23e8c82510121f42182c46306091f462fb839b0fa120f62218d24900308cc11783751df91ffe2f28ec6892b125440047e5842e03c23eac5330fc90c163e18825060a17dc18e85f5042e1842182c83d104a10242fb885f0faa0ea41d383050ffd20f63e1882510660e6c2fb4305860a20f26edc0592169363604a85dd0581359e06f92149a83037401447a7842e1e9a679cf7b01ed33a605280ab15591fbe2a081a10fdd32fe05880a9153932e62399138991f0a5c75e44d78b2e135c7f040018002001c0964c81807e0a147f887c697c7041424e4bc1841238b40af8aad217a09ba5aec08723452cc68e885ad22b5285e32e851f0ede1d747974237844a08da308c5310c21005600a8a16824700540914b2f802a477a0f7c01503dd281600a8a04833b00540ce41f5802a07d20f6c01503d916d600a85b48c8300543204b2d802a3e92595c0151f652ca600a8ede963b00547b04b11802a3a3a581c0151ebd2bde00a8e2a95d300547574ae1802a3912556c0151c852a7600a8e4680530054014457f802a15fa541cb5d05ba0b7c5e046b78206186c35b41b1842206c2520c21122dd11f6110847c84a3118c1284a1184f23b8a4fcc0db222117e601f85f8925f16545f1490f86e62e42143c589050d21de0128a9c90c700945814861804a2cb242ec0251655215e0128ae090ab00945744851804a2ab2427c025150521360128b2e9097009458e4847804a2ca2421c025166121060128b10907f005417f85f71c651e3e1d7878e8c2b085430a483b84223c020a7c22b029d20e61638876906f0b1c487483587f645b2414c5311d35208631090108ddf0ebc37745278a72149a40fc28913f120764188eb6902f033460e8279186520568fe8c3c90130ea4204469781aa1172050c47f014217a434b4807804a2bda3f7c2190276078a204c4090ff220942fb822d04620c5c660460f8c1e3c4a38fc22d045e1c7a3a3c21d1ef91c7e2e58e948d8f08b41178e948bef3ee440344078cbe14942038f46892b08b4118802105a511ae71d8c58881308b411882f687c7005407f8f1701a23d7a198c2111cd9064e00a8c8082ef186c1fb85a70b2200cc1dd804d044e0d1c18f86cd0d961b1c38f86910dca1db41f1900700de3e7419885f7081211ac063817702e6064c24a45db89da22ea2bed1870e8e3eba2bdc1db0aeb022c7aa456d859e4132274ca41125e14a451e43cf8b2a161c6204129807a04a21e6c7ef0bca1fd2094c12907a10f1e0b5913e878b0fdc1fd8d92878716441e843b985e20a8a066c273191d02761ff8ce8804f1a2435481b8804713a40f98ed0803b192440e40159052007400a8023078e0f1449980cd0a85008e1e383c51266205c066857d0ada18dc93b83c71a9a350425f8d20802b205c00a80bf019a15f42b683c5078e009c3238649077224cc93b8637013a150c01143b987860f1c41d8dfb106d009e05f8817019a15f42b683c5078e18dc00e893324ee150c011886108f615543b0879d004e181c915865080a32dac52880b4804f0f1c40440238c5e470200ec57d0ada033431b80bf102e005441f88410a6218bc2f283cd1c3d005640b88350afa15b4066863706f602fc013801d004615ec1dc857507860f141e3862f0a6e207c1a18015058a09bc02880cd079b20542a140519bfa385c6ea8deb1ace33cc65c861f020e0f341e785a70bb6014240fc3c3078e37ec06684f6903b0da48c9481b9b1a36846ca84251b59205e066881a901f2e844078bb2902b0f141e3851920c61442408ce5720b1203e25f8bba901338546e984bf1c3d201639c8fca8fef085487c47e38b0e06cc2d18e928fbf0d946dd47d7891e36d23e9c5f51d3d1f367908f2e819b033441a409d87860f1c323809c8f9332fc61982d51a15033605f87cd0fae13d440e881510421f243f187f70fa6033423a91850ec21e7432a85c106ee1f7a3fbc53504223cbc3b0879d20e220a23f1c4f5103a154441088110f921f8c1b280cd0fa614d41088f2f0eba20e43b740cd902a0f0c1e2821902761fdc40f8475230a1d7439680cd102e0dbc23047cd817e0f0c1e387cd002a2024402836923f2203a402c7cd017e20144104811878a0f1c32f8810900b15343e487e3078a0f1c40a880510721dbc7df88118cba2044499881e907317d441448058eba) (q (ReplayFast.packedGroup 6 0x2ca02bc19f01a6015c18842db98da0fdc63242bd84da2814077cae10411015e02b80ef05b60af47ce8c4e85b703bc02b82e3057a443a077c0ef057b3d4452840ef85ba02cc07a819f01a6038c235805701de316462b828d0c0e25e412d8b11173a00bc79a8c5124ae314a077c46b033e0b7405980f501a6038c02b82c705c631fc146848712b6097412c80ef015630ac6328fbd05760af42308c6d1d2e013c47791b11f890af60698fbd01ea495c15e83910356151c61740ef81a6096c12c8089081202ec7368a0503de082445d811108c20e445b740b381de02cc5e382db033d03be02b8c5505c631ea059c057178e03bc0598c3105c631541fe8c4e816716ac163819f05ba11ac044883904b20a541db8b6b03fa02cc2e480110ad215ac8a890aa81df2f1c02b91091852093c0cf8839114a096490d8a27147e290c47c80ef1f1930c663d83fd18c930a661482e31ebe315a614cc7b080231fa5f4c2050402078a5e4d16307fa10046314bc79d52067a0e5c1d503960822235c0571f4611aa5cec05717920b8c5e34b57811230a44d0475189da3c2216ec05716ad0b6e4ff88a680af067c6d680d3062236b43a882df05b60b2466f82dd173a067c02b8d9501a616547cd83f707fa366c6d3805b0bb63d4474d8da91ad22fa4082817509823f4202bc19f1b5a1d4416f82db0592337c16e8b9d058e365406980e30b2a3e6c6d080f51b62366c0279013096e30c40208e9b00ae3042618c59517d230c47d48d989b6316ac069805b1d36293c6184da19f3616ac06980891b4e054407e821b1b4227bc22e80bb008230c41c885970c463bca6d0c41f1caa36826d6c75105be0b6c1648cdf05ba2e740cf82c71b5a36c46ca89ff07ee366c2d4914707dd36c61848f9b1b2a16ac044859507ee366c2ed912b1b52388c5f484c1020a02e40d78e609b5b1d4416f82db0592337c16e8b9d033e0b1c6d689ff0916369c6ca841f200a36826d6c3091f36365480084b7017230a461886378b2e18da6ccc597243a35a26bac5970db51d4616d82df1b5e208416f82db0ea232ac0cf8daf05fe365463ac779064635d23a8c2db05be36bc3a8882187fe36523a8c75105be0b6c1648cdf033e0b745ce82c71b2a038c1848daf05063aa407a8c750082208263acbe92002207c2608d9b0bb636a2410ce9b16ba38b23a8c2df05b636bc6ca83ff05be0b6c16382dd173a0b2466f8d95033e0c246d782831b5e02e46148be9186200c43a890010d72131c26086811b5a36a40ea8f07104130c675e8be89853022471181cf00ae2c42454c3ff1b310bb610c8e52857b44ac765419f833e36c41638b5718520b2c1718eaf1861067e6d882ed058e2d5c61482cb05c630c463f908901120af414685711152443c72c80f5033e3df2454cdb116ae0b1c61482cb05c630c4844857118fe0a3404482bd05da44244548c7b02a210041c8897918ea0a72614cdb1058e31641678c291b1a314e6298427189d067e14e837104de33840cf8f7a9cb30b1c84485790ae2022415e8873053a0dc4137800d0032396482b815898eb0d4c670826f04363e2a454cdb122120bb41638873053a0dc47f48fa105960b8c6188c7b18da36340778c7508b622a27d0cdb1058e316462a82cf185210847d04fa385960b8c6184fa19b1a314a7cec3ff18ad3d7e2008c548ef301342d2828d0066161c3bc4db19b620b7416f82c905b60b1c66f8b9d1d5f3b5c8444db185be0b2416d82ed058e452c7af80e319be36bc7cd90890b1215c46ca83ff1efa0dc490d829d130209bc6d880491d5e3f127bed13312f13d7e24782db05be0b247af8cdf1b4e0b1c6c6869708c93d7e16f82db05da0b1c43983711ebe36346d388a708b63d867f4829c9ebf0b7c16482db19bd1de636285c5062a1de25a8c04d0b4a408a176ca5116a20bb4163887305460a642d58f611ebe2d5a7b0c2c70b560b7c16e8b9d1ebf2ef48444b5196a20bb42354b5185da0b2416f8cde85db294417648e9a25202da176c2e105960b6c1768b510c1f0b1c5b580b885db294416382ed01120b8c16d860f1f5a2dac4d08bc902ea219c18a88d28c1f183c16d82e318991f4e08680288c1f311c16f8d688a4302fc8cd88d285d7333c1758d3c8a3f44ec05f860f0a42147c1b489e48c1f183c1b489c313be246418b87d28c1f234c7c188f111d20c5c2fa860e9e8f048c28a42e7987a2de41738d10822304440b64cc5998a34b26facc3f19960b546a545fb8b2617ea2b1c5630baa1274280841c945f0444104481599e22052232c465145e27f26f0c425086213146fa4d1b9bc23dea211cb751a3a108c68d418b8316479469a841f1a493cfe8fa91e881f32cb407c4e6d8436034c73680f686df08041b74f2186e2294414c90bf1db646ba78fc5a922553c760b08f13843206740c34f0f843e034c1044849882621242304f0789c613b47e98d9a8afb00ec2c9823d17ca1ae439c857d1da13c0608c862520ad3bf6265803b07861c2c37181030c363b1c3d683329dc70ffc14490009dbf0bc447f4ed18c321fe2765c38d04113b1e2ca8f0e9d7b36c4265900094d711a45354eb78b223c7a757c4cb1d5e2fa2384c4cb0e123b2c1e14eaf897e13146d48c251b59305693684aa98234304606c1c30411137e26f8fd897e3303460a8c11098a2fc260ac4b90976) (ReplayFast.packedGroup 6 0x20dc06b8312906f0dc4151477989e20c822fbc8d11279027616385f70086015c3bc911b21b602e405b821d22523b6c0a58567013a13c41f8cddb07e11de602b82c70bee010c8858ed30446035c76d856719c20a841bb8779064215a4844912b013a274a3bccedb0ad60b1c021910b044608b477d80fd22522cb405d83a703b20cf443845f781ae1de4189c31310da12ac74a85f68f4f38b413345f7929e0c5c4b340b3816638e223ece9f022d0676100819c864303d40798208833b46042b88ce081af067406b832110720c340ce88310b5a0272190c19d01ae0b1c8719033111a256c19089fc876b014c136419d85fe17dc02b82c7076a08843d3847d121e057c7b1819d07551e9e06b883701ae0b1c06983111c8240cc02b83b313a90ed61da8e8b01ae20da2a2cddb07d90ed606b8057072e0b1c04b8a4310f63b9441c87a7091a21b44ff80df11760ecc0b5912f0a8a0ed4104887f0312072452088688f4f015c06b887b058e02248488ee5165227fc74a8b110f4d2ca652182c700ae022443d909101ae3b941d9912f0f4e0b1c02b83b301ae20e4588886d13de22ec1c38e6890f7290c04480d705fe17dc02b82c701a6088c1888f630766099415e887b07550af605582bc9487035c52188369623035c02b883917920b7c1d98b8f114e05d46be4a438e62015c06b8e4114863b94436883894870b1c06b90331c820de44ead12f10da256a499c54b0a8e133c499491785fe17dc0e480ab171921ee1c38a4288a312d42284865a09246423d3c8650646231a2a2c87b0646261a29ec4c717e10b865f884cb1ded0b664f2836911e1028e48e80a30a7a111a167c2170f4e19d42ac42cb817e23c47c489e481af09c402b87790a8a27547a0892916ce08741d382a104ba096c18782cb01ae0dbc48b40d7858e0c3c06b82ff0bee09345978b2905c2450c16c42cb861e035c103820505fe17dc02b804312023b6c0ec883f0b0215ac854833d2286046c5ad82e1059648c440e809d173a0b3c6698cd1162233525adccd9059e362204ec09d059e37b24eac5450ef224a45b382a104b63d04163883105fe17dc02b830f040a035c92983ab072a3a3448b85ad06de2c748f948098c9e20222a2c2c70ef22e4c02b83a70a8a2dbc49482ff0bee3a2c38382a104b60c2448b814b1e3a275445d8b5a97271c1c15082c70ef224a43838b931f0e09745cb89170442061c89587d702952e5e16387790612015c0228b9b172d2e766bb8d731622361a48bd143122e052a5c9c2c717252e6e11082b907552e5e02283b521e92e560a2822121812e4e745804324b92e3e60b83ff17ed245e48b82e522612e1e02190da970b134484d45458a8a3b6a5b4cbf102ea2f825a7c1131dd12d2e8df8c0296932d245a7842716952d9e148830c96c32d845fa83f717f52d861ff83fb17d50ae617f85f705720e2c556820896b711842464b47891a229c6674a838c760b845414b11809e1e94809870d064638ea47ccbcf178523de06f8309091a229c67848a59ca622ea446c8310b5a2d6a438d1d9023521b623682df1bd91de615187078766015a307ca0113fa1c1c4f945458ad242aa235c81f1b6d114627084f8873f044c3134315803e05b2171c11309c10b8616588970646282a165d22714460c8c450414b88a227f205ec8f71f19015e1638057062a052c1658599017a3acc0078b69245e0b02165c14b073e015c1638315059621c42358b6085970b8c0a5839f00ae0b1c18a82cb05c211ae92d85691d650b8e18a814b073e12ac1e282e31bd9052e02b82c7062a052c2358057058e0c542a28ed316c111ae2358545862a015c1639033107111ae02b82c7062a3b4c170439f86260c56163839f16d2151402b83150b32393400782c10ae2172218ac315073e2d84170c2e305c22e9c1ff8bbe862b0e7c02b860f05220c54163854516d2363423543158a8a2dac52883148c1f0e7c4364545873e0b1c02b827105fe183c5b387790b320a4c14b8e4d1eea27fc4468545001a00ac393804d170a0fdc43586cd0d22425c03780e9168d1de61cf87790a8a0a8412c8e8b2436450a3bcc60f073e015c14889ff16c2453424588a7194e36943bc8d8e8c1f183c459860f073e151412c921b14a2450a307c2e105c60e7c02b829705222e9c5df83ff11f10e7e1cf88a50c1d290e73484fc914b29441cfc2c700ae3b3c2b48b872112166414882cb073e290c45288710ef10b2e16582e322aa2c425c3c2c700ae010c85e8b87016d2e365568f0e970f015c398829114a12e166cd82e517292d9e6ca82e5172503865c283f7170d023604680e090e3290c41083ff10e1027662d83f701392d8641082e517360ffc5c94821904236ba513d1d91cc922a60be818104110f161e288a91b15275622e85ad1b69245e9048b8c916739741db4871859e337213dc64f0b0a09ea436c8f9111a289c1728daf0ef236521cfccdd059e36ba18ac86d10e20c544ea839f122d21c6438839f11652c4616582e3191633d43bc8ce69487336c1678d94947f39545cf4a2797361de45c948f985c60b845df8b67174e1de663a83170ef1229664382cf195522365b082e5195515162a282e305c22e3a436c323062e21b41cf888c8a8b2e0c1728d6888d743541728b9685bb14642a2419f84122b8467040b382ea448202bc057091e))) (q (q (ReplayFast.packedGroup 6 0x6c64b581b112152e4e9328a0a86330c644b38875063a253a18ccb9306320c944e64b93913a0c6c4444b8f91aa0d0246fc36711bd2e368928c13098e38725c3cf6d147d2dde802877c82b321640ac854696d349bc7b64b678a1612ca5aec38d202e0d0a4bfc50f09c125be4188b6f24e506a64bd896f12ee06a4486477da0ca21647fc47058e0a1df243cc057131a40c44a1447190f211c443c8cb912fd2d6e6ec84c91ba12d56018902a96a3015c6fa4b4780ae3312098c28102612cbe02b91e68bd317a487f4b2b80ae409a18bc3fb062d245e0528916833b0c240ce4709807a1c22594c05723c500567dc80149173132c45c4b1180ae3302541cfb916550c9e02b83268657015c19548f7808a23da521c2f1170d27e601f8f9288e711cc79c432382ba27e2050c323014101fe114807e8d8b015c8ac4131806204c2211c27d0d8907b611981ec81c303842118d2f08522de23f5c6230fd52906140828d18ad275621e8d38920f0d7c8c78ae091f319fc38583d0858b0be446a82c491ef427483a453d897a14f46e74435886a2dfc7988b78886b10d468e88dd888234f221ac43b086a349246cc2811891235617c838705f9128625081ac83eb463c0fa48d1a3f6247245ac64920e522962048b2c8adb01342d2856c90ff44dc684487b86763eec19e42e3824600a42a382e285c33bdc1708f0517e121ce8ba854690bf3d4c39347f598d626920d8c39d036103360668c3304ea307a3f5c6210235033614080cc8127024c20b426b9c5a09aa3f0c0a5015600a23e7c18719d247723e4d177095637ea383c1230a25121609184848cef2f644af45c9a3ee256a28fcf951f210e561ca83aa89d30104860441f80623e9a1e3d1f108020ff46b843178b120c5a1c4c3c709f90c5e0188316848f09f45a84245848e09142b38c2c869f159c70a431785123bba173c05723f90b96219825d80ae097216fc419173d0b6e655827d1b5d0b3668a83ff1a1d0b2668a827d1921097612e8d248583015c17342b991a213a212ec0571c41052e02b87c881c3108c21a841f16ed032e01e8bc48167234442f409d8122440a02bc25d019602cc04e8057052a0c4406d89ff052e1c9c24688a705be052a02bc2c90442038416082cd01660a64184809d0196015c1638ed7168e0b6c15c8a83027a011a16dc30916de0b0c230809111490b2607082c101962d54059892922850b0607080cb0532015c16382c1074e02e2160c2c70166032c04e8ed711ee42ac18740e1858e02cc065809d00ae16641498f75062227fc06d836f125223cc8a1872701c2052a15fcef12422236a059c0cb01650a9e46d829884bb174404e416d8fc21fd43f581b10f9d032e04e85d1013a0b1c065816d1d1609747ab8ed7127a241a12ec09d058e05b474580cb00ae09741d3893d013a0b1c76b82be84bb088c0b68e8b019602741638ed7127a0b341609181001e43d20b6c0cb013a015c163804103b221ec0b68377232e0a64153825d02fa2d7419042a781a62e6c7a0425d84463c5c0a88b2d11b60434216416d80ae032c0ec82c710c9032e18982c7044609c404e8057012e032c0b78377121e465c1b781871de216d478b816108c613dc25b848702da0a4c2d588db117617247a084610b020eac1c38405033e17a4051825d05c9028e50089fb230a46e4051425d85b63f440818d6107ee35720cfca1b1446249c19885350bda475a0b6d0bf0532172402189d481971c1c163809d00ae032c7a0873104ba05b41d38bbd215505b604e80cb12520b1c3988ea908c6015c111825b04ba093c7a080d3012e16c41cb83ab07160824824816d0b9244ac277848709fe165c23084e1080a146c05f819f054e23ac45b834f11bd0a9e3d689df13ca278488f85e71f1d067e05f913b05b2067c2f388eb116e475c7a6419f813a16c402b83970f5a0b644ef891913b2179c75f867722d5032e111809d00ae0b1c8cb887f053216ac15380a503920e9c0558fd7033e21cc07980d5019633c2153c87f012e0b1c1648fd710e60a9a164c057013a21fc14c85ab04460b1c18b84630b923b5c27e856b21120b2428f816b1cd20e24190451f813a16c402b839711b606ac28f431780ae088c04e81511df6367446d835f070e0b2447c8cf102ea032a153c2a7116a0c5c46c88dd11aa084429a85e70d5d27562d480bb090e022c23049d39df620e245ac2a7062e22d249ec5991ee9241e8c082cc920705f441c48f3a17e3b6c14c48db8b56338246bc321117b01045ae488d82ea2f9243fc09d00ae21ee2cc8eda90e70b240ba88f885cb2fdc1fb8bfc85bf454c16f8c6881c303841728d7307ee35da25ac113096907be05281ee854f22f447988db12060a9c483486da3b22cb2434ca9d04110b264348cd705923132434c2df184d20e689480ba862b005c18a44519cd222ea06bca9d09f9027606b80b3013a0c4e86c822321e636748a640b3a2e2449a04ec0d700ae0b1c04e80b310e620dc0218901223602e482290ed016e08740ec808b1db644a4487856b02d6145c22840b3813a035c02b82c704460c4c116804312023b4c76d910b06e23c84130856904be422441c83a7014a077c0ec85b515c2067c19087bb24c2396c05984e111da2da450540b389c2035c18b80b30c12235c6f082e09073442c05d83ab2252320c1ca4313813a) (ReplayFast.packedGroup 6 0x2461048a2f012104565e491810229291e62b8d55148e2f9a6d4c5ff22c133f688490010c11330e6938cc319f20b5c6924c8d991a327464f82d71909332e6898d4d1a9633f416b8cca9b47076c8e24d658086092a64cc27d1aa130262188d248253371c0948c0885b70b2416d8c99084e0a346cf4d1b9a36364a676cda31c1a382c6b282d719d936861469168996f0a3465b4c9999320a346ec4c99851a356c64c8d929a3737646ad8c9999ca0b5c6eb43cf879e30dc2c48d22986731048008d22978709644ff47c3a08a1f0a474c0b9008223a2289ce9f0a25292e05f88cb133a3e344c84a1984fa326246cc27d16bd22c650f8a2309062282402c4e31009147628e8c32915b15342a8855314950d861b0828b11b122ae7c088ea8f8701040a342778b0e09da28ec7c30a3a2862292c8ad1156149445844958a6212525b9c13715ed082e05f820b069522b6298851d11592d760998af68a5714ac5048537143d14ae295853114190236184808c96ab2f0c147828518f1069e19b81a694b314742988a588a4714ac291853714cd15b613a856c9383346c419427780662702002c277000902460488b5c9023164c5aa42d785ae20423e9c3a716e50676102819c85c708cc3e941fd83fa0b8a15ec21b05792f061178bc0942f153c50b456d8c0e15b2608c0411821366e0fe8e46938316946f547e3877a1f8a4c7d267076d221e02b898f110e0c744e04ca789a6329a6ccc289176d36564d189110a6a26726c8c13f026e00a208ac33f022a0cf26c5c05721de267a290c52122760c7489e496f998221644b74d89a16236326c3c375242135f683a8e3d02be3dca6bbc4bf23fd05de13c8176999f0ac46674d73945e0cea5e5c27d17953166720927318b1116e74c84ab08b535a669f86691a71069e0d3802882ab191c0aa90a309d5190612d86409ac3004482b857320b9319e26991f8989f224c4e3c9fd063a271a497cc4f125e319c2c28c6288bf036422f4d5d898234726a3c2b1107d28e66918bdb1aa238d467f4a37946e16f451c4d4189e213f22a2cd9d0a8922d62dd88b49a13017427e4d01806201aa678c8ed10ce0c744694ce98aa63e121f6d21501b6037c1f64ce797de0ffc6034cb784ea32da5f2c1cf17c933861bb85d094531d843ce8f8f145219523e8c7d10679337e0798f7e99bb00347444cd986e2338414e4cd787263ef266ac4cb1a39334e48c88b71f1a249241fc83f0615334664b827d1a75333e12d8028998b27ec47180bf1f1a27621a5c9d711c23e344f5420b841624941ce8a1e841702fc2aa820b0ec21d741be86ed0df20d2c165838112312e6e1b88f608fcb1f942aa420b8aaa2e6c3ae8f8d0df2279448c820b13ad3306418906524e530be61b82891a45071e0e38c2e973b08c4184825b05622e7249ac0f505c60c8229cd191238a0424085832083af24d429c81d699730a741ba8fe8995703542434ca789da12c2648c8310b5a0c32645c2911d69321e0c1901a98ff40e482d4c75840a08040f04c6da2ce30f41448d3a98d720fc1874c69987e0a246a44c5b965a3d5a62cc4ab04ce014c23047738bea1dca06cc0d91a812fee471889300c6256a0e8d0ad17f5071e0e881c70411314e7b88ea298a32b841b14c4f925e164c2c48dd892e7006482e48f59b220ffc6d541d7926a075a451c8f512e6018c4514c4d917e457c1c749398b7a3a7229cc5230a7224e2624ce051c1a12fc6e14c338f86287a618c5bd1f1d30be0069244985b00e45ac460b924e288c1ce89ec8a4f149c3054c2b82762d4a614c429088237fa131c26302be3c4a0e6c1cd0a9523a60e788e8984f02fc4ce899118d6232a607cd471e06303c25f8bf4983f3edc05f4c1787fe367a5c1cd0101d22e0a328d0e50ca1304e02185991c99300e6ef83f71b852ff60088340934344a44d043eb87d60fb42b8905097f7115410447f18fe23cba02ec16900b92fde03288ca97e330f469d8ee31a392fb6180888881bb0c04211405d81ba01725f5c4db0a9504460888eca97cb04dc0e18ddb00512f8689480b4979f25944b5890b0e0225624dfc0431d1116fe2df89be8bcf25e42f3897a835b16b40d64bc9945e0cfa5e3c1d9081233a21f8c5a907e1033690f80cc902f3d641984361987a0a1468240cd902e0a2c06641ada2b642dc1b04017802e06b47164bc5889641b2036c03300d92f0e6bd828918912efe7168f449007256c40188e2974717d48b547838bea1e0a5b3c0d32301045608a8392926f28bc1a047ab8bd2267a293c47f08f6226a25ac4d90a9510ee104811316cd10e62a384b509c109463d582510872374c21d8ba283af149c49b41cd83ae07341044bbd88ea38625d3c1230a31004e20481d90025074e0e981c9041126c62b38f1891bf02fc46f80bf12ae0da446143cd816a448c05b416d879a05b2233c46713612e7651780288a7b38dc0a342e185c22fc4264853c836325640d88964973723c445b870111c12d2e50089e70e02247246fc36b11bd2d264a189ab0b7a26a232ccb49169610bc2208bec8507015c141865896ff46ec517c115145d2dee05f85c112b616f44fe45c18b82484a5bac5e912cd20f65bd8b75107a34825bdcb7b087a10fc5bf4b7b9a9611045bd4b8d85de22ca5add125171a2d6a5cbcd8d074a3fe2257c509095d11a64b3846912b9)) (q (ReplayFast.packedGroup 6 0x2b41c6856f014e0ddc0c9801717290e360fe838d1eae0f1617a921a871b0ddc15143758b76195a16dc98514ba28da153c2a7054507f60fe8cef1da60b6c528839703fa33bc00b85d10a3e41241ba894b128a24244a48947129a18bc41443758a96015c712863b0ced0b6e677821f02fe0b6c021883885b707f42e882db02a2087c75381fd06e61e9c1ba8e9512810dd610f82db02a23a9c0fe837506e61e9c74a80570b910dd60fe85d085b707f46778ed305b633bc0bf8321043e44a41b981fd002e3dec2e8848712820dd474a42db99de05fc190821f22520dcc0fe8183002e3dec2e8848705b60dd67208c591c5e143c8f942db89ee015c74a89ff137634ac276895f16f63faa0feccef002e087c1bb81fd01fa412c1b741fd86ee07ae67780f3002e087c274919482db489c4d1415f845e016c014415b98fa37a440f8e1a8253378c63d881f1c1d028e62a8da5103e365a036d15b09ed005e00b8cef015e01b4769801719de02ac09d80a500da08b41bb819280db005c67780a5015604ec0368193232e15bc611406d99de005c09d80af0156087c27a81af096e05bc0bf83770ba201b420480a301fa054406a8b2d218a1514232810109b236d449789ad0251028e00b806d0fde10241bb817f19de02bc05280ab01e6121c1908f73140a0dcc0518cc1236e337c13485711af1028e2e88e411d2a430c5f3406d86ee17440bf8cef002e02bc10f84f5096e05bc07181c9122e0c842a28d9d1b6a119443c83cf1a523474027806c802f056c2e88cef02be005c0ad837314a23b941d280a282bf005c0af8cef043e2544487801682b7005c0af821f19de44a41ba8eff100242cc58e4017802e3eb4677815b096e087c0f583770ba205b407e8ea702a203543d3846503fa0bc472a8c2112f233f40c541fd81c612dc00b815b03d60ddc2e8816d19de029c20480ad155a087c27a81510a8a03f406a846519ae34441c6828d1b4905b61bb85d103d6060c1b284f519de056c0538017081202b4556821f08c603cc243816d03fa0bc42f38fbd12b626c444f82691d2907f60b68cef02b603cc1bb81eb030613d40538017081202b4556821f05ee3f04104824b1f7a06ac2b5843882db33bc0ad80f306ee17440f58183014e005c20480ad155a12dc10f816f03fa0bc410482bf02da29044ad41fd99de056c24380f306ee17440f58183014e005c20480ad155a12dc10f82f710623f04104824b1e2a07f42b58019236e0cfc22982db12b50e366c78da71b2e163488242bf871a35ca0f5c4f519de056c0538017081202b4556821f06ee174415f837702b613d46778017015a087c079848708da0bc41e2848710623f0423185d106ca12dc1258f150ad62f241c7804916f602fc0cf860b1a360f8c2f289e513a207ac50f43e387e2353a1e2c5d101c60b341e288211c82114c1f18427182d11b6677815b090e03cc231837703060d9427a80a7002e10240568aad043e0bdc23685e709b217441b289b1092a3904134889f017e067c6f3860a892b118c24a45e78412145c62c84948a2f4194286897e892b174474a8b7b18ae02fa236ccef0306005c0ad82f7090e03cc1bb85d109ea029c20480ad155a0b1c25b821f02de0f146b38e4101223a542e88b7b148d0fc61ff8a2919ea32ec2aa830113950f8e6c98ca50ada336a0b6cbd1186a343c7638cf682b7056c0c1801714a1056e00b840919de056c0218e4d0ace05b477f81932256022c66f8efa82db33bc1bb8ed282b7005c528815b0ba213d410f816d07c63a9c0a887a70f063a542f3894287c70d942318b7b13f62474108898882db056c0bf85d109ea005c10f816d057f05442a28db482db0d942e8846316f602fc62b8e951f2e390423683c505d21eaa0adc4f5002e087c1bb8ef107e20dbc10f829905463c5c15f924d090e2f244b7401799de056c17a83b3074a005c2e880a38a3e01264b3896b0bca06c200bc0a302b60e947518cef05e60ecc7a084db027a392c17a821f09ea04d41cb8097096e05bc07182710546465c47988db07c62c0c45d80170312118c024850102da23444fd416d82da067e24a8b6e82db067c1e583f700d637940b68d5e833f35646e58c611a0205b6785903e82b7028c09e8cef043e240a051c3b3072e33bc77f815b02ba028c1d28b03232e15bc363816c81470ecc778836f043e33bc05180431dca393447985671781028e1d98ef11dfe0dbc10f84f50146174407e851f0ba2256c28b8b751bd9028e1d98ef106de087c27a8cef012e0fc407e846319be10140cf85e912ee015c89a80a292ef268c4ce89111b2a475c198419f833e267a4a8c13d10711e0e1bb8cef043e05fc670854506423c3c6ce8db50f4e21e474a897712e22544486897908de08443c1406d80da00cc75c4517a256419c2b989b110e6145c21c45bfa1be2d248c485be93772544486897912ee26ec4a140938a1a024a6aac22d18b530a6614842f1b7927de14e822f18b51a1e2c88686931302fc4c489f699df087c7a44c5792ca242c62b8960984708bc61187da87e30fc445d829e98f33a0463c858f1c3d31e62c98e8096df24ac2998a1e8a23389c5b78510977b2ef49004c578c8e43ea603d0d91d161e9a535ce0f1c22381c63c8c07240a33ba4bdc9790bca25ea4ddc5f51651119e535846713752f9e5bd8b2f1281) (ReplayFast.packedGroup 6 0x49845e4419381463b5c1d98295052e16c400b81930e624224588898b133e26544ce88cb0bd22e8a0c9c0a31dae0ecc2048295052e005c05682f704460dc43988ffb11de3a5c0c98efb1d221a5c596885f144d064e926840901e62f241c881a3032504a663b8cb318f1045633c90ea8147024407f80a3015e086c0488115053a437407e812906e20674588829d1fd2066e6da89948253028c0ef809121ba04540578b9b0251056e0a882231d523362051c091022a028c1d9815b06e23aa4748829d02a23ff40ce839282b70ecc048811506a2056a051c371022a0ecc04880a282b73bec20480171d523a445cd8a271659028e14e824f1df605441b2801701c6088c7548d9d033e2e6c1c884650416028a094c0e31b6a26b4094819b0862056a0accd3b187a207c694411b80ae046a088c0171f05024608a8365002e0a74111837101222e6c02d80d3221a0ecc7a081c902b235cc15f877902210566117822300b6034c1278463002e292c02b85db09fe0fb466284e103de0b3428d81588393088c886809700b6034c127822f08c6005c44f87b3160602b40898fe5174e02cc05f834b19a6063c10581d681230dc41118115053a093c04881c901ee06741698203017d072604883710446045414e827107660c54497824f045e118c00b80e31496087c02b8b11003238b40e48fe7211206ac25b86ad17ad0c56111809106e2045414e827104b6093c117821f925e03cc231801701c6292c02b81c9096e2f6427c81ef0a95080e00b8991133e232c8b2899481230454048815d87660bf2048c3710446045414e80f3015a0ecc17b859d040605746b98c830121080e1178b9d199e0e7c541415982b2082a0ebc017017e33140cf8cd30de623ac50d916513bd07266958c331872400440f8d188337375c2358c6482bb0bdc3be8cde8237005c4d289ab134e233405e89a8822b05741898043052208b4138801b04460dc4398819b1c9a159c2b4856b24b604541c781c902a23bec07e91291b3a2cb408d84a5094610747508db5132a015c0c541c9896e038c0eb820300ae0722101c017134626444cf89931196262c4ce80bf0ffa0ebc324865f0bea153474341d781e6005c0eb84fd090e01740f741d7907202ec101808b062a3d7440d419b8446010c11682f10336054477d80fd1b3a2cb40a883931df6005c438887b09f9072666183f1203232320cdc0f3014e02bc00b848709fa2a7402e893483272c0c0bdc0171a12121a0aec313008608b400b815d02f6006c270822310da03f20bdc15d06260bd4021822d002e03cc07a801b09c2044c1b8910b02f60c840c2c0a5153a005c27e417b9ef6475441c415d86263b6c2b582f50086077c1d5822306e2274c0798bc90176022462e8546823313bc5a74049802e02fc4cf899d132222d4465401b89fe005e0248017043e33bc055819b009233bc08c801b014a02ac0c991970b950466670801b82ba012400b821f023205ec0c28139026613a400d418580922d4c2368577225505ee08c815d0092005c10f8185027204cc0bd848500373aec00d80f8830b061408c815d039201240578ed3043e03f475391f50b8615c474a908917cd07260e484090092061408c815d1cda0124057821f23ea403c65c41c9843e01240c2811902fe02bc0ae801702de07240e989171b3a151472284ed0ace15c41a784651d9e422440a8a6b087216fa08cc15d0092005c10f81850156046424a819b826613a208cc183002e18ec0cd8049030a02bc1bb815d1b6a02ac2048017043e05bc07e8ea713ea2cb443c8bd702322dec51c419b80920614057837702ba005c6da81df122e21e45ec89f4830b03fc0aec1d702ba143c079804902fe06141c681d300920294079817f1ee602bc0cd80ab02be430c1bb8ed31d2a2c444a0415d8a1e01240ae80f3015e02940558017043e3b4c2da8bc7182116d66118192871b05fc287804901e606140cd81d308121f848db81cb0306012428780af002e16d41bb838c8b6b0a44769456f940217944fe450f809232ac86644e9978e121224ac36f1e2d12166089087114911b6024821f0f9d05760249197054616d4022813308da12140ae87e088db0124099813908da235c242cd5513ed11b602480af2356316a234c275233110e60698cb8858b0e446b741fd98de317a0f5d2111de21e9a091cda1185d012602481eb03fa0b142e881230a3e0f8e17a8fac80930b1409181fd14a20e9402441eb83d603fa170c62f12d507ae09181ea85b72f2c5ed41238246075e00b863a824707f467781d705e20bd41168017015a048c16285d102fe087c27b82091b3a0c846b28b2d0ace15a41c991f524c236d416d891d1f7a183a16dc4a90a31075e091817f043e367478782c50ba20d941b987a71d2a02fc4b3895d12d6255c4ad84690be61832091c15103fa08141f190d905e20bd40568017045a0b142e88183043e13dc243883106e6359478a90630ad215ac02e848517922c0c091811303ae0b8416d8d1b1bf2109c70d43f1999a354467f8d231a9e2f6c26582d687c7005c16285d10306418c1c6c38d16f62d6a1c6c5d105b6257c5058a0d0bca3e5a162c38d01aa034c06880cf040e08140fe8017043e0ddc0c384f7058a011472583e305421c9c8f943e38b5a47ca162c2a3054e3b5c734810d1c4a0b121c6c1fd1eae))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac0a0903b07b5053617a82f102ce486c24a814c87b70dc4483414d85ea0bc420684b702ce486c1218021008204748e281c3039e02a489183db1ef22f945b98365104a16bc31383e30afe177c74f80d908be0824231814d0a3a332c67887f7088b471c44d440d82ce0bd490d84fe87c714642bd851487b7073c0ed804116e63de441f416787b60bd40b383e306c70de45b5416787b600840b391c505e20bd402080a915c20d8c7b888f682cf0bd417883db1aca159c0b38f2b0042010450983e303b6070c0e780a916e638b41358fc91e8e20c492a88a7088a103440d4445891611146768a5914b511162918c48881b122c6b48b930a6e31221f1c3db2389059e891898f2076059a1edc18307c50f6667f8d4f199a0b5c6a843cb83b6010472542e1802e050e26d814284c707642ba41f7815e397a0f5cc5106c602b487941b3932a265c4418991133e3fdc4cd40238046256a0abc3ed1ed904fe02482a28257429c485402392ca25ac09582e1002e21d423c821709d2155c3ae874d0ec21d2405f84f512c2191c01189630a8207aa095c0bf09d20b842878157020a06bc25b816f02561a6439c813f099a126a09fc01710ea13a4170850f02ae1f743ec813f0365055e0d784b702de04ac34c8739002e21d410b89631cc62f8c3f7861d072e28844b5413f82ae07cc08281af096e05bc095869f0f2a1a6423c82170aae1d743a687610f3a07dc1e5867f081a3ca41ff813f1f6107de272814d0c8e155c3b0879d0e4612dc20185b903ee47fc3ef8c2a836706bc17084b702de143c09586990e7206cc731849c836725ac00b887508f2085c27485570ec21d2432384eb07b20f6c170850f020a06bc25b816f02561a74388869b0dea1a643af872b0f3a1da42a687dd0fb2124c0d9849d0c5a1dac20585e1088906ce1e581b30cfe195406081970f621ac20fbc5570ec21d243ae874d0046124c32e872303e607dc2728507142e100c20585a10ed507ae287801710ea11e44b2821709d2155c3b087490276086427381eb09a213bc6e541eb89ea258405f81af096e05bc09586990dc6393c09d82190fb613846ea84910c96476c4ab831f214a32bc6ac835304c607aa273c4f512c202fc323801710ea11e410b85570ec21e743a484e712c218a47d88dbb07ea0d947ad921112ad143e09d801710ea11e427a8965017e25848e586470ec21d243ce850f06ca19542d88b6107a63d6c1b989568a1f005c43a847912ca02fc8e587610e9213d44b08647027630ac0a684eb07a617445b044ef85c204ec27484ef09b22fca277c629093b06bc17084b702de04ac34c8105002e21d4274821712d6127430e8a21072e1fbc4b184cd8926460a24ec739093a19743f885e512cd0b8605f895f0792005c43a8479042e13a42ab87610e8a1c8c2e0840307a60b8491e84cc89cf138424883f709cd13a6298896a894b21d44b289671c92253a251c017030205f45f0449598a640ea244c4cb1d6d121600b8145015e0bea23ec2931df111b602b82811d010a1e142888c80e70a24143817500e511ae2c98031050a08f2039ce7d00e5113e82c901f20be3f4c227900688d305d41b644398b120a2473a83fb1c8510762c4828907f6013c0c943f199ba3d121cfc2971d110e4e28490648723166414b8ee6871f0a3465e438d89b23f6a1a7cf3b1d910c563118d7d20350b4e8c6911e859b013c1f342c58d7e1c0c1d142bf82320822124c05d091104260848320843f06b46fd420b8ad6159c4b99056827f00f42c88e66826f11a412440ef81de102400d8017026e04fc06780d101a6087c596413f844603dc05281c310d104de11180ef0812006c09b8b2d01fa03dc09f820a81df0b140778137826e082a077c22303b203dc077801b057d0b1600b822303b203dc06880cf1d1603bc00d821f057f1c7c596421f85c6043c10f40ef81de256a10fc7c906f1082e00b84fa840708543e6817881f3134c7e440ef81f2006c00b84fd09fe0de4633816b04063a2c2559177046603bc8404203802e03cc6cd832081f3005c75485d109fa36d46a084ab0036088c00b837922ee08cc0869081165a303407c413f802e04a420480ef802e03bc1bc401b8036005c02090d9044643cc6ce8145139e010400784d308f9006e09f801a81df04dc09f8223002e2cb407b8d9b014a03ba0ebcdc71b7210ac6e141c9887a37ba0d1c433084e37720cdc30916ad064e0188a6c830b0344679415b9a4e0ffc6a8412983b214e2051c51d19d901261118f4902523bec0a880490766102400b80a310ca27040528d910035028e0248017015e464408783b302b601048408295104a029c16381291df6054413880e3249a3b5c1b182231d5236740d1846510be028a0adc129076601240ad801710ca076c052821b117a10240208efb21ba03f44e08d9d165a0b8c6c8810f058a3a7c0c28e4d0ace39146da89ad245a311470f84251c05061614e8b110b5a066a0adc049002e02bc0a284b7008242040948efb02a20ecc0ad82f104463674232819f139e33b20adc017008202bc840815105ee3aa40ad857107223fea094c3b308120124020801701e603d429c8d9b030a0822051c5130166300c094404986260ecc0518295052e0d949268ed70326146c11183710e62068c8448b11009226520d1c0af05ee151c7fd88590fa2) (q (ReplayFast.packedGroup 6 0xb5422f84ab0ae22d1c02782e500620a2418b806f0c0a1a3434090211d4a34d2172c14b05aa03cc100845f0ae2205402b80d5019e310c210841918750b56079881504ba2cbc2008057060a0b541728c4285ab038c2c491ec84bb052c079881500ae035406980cf040208140718bbf060a013442f8b4707f209741e7803104e601bc3468681089a331c16a8d34879f310c2108c3a860b015c182425da45e10620a5c0f3102a2c4402b82c701aa033c071827110b60f3c12e83fd031610cc218841718862f745a885950a12351426082872026052c026829519390f3e58880f3079e077c5a88815086209721e7c0f3102a2cbc200827100ae0b1c06982070402005c0718839081a00ac5a38835079e097402784e3202612dc27d42ed8c423f3a16ec4d909ee439c26c825709da121c83182dd08ae0bb224ec4ed2039124e0ba8e3282cf059c00b80af207510ee1dd804f07ee23e203ec4ed00f9012e2c5861b005e0efc24491eb0cc61c2c025870c8707114c7524303807a132c1df422b80860bc479e41fb809e169c13a906a8193133c047407d899e12bc00f84ac80971c2471a820d0dc643440c790a50c36040c11584cb007a0eec06483830bb21dac025843b0b421e3a025c04b00fa19fa064c649075e054c081822b007a0eec37e86ff0df61bb43ce81fb0efe423c87080c90b4217fc2eb83030bf911be0c786710d5e38fc3d78ed5009607ea234c6071a990f9e26583e683c308740f0443b8e9e1e8c87043e78b22040c30d9046877f1a1c1e143ab99ce47bc2008ce686171b44371861b207907ce0f9875f0d5620b2162c46f223d08a65c481750cb104ee0ef84b4824f163c3a187390d861e44114823e82470f9c2b087b482330464213842f174a020e04182350232109c085804117ea049c6ec83ab0276005c05680ab027e048c48888c1024a0c2c4a2413b8232109c210848f1b89049e08c842702761084085804117ea049c00b80ad1a46015c46584d90589049e09d80830232109c09382c705d243b46c941278232109c041813b0842042c015804117ea163c11f86c10d3e0efc6ad810309b20b1409381af0a950b163148175058a02fc1698a08877f042c01580830b1e0464213801100822fd411f86bf0dee188c8dd8345077e35c41428468877f0464213810b0056020c2c78011047e1ae41a28e4f046a10bc2159057196209cc026825305fe0a7425243ab80ae348a085c119084e042c09d8ecd1bb10b1625b816f09fd042e08c84270276020c162810a8617020c08c8427061604ea085c119084e042c5fa80830276152c185c4cf1b9a126c2808546858b06bc0ef8d9305d23b0c33382c48217046421384211b8a042c09d40bb8112077c17980ba85c30a147e842298bda47fa09dc119084e10ac6e841099fa2001c20f40838232109c2158dd1023210bc210842718c62e946e2804301062fd40ed80f102120b82048c6230c7d020e08c8427084237142478427085e2e942108dc50276364c02183bf01c603cc691802f01220bc405380af19ca08a404183ab14a242847e08cb1061609c4026908b06021b5c348800b00d6047c48a43ab805e03cc07a8043045a45cc6ec8ce5045204746c98c0f1b9a346c0828d03145e1e4447e80288123044447f811d02ea35c40488ed28277077c48082f50926412400b8ee117ea04440ba8d7101223b9208cc11918522eba08cd2631be2046400b848e8233498c6f88119091d04ae310909a823336f49318df1087a37e40a18c01007a163407a80f3027604ac0d780a503be02ac0e584091b3e2a741d58e010cce399c45c8df71ac6133c31281188757136427c413b896e132c2608e011bee188409d843a8257498c6f88dbd087a37e40a18c01096a04ac6fc854b099e37dc25a8e010a8e24cc28087370e721e446818d9f05ea0eaa095d2631be236f42c6843d1bf2050c6998057180231cc140803d04761afc3c08e01027e230c0958967099e17948ff8df682870104085c1db093a050c084c10b021240b224ec1db0082128a08cc1d50232072a24dc58b0c32130c82a873689270bd487641118222005c467445f9d4e3c920e4c43303910236029808c857b08bc15e440d97360a8a1f8c04117c907be10d81ee87c711ec4fe433f969627ea19cd20b0545098619c857f04c20cfa0a0c14105c5044e14b83f0811f3f8c2848579011e12cc85d811282d705ac6058c1b08662fe20b5cbf9183616342138c0504ae2ffc027816b07ee306424785d101c6005c1389269202505ae60d8bf902d62f7a12bc453090d05ae01986071e6a2f140b542558b3211f20b5c587051a417c72b8a68829b1e646e0413b8c420462051c0b909ba076402080b70116136c01084d310661c1c86d88e9091e12dc09d816b0a4e314c051413b827613f2078ca43029a03c40bcc17d11d103c6020814d1da610340ec8493049a076c7ba856b0b0209c449e8097023a42fc1f183651c7a13fc25b849b1996117c64683d9198601342d283ff0f4a404c019870b0e2a1c3472786930d06095c12a80710b8e19240a980c5042605e435386a50cd21a5445880f0893710340ec814d1da6362c24ac30d09270a445b5445f9a2e343c21e8d12881b02e40a6c04105ea059c90d840d01f20532206c2f502ce486c6d1414d80820bd40b383e31e3605321f1d21b06e2) (ReplayFast.packedGroup 6 0xe453c84d50a9e1534284839324b229cc6268a7506fa28aa0b3c03900de213c0b381ff048e211c43184cb079621da123c4bf10c507fe431816700de213401c884f03fe21441e08847082609a4213884b1fc615e481682468827109c42585091d6201f431543c1807e13ba0ffc1670072213c426806f00860f0442381ff10ee076c2518f0c878309a402184271096022c28480b522023ac2134c1af03b6077c43b88070cce22e442b84cf24b2109c42541ff8086493c39c84270f22212c681808b100e0bd473b4167909a217421e8862807300e40b3884c8293043c0a441678882218a01cc039088213ac209806f0072162c2a785510a9a2bfc0b3850f160a0f0430c924f0e861cec39f86d90e32121c2298afd08622afc0ff906510a6297c5638dfb0bb2431c2b282ff0b3e168c1348293161107fe2758aff00de00e4287848708a6104c2218b0702ce14342a8854d03fe298c2f28a6083ff2bf4582924f0e761c646fd851303fe13ca289c431157e154471686391fa62c22287c0390a1e110c583450f89d62bfc20984fb8a9e153428484cf14ad059e2758aff082600e40378aa708862c1c27d8b050a12143c0b38ade8a1f01bc5538039082613ac57f84fb160a110c5838e6f0d7e1e04284854f0a9a24142f28a6489f700dc277c127249d13ae217803889d314242a144e780ae2b42218c5530aa23fba209c4e70072104c2208b06882712dc2a8854d090e150c27485090826283c2a58543090e10c427f44e9807210bc2208afe89cf110c01cc039161513962768453115900e601c8b190852133612b8b2480730fdc01c806f085217ac5928b37099a10fe21f8b3c89bf1c2c34083e0899b153c2a68509147912ce563841115fd12b61fd8b08894b15442a685eb248e28ea22fc591078639c438685610eed09f6276827c88ab1b0c3ac43f3850a0a3c55943df898a132c550416b87ea0f7a037cb4507e62adc11684551516010c586858d084e2c9c21e806f167e05ac799445588822c321f9c3f315b90f862a98551009e0fdc1f043f390862c342138b270b1e024c12b8b1a8227015c140823a8127015c01f85530aa20a0402783f7047642641f0406f85e2210c56e843d167e2b3c021858d011605ac05a80e31e8203d40378b1b08a60e0c04985710642376c54e83f280df00cc2a98551009e0fdc79a83e116861c84345869303f601bc562828b02262bba0b5c0331086076c0b580c916721304920873f0e22095c1e883f7163511362f4899f0bda288a218c21902c2074483044218232383a20bc36522450ff600b853d008203da1f5c0490ba10f667fa80310e95009e0b98175004d0f3e2e78fda871f14d41088f691d5606fa1a0c057131a221418e89a8866f015c62082e91a9d0cc63148048822b3dbc2dd848102290b5e00782d685b726c452742d7803e351a102c6410029080e19887610f3a17d43b2875d0a6a15341b486f10c92054c05e90e11f7e194c10282030b4a16dc32d86b68593004419b890684fb114c1f54167899e457a0a3c0170631042e0b3828d04ea09f408584411975042e13e810b096e059c74a827116ca0a3413a80431dca3f041c7814709962f3213ec167051a09d4658410b82ce3a541388b65051a09d40218ee5195232ec1258fc11c2e15a42b5838f19120b5c6508433196a042c21e8ea51d2e0b6c65b41679d2a09c464983fd02ce09f45be8ee51c2e010c6b28d4f05923f042b4856b07b2042c21e84331d4a3a5c6a48cd105b7115445f893721760d0213ec167192611046a74167992609f464e8167088223620b3ce9504e20f3c16d8f2b219e09f464983fd1dca385c0b38c8d05910f3e1388e9519260ff43d2870f0ef60ffc13e8421079e105c5af8ee51c2e3b4c64e82c9190a0b1c33385d90c6a16f491b4417992609f420b442184e23a54649827d0b36359446c841788823272200c62117090ff625b8e9508020b6c26584c1079e04ac1fe44019d2a100443f8271008a3cac1e784bf07f20ff2200c28f04f2326a1feca191a850fe60c180f8879f326464f4317846200a415a8e4c848f133c91d420b8522082c12541ed83da097c12341eb821a137a0e4c1c91be610947054147808203c400b81eb028e05140e78e36800b1b447278004860b0fdc8d942e580920a6216ac2af0619091e15a81f4840b0ec43b941f783ee010c068822d165a081c10287eb1db107de021822d0092092c2b38b2d01aa081c00b91a5144d03460fb80d103d708040f583b683ef005c0fb824c83d73c6c1168043165a043407980cf04020124867824b0ace117c00b81eb06f10346069822d00862cb408680d1040e0bd47ba82470ace1eea12ecd3b0b4634a2123ced31d9e166402482a082970b1c0a58b671dae0b1c0a580d31b1a015c0798247079e30f2123c2c702962d9c2b8805701e6080479f8057048e163c2c48d4e848f0b1c0a58b670ae2015c06980f304020b54123825d009e01346968c9d081a117a12ec25d05a9091e163805701e6038c12382e523da325a123c03101c6181412380d3058e363402b82e508423252172cb670ae2080418242d5819e034c06882c702960b945b3857100ae03cc10082d5009a326c182c45f130204fa172c27120d23a5216ac0e31cfd097607182891cfd052e02b80d501a603cc10080e3102a052c12e8b2f0802))) (q (q (ReplayFast.packedGroup 6 0xf4c037814303d6042439d8719007215447e981ff8c6e2c220f5c0390a9e15442a68adf0d9e41dc6fd8e2714bd059e82d8a8e8007000c25c84c1096e124415f83d302ce07ac1f086810b461dd41fb8aa51faa2a4a0eac84903aa41840e8808b153907ae03780390aa6153c2a8804103b6050c57182330d9e043483b81ff1bf6389c06c8a4883b701bc01c885703d621720b3c06f02ce010412a814303b6425442b425580722cec6ba8ae282cf00e431b8aa28007137c2a78551050a126424b80030abe0fdc1e840f985de20c2037c26900de12d401c406f84d209f416e854104aa059c07c806f007215342148441164a2a94229850916321cd451a83f50c6e2d0216ec0f90072153c2a68a3d0792293215fc109050b1cec38c83e084fb121c0b3426981f201bc220843e84ab00e426e863b007107fe18a909482cf01bc07c84411099048e25e924081f301bc07c8123002e052687380388247123c43140f9960e110c585406f94f601bc537884f00722a2421e8a8705ba29f401983e107ee1c8434980f902de060c8038a7704e20a147958a7081f300e44278a89087a2a1c16e8a7d07c21c7439f806f14de137407c8a8509f237ec3678a750213187c08387be80df29ec0a4806f09b200e2037c06f150e2a2421e8a7a80df29ec03784c1150a03e6544842709d229fa037c06f14fa213c05dc2dd007101be53d854d07ee28d201cc167007201bc05d80f9021212dc0ff8a7b16162c1c26484bb152e2c140788aa704aa1ae42358ec315ca048c57842558d0209542158afe84ab043c020888b0aea09f457b8afd08622afa0ffc109096e03e405d8167007201bc26284bf07be2cf45438b3301e22ac40ff86b90d020f8421383ca83ff11ac7618aeb15f2048e0c190f6821303e405d81090782048c07881ff04aa10f4209804100de153c2a6888b0aea0b1c0d781d915f619a429f8455209d095605d8109078203e409180f103fe01040378b3d084e2c844458575058e076457c8ec30d7220ac39c83f704a9048e05d810900de048c15f82690e72095612a924f02ce104421e8b3704fa104e2128b248823059c59e8b33084e09f459042bf81760424019806f0b2203e40b3870b07a20fdc12a82bf167a109c8128b20857f042407c8167087a10948128b2484ab2c5421e8b1883ff2ac421e8ab482472a8421e8aa4821303e405d803900de153c2a68a7b16162c1c332842b15fe022c08486b90ea614fc0d78575016a02e454b8043058e07fa084c03914f601bc58580bb160e10ac57f808b0cca03e42a7854d024614fc0d78575016a02e454b810900860b1c3cb8aa70d861d6a091c06f161602ec583842b15fe00e453d80f90eb21d5c3618795021203c42ba81d9082504260378739249e2c143408167161602ec583842b15fe2a5c084827d15f904262a98551009e048a07cc109002e02ec01c825514f62c2c5838a9700820afc20880f91609104e9258aa6882301bc33281670a9e1534927873d0eaa14fc0d7853881f3005c07c42bf8176042412a8167007229ec54b80f301ea12dc1fe4255802e00e40378255057e131425f83df150e2ccc02080f8857f00cc0b3806f084e10f45908257162a0fdc1f08e7307850956552816700722a2456d805700de2cf4262804101e603d400b854f0aa2095459b91a109a6070c8d682bf136a129c4d9425580de00cc2f583f70821042605d816700de104c22b8175002e2c2c56881091612181c476410988ae05d4071806f1616162c05d8b0709922b441458109154e09542cc8abf1b7e1a34340843123c22bf222bc0bb08ae2c2c572804915a2126c1f58b0889371534303828d130d115e0b3806f082709a42088427087a2c8412b8b148823059c59e8b19084a1332134c3f704d10f2e59084e516290f0601c8149951210f454340c98116022425940bb80de032458581490176077c57886670812059c0a18a970aa6153c2a8854d15a2015c1e080a90162294c5338a630a822a7452d81cb098603642548b04878315344de40bb8176152c06481670292050c54b806f00862a9c585854f099e126c58240bb8192059c0a48143152e2c2c037854f0a96133c58287370e861cf439c86c30e521e446818af101762b1c2088aff1e660b1c17a81ff8eb62a9a064c14902ce050c0a4816701920f0412b81ff07ee2a620ffc3f702ce095c037854f163207fc39b849b0e722aa43c880431a062bcc0ef914e87830524064806f0a9e0f042138a9b07ee0ffc2658b0f164616a41e58b1f0e6e126c39c8aab0f22166412a83911a062bd447985cc879715442a684cf09da29521e0c1670192121c037854f154a2c941fb83ff16322d0422b85a92256072c2a58adb099e015c59b87370e861cf436187290eb6104455a822b159903260b3806f0aa2153401985eb019207fc12b8a3b094a13b4123c427166d032603780330bd6059c123826901922a7a123c06f048e09a626f8488848f2a942138a9a83ff01bc54c8b131632132c27d8427161d052601c8a7b029229bc01c8a89007a01bc265842714fe059c12b8a7d09f62a141fb85ea829300e4544814914e209a4542824709aa142483e81fe84d300fc01c8a8900de12fc277414980722a240b3806f02922a1425f924f0e76109c38c8a7f07c2095c53e414980722a2426a814903fe091e2138a7e83ff) (ReplayFast.packedGroup 6 0x4e0018025007201cc268884100de400c0098021084a2c3c045809280e7000c0128b1707fe02845548007962612e40034025814202dc05d885110c22154431802500e6059c423407390c600e417680f510ee04042638f9e804b02ec430886307fe02844288589016e21540128b5500de00e4064884705da03d443b810102ea01cc3d080e3010503260a4887703b61f1c7f681088177037406480b7014200e42a980bb024604ec59d8aed166a0fcc14384b9154613742128b2308a6495c14f897c8277048c05d80dd019202dc050855307fe0a240b1813b1642109c59e413b8276059e25c8ee282c7114c92b829f12e104ee2128b1e824702ec06e80c9014201bc01c85530a9e15445598aaf15620ffc0a484b9151a010426e8a2d108a28c451983e908a61c1a07ac4d10939032605b80a10072154405d8b09154e2b94583828901922c1426884ed093a176c258829f157e058c56f834712d9032658480a1154e0a242c480b715ca03d454b80c9021a2b7c0848fed1fe9032654b806f00822c240508aa7051202dc2a68ff50d721c5c064815f053e259207ac175020a12f47e840b7814200e405b886316122a9c05d8f1b160e2a5c06e8b0502461d0c36180f4816f028405b885110c20a241ff813b10ee05244239001098e217403e81ea827702dc43083ff01422144037803903060bb4003909f108e12e442e40b7817604ec01c8f1b017603740b38149154212e405b416787fe028454f8aaf1666131c1418ad481bb00e426884ed09ed028606e80a1161201bc01c890115e2218c0b4800315fa02ec58381b515a2015c0b382f1158e2c2c2ec85830c0e19ac2f787050745059e5b589108143000c01c81670386028426c81d5108221dc0a488470c4213b480581eb9096109c42641d580721364001806f017605ae54c81491626023e0478b0f084e2c62050c1c302ce0ffc06e806f00722404001855102d6028456b8aa1162a0a340a48b3309da176c150897482d72154403885d02d621da0e1c0dd00de00e448084dd01e2093479583b9090905ae1ff8587038502860b383ff0b0e037403780391202000c050816b15322bcc57381c382ea131c0da891282d7059c1ff80dd0072166c037816b054235920b5c06f008608b42a7854d0bb6016c92b8ba71479059e001816682772cec21e8b4081bb04ec0b5806f00723b7c02190a108020374561814915810376001803901ba2c5c56c8acb16822cd418084c11922272426c843d167503760a48ad501ba2b220a4c4c124861e9206ec3ff0b0e09dc06e86070e6904ee09d806f00723b7c02190a116122afc5688ac71616181c180856d0b060194211413b82d601bc01c8edf008642842cd89010a9e15440a484b702762c24200909b0db6185c5828105093e1d0c34586e903862aec55c8fdd1579070e03780391dbe010c7e08271009a1694568906b158d04ee0a4816b007213040e1813b08022cd20e1c06f008600e48508401158104ee1ff858709820eec25b802f00de00e476f80431f8209c42cd8227009a1694038868f0276185c310876d0e6a1764564416b80de00e476f8043214205ac050816915462a3c5498a91154a161c1ff860701b905260378043007242840a4816b014205a45518a8f04ee2a4a0b5c0391e3621da0b4c0a1152d052601c806f00863f040a48b0900de00e476f804321422afc5688ac7080245f458286cd0e8249020a4c271000605241ff8167962e21845a0842704ae2c8a0a4c02f02921c543d283d10b1a2d020a4c02f0d421a4c000c00100e103d62738e748027043c02080172386004c0e181cf0fc22cb40b48208816f00e42a785510f4a1c2c7278739093204240808a9523760d141a98166814301bc020803901e2093400b80f501e602bc87a40078b0e00cc1e8870d0d061c54361870b0e7219ec2a781f103f2154414482831cea2b5424c8497000e158480980a10b89024e08780410126092401440938082043c7aa8af7016d020e0d7902c8007000c041809307ee12b2049c03909a24102001c08300060fdc58240838106000c0a48aaf160a2b542ca80928293000c0418ad500ae2c140f583d300de00e411680430b36052458f8b37087a2ccc0b582f115920f8439086810d161dd40fd91b5158211f459a416b80de154c2a785510a9a3ccc4dc89af03aa26da0a4c0030106091c5824083810648fc58586810eea00e42688ad1236a07fa041c083029200e209dc63d0071020e01c84d103d604ec01c859700de2d04041843d011e2cea09dc0390b3605ac39086c3249205ac39086c30072166c0378427087a08fc5908aab02762bd4174904e847f05ac39086c30072166c26881eb00de023c92841eb800601bc431884703d615a44268427109610f47f1885c83d700e40018847029313447f04003800600e40a48a9709ba07aa0a4c14900060414920873b0e3210c455f823f0072165c90e8ef916162b941498175154e163c170423f8aa6417c5844149800612dc0f58a97097a2c1c0a48adf020a154c2a88255154e09a413e803b047e1ae434087390f7e1584166427d8b1e2c2a134c03900de04ec57882e91615095601c862321350526001803900de12dc0f58a97097a2c1c09d8af1020a187c08487430dd21b0c19a837d158e2c2c0a4801714862a9c01d858f1cf507ae00188630922)) (q (ReplayFast.packedGroup 6 0x136c69c8d1d087a34f2068c62900ee12dc0008d3b006a2f5426d806e80ef34dc31d8d3f0c32034461e80310b2601dc5ea8105098603d435c86c10d7e1ce434f878117c604bc8ff8501035e14a42a48d3881eb01dc5ea80d1187a18ec69f85fb006a31b203bc0d1187a01dc69d8ff500ee34ec31d8d3f1a6e1b0438989e31a3901de0688c3d006218ec69f8d371a3a12fc03b8cfb020e03d464b81371022410c35c83470e7234148068fca81eb34dc31d8d3f01a201dc67d8f511a3a12fc61e8d0506c2400423591e90d72201445d40779a6e18ec69f8d1d097e034407a84351a3a30f40208c8706c2400403b91e881eb34fc68e84bf187a04dc07a8041190e341414c89230d0a260a07acd1d11ba2de2068c0f517aa10d407880d102c503d631d80350c7634fc69b84c3000234ea009c01323d102460c5807d00dd01de68e8d3d0b52293c69f8233187a3d4402d85ad0bb6341469b8167097e248c086843d0cce34e40c584351a22136c0ee8549082a216c581857a800308b468e85b10f4a1c2c368800117aa01140488cfb021a03d468281691422325c0938d3f049a3cac2cd86cf20ee0b1c0f68c6b04be00e41bd8261199201dc2ea82ac824f0ffc019813a81eb011468e87a50e2a1a4c1ff85b10066082c64b810b024e01341a28071202a3a8c0b780e32036420407884db0fa502460008bd51a3a0ffc01989f51e3634fc30d83bf048e136c69c40019a3a04740008cfb01ea040c8148d04800334743d287150d261a841ff85b100660244682816902ea0002048cd1d01221e9438587390d020ffc2d880331a7e089c694825d009e0f943b381551a6e1cdc30c8813020a112c39c83dd0fc601dc20785631a5d05562d88e8d1e020d1464b810b1bf902462cd809100dd03d65ea8d1d0f4a1c2c39c86810b6247dc07a8d3f04ee05bc0aa806f0b460f9426c905284ef2f5467d81031a3a16c48fb85871de903d65ea8cfb020634743d287110f021c54350870b0dc600cc2d891f707762b4c13d861b0e1238d486883e70a360c0c0258171041a03d2113c7a50e2a1a4c38587391c9e0d9401985b107760cb46458277192e042c69b8227024e013483d81050e6e3b4480a867f00e2031410986ee84f734e45ea8d1d19f6186c123830284ef3a34645834520b6325a0aacd1d1a7e0554139c4d900dd055669f84011a6e0d942c3909b0c2e1fe46258155017d09a6276810f095e329c67d8d3f1a0a09ec64b875101b2117209dc64f08bd049e63f87a4807b34e49078b78806b347469b84c1020a16c401e811d1a7e164430c8269006a30f411282770ad234f409391e91a523c448008d7f027610ec16382e704e63bf4688807705860e1c67d41279a7e00d41b28d1d0b620f4c13e8271024d09f669f8c3d0c323474260803d0afa280c2f68fc6824f30f4260803d026e3ad445d8cfb09c6049a13bd2031a7e34dc68e8269006a30f4260900104e23be409b4035820a347401e83bb2442166414b83911aca47a46948b790912013c38587151daa1a84664803505de3442134cd1d1a6e1304082811d1a0a059c2498c3d23d209562cc91e08393072464b8cfb06ca040c138817504aa0a8c61e85ab1a3a16547e884cb149e34fa132d1e9200e34a212ac1c9192e0a4c69d91f719f6040c68e9029096e05d471a8d3f098204ac69b41c999f60d940818271049e0d1c15090bf005e05d402681c90d1a480c0384249899e05aa123c6651a7908fe52888b30a41086e4c880bf0f5a232a0ffc6e50b6615920fcc96713fa01a447641f180ae2fda0f5d2332469076e0528ae103a5046608c8e1a83af3fa414c41d591760a620e4ce4f0dc640dc7a741c399d631aa0dbc8ed0bca23c20c4c8c90bca231a044d149036a015c88c808900ae3a2c2e88ed30a3e2502044c017044606d402b8365036e3d040698ea70e623a2c1bc8a1d0112118c04b835704ca0af41048911031225044ce8057119602fc2de911f05a61d7c61886ab1346199c2e941b780ae25040da8057222d06d602b899e836327f419288928357354c3278d4e82d712c48ad8e8c82d30a3c69d41679a0a2f5468e82871a6d058e00b814504360ff20a5c291095505260e481d6824f049c7e5414389b620f209dcd3717aa020c6ae8f108247052c07e41099216253c4b385f507621f7423d82110a663d0c3ea8b290ebe21d44a080bf0f26005c461822312d6179430881b11ad6080c1d2895714a2009c4b1865d142e19343364027835621640db83550412498443987a88007000c013404b8006012a07ac00308dd03760018da88197000c7df40c980061aca05dc00312d102de00187708143000c344409380061ac2047c0030edd020e02b879e80e734145ea825d1a520f948429096807700ec0658c36807700fc01d8bd280df01bc69e8c091a9501be0378d1d086e3482037c43313a900e61718906800f2edc3038bb88007001c00180390027165c8f040038006001c01c8013162a009626c86368027000c58c843d15f9001e001802515fa0284001802515522c5c420806f07fe004c0398a990082050c58a83f9000d01ce0508003004a2aa458b8149162601cc58a84c71dc501ce001802500721344420808f00dd004e0018025162e2104037803900262c5426c814302d5004e001802515ce2c5c1ff80a11552004c54c84c72125) (ReplayFast.packedGroup 6 0x732060c00f05bd02ce03980450082003405e80b305fa0be41d282a5018204f489188df179e118c07580ff10e90306060800d0082011405e807305fa0e9417c82a50166448c0a28017028e27fc2388bce8183010400682671d1609b42b8800f091e2da416f40bd80e60114020815c81670334897407380e6020e00b8139091e01045f5825080e701cc041804109fa473427f84d318ce094408b8453043d01ce022808901060a6412780728107020400d8d8a807f225c5048075141500de041803f006e2e82041cc2d18bd0206034808900ae0ddc4ca805703e2220a00ec01d119501ee7dc813d163a04d40e1407380ae232c4c880bf133a02f44cf406981121fec00b8057044601a403b8057184e0222037c0571195017652880138446004c0348313012e0bd405782f103ee3a44231805d00de3b6476e8a01123a27ec1c789e680df0bc47a080ad03ee029c17a806e80bb01a4009831305e2088c17a8f4103ee3a4405680a700ba01be0248d650ad215ac00b8379090e08b427e806f1bf61f240a5817b034e24da037c01709fa24ec276841b0fd10176034801306260bd40fb8e91090e02bc056839f05e2029c11680171db242844c086211dba439c27e8a9d09e601741c18f47016623d405f860b0b760462034c01306263b4c47f80488077015c4ca4013802600d62318223004f03f406a8464802700ec4fd801307660bf404b822300de01cc0348503007600d405f8925033e08342f2844913d6227c4e585f5228a277c1b8802712ca151c18d8c6880e700ec50f406f8076286a034c03b002e23aa01dc01706ca00ec05f88e311da23c424085bb00a900ee01d801706ca00d405f856f140227f41f191851862256c1b8882f198900ee05f806906ca11d48c287610dda01bc2dd803a80df00d4037837113c220bc7c4406f802e07e2034c475223e1d843ce806906ca02fc511896b06620dd202ad185007717947c74013802600d69268f2707d5004e009836500aa00d41b8829d049e00ec037807280ef118c7a5846680e7005c10d406f849e046c889899e80770d94009801700aa00d4024803b1886439c61f843d186d00ee00b801300aa0d9401a804900de01241b88013002e13f427f8f1b09a2138c25b803b20f21ae436087390e261e9411180e31a3e45747e58d1919f210340698b7e80df353c8738d49087a348a01ac0890069015600b917a807b05b44cc4035802e251c4a188c11296252410a81148027005c00983b3007a0de2009c01301fe004c11181228027005c27e8223058e015c02a803506e216c414e819d009203dc118801721ce13fc24384d10a224194230805b03de004c2268d4a806b01241d982db006901561d98b10807b0dc42e88b7b006b015c19b8d14805f39542ee81d0802717dc15c85bb127d000601a806f0002004c69f8fc30315004e000807723d2004c01e8d051a52013c61e803500de3eac0b7802e807b00040378035030600be61284348027000401a806f099e02040958013004a020c0684025899e13b47bb850b1f9e15cc8958fcd00aa22a40e340139a3a00d403784cf000204ac69f80811a0a004c5698d29004a0a4c64b8177049233ea012cd29006a01bc2678001025634fc68e859100660204682810f002609c469d864f10121ee4271816f095e30940704001804a00d403784cf17aa004c0008d05039212c42768d2909c605d4017827104ca47a434680730d020a4c7428c96804b00d403784cf17aa004c0008d05039212c42768d29009e05d461e8d1d23d23202000cbd5000230f40098271006a347403d87c70d821c4c0128d3f007a1222012c02500dd01ee5ea800117e201dc03d4001802600d414b84011a7634fc68e84cb000102461518597242d020602283f88027004c68e8035096e012c04083cf1a7e131469c85cf2476062a040c0350122004c25b804b0102043c0b28bd51a3a4834265838d1a7d024600984b709ed02062768fcd0032173c774404b809601de04880348097012c03b8bd50026335469f40778026012c03b8bd500f734ec61e8589044a31b469483fb009e0ef4017803509222b4c7fa815907b21ae436086bb042604840b886810d221a0c33f844f0182020403d80c88097012c63685c8809700d402283f91e56004c682804b010734fc022822d1a7612dc01a8d1d23ee13141348d3880973cac69f8d3b0b0a011401a8013096e34a440484e3213a3baa009c01301a100f604891e88027004c5ea803509a6135c69f803d23d248b201ec5cf1f9d004e01a801302de00f427684fc807b004c068816f006a012c01e85991aca47a426780ff1145012e00981751a0a034461e8d1d23d2400409b80f51a7e30f48008137105600d469e808300963c0467d40f58b563cda068cd3b00022fc2009c02f00261a74068812d020633ec01a8091187a00d468e91e920023a3409b835306c1034601a8401000234ec2cc8ee7005e34fc068870b0d02000469d85991a3a00d48f48d291c6a33ec07a84b109c63a1477c8c9681eb000469d8035099e00f64df803c802703d43888c3d020a34fc68e87a513f2004c69d4105987a1c4435f802f006a17ec09b8d1d0786176c8f440f58e2200bc03b8d3f01a3347400083c31a7647a42cc8ee680ef100401ac077006a09cc69f403581a218a403b84b701ea2f5401a8bf081eb)))) (q (q (ReplayFast.packedGroup 6 0xc2430f834924be338c154819506fa1dac05083d70d5206e448f407f85fe01bc00080570562022c03f408d86ca00e40108aad0261000e08d811118be3db417f8db301a20ef402780031b8d01fe671878b1b71000e6b68c5f05460b6c6e4800101be1af437086bf0e061e0435c86d10532027413882ff000600246c78667244a0c9a004c06f0002015c1798ce30bb21e2c1558db9001201fc5f781430f323f443d08dc1096e13240d78fdf1b8501fe01c826280071b4462f8031012e01bc00080571602064c2368fa90286084c0b980e7008a02341cb82f303b2338c2ec807f0f16000c049892d12621ccc23940d184e236cc0008dc70b1e041435c86bb1c9e1a0c4358113195a0a546e2408d97de317c6e38097007201bc00080571602363c17b8667011a0e8c1d080d1031e46840508dc10d521c6c0dd41318442061a08dcdb30002317c6e3858f020a1aec34181130ba2371208cc34506a642946ab41119eda046c037404181d20c9a01cc11118be000401c828112ce01044b5403980de04440098d6d06a2088c00b80ff02a23aa414c8dc7014e38b41538039028606da088c06f01fe0bd452881f71d21036e30480b9851a259a037c11901b600040448057052a267c0378dc70bca04c405c888701fe077c52840b9800201bc05c80ff1b1502e60008dc70112036c14a8d6d01723bec0888a510446050c894885a8263000412881490116371c02b8089133e179403780db052a35b4443811114a2216c0a1406f8002022406d82951ada015c12c806f02a9037e082809d8b1e371a037c0db000202240378db3009e01a414a829318be05bc04e830f0402081c1b78133134204c45d0409d82de036c000808900de36cc0278f6d04b20a546b6829318be015c4cf82710612037c15d82211f5a027416d8e531b8e3724709899b0c023eac20f8991037a265a06fc16f01b60004044806f1b66013c1498c5f052a04c45d090ab0ad20ce2037c0df0442000406f8201061e036c0448069052a35b402b806f0286066c86b8ba080df01bc00040df9e3e000406f830f01b6022414a820902c227bc1c583b682c3036c000808902b7096c39340df81b60004044825b01be1c9a06dc001011209c402b8cad0232056c62f816105fe27fc18880db05b6384c02680310d6a169c3938db282c30004044811902b6362c0aec2db05c9046608c8dc682b705740ad8dc682bb1664656800119c60c341808ecf0002015c5d080ff1101056e08c82931826056a08cc001023237120adcd89173d05664f68f671429055e168830a82ab309c46f414b863e423484b414382ea2fba0a0c5f50c25048e2458122827714cc3f241398c920da43294137823a361a099c06d16a504ae6dc90f11959049e03690948247229c0a440f988b2114c74884530002049c07c812b10620bcc091887482570c64000412788a6259c07cc10b18da03e4255412381d2001a090c60912cd046e51f82f88233181c0da4115a0863bb470440f5841600346b040ef80020be404440d98a5e14ec50f40bd841e027c05e40a392d614c44b2404b843a06843a3802f03c501062f28dc6805f00bc03684fc805f0764017804100ba028a020cf1b008201240774041805e01b43e1402f80820fe40ec8409197e02a403684ff07e213ca011d123075208641bb802300da079c76682fb18ea07840bf8ce106e6005c2938b7b005e012c28b848f084100be5bd8d5101ea0c64017848d18b20c42025d22d183e042c72087d680470ea4670806d002e123c29380d917d20ddc0258023002e290c187814681b3005c293848f016205fc670837306ee072c02580230496290c2b383b5061a051a011cc6d004501b60c1912302320454099813902fa08640e28209002e008406c808900d904660c18219076d045e913852d0ab219d43f84115822a060c8914115822a077490d4115822a005c247811703b2094208bc017043205e40f24115838a060c7d640158052096c00a40d196ba0342089c3fb236904160188112803f007c16440fd87520d8a07bc223180d03d62938b7b1c2103ae29891bc81c314bc79181f30aad035639780450281034e0f58bfa81a302c45b981cf0a7903360278faa819301944fd40bd8bca3e62059ccad063e36ca036c48d00d9020e2438465000101b64538000808b003c020806d008a0bf4647883c80db020c03640738a4e123c000406da246051400780410285004602280110ba2147a008c04500820bf4007801116e2200c09c813d074a48b40d44011801e01142e880410022328c74791f71a5601b45c788d50c460cec0ad81ad08a602fc32781ab085e34ca036c5d1001e34ac036845106b901b600785d123ee118c6518041008a0be415282fd11be04e41d28bce801f02f4007401b991e0942007c0450082003c059912f019203fc457806d008a02cc89780732246003c00d80cd035a12ac0608830819b032402280b3225e003c1ea406d80360104064825109b601b2060c89f01810326020804500e6003c059912f08c60be417e83a5224603061528bce81671744007c0450546006c14c825900e601040078ed70fcd006e02280b3003601cc02082fd191e123c12840b381660114020800d05320a8c2d5826f1d16123c020804501660a8c14c85ab04a20034137807305f20c2417e8ed70182055c8e6813d02c2) (q (ReplayFast.packedGroup 6 0x61401f883880b30a8c0448058809f005c1118313005e004402380411e8201a402782a300b3028c5ba8bdd1a9634946a78c431a163b347418e932125013e528831300223b4c024822a807f3b3c2b38043045e09bc71881db06b20e52017c1290a7200bc1db40118446004c528801105ea3d22018c03307a100460099123008e010415180110e62013a008c01300820a8c0088463008e005c46180bf049e00c44b28f8d12ad0046008803e806308bc02380132246005c02082a3118600c4111890715c2035402c90d905f208a46ce8e5480b3004c117912300622b8400b8a51074a241c02082a3044603cc1798321145e3054250404f82122592024c0a501e6074c0558041002e0a6c06b40478082042c13882230026017428f8ee521e6436474580f706be09ac12285670ae60e945fe824a8083174400b84ff008e010485f85690446005c0248f490bb624ec74b87ec8093011c02090bf049e165c2b48567232e29441118463002e121c7a4812909c213f40ef85470092095c045850d03a20e2454e8e2d04de02b4034844d226a3312024c1df0a8e337c28c8bad00b62c0c4a9404785b60122020c2230026017419c8edb1e9100fe05680468073444c4ad4031814e033c0f4402d9b02341c3038d828057049c80d40298bb2055a00cc28b051a35ea004c2810001001603c86a3218d000e014800905fe000c00285a900de0004138802b1ada0a5c16d829518be37247098cad13fe041402686b91c9e1ce41298345005a138c1f78c91234a006402c82af09da49346e083431aae3f2c25b84c309762fbc6e18183038d00b60048005005635b414a800313fe0692015c003000a0d94015829303aa0024037802d10620ac474c8003000a00041b2802b0526317c04e81050d721ce42d484e3149e372401c815f020200c4086810f1aae370430d849f0a024952018c3650056000c002829318be16a45278dc90002015c0184039800600142d48a4f1b920d94015829318be000402b800f00632fbc0a187990bb63702016c003000a00241b2815b005701bc0018009053227fc16b824105aa07d40158c9110f60bc41778b77173d00ae004806f05660b5c00180050b52207417882de801300e400083190012317c000802b04fe015c04e82390d7e1bdc018802d06ca000c14c80651fd20d141b64031805a01bc0158365224600142d8800307a600e4450886f11363da43b08723080500b601c8893138e0002015c00918be001401c800100ae35b416d8e1300520a54656802b19e200b44e387b6805b00e400183d3000a16c403284030e4a1d8c88f889a805700a41bb8d6c805317440024009800a000c00483911ad9002600180050b323b9c0028293195a01bc01c800100120bd41778ba119c603a45f6400986ca00a2002c0010c1200ac0028dc5001200b45cf803105224012018c001001209c45d082ff18be41fc35e86e101d20caa016c005000637140158ba11922002417f8001005a0ca462f402d80de0bbc6b68929243644ea015c06f00560bc462f80051b8a0004304800904e2371c2c182ff00621b12015c00319220012004c0b9000100160028009081a000a005cb9705e62e7a002c0010c12371c00482711b8a00e4037800b052232b40028ce305e238ac5d040059656001436f400b80de00e40008d6d001603a45d082f501e2486c0a18cf08053486c1db88fb0a41002e01c889c8013000c00084ab02160482001c0010072000c18c8271000601bc005800905260a5c6568d6d224600a436586f7005605bc7d6836d074a49341a28347067a355a015c039000233c40a180f11e1a0942014c00b001201bc14b8d6d052632b41388db3000202cc0fd834519c60bbc90d823e8013000c0378009012e2e7c17c8b9705f900261388dc718be163c0008057006208ec35c8e4f0da2002c2d88db3007201bc5d0802905e6338c0fd8cad052a35b416d8dc9005619940048dc3005a489c01f402d89b6133c5f78143029900ae14a8d6d1b92371c03782f319c61764138858f0002015c018823b0d7a1dec35c86d1007217bc450831d001100a61388dc718be002c0378d8f05ee163c0008057006208ec35f870300060b6c6e4866707420dec76b8ffa801700046e28db300de015c6e38609005a044c21c8ba10eea317c17a8681243645047e9400380020bfc00180291b8e002c14b82911b8a36d43048cad0b06108a005c0010016036c6e2400b9b66013c0018029077a00e40008e89137e209416d800d00562e845f78dc901d221d43e08275195a03d431c8d570232040c373800b00f22e1c6714029800600e40008d6d005201045d0828b01d221d2020c06b00dd00a60018f6d05fe36cc037800100ae09c40148293195a0acc43586c90da61b8402082f11d4a04aa020c00100822e82014c06f000600a4035c2f105ea263a014cba11b8a36cc000802d1b8d000e6d9800100ae317c001816f005210746e24029823609c462f82ff1b66000402b809d005235b414a8cad009a19f2014cc5f0236000c1918111012e3db46d9806f00020d9406f86b90da201fc014800f06de0c3c179921a8053000462f803104e2013c0b780df0d821a4403580ed01ce0b6c6e486b90dc6027402b819306ca0a6411283bd007200845808aad005202340998101023a0604171810f046e38dc6ab8dc1022a) (ReplayFast.packedGroup 6 0xbdc001c009002a0114178804305ea002c054849500b2003401c8f7100e2025c298805d000610148c2875d0ebe1d3439584470bca0562001c043073e000a005c04300a200640438085001611744398010802b0024178801480a72ef40464045801213fc1e2807705e20bd46b285670ad60c34047842d245100e64e88047063a288a000c00b000100ae100820700a601ec1b740198116014200bc00b008a017400b85d100320e945c884fd22b62cc48e880f908b500667d6805d0ba2005c00c8967005600e4707402b8ba225ec0c483ab02ea0f1a00cc05d0031005e015800b0012005c03b85d107da36d2015c02b008b0224004402b808a448c734802b09ea035200cc0190001001629a855b0ebe1e4c355875d0df21da424183ad24f60e040c781bf0cbe1c0404c866f0c36053c03f80a10186001202ac47b00a9027610880e080df11ec075406b804603f2017c08906ee015c4cf803313463eb44ce8397042e120c03583a7005e264a035c0bf00ae02240358929132219244cf8033133a120c10b8fad072e268c4888d951ed21d7c3c9806f007a1944303867280df015c044806b125213d4037808187da020204aca23124e205c4f64091977a005404480c100ed023e44f830d2106263a00ac0771062005c2e88c91002a36d203bc14700ed02364ac896b12160e3c4b2408180163db203fc3b1018a024a03ec5bd0ca9000e004800b00ba005c00183ff084101ce23c847700410026004807280f3002429240778012034a038c009088901be00481b280d700246c54069801233c202ec0090a4d016e0048b9280b300241e6400f801e2ba2028c0090169013e00487c4809b002444b404980122242023c009114101060048892807f0024447403b8012226a01bc00910cd00d6004887480670024441402980122222012c00911290086004889c8037002443740158012122a009c009113100460048122801f0024010400d8a82012a004c0350011002e008848e801300440044007800e2e2c005827100262eec006803f001d001e0098bbb000e2e840068b590b2a00dc0058271047a1afc37b836d068a0d9400a801b03ae2ea2005c013177600545d0800d16b200dc5dc800b05d239e433386bf0e06109c5d583a106f63fe4077400b802a00345cc8b790112002c077401385b6004a00dc3f7019900560008015002e2ea41fb8ba0802b005400b85d1220d005602b8ba1001a2d642ca803704e208ec35c8739002e0fb427184f109da0054874910717662e8416d924d1776203c7688fcb169a38f45c04015973e005414a9004801b004c0068b6300360a5c003800104ea2e7c4619005028d00365d0801b104a2d3416d8bbb09960e7c0068007007618e45c0834510f9006e16d8bbb005200945a68b8b1742006c5d98001051600cc5d4805b1f9900a601482db177500a65b18025169a2e2c2cc8ba100820d1401491e1175101065b18ba1000e2e2c0128b4d1d822e0400d8e8d176500ce265859107ee3ffa00dc025169a2e842c880070036312a014c27907ee052a012cb8b17422a0416d8bbb005212dc40784c5176a00945d48c1d16c605dc0b58b80805330745d08b8b0066001c5b18279009a00a438a8693003601c2014cba105b62eec019801b0785001e00080071742005400b801b84aa03ea00ad107002d001e05f800717160dac00a80a3176a05bc0ba91cd1699005600a8007012100560038b8b177605bc0ba8b4d001e43f41284007800e006c5dd8041001f2ee45cc8667174200dc5ac8e79084e2eac2ca86bf0f0235dc5d986c10d3e1ae4371840900020bf412884cf24b22e041f38029169a2db4007810f1b1a025400a4041800e09c400d803f817e2eec1b28ba116b209445cf8c8f169a00fc1fb83ff175215f403e8bb280373b34128400796b2006c16d8d990002001c4b3401b82de006c88383eb01a5006e00d803f97762d645d08b4d05d639aa00dc01b16b22e84160882b04a22e7c407839301dd00ee14880f48027441c009400980120002013c5f10f79004e00b800080130c4c00480111df6088c0a88d9d00ba004c04488f30b5a015c03b8017089a454a00bc01700ae2654004c2230022009c00440318a963612017c65f01d5005e00b81b112b5005e4fd8031005e005c62788e3113e085401d83af02a627cc44989fd13ce02fc06382c50be619243b0875d0dda023c050837f176100ee49489d8806300bc453801700ae0d0446689ab010224a43fa402f989e27fc1278bc3002e149c662401780ae265400b921b06ee448c1d28c4f10620a94293833e802f486c01d8c4f114e0ddc89183a5017e24a448e89fb140208444ec855d0eba19244f989fd19d2279a004c01101fe00bc00880010012005c636910912ce004c1514017801200440fe80111d223b5c93040098022002411a8011002e00c401f91010b5900fe0ae829c8063004411a80170006038c1638595060a029c0578de3087a068c01f862b083212d476b813e802f17444b3801100ba00040578017058e000c86985f90d821c4c02088c5121a00c425b8125028a4482020c0110006259c00082f307fe36d47078c910bca12ac8648954807f00440718c77060a377a017c2f5014e02b40088e9103ee0142008c013002e088c189802f01e60044023804114a2013c02c8ecf1da6010c85f80492216))) (q (q (ReplayFast.packedGroup 6 0x104018800f1385000600080150a36067c89183a900961472000c02d002a227c0138001068a00c4008855b0ebe1e4c3ae874d0df202fc00e87dd0fb225644b5865f0bc6002401788c3000a448c1d48365001a002c4b182a5033219840038f66800b25ac4ac87d90fba00c4008855b0ebe1aac10b80531216026c3f9839d000900be0118090800b047c002401d803a0042016c027002e016c00440279252000600089e5006200442ad8001101a1d7c3c986ab0eba1d3437c82ff042e005402080bf113e275c32f85e30056246401381bf24f61c0432286430f7900ae00a889f13ae197c01880bf101a202c00b89db0022010489183a906ca003400589dd054a06642838505000f0e1430f8107081601540ff83328003001c0158011008225ac192800080570054003806b002200ac00e890a8057001c00a889f0062004417f8017008200644ac801d864a002200cc55b0ebe1e4c355875d0df2085c32f81bf24f61fcc3808381073a3944337809b0206431c19786d70daa1a7c3c0812d0c62003e00e8f8c800f00c4008855b0ebe1e4c35587610dda1d7410b802f0032001c05f825b002a004402080310c923e343e5802b043a0ea4891800b06ca38a479683091eca02c400788e6805700440208015113e0d2c17f803119a60b2c013c6f9037e197c1c0927b01960e7401340078032005444f80310022156c3af87930d561d7417f82170082008c90d80bf072e192401684f500560bcc0408083090e03a4003402b86ee00ac187402d8df2005c01880110082283440c892113d206fc32f838124f6032c013c7010bc619bc30d8026803300bc00a80310022156c3ae8019017e004402080310c923e34016402f802a093c01880110ab61d7417f8017008202fc324801d005a00661bb8019053100b600a89ff113e004447088e50be6032c478401d8c920ebc2ad875f0f261d843ce86ed0eba0da45d8917f0272438430d810300c216dc83d86cd0d961a7c3c086e5025e18cc19a80dd24f5005600a803322f200bc0044017802a00e400b8941011200c401984b7002202fc2de803d2431005e00a80390066005c48884b7002200c400e8397074e268c01e8d311325007600a802d0072262c0188929017e268c90d801d132100ee005804305f900e60168017096e004401880390036245410b889f123600ec05f892b0732197c1ad83971f5a0d941b991a6807700e400b88b723a6006a01cc023007600b400880410062014489180bf06ca15543b0875d0dda1e743968039042e015c47880630c2a25ac49482cb00ca093c88a89ff215e281a02bc5e5022d00e601880110076010401185550ec21e7405f8047006e00e49138a4480a3008c016803100522744469821700c6253c89180bf06ca0dc489689c2805b00b401dc4b70a5500b60188011008200542aa87630f1200b4019844d144900b60088041017e00c42aa87630f1224e43ae8ead002e00b400d890b063a3b24152802100160d941cb82cf125500b60088041017e00c42aa87630f1224e43ae8ead075200e40168ec88073008c01a8037224608541b28371008e44b401f4017802e02fa016c2a5001500862fa8075056e0c1a00bc0310a5e06bc25b80110a9600b425b81af006200e42a580210a5e0044020804713ca1f5404f89d1013a24a44788373002d00e61b284b7035e152c01080310a5e004400b802d04e20044018804700761f5449489d0802f00e400b89e4807312dc008802d8bca00e2010c031002214bc0d784b700a218ec2a580210c9e11a470f4021896e06bc2a580510b6200440188211008214bc2ab87610f3a0084896896b008e027c04e88f106ee00b2028c01100620844020852f0aae1d843ce80210c920d1463886510c5e00ee0088041002a00c44d1896b05b2011c04f921b072e0e943c289f0804319241b3807c8023017400a899f0062004402b8a2280230084008921b00a223b2008c031002200544cf8021007623b4011892700b22734062809f0275016601189270042227c4f68f6b1445004600a899f0062288c02b8011017d015e01083a5075227b47b58926802300c400a899f1446015c02c921b11da00840338011124e447c3af86ab04e2209c074806100be06440e085d3142a05d408f818d10b208dc19686f113c20dc462380031705019e0188015133e288c02b8059243623b488f87610dda1da401082171046209c0d7912306ca0dc476289e114160ebc0a9834d01ce018402f800d0fee024c0818a15032e40d202cc02112ce01dc44f89ed1ed6249c011806311d9015e00a899f072e015c47680232436182c44f807680af0084028c06513f9010e1218241062d00ee03189668063010c50f8031124a286c01d839b017a272c44f89ea8063105c0184045875e02fc32489ff049e3e2437586ed0f3602dc3018654806327ec018803b00ca019c475837712c900c601d8031019223aa018c031044201140388a1b139617d41b78ef11ca6283c02080bf13f61e1c83840458076286c00a899d2246227c49289eb017a287a018c03b13f6019403388eb12ca0054018899d143e3c6c09e813509b608140388d0c806300ec4fd806511d601b45048925143e18ec06c92270061010e00a899c808311fc03980408017002c17d40398c76489c70f4019971a0c3200ac0570011004604a8a1a8017) (ReplayFast.packedGroup 4 0x8440278015002201047b4838f0ec601243c4889f074a00a42fa8939006a486c01b8007040600fc1b8801f219600ec00188370b6246a2003c0110bea0004002801b006208443084005802a008c0088041006202fc0008037223e1d7c3c9875d0e9a1be410a8005002e013400a889f0752448c0248365001a011c03c80130cbe178c2f28407186200240128035178601140154005817e005c000804d002a0044020803100520ec42fa8005006e085488f87630f1224e401a912307520dc40068047007e004c3248a16800b008c00a4001802200040188007002a008c002800e800f00040088005002a00c400383a9001f1f5449540078002001400a8011008200c4478800b054a0d3c88f4001800a00044e840058002001403b8008800b02fc00a801100820014011822124360ddc1cb83a5000e003c2fa80190dba1e3418382b70281006600880310eca067c2ad400f800200c400b8011008224544e285350032063c4e181371075001e0008031042e005c0088041063a24544e285351ed2197c00c818f071e1d744e180e501750016008800500120c74000919e800b005400291230002004401888d300d222ac2ad875d1d5a0082002c00106e200140348008800b00440208031223e1d8c3c480070a620012003c7ff0021001600080170022)) (q (ReplayFast.packedGroup 1 0x1dc90d800b05fa090405f8037056a080c01f837103da0f6a003c001008e0044018801b0422012432f839d00dd000e0008047017e00c400080050036) (ReplayFast.packedGroup 0 0x48001000a006c0018097009e00540088031008e001c44f83a50052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25554 : (runProg 6 (evenMask 217) (s25554,get4 s25554 0) p25554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s25554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4302 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R (R (R Z5550 u26 26) u90 90) u100 100) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1837 4),Z7149,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2863,Z7816,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z212 1),Z4784,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u4 Z982 4),Z6073,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2047,Z7291,Z2047,Z2047⟩,Z3318⟩,⟨⟨Z406,(R Z5050 u126 126),Z406,Z406⟩,⟨Z1130,(R Z6541 u98 98),Z1130,Z1130⟩,⟨Z2295,(R Z7501 u88 88),Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u108 Z604 108),(R Z5289 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z6964,Z1470,Z1470⟩,⟨Z2541,Z7682,Z2541,Z2541⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1927 38),Z7181,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u38 Z263 38),(R (R (R Z4825 u26 26) u90 90) u126 126),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1021 u68 68) u88 88),Z6155,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2110,Z7329,Z2110,Z2110⟩,Z3420⟩,⟨⟨Z463,(R (R Z5108 u26 26) u90 90),Z463,Z463⟩,⟨Z1195,Z6615,Z1195,Z1195⟩,⟨Z2352,(R (R Z7527 u88 88) u98 98),Z2352,Z2352⟩,Z3651⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z6994 u98 98),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u49 Z2595 49),(R Z7710 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4512 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,(R (R (R Z5785 u100 100) u112 112) u126 126),Z902,Z902⟩,⟨(R u38 Z1943 38),(R Z7212 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R (R (R Z3017 u90 90) u124 124) u126 126)⟩,⟨⟨(R u15 Z302 15),Z4921,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1072,Z6271,Z1072,Z1072⟩,⟨Z2145,(R Z7400 u88 88),Z2145,Z2145⟩,Z3495⟩,⟨⟨(R Z506 u90 90),(R (R Z5194 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1286 u90 90),(R Z6703 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2381,(R Z7553 u88 88),Z2381,Z2381⟩,Z3704⟩,⟨⟨Z697,(R (R Z5416 u120 120) u126 126),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7036 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,(R Z7748 u98 98),Z2667,Z2667⟩,(R (R Z3993 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4720 u112 112) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z952,(R (R Z5857 u112 112) u120 120),Z952,Z952⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7253 u98 98),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R u63 Z3140 63)⟩,⟨⟨Z349,(R (R Z4967 u26 26) u90 90),Z349,Z349⟩,⟨Z1090,Z6423,Z1090,Z1090⟩,⟨(R Z2187 u98 98),(R Z7444 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3547⟩,⟨⟨(R u79 Z545 79),(R (R Z5229 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6921,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u49 Z2515 49),(R Z7603 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3760⟩,⟨⟨Z718,(R (R (R Z5518 u26 26) u90 90) u120 120),Z718,Z718⟩,⟨Z1787,(R Z7108 u98 98),Z1787,Z1787⟩,⟨(R u38 Z2761 38),Z7779,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4316 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z5568 u26 26) u90 90) u112 112),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1874 38),(R Z7156 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2875,Z7822,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4799 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u4 Z986 4),(R Z6095 u118 118),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7304,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),Z5057,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1167,(R Z6559 u98 98),Z1167,Z1167⟩,⟨Z2326,(R Z7509 u88 88),Z2326,Z2326⟩,Z3620⟩,⟨⟨Z618,(R (R Z5311 u120 120) u126 126),Z618,Z618⟩,⟨Z1479,Z6974,Z1479,Z1479⟩,⟨(R u49 Z2545 49),(R Z7687 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5640 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z7191,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2965⟩,⟨⟨Z281,(R Z4880 u120 120),Z281,Z281⟩,⟨Z1043,Z6199,Z1043,Z1043⟩,⟨Z2122,Z7350,Z2122,Z2122⟩,Z3451⟩,⟨⟨Z481,(R (R (R Z5113 u26 26) u90 90) u124 124),Z481,Z481⟩,⟨(R Z1204 u32 32),Z6631,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2358,(R Z7532 u88 88),Z2358,Z2358⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R (R Z5379 u100 100) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1540 96),Z7002,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2623 113),(R Z7721 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3873⟩⟩,⟨⟨⟨Z88,(R (R Z4574 u100 100) u112 112),Z88,Z88⟩,⟨Z913,Z5823,Z913,Z913⟩,⟨(R u38 Z1950 38),Z7231,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z315 15),(R Z4936 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1077,Z6327,Z1077,Z1077⟩,⟨Z2155,(R Z7404 u88 88),Z2155,Z2155⟩,Z3501⟩,⟨⟨(R Z510 u90 90),(R Z5205 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1344,(R Z6891 u98 98),Z1344,Z1344⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z7561 u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3719⟩,⟨⟨Z705,(R (R Z5424 u26 26) u90 90),Z705,Z705⟩,⟨(R u38 Z1723 38),(R Z7051 u118 118),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),(R Z7753 u98 98),(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,Z4060⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4751,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z965,(R (R Z5868 u124 124) u126 126),Z965,Z965⟩,⟨(R u38 Z2033 38),Z7258,(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3196⟩,⟨⟨(R u4 Z365 4),(R (R Z4974 u26 26) u90 90),(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1094,Z6467,Z1094,Z1094⟩,⟨(R Z2212 u44 44),Z7458,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3561⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,(R Z6932 u88 88),Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R Z7641 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3764⟩,⟨⟨Z723,(R (R Z5525 u26 26) u90 90),Z723,Z723⟩,⟨Z1809,(R Z7126 u118 118),Z1809,Z1809⟩,⟨(R u38 Z2769 38),(R Z7792 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4376 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z7162,Z1897,Z1897⟩,⟨(R Z2883 u64 64),Z7831,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4814 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z998,Z6111,Z998,Z998⟩,⟨Z2083,(R Z7309 u88 88),Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u65 Z446 65),(R (R Z5074 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6575,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7515 u88 88),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3637⟩,⟨⟨(R u15 Z622 15),(R (R Z5327 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6981,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u49 Z2549 49),(R Z7693 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4416 u26 26) u90 90) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5768 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1935 38),(R Z7200 u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R Z2989 u26 26)⟩,⟨⟨Z290,(R (R Z4900 u112 112) u126 126),Z290,Z290⟩,⟨Z1052,Z6219,Z1052,Z1052⟩,⟨Z2133,(R Z7359 u98 98),Z2133,Z2133⟩,Z3460⟩,⟨⟨(R Z485 u26 26),(R (R Z5154 u100 100) u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1257 u26 26),Z6651,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u38 Z2362 38),(R Z7542 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3684⟩,⟨⟨Z679,(R Z5394 u120 120),Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7014 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z7732 u118 118),Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4692 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,(R (R Z5833 u112 112) u124 124),Z922,Z922⟩,⟨Z2002,Z7239,Z2002,Z2002⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u79 Z331 79),(R Z4951 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1081,(R (R Z6363 u88 88) u98 98),Z1081,Z1081⟩,⟨(R u108 Z2165 108),(R Z7424 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3517⟩,⟨⟨(R u15 Z517 15),(R Z5212 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1367,Z6902,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7565 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3739⟩,⟨⟨Z710,(R (R (R Z5430 u26 26) u90 90) u126 126),Z710,Z710⟩,⟨Z1736,(R Z7084 u88 88),Z1736,Z1736⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z7763 u98 98),(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z165 4),(R Z4765 u120 120),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z970,Z6035,Z970,Z970⟩,⟨Z2039,Z7268,Z2039,Z2039⟩,(R Z3201 u64 64)⟩,⟨⟨Z377,(R (R (R Z4978 u26 26) u90 90) u126 126),Z377,Z377⟩,⟨Z1108,(R Z6495 u98 98),Z1108,Z1108⟩,⟨(R u108 Z2224 108),(R Z7472 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3579⟩,⟨⟨(R u4 Z567 4),(R Z5269 u100 100),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u96 Z1425 96),(R Z6947 u88 88),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2530 113),(R Z7649 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3773⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R Z7131 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2811 63),Z7800,(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4395 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5580 u26 26) u90 90) u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1920 u102 102),Z7171,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2920 49),Z7841,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,(R (R Z4821 u26 26) u90 90),Z249,Z249⟩,⟨(R (R Z1017 u68 68) u88 88),Z6135,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2105,(R Z7314 u88 88),Z2105,Z2105⟩,Z3412⟩,⟨⟨(R u65 Z452 65),(R (R Z5102 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1188,(R Z6595 u118 118),Z1188,Z1188⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z7522 u88 88) u98 98),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),(R (R Z5333 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,Z6985,Z1508,Z1508⟩,⟨(R u113 Z2571 113),Z7702,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4468 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z886 u26 26),(R (R Z5772 u100 100) u124 124),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1939 38),(R Z7206 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R (R (R Z3013 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z297 u102 102),Z4916,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1063,Z6235,Z1063,Z1063⟩,⟨Z2141,Z7394,Z2141,Z2141⟩,Z3488⟩,⟨⟨Z496,(R Z5183 u112 112),Z496,Z496⟩,⟨Z1274,Z6671,Z1274,Z1274⟩,⟨(R u38 Z2366 38),(R Z7548 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3697⟩,⟨⟨Z692,(R Z5408 u112 112),Z692,Z692⟩,⟨Z1659,(R Z7020 u118 118),Z1659,Z1659⟩,⟨Z2661,(R Z7741 u98 98),Z2661,Z2661⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4709 u112 112) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z948,(R Z5846 u126 126),Z948,Z948⟩,⟨Z2016,(R Z7246 u118 118),Z2016,Z2016⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z341 79),(R Z4962 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1086,(R Z6391 u88 88),Z1086,Z1086⟩,⟨(R u108 Z2174 108),Z7433,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),(R (R Z5223 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z6910,Z1381,Z1381⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7593 u98 98),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3749⟩,⟨⟨Z714,(R (R (R Z5511 u26 26) u90 90) u100 100),Z714,Z714⟩,⟨Z1773,(R Z7091 u88 88),Z1773,Z1773⟩,⟨(R u49 Z2707 49),(R Z7767 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R (R Z4197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4776,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u4 Z978 4),Z6059,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z2043 38),Z7275,(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z401 u68 68),(R (R Z5018 u100 100) u120 120),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6519,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R Z7491 u88 88) u98 98),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,Z3589⟩,⟨⟨(R Z588 u44 44),(R (R Z5274 u100 100) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z6952 u88 88),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u113 Z2534 113),(R Z7665 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3799⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u4 Z1825 4),(R Z7136 u98 98),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u63 Z2823 63),Z7812,(R u63 Z2823 63),(R u63 Z2823 63)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4304 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1839 u44 44),(R Z7150 u118 118),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2866,(R Z7817 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4785 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z983,Z6075,Z983,Z983⟩,⟨Z2050,(R Z7292 u118 118),Z2050,Z2050⟩,Z3320⟩,⟨⟨(R u1 Z414 1),(R (R Z5051 u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1148,(R Z6543 u98 98),Z1148,Z1148⟩,⟨Z2300,(R (R Z7502 u88 88) u98 98),Z2300,Z2300⟩,Z3602⟩,⟨⟨(R u108 Z607 108),(R Z5295 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1471,Z6971,Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z7683 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1928 38),Z7185,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u38 Z267 38),(R Z4861 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1022 u68 68) u88 88),Z6159,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2113,Z7340,Z2113,Z2113⟩,Z3434⟩,⟨⟨Z470,(R (R Z5110 u26 26) u90 90),Z470,Z470⟩,⟨Z1198,Z6619,Z1198,Z1198⟩,⟨(R u38 Z2353 38),(R (R Z7528 u88 88) u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3654⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5339 u26 26) u90 90) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z6997 u98 98),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 Z2597 49),Z7714,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4560 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,(R (R (R Z5786 u100 100) u120 120) u124 124),Z903,Z903⟩,⟨(R u38 Z1944 38),(R (R Z7213 u88 88) u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z305 15),(R (R Z4923 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1074,Z6283,Z1074,Z1074⟩,⟨Z2146,(R (R Z7401 u88 88) u98 98),Z2146,Z2146⟩,Z3496⟩,⟨⟨Z507,(R Z5198 u100 100),Z507,Z507⟩,⟨Z1287,Z6707,Z1287,Z1287⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z7554 u88 88),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,Z3706⟩,⟨⟨Z702,(R (R Z5418 u26 26) u90 90),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,(R Z7750 u98 98),Z2668,Z2668⟩,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4728 u120 120) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z960,(R (R Z5859 u112 112) u126 126),Z960,Z960⟩,⟨Z2030,(R Z7254 u98 98),Z2030,Z2030⟩,Z3182⟩,⟨⟨Z353,(R (R (R Z4969 u26 26) u90 90) u100 100),Z353,Z353⟩,⟨Z1091,Z6435,Z1091,Z1091⟩,⟨Z2189,(R Z7446 u98 98),Z2189,Z2189⟩,Z3553⟩,⟨⟨(R u79 Z550 79),(R (R Z5230 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6925,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u49 Z2518 49),Z7609,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3761⟩,⟨⟨Z720,(R (R (R Z5519 u26 26) u90 90) u124 124),Z720,Z720⟩,⟨Z1788,Z7112,Z1788,Z1788⟩,⟨Z2764,(R Z7780 u118 118),Z2764,Z2764⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4369 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R (R Z5569 u26 26) u90 90) u120 120),Z758,Z758⟩,⟨(R u38 Z1879 38),Z7157,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2878,(R Z7828 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),(R Z4810 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u4 Z987 4),Z6099,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7305 u118 118),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3328⟩,⟨⟨(R u65 Z437 65),(R (R Z5059 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z6563 u98 98) u118 118),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2328,(R (R Z7510 u88 88) u118 118),Z2328,Z2328⟩,Z3632⟩,⟨⟨(R u15 Z619 15),(R (R Z5313 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z6975,Z1481,Z1481⟩,⟨(R u49 Z2546 49),(R Z7688 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R (R Z4413 u26 26) u90 90) u124 124),Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5698 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),Z7193,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2968⟩,⟨⟨Z284,(R Z4894 u112 112),Z284,Z284⟩,⟨Z1046,Z6203,Z1046,Z1046⟩,⟨Z2125,(R Z7351 u118 118),Z2125,Z2125⟩,Z3452⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5114 u26 26) u90 90) u126 126),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1205,Z6639,Z1205,Z1205⟩,⟨(R u38 Z2359 38),(R Z7536 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3672⟩,⟨⟨(R u79 Z660 79),(R (R Z5380 u100 100) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z7009,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2624 113),Z7727,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4636 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u90 90),(R Z5824 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1977,Z7235,Z1977,Z1977⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z4938 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1078,Z6339,Z1078,Z1078⟩,⟨Z2156,(R Z7407 u88 88),Z2156,Z2156⟩,Z3503⟩,⟨⟨(R Z511 u90 90),(R Z5206 u124 124),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1363,Z6893,Z1363,Z1363⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z7562 u88 88) u118 118),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,Z3721⟩,⟨⟨Z706,(R (R (R Z5427 u26 26) u90 90) u112 112),Z706,Z706⟩,⟨(R u38 Z1725 38),(R Z7054 u88 88),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R (R Z2695 u120 120) u124 124),(R Z7755 u98 98),(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,(R (R Z4067 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z162 4),Z4752,(R u4 Z162 4),(R u4 Z162 4)⟩,⟨Z966,(R (R (R Z5870 u112 112) u120 120) u126 126),Z966,Z966⟩,⟨(R u38 Z2034 38),Z7262,(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3197⟩,⟨⟨(R u4 Z366 4),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1095,Z6479,Z1095,Z1095⟩,⟨(R Z2214 u44 44),(R Z7459 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3572⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5234 u26 26) u90 90) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,Z6935,Z1414,Z1414⟩,⟨(R u113 Z2527 113),(R Z7644 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3765⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R Z7128 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2770 38),Z7793,(R u38 Z2770 38),(R u38 Z2770 38)⟩,(R Z4238 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z7167,Z1911,Z1911⟩,⟨(R Z2884 u64 64),(R Z7832 u118 118),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1000,(R Z6115 u88 88),Z1000,Z1000⟩,⟨Z2095,(R (R Z7310 u88 88) u98 98),Z2095,Z2095⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R Z5085 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1183,Z6579,Z1183,Z1183⟩,⟨(R Z2343 u111 111),(R Z7518 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3639⟩,⟨⟨(R u15 Z630 15),(R (R Z5328 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6982 u98 98),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u49 Z2550 49),(R Z7694 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4418 u26 26) u90 90) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5769 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1936 38),(R Z7203 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z2990 u26 26)⟩,⟨⟨Z294,(R (R Z4902 u120 120) u126 126),Z294,Z294⟩,⟨Z1053,Z6223,Z1053,Z1053⟩,⟨Z2134,Z7363,Z2134,Z2134⟩,Z3464⟩,⟨⟨Z486,(R Z5168 u112 112),Z486,Z486⟩,⟨(R Z1259 u26 26),Z6659,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2363 38),(R Z7543 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3688⟩,⟨⟨Z688,Z5397,Z688,Z688⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7016,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2652,(R Z7734 u98 98),Z2652,Z2652⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4693 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z938,(R (R Z5834 u112 112) u126 126),Z938,Z938⟩,⟨Z2004,Z7240,Z2004,Z2004⟩,(R (R Z3094 u44 44) u64 64)⟩,⟨⟨(R u79 Z334 79),(R (R Z4952 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1082,(R Z6373 u88 88),Z1082,Z1082⟩,⟨(R u108 Z2166 108),Z7425,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3521⟩,⟨⟨(R u15 Z518 15),(R Z5219 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R Z6903 u88 88),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7566 u88 88) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3742⟩,⟨⟨Z711,(R (R Z5470 u100 100) u120 120),Z711,Z711⟩,⟨Z1765,(R (R Z7085 u88 88) u98 98),Z1765,Z1765⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R Z7764 u98 98) u118 118),(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z166 4),Z4769,(R u4 Z166 4),(R u4 Z166 4)⟩,⟨(R u4 Z973 4),Z6043,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,Z7269,Z2040,Z2040⟩,(R Z3203 u64 64)⟩,⟨⟨Z383,(R Z4999 u120 120),Z383,Z383⟩,⟨Z1110,Z6499,Z1110,Z1110⟩,⟨(R (R Z2241 u111 111) u123 123),Z7485,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3581⟩,⟨⟨(R u4 Z573 4),(R Z5270 u100 100),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u96 Z1426 96),(R Z6948 u88 88),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2531 113),(R (R Z7650 u98 98) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3774⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z7133 u98 98),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z7801 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4396 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R Z7172 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7849 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,(R (R (R Z4822 u26 26) u90 90) u112 112),Z258,Z258⟩,⟨(R Z1018 u88 88),Z6139,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2107,(R Z7317 u88 88),Z2107,Z2107⟩,Z3413⟩,⟨⟨Z455,(R (R Z5103 u26 26) u90 90),Z455,Z455⟩,⟨Z1189,Z6599,Z1189,Z1189⟩,⟨Z2348,(R (R Z7523 u88 88) u98 98),Z2348,Z2348⟩,Z3645⟩,⟨⟨(R u79 Z645 79),(R (R Z5334 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z6989,Z1509,Z1509⟩,⟨(R u113 Z2576 113),(R Z7703 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4492,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,(R (R Z5775 u100 100) u112 112),Z887,Z887⟩,⟨(R u38 Z1940 38),(R Z7207 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z298 u102 102),(R Z4917 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1064,Z6243,Z1064,Z1064⟩,⟨Z2142,(R Z7395 u118 118),Z2142,Z2142⟩,Z3489⟩,⟨⟨Z498,(R Z5186 u126 126),Z498,Z498⟩,⟨(R Z1282 u90 90),Z6691,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,(R Z7549 u88 88),Z2367,Z2367⟩,Z3699⟩,⟨⟨Z693,(R (R Z5412 u112 112) u120 120),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7021,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R Z7744 u98 98),Z2664,Z2664⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4710 u112 112) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z949,(R (R Z5849 u112 112) u126 126),Z949,Z949⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7248 u98 98),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z343 79),(R Z4963 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1087,(R (R Z6395 u88 88) u118 118),Z1087,Z1087⟩,⟨(R u108 Z2175 108),(R Z7434 u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3536⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1388 u95 95),(R Z6915 u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2478 u64 64),(R Z7594 u98 98),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3756⟩,⟨⟨Z715,(R (R Z5514 u26 26) u90 90),Z715,Z715⟩,⟨Z1774,(R Z7092 u88 88),Z1774,Z1774⟩,⟨(R u49 Z2719 49),(R (R Z7768 u98 98) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4780 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z979,(R Z6063 u98 98),Z979,Z979⟩,⟨(R u38 Z2044 38),(R Z7276 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z403 u88 88),(R Z5032 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6527 u118 118),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R Z7494 u88 88),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3591⟩,⟨⟨Z594,(R (R Z5276 u100 100) u126 126),Z594,Z594⟩,⟨Z1447,(R Z6955 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z7670,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3813⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u4 Z1828 4),Z7142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u63 Z2826 63),(R Z7813 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4312 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z7151,Z1871,Z1871⟩,⟨Z2871,Z7819,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z221 65),(R Z4789 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u4 Z984 4),Z6079,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2055,(R Z7293 u88 88),Z2055,Z2055⟩,Z3323⟩,⟨⟨(R u1 Z415 1),(R (R Z5053 u112 112) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1153,(R Z6547 u98 98),Z1153,Z1153⟩,⟨Z2318,(R Z7505 u88 88),Z2318,Z2318⟩,Z3604⟩,⟨⟨(R u108 Z610 108),(R Z5296 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1473,(R Z6972 u98 98),Z1473,Z1473⟩,⟨(R u49 Z2543 49),Z7684,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),(R Z7188 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u113 Z2958 113)⟩,⟨⟨Z275,(R (R Z4865 u100 100) u120 120),Z275,Z275⟩,⟨Z1023,(R Z6163 u118 118),Z1023,Z1023⟩,⟨Z2116,(R Z7343 u98 98),Z2116,Z2116⟩,Z3436⟩,⟨⟨Z472,(R (R (R Z5111 u26 26) u90 90) u112 112),Z472,Z472⟩,⟨Z1201,(R Z6623 u118 118),Z1201,Z1201⟩,⟨(R u38 Z2356 38),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3656⟩,⟨⟨(R u79 Z657 79),(R Z5342 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1528 96),(R Z6998 u98 98),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2598 49),Z7715,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4562 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z911 u90 90),(R (R (R Z5787 u100 100) u120 120) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1945 38),(R Z7214 u88 88),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u15 Z308 15),(R Z4927 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1075,Z6291,Z1075,Z1075⟩,⟨Z2153,(R Z7402 u88 88),Z2153,Z2153⟩,Z3498⟩,⟨⟨(R Z508 u90 90),Z5201,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1341,(R Z6711 u118 118),Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7555 u88 88) u118 118),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3710⟩,⟨⟨Z703,(R (R Z5419 u26 26) u90 90),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7039 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,(R Z7751 u98 98),Z2670,Z2670⟩,(R (R Z3995 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4734,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z961,(R (R Z5863 u112 112) u120 120),Z961,Z961⟩,⟨(R u38 Z2031 38),(R (R Z7255 u98 98) u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3194⟩,⟨⟨Z356,(R (R Z4971 u26 26) u90 90),Z356,Z356⟩,⟨Z1092,(R Z6455 u98 98),Z1092,Z1092⟩,⟨Z2204,(R Z7450 u98 98),Z2204,Z2204⟩,Z3559⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z6929,Z1394,Z1394⟩,⟨(R u49 Z2524 49),Z7614,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3762⟩,⟨⟨Z721,(R (R (R Z5520 u26 26) u90 90) u126 126),Z721,Z721⟩,⟨Z1789,Z7117,Z1789,Z1789⟩,⟨(R u38 Z2767 38),Z7783,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4371 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5571 u26 26) u90 90) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1880 38),Z7159,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2880 u64 64),Z7829,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4812 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u4 Z989 4),Z6103,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7307 u88 88),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R Z5063 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z6567 u98 98),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2330,(R Z7511 u88 88),Z2330,Z2330⟩,Z3633⟩,⟨⟨(R u15 Z620 15),(R Z5317 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z6979,Z1490,Z1490⟩,⟨(R u49 Z2547 49),(R Z7689 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4414 u26 26) u90 90) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5761 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1933 38),Z7195,(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z2976⟩,⟨⟨Z285,(R Z4897 u126 126),Z285,Z285⟩,⟨Z1048,Z6207,Z1048,Z1048⟩,⟨Z2130,(R Z7355 u98 98),Z2130,Z2130⟩,Z3456⟩,⟨⟨(R Z483 u26 26),(R Z5149 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1235,Z6643,Z1235,Z1235⟩,⟨Z2360,(R (R Z7537 u88 88) u118 118),Z2360,Z2360⟩,Z3680⟩,⟨⟨Z669,(R (R Z5381 u100 100) u126 126),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7012,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7728 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4640 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z915 u90 90),(R Z5828 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1978,(R Z7236 u118 118),Z1978,Z1978⟩,Z3073⟩,⟨⟨(R u15 Z320 15),(R Z4942 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1079,(R Z6343 u118 118),Z1079,Z1079⟩,⟨(R Z2157 u44 44),(R Z7408 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3505⟩,⟨⟨Z512,(R Z5207 u126 126),Z512,Z512⟩,⟨Z1364,Z6894,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7563 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3733⟩,⟨⟨Z707,(R (R (R Z5428 u26 26) u90 90) u120 120),Z707,Z707⟩,⟨(R u38 Z1729 38),Z7065,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7756 u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,(R (R Z4068 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z163 4),Z4753,(R u4 Z163 4),(R u4 Z163 4)⟩,⟨Z967,(R (R (R Z5871 u112 112) u124 124) u126 126),Z967,Z967⟩,⟨Z2037,(R Z7263 u118 118),Z2037,Z2037⟩,(R Z3198 u64 64)⟩,⟨⟨(R u4 Z370 4),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u4 Z370 4),(R u4 Z370 4)⟩,⟨Z1096,Z6483,Z1096,Z1096⟩,⟨(R u108 Z2217 108),Z7470,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3575⟩,⟨⟨Z562,Z5241,Z562,Z562⟩,⟨(R (R Z1415 u26 26) u32 32),Z6939,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u113 Z2528 113),(R Z7645 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3767⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z7129 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2773 38),(R Z7794 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,(R Z4240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z7169,Z1912,Z1912⟩,⟨(R Z2885 u64 64),(R Z7838 u118 118),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4818 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1005,Z6119,Z1005,Z1005⟩,⟨Z2096,(R Z7312 u88 88),Z2096,Z2096⟩,Z3395⟩,⟨⟨(R u65 Z449 65),(R (R Z5088 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1185,Z6587,Z1185,Z1185⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7519 u88 88),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3641⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6983,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u49 Z2551 49),(R (R Z7695 u98 98) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4420 u26 26) u90 90) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5770 u100 100) u112 112),Z864,Z864⟩,⟨(R u38 Z1937 38),(R Z7204 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z2991 u26 26)⟩,⟨⟨(R Z295 u102 102),Z4906,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1057,(R Z6227 u118 118),Z1057,Z1057⟩,⟨Z2135,Z7380,Z2135,Z2135⟩,Z3465⟩,⟨⟨Z489,Z5173,Z489,Z489⟩,⟨(R Z1260 u26 26),Z6663,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R (R Z7544 u88 88) u118 118),Z2364,Z2364⟩,Z3690⟩,⟨⟨Z690,Z5398,Z690,Z690⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7018,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2653,(R Z7738 u98 98),Z2653,Z2653⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4700 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z940,(R Z5839 u112 112),Z940,Z940⟩,⟨Z2007,Z7241,Z2007,Z2007⟩,(R (R Z3096 u44 44) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4954,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1083,(R Z6379 u88 88),Z1083,Z1083⟩,⟨Z2169,Z7431,Z2169,Z2169⟩,Z3522⟩,⟨⟨(R u15 Z519 15),(R Z5221 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,Z6905,Z1370,Z1370⟩,⟨(R (R Z2475 u44 44) u64 64),Z7585,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3745⟩,⟨⟨Z712,(R (R Z5507 u120 120) u126 126),Z712,Z712⟩,⟨Z1770,(R Z7088 u88 88),Z1770,Z1770⟩,⟨Z2700,(R Z7765 u98 98),Z2700,Z2700⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u4 Z167 4),(R (R Z4770 u26 26) u90 90),(R u4 Z167 4),(R u4 Z167 4)⟩,⟨(R u4 Z976 4),Z6051,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z2041 38),(R Z7270 u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u63 Z3237 63)⟩,⟨⟨Z394,(R Z5014 u100 100),Z394,Z394⟩,⟨Z1119,Z6503,Z1119,Z1119⟩,⟨(R u108 Z2272 108),(R Z7486 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3582⟩,⟨⟨(R u4 Z579 4),(R Z5271 u100 100),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1428,(R (R Z6949 u88 88) u98 98),Z1428,Z1428⟩,⟨(R u113 Z2532 113),(R Z7651 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3793⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R Z7134 u98 98),Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z7802,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4400 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1923,(R Z7174 u88 88),Z1923,Z1923⟩,⟨(R u49 Z2929 49),Z7850,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z261,(R (R (R Z4823 u26 26) u90 90) u120 120),Z261,Z261⟩,⟨(R (R Z1019 u68 68) u88 88),Z6143,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2108,(R (R Z7318 u88 88) u118 118),Z2108,Z2108⟩,Z3417⟩,⟨⟨Z459,(R (R (R Z5105 u26 26) u90 90) u100 100),Z459,Z459⟩,⟨Z1192,Z6603,Z1192,Z1192⟩,⟨(R u38 Z2350 38),(R (R Z7524 u88 88) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3647⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z6990 u118 118),Z1510,Z1510⟩,⟨(R (R Z2593 u98 98) u118 118),Z7708,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4498 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),(R (R Z5779 u100 100) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1941 38),(R Z7208 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R (R Z3015 u90 90) u124 124)⟩,⟨⟨(R Z299 u102 102),(R Z4918 u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1070,Z6251,Z1070,Z1070⟩,⟨Z2143,Z7396,Z2143,Z2143⟩,Z3491⟩,⟨⟨Z500,(R (R Z5187 u112 112) u120 120),Z500,Z500⟩,⟨(R Z1283 u90 90),(R Z6695 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2368 38),(R (R Z7550 u88 88) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3701⟩,⟨⟨Z694,(R (R Z5414 u112 112) u126 126),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7032 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R Z7745 u98 98),Z2665,Z2665⟩,Z3886⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4712 u112 112) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z950,(R (R Z5850 u120 120) u124 124),Z950,Z950⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7249 u98 98),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z344 79),(R Z4965 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1088,(R Z6399 u88 88),Z1088,Z1088⟩,⟨(R u108 Z2178 108),Z7441,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3542⟩,⟨⟨(R u79 Z543 79),(R (R Z5227 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z6916,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7595 u98 98) u118 118),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3758⟩,⟨⟨Z716,(R (R Z5516 u26 26) u90 90),Z716,Z716⟩,⟨Z1783,(R (R Z7093 u88 88) u118 118),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z7769,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4199 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4781 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u4 Z980 4),Z6067,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z2045 38),(R Z7288 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z5033 u120 120),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6535 u98 98),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R Z7497 u88 88),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,Z3593⟩,⟨⟨(R u108 Z595 108),Z5285,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,(R Z6956 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z7671 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3817⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1831 4),(R Z7143 u118 118),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2829,Z7814,Z2829,Z2829⟩,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4314 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5565 u26 26) u90 90) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z7155,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,Z7820,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),(R Z4798 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z985,Z6087,Z985,Z985⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z7296,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,Z3324⟩,⟨⟨(R u1 Z426 1),(R (R Z5055 u120 120) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1154,(R Z6555 u98 98),Z1154,Z1154⟩,⟨Z2319,(R Z7508 u88 88),Z2319,Z2319⟩,Z3613⟩,⟨⟨(R Z612 u68 68),(R (R Z5307 u112 112) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1478,Z6973,Z1478,Z1478⟩,⟨(R u49 Z2544 49),(R Z7685 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5614 u100 100) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z7190,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z276,(R Z4879 u112 112),Z276,Z276⟩,⟨Z1025,(R Z6195 u98 98),Z1025,Z1025⟩,⟨Z2121,Z7346,Z2121,Z2121⟩,Z3437⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5112 u26 26) u90 90) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1203 u32 32),Z6627,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u38 Z2357 38),(R (R Z7530 u88 88) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3661⟩,⟨⟨(R u79 Z658 79),(R (R Z5378 u100 100) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1529 96),(R (R Z6999 u98 98) u118 118),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2610 49),(R Z7716 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4572 u100 100),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z912 u90 90),(R Z5819 u112 112),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1948 38),Z7227,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z309 15),(R Z4934 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1076,(R Z6311 u98 98),Z1076,Z1076⟩,⟨Z2154,(R Z7403 u88 88),Z2154,Z2154⟩,Z3500⟩,⟨⟨(R Z509 u90 90),(R Z5204 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1343,Z6890,Z1343,Z1343⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z7556 u88 88),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,Z3716⟩,⟨⟨Z704,(R (R (R Z5421 u26 26) u90 90) u100 100),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2671,(R (R Z7752 u98 98) u118 118),Z2671,Z2671⟩,(R (R Z3996 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4737 u26 26) u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z964,(R (R Z5865 u112 112) u126 126),Z964,Z964⟩,⟨(R u38 Z2032 38),(R Z7256 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3195⟩,⟨⟨(R u4 Z359 4),(R (R Z4973 u26 26) u90 90),(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1093,Z6459,Z1093,Z1093⟩,⟨(R Z2210 u44 44),(R (R Z7451 u98 98) u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3560⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z6930 u118 118),Z1403,Z1403⟩,⟨(R u113 Z2525 113),Z7629,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3763⟩,⟨⟨Z722,(R (R (R Z5522 u26 26) u90 90) u100 100),Z722,Z722⟩,⟨Z1791,Z7125,Z1791,Z1791⟩,⟨Z2768,Z7791,Z2768,Z2768⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4372 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,Z7160,Z1886,Z1886⟩,⟨(R Z2881 u64 64),(R Z7830 u118 118),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4813 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u4 Z990 4),Z6107,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z7308 u88 88),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),(R Z5070 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6571,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2339,(R (R Z7512 u88 88) u98 98),Z2339,Z2339⟩,Z3635⟩,⟨⟨(R u15 Z621 15),(R Z5326 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6980 u118 118),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u49 Z2548 49),(R Z7690 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5764 u100 100) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1934 38),Z7199,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2977⟩,⟨⟨Z287,(R (R Z4898 u112 112) u120 120),Z287,Z287⟩,⟨Z1051,Z6211,Z1051,Z1051⟩,⟨Z2131,(R Z7358 u98 98),Z2131,Z2131⟩,Z3458⟩,⟨⟨(R Z484 u26 26),(R (R Z5153 u100 100) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1248,(R Z6647 u118 118),Z1248,Z1248⟩,⟨Z2361,(R Z7539 u88 88),Z2361,Z2361⟩,Z3683⟩,⟨⟨Z671,(R Z5393 u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7013,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2645 u119 119) u123 123),(R Z7730 u118 118),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4648 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R (R Z5832 u112 112) u120 120),Z917,Z917⟩,⟨Z2001,(R Z7238 u98 98),Z2001,Z2001⟩,Z3086⟩,⟨⟨(R u79 Z328 79),(R Z4949 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1080,Z6347,Z1080,Z1080⟩,⟨(R u108 Z2163 108),(R (R Z7409 u88 88) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3506⟩,⟨⟨(R u15 Z513 15),(R (R Z5208 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1366,(R Z6899 u118 118),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7564 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3735⟩,⟨⟨Z708,(R (R (R Z5429 u26 26) u90 90) u124 124),Z708,Z708⟩,⟨(R u38 Z1730 38),(R Z7080 u118 118),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7758 u98 98),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 Z164 4),(R (R Z4754 u26 26) u90 90),(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z969,Z6031,Z969,Z969⟩,⟨Z2038,Z7265,Z2038,Z2038⟩,(R Z3200 u64 64)⟩,⟨⟨(R u4 Z372 4),(R (R (R Z4977 u26 26) u90 90) u124 124),(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1107,Z6491,Z1107,Z1107⟩,⟨(R u108 Z2219 108),Z7471,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3578⟩,⟨⟨Z565,(R Z5248 u100 100),Z565,Z565⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6944 u118 118),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2529 113),(R Z7646 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3771⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1814 u100 100),(R Z7130 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2775,Z7799,Z2775,Z2775⟩,(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4392 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z7170 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z7839,Z2912,Z2912⟩⟩,⟨⟨Z247,(R (R Z4819 u26 26) u90 90),Z247,Z247⟩,⟨Z1011,(R Z6131 u98 98),Z1011,Z1011⟩,⟨Z2104,(R Z7313 u88 88),Z2104,Z2104⟩,Z3399⟩,⟨⟨(R u65 Z450 65),(R Z5099 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1186,Z6591,Z1186,Z1186⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7520 u88 88) u118 118),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3642⟩,⟨⟨(R u15 Z633 15),(R (R Z5332 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1500,Z6984,Z1500,Z1500⟩,⟨(R u113 Z2569 113),Z7698,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u26 26),(R (R Z5771 u100 100) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1938 38),(R (R Z7205 u88 88) u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R (R Z3012 u124 124) u126 126)⟩,⟨⟨(R Z296 u102 102),(R (R Z4907 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1058,Z6231,Z1058,Z1058⟩,⟨Z2136,Z7392,Z2136,Z2136⟩,Z3467⟩,⟨⟨Z492,(R Z5174 u112 112),Z492,Z492⟩,⟨Z1273,(R Z6667 u118 118),Z1273,Z1273⟩,⟨(R u38 Z2365 38),(R Z7546 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3691⟩,⟨⟨Z691,(R Z5404 u112 112),Z691,Z691⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z7019,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2658,(R (R Z7739 u98 98) u118 118),Z2658,Z2658⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4708 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,(R Z5843 u112 112),Z941,Z941⟩,⟨Z2010,Z7245,Z2010,Z2010⟩,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u79 Z340 79),Z4959,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1085,(R Z6387 u88 88),Z1085,Z1085⟩,⟨Z2172,(R Z7432 u118 118),Z2172,Z2172⟩,Z3524⟩,⟨⟨(R u15 Z530 15),(R (R Z5222 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1375,Z6906,Z1375,Z1375⟩,⟨(R Z2476 u44 44),(R Z7590 u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3747⟩,⟨⟨Z713,(R (R Z5509 u26 26) u90 90),Z713,Z713⟩,⟨Z1771,(R Z7089 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2701 49),(R (R Z7766 u98 98) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z4192⟩⟩,⟨⟨⟨Z194,(R Z4774 u100 100),Z194,Z194⟩,⟨Z977,Z6055,Z977,Z977⟩,⟨(R u38 Z2042 38),Z7274,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5017 u100 100) u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6507,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R Z7490 u88 88),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,Z3585⟩,⟨⟨(R u4 Z582 4),(R (R Z5273 u100 100) u112 112),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u96 Z1437 96),(R Z6951 u88 88),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u113 Z2533 113),(R Z7658 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3794⟩,⟨⟨(R u15 Z736 15),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u4 Z1822 4),(R (R Z7135 u98 98) u118 118),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u63 Z2820 63),Z7805,(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4252 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4404 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1925 38),Z7176,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),(R Z7851 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1020 u68 68),Z6147,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2109,(R Z7319 u88 88),Z2109,Z2109⟩,Z3418⟩,⟨⟨Z460,(R (R Z5107 u26 26) u90 90),Z460,Z460⟩,⟨Z1194,Z6607,Z1194,Z1194⟩,⟨Z2351,(R (R Z7525 u88 88) u98 98),Z2351,Z2351⟩,Z3649⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,(R Z6993 u98 98),Z1520,Z1520⟩,⟨Z2594,Z7709,Z2594,Z2594⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4500 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z889 u26 26),(R (R (R Z5783 u100 100) u112 112) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1942 38),(R Z7211 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R (R Z3016 u90 90) u126 126)⟩,⟨⟨Z300,(R Z4920 u126 126),Z300,Z300⟩,⟨Z1071,(R Z6255 u98 98),Z1071,Z1071⟩,⟨Z2144,(R Z7399 u88 88),Z2144,Z2144⟩,Z3493⟩,⟨⟨Z503,(R (R Z5188 u112 112) u124 124),Z503,Z503⟩,⟨(R Z1285 u90 90),Z6699,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2371,(R Z7551 u88 88),Z2371,Z2371⟩,Z3703⟩,⟨⟨Z695,(R (R Z5415 u120 120) u124 124),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7034 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R (R Z7746 u98 98) u118 118),Z2666,Z2666⟩,Z3984⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4718 u112 112) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z951,(R Z5853 u112 112),Z951,Z951⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7250 u98 98),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4966 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1089,(R Z6411 u98 98),Z1089,Z1089⟩,⟨Z2181,(R Z7442 u118 118),Z2181,Z2181⟩,Z3545⟩,⟨⟨(R u79 Z544 79),(R (R Z5228 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6918 u88 88),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u49 Z2511 49),Z7601,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3759⟩,⟨⟨Z717,(R (R (R Z5517 u26 26) u90 90) u112 112),Z717,Z717⟩,⟨Z1786,(R Z7094 u88 88),Z1786,Z1786⟩,⟨(R (R (R Z2750 u118 118) u119 119) u125 125),Z7778,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,(R (R Z4200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4783 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z981,Z6071,Z981,Z981⟩,⟨(R u38 Z2046 38),(R Z7290 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3317⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z5047 u112 112),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1129,(R Z6539 u98 98),Z1129,Z1129⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R Z7498 u88 88),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,Z3595⟩,⟨⟨(R u108 Z601 108),(R Z5288 u112 112),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1466,(R (R Z6957 u88 88) u118 118),Z1466,Z1466⟩,⟨(R u113 Z2540 113),Z7677,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3820⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1834 4),Z7144,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2860,(R Z7815 u118 118),Z2860,Z2860⟩,(R Z4298 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25554 ok25554)
