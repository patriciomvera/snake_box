import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s34608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440927) (lf 1062930883167944724) (lf 90117)) (node (lf 1564823) (lf 85768349646872) (lf 846774594265645106) (lf 1564823)) (node (lf 1153027620231151776) (lf 864793389479493690) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 909834889686761540) (lf 942187) (lf 942187))) (node (node (lf 92368641532036) (lf 3457359) (lf 7674755343157132083220) (lf 92368641532036)) (node (lf 12416524425) (lf 1080980466318344216) (lf 8117513256112264724548) (lf 12416524425)) (node (lf 15906611409) (lf 1004417075240370184) (lf 15906611409) (lf 15906611409)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 927831143100301328) (lf 936852081955274788) (lf 7674566190327676371080)) (node (lf 33538930286613) (lf 954855485616848936) (lf 33538930286613) (lf 33538930286613)) (node (lf 133604958691475) (lf 105014500835364) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676543674628493180980) (lf 7305739390291907379208) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946378259) (lf 92368640737296) (lf 6789203553321033809962) (lf 1946378259)) (node (lf 33539064487979) (lf 136353669906516) (lf 33539064487979) (lf 33539064487979)) (node (lf 991317) (lf 990885382885965866) (lf 991317) (lf 991317)) (node (lf 2105595) (lf 846753699786522636) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3162411) (lf 7674611227969055965204) (lf 1335443)) (node (lf 10805813393) (lf 12214255640) (lf 7674692312553558081592) (lf 10805813393)) (node (lf 5839118407) (lf 954876377143345230) (lf 5839118407) (lf 5839118407)) (node (lf 8929278100447367282850) (lf 107764958265412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3490139) (lf 828753594659684388) (lf 1155085)) (node (lf 61026184060967) (lf 95667980976156) (lf 8707800062571324244042) (lf 61026184060967)) (node (lf 44535523139599) (lf 1004400582834143244) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 990902974870536228) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7896161319033439420456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995624981) (lf 108858027065380) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 7453367386077380771848) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 131951059927056) (lf 1062947375842476080) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 837765192095268910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 129755190755376) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067569) (lf 7231952416195958210572) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 1368103) (lf 963865983540641816) (lf 7748542339243313807416) (lf 1368103)) (node (lf 663621) (lf 1117009263874277460) (lf 663621) (lf 663621)) (node (lf 1892519) (lf 1004417079669555274) (lf 1892519) (lf 1892519))) (node (node (lf 5301739535) (lf 3228003) (lf 101158828245028) (lf 5301739535)) (node (lf 62125695688721) (lf 7084387479601361141788) (lf 1062970466124005468) (lf 62125695688721)) (node (lf 8781650092016033906830) (lf 105012756643852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 891787497707962376) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840614172431630340) (lf 95668451147822) (lf 882796790993518630) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 12214255668) (lf 31339772813353) (lf 31339772813353)) (node (lf 117112149942421) (lf 7785406500) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 6272559594774731063308) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 7084369458605781860368) (lf 103361878130736) (lf 103914386186381)) (node (lf 106115557187741) (lf 1116988373153349678) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 990896933328093234) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 7674737324360576057356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7305757411287486660628) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 963870381587218456) (lf 7674737350748855124028) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 860278797419986952) (lf 129207314800843) (lf 129207314800843)) (node (lf 136354878750888) (lf 1004423677142073424) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 44531361882121) (lf 3277173) (lf 945853783786012708) (lf 44531361882121)) (node (lf 837769598262853778) (lf 105564391079976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16174948497) (lf 891817739512496148) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 846751500763267080) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 7674728331454972461094) (lf 12282159239)) (node (lf 66524816023593) (lf 138550948364346) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951382) (lf 105014501474342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653501) (lf 828739301008506892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778273) (lf 9298113855443775946768) (lf 990906273405468720) (lf 778273)) (node (lf 1564847) (lf 981897974504865844) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 882808887433527356) (lf 794719) (lf 794719)) (node (lf 3424531) (lf 945832895347048460) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 6789149498030877360148) (lf 155659)) (node (lf 1318945) (lf 92362466721816) (lf 8707746006181656166450) (lf 1318945)) (node (lf 614467) (lf 927847082797678656) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 936856487451033668) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3260753) (lf 909808496374530068) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1080981565829988376) (lf 7748542346939895201862) (lf 10994736874783047434250)) (node (lf 14832672909) (lf 1062924286098661384) (lf 14832672909) (lf 14832672909)) (node (lf 1639371844329750628) (lf 122610311397468) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 936836693155217544) (lf 1597464) (lf 891820483057057828) (lf 936836693155217544)) (node (lf 64325255864341) (lf 7084369471799921393704) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056162730178) (lf 122606955348004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 8117396129536604045320) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 756683908678221840) (lf 828755797709619242) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794649) (lf 105015306240048) (lf 794649) (lf 794649)) (node (lf 2105535) (lf 936825693676109836) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 846758097833033748) (lf 1409359877)) (node (lf 303139) (lf 14227767320) (lf 7674728341350577111096) (lf 303139)) (node (lf 118211393151111) (lf 8855401038958056620110) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 1004413780866187334) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206980094170578948) (lf 3293533) (lf 909818389160312868) (lf 1206980094170578948)) (node (lf 131403384971407) (lf 113260167282716) (lf 945866980207509578) (lf 131403384971407)) (node (lf 100949364644900102929432590) (lf 882810539720867852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 990906273405468708) (lf 14161240211)) (node (lf 135802102669491) (lf 1080956277062631464) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820741) (lf 122609103093796) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 8707745983091911983112) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 891813885987192880) (lf 51129237020685)) (node (lf 1548349) (lf 1135002771930906670) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 14966226992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 7748461250260765179916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8707664924895688933396) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1135002771930857496) (lf 7748569360841078079544) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1117010363385905238) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3244397) (lf 111055640854564) (lf 11745239183)) (node (lf 62126769446929) (lf 9298023790048298139676) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465169) (lf 81370236092436) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 74774575611912) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 117108525670533) (lf 100066497658934) (lf 1062940778772693030) (lf 117108525670533)) (node (lf 35737953558553) (lf 14227767348) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112082825364) (lf 1004400584578973734) (lf 117112082825364) (lf 117112082825364)) (node (lf 70926889558109) (lf 6936642381429482881036) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386137229) (lf 8855301925681393827856) (lf 1062957271447273520) (lf 103914386137229)) (node (lf 105565801365660) (lf 100062001020980) (lf 105565801365660) (lf 105565801365660)) (node (lf 12839492374438441811996) (lf 105015306780722) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260681) (lf 891789699818504204) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 8117414150532183326740) (lf 22541666230281)) (node (lf 22542605918217) (lf 864793387331960856) (lf 8117504244514963456060) (lf 22542605918217)) (node (lf 14832771275) (lf 1004400582565707784) (lf 14832771275) (lf 14832771275)) (node (lf 7315742795) (lf 114356994695248) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398537) (lf 3449251) (lf 846777889042399268) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 119858042454056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033618214931) (lf 936830092729516052) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 990866690986606600) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910037) (lf 136350381572192) (lf 7674755353052736733222) (lf 1677910037)) (node (lf 94300641436780481642561560) (lf 119859653066816) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 712789) (lf 860285396771553322) (lf 712789) (lf 712789)) (node (lf 1153060609606910140) (lf 936825693676011532) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 778255) (lf 9298140877041540218896) (lf 1062964968028782640) (lf 778255)) (node (lf 70922862534689) (lf 1080980466318344244) (lf 70922862534689) (lf 70922862534689)) (node (lf 1827035) (lf 936852082962071612) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 747678904554389524) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 7453232284685629177876) (lf 1138821)) (node (lf 6509830173) (lf 954855485616750616) (lf 8117477217419641045042) (lf 6509830173)) (node (lf 1663171) (lf 963875879816708160) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3227987) (lf 936830094138802196) (lf 10403029131)) (node (lf 837765199679471754) (lf 1080983764853276696) (lf 936857581929496646) (lf 837765199679471754)) (node (lf 990906280788394124) (lf 122604674252808) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091627) (lf 5460866824533992112136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 102265520603160) (lf 909835981346619428) (lf 3422724115)) (node (lf 64324987297813) (lf 9150404808059149271080) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056095482002) (lf 105015708942372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 100065222246416) (lf 891806192492920874) (lf 14698127515)) (node (lf 138001394393267) (lf 138553095848026) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 107758515421232) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 76973598965772) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 936830091722620948) (lf 2483134469)) (node (lf 1368227) (lf 16107044888) (lf 882806689819557944) (lf 1368227)) (node (lf 1035945575395639430) (lf 1117005965339394126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941733) (lf 990900782491205702) (lf 1941733) (lf 1941733))) (node (node (lf 10537246859) (lf 3408225) (lf 1062940778772611108) (lf 10537246859)) (node (lf 1071961176664260750) (lf 10469769244) (lf 8707809073069113884752) (lf 1071961176664260750)) (node (lf 114912858267791) (lf 909804096918732812) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 7674512142180183867400) (lf 16040943823) (lf 16040943823))) (node (node (lf 29138736029715) (lf 12886237248) (lf 1062964968028782628) (lf 29138736029715)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704818709) (lf 115461539381284) (lf 5704818709) (lf 5704818709)) (node (lf 16980599003) (lf 8707800026287440527368) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 9150368766067990708240) (lf 990893079265738800) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 864786792409727022) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 882803389875388466) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 7231970430594467725324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 100616656707719) (lf 117653515960344) (lf 8707809059874974351416) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 1135039055815114848) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16711999657) (lf 111058459639871) (lf 16711999657) (lf 16711999657))) (node (node (lf 11745222791) (lf 3285391) (lf 129749620228132) (lf 11745222791)) (node (lf 1466419) (lf 963856088607408156) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 105013292957716) (lf 7584096337) (lf 7584096337)) (node (lf 17248952557) (lf 6936723444023752441864) (lf 17248952557) (lf 17248952557))) (node (node (lf 116558232961156) (lf 1080966176089964602) (lf 7231952430489609371686) (lf 116558232961156)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986667603) (lf 1004410480183771174) (lf 7986667603) (lf 7986667603)) (node (lf 68727329235005) (lf 7674512144379207122956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6936696433977169445004) (lf 8043708236831480463376) (lf 990900775847247920) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 1135009369000722484) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980353243) (lf 882806688410271800) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 8707773006888699510796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3342663) (lf 7748515297854340235284) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 1080969471201902616) (lf 990895279899902012) (lf 31339370061861)) (node (lf 15906463941) (lf 882780300131205128) (lf 15906463941) (lf 15906463941)) (node (lf 16040960235) (lf 1004423677276291154) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3416479) (lf 936849882931986468) (lf 79724190736521)) (node (lf 64325255864371) (lf 138549740404776) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438002440724053245970) (lf 990873288258060308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 6936777487219280986120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677893641) (lf 79168327057424) (lf 936839989743452198) (lf 1677893641)) (node (lf 136902151184553) (lf 138551351017536) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967255) (lf 882810541734133802) (lf 8120967255) (lf 8120967255)) (node (lf 1153060608667254972) (lf 76973598867468) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1319055) (lf 9150666003643397701648) (lf 129750157590576) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 136347495694388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510321697) (lf 1004423675799896124) (lf 6510321697) (lf 6510321697)) (node (lf 3473689) (lf 828743699055018004) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 747678909788897300) (lf 1204359)) (node (lf 4362346513) (lf 1116985074618007576) (lf 8707854092572713254962) (lf 4362346513)) (node (lf 15369674949) (lf 1116998268757999680) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3211609) (lf 8707854076080038838292) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 138546787385368) (lf 8707854103567829532742) (lf 8633913991695749628042)) (node (lf 1062970472298741900) (lf 122604942032908) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175177957) (lf 6789032397843495747592) (lf 16175177957) (lf 16175177957))) (node (node (lf 82814444134824463330082835) (lf 10939531288) (lf 1062958370958917668) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 8855301938875533361192) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433491) (lf 107758515421220) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 8117414143935113560072) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 116557896908816) (lf 882803388063301680) (lf 14698111115)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 114362027737136) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 8117369110137863028748) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 81371645476884) (lf 4630814725)) (node (lf 10773348927599102173218) (lf 819750793317302296) (lf 8117459206319666413624) (lf 10773348927599102173218)) (node (lf 4765294601) (lf 963886874932985940) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 108864469893190) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3514795) (lf 936842186350477348) (lf 10537246853)) (node (lf 26941189333009) (lf 837755296490618908) (lf 1062963869054238800) (lf 26941189333009)) (node (lf 8781650092566125297862) (lf 1004418175020449804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 801715503818375176) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801155093) (lf 1335392) (lf 129750157590564) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 11677728814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045589) (lf 122610311200804) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 990866692597579784) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 954842291477315600) (lf 891816085010481200) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 954858784957300782) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 936853737799548978) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 846753703544717324) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8117396136133673811988) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 136347495333912) (lf 1062950674914705464) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 860268901815189512) (lf 13893197963) (lf 13893197963)) (node (lf 16712081577) (lf 945870276460675135) (lf 16712081577) (lf 16712081577))) (node (node (lf 1187857) (lf 3506545) (lf 882803388063301668) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 95668786282536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396716473473078771728) (lf 1004406080929234964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 981897979403911246) (lf 8117396146029278461990) (lf 5838659603)) (node (lf 31339638497305) (lf 136351656640566) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 1004418176765280294) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180253) (lf 666609718449569804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414155484147122316) (lf 7896161305839299887120) (lf 990902974870536240) (lf 8117414155484147122316)) (node (lf 516151) (lf 105559559241780) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 945860937456959544) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 8707800028486463782924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3260747) (lf 7674737328758622568468) (lf 79174032212100)) (node (lf 10920724719606218145800) (lf 113256140750872) (lf 7748569367438147846212) (lf 10920724719606218145800)) (node (lf 15906463885) (lf 1004411577682149384) (lf 15906463885) (lf 15906463885)) (node (lf 16040943819) (lf 115461539659858) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3408255) (lf 101162854842404) (lf 114908697043081)) (node (lf 29140480991253) (lf 8855220874082240544808) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605092925651) (lf 1062972117538930708) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 8707664918298619166728) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825475609) (lf 79171279847440) (lf 828755793683021866) (lf 3825475609)) (node (lf 136351858475176) (lf 117661971955796) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120885273) (lf 909832139498405930) (lf 8120885273) (lf 8120885273)) (node (lf 1007735) (lf 8117315066942334484492) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 837755296490422296) (lf 828760195756130354) (lf 1269903)) (node (lf 141300197728417) (lf 8855301946572114755638) (lf 141300197728417) (lf 141300197728417)) (node (lf 942181) (lf 891820491177246788) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 909808493555646484) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 81371645378580) (lf 155653)) (node (lf 1564815) (lf 1080949679992307736) (lf 7305793456577180106802) (lf 1564815)) (node (lf 1153027620231119008) (lf 9298023806540972556346) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 909834883244310596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3490127) (lf 7748542319452104507412) (lf 1138699)) (node (lf 101166412513416) (lf 1135023662652096536) (lf 945863681672626244) (lf 101166412513416)) (node (lf 14832771213) (lf 990896930509520904) (lf 14832771213) (lf 14832771213)) (node (lf 9224444023324234301610) (lf 1062972122370768988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 89619862126608) (lf 990895278289027108) (lf 936828446616682632)) (node (lf 64325524332597) (lf 92365419610152) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 91265840758820) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 7453313342881852227592) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946378251) (lf 6420223621556246741008) (lf 7674647268860702900266) (lf 1946378251)) (node (lf 32439015923739) (lf 138552693194836) (lf 32439015923739) (lf 32439015923739)) (node (lf 696345) (lf 1004423674591936554) (lf 696345) (lf 696345)) (node (lf 2105591) (lf 882782497342357516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 765693308298412052) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 12482723864) (lf 846777892800528440) (lf 12953329821)) (node (lf 47834057990151) (lf 8855392031758801862734) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 107759924928580) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 846767993437601828) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 10469408796) (lf 936859780952752202) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 860290892316508172) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 630578722407284744) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 11274838056) (lf 1062960569982205988) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 954855486422417448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 122608834625572) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477880) (lf 7674728314962298044424) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129237069837) (lf 136349106503696) (lf 97864319909936) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 864786790262145070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 129757338239024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 7305739392490930634764) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 7453286327881157722132) (lf 13221601413)) (node (lf 30239724216359) (lf 95663954444312) (lf 8117477220718175928376) (lf 30239724216359)) (node (lf 5436383241) (lf 981902372954128470) (lf 5436383241) (lf 5436383241)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3260771) (lf 103358119936036) (lf 5301985295)) (node (lf 35737416572945) (lf 837755299040804892) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 76973599350796) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242064) (lf 936823494652755976) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 83418980840616371454885892) (lf 10939531316) (lf 891803990382477350) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 12482723892) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 14966226980) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084845) (lf 666609713886167052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88521223348365) (lf 8855256889685120040976) (lf 891820483057057840) (lf 88521223348365)) (node (lf 139101174472891) (lf 9150666020136072118318) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441861204) (lf 990889780932476978) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3318163) (lf 7748524300655548481548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7453331363877431509012) (lf 13356032135)) (node (lf 1384489) (lf 100062001020952) (lf 7674755365147364638780) (lf 1384489)) (node (lf 129206509461643) (lf 1004393985495842824) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355549855912) (lf 1062963868517261392) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 26940249612301) (lf 3309941) (lf 990889780730806308) (lf 26940249612301)) (node (lf 1089973376620322978) (lf 113260972589096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131955422773392) (lf 1004411578487455764) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 882780298319101960) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 117658683703382) (lf 882796794214907942) (lf 14429642887)) (node (lf 66524816023577) (lf 113262583201856) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568553853078) (lf 91267250511910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 846753699786424332) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 963849491537641488) (lf 1062963868517138480) (lf 221207)) (node (lf 1581121) (lf 113256140750900) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 1004410481660166204) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 8707854071681992327180) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 6936723450620822208532) (lf 286739)) (node (lf 2214830105) (lf 819747494782369816) (lf 882803391284674610) (lf 2214830105)) (node (lf 680003) (lf 8855365002464456196160) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 936856481008582724) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3293521) (lf 7748569341049868779540) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 1117010363385823256) (lf 909835984165224518) (lf 10994736881380117200906)) (node (lf 15906414733) (lf 1062972116733624328) (lf 15906414733) (lf 15906414733)) (node (lf 1639378441600868458) (lf 129755190820972) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1204243) (lf 95668450738200) (lf 936856480001851428) (lf 1204243)) (node (lf 33538661720085) (lf 7600878305864728363048) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 12818186276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 8707691939896383438856) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 8855193839290336739344) (lf 7453367404769078444074) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967193) (lf 105015708942384) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 945832893065068556) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 882786895388868628) (lf 2483101701)) (node (lf 319523) (lf 14362001432) (lf 7748515317645549535288) (lf 319523)) (node (lf 1035945575865442498) (lf 981897974907617358) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 936857586962661446) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206980094371930116) (lf 3342685) (lf 936839987327189028) (lf 1206980094371930116)) (node (lf 131403384938639) (lf 116558702215196) (lf 990902976481296458) (lf 131403384938639)) (node (lf 114912858300615) (lf 882782499154460684) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 6789068426640514777096) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 92369916264488) (lf 1062963868517138468) (lf 14161436819)) (node (lf 101717107859607) (lf 1134999473396383784) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852499029) (lf 114362027737124) (lf 7852499029) (lf 7852499029)) (node (lf 8255135803) (lf 882780301540491272) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 7084333429808762830864) (lf 909828284765110320) (lf 51131384569877)) (node (lf 35738222026805) (lf 7084369475098456277038) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 860288695843356722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 8117396131735627300876) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 801722105317441556) (lf 2617319431)) (node (lf 100617059377319) (lf 100059182432280) (lf 8117504242315940200504) (lf 100617059377319)) (node (lf 12175328519692063694914) (lf 1135024762163822678) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 3260781) (lf 114354578391076) (lf 13892722831)) (node (lf 11215908654132681310224) (lf 8043708243428550230044) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 62128917192783) (lf 122605478903828) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132188794928) (lf 747672308155727880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85771907383428) (lf 1116992774085738550) (lf 91267250126886) (lf 85771907383428)) (node (lf 66524816023607) (lf 786484) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 860288695038050342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926889558077) (lf 7231790286609372577804) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506572181645) (lf 9150449830861283524624) (lf 107759924707376) (lf 121506572181645)) (node (lf 138551351550138) (lf 1080963973643681844) (lf 138551351550138) (lf 138551351550138)) (node (lf 14832853205) (lf 122607492825138) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 7674755338759085572108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 8707709960891962720276) (lf 1677860873)) (node (lf 31339370061863) (lf 963875879145439256) (lf 8707800054874742849596) (lf 31339370061863)) (node (lf 15906513099) (lf 860288693024784392) (lf 15906513099) (lf 15906513099)) (node (lf 7315742763) (lf 122609506091088) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907356971112272592904) (lf 3187075) (lf 882806686598234148) (lf 82209907356971112272592904)) (node (lf 33538930286643) (lf 11275075624) (lf 33538930286643) (lf 33538930286643)) (node (lf 63227757748243) (lf 1004417076045676564) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 1062924286098276360) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 136352529055840) (lf 909818391979180070) (lf 31337759301641)) (node (lf 106115288719529) (lf 12885688384) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120885333) (lf 1004400584847409194) (lf 8120885333) (lf 8120885333)) (node (lf 1153060609606779068) (lf 945832893064970252) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614215221262) (lf 1080943082923098128) (lf 115456506216496) (lf 86441664369572614215221262)) (node (lf 96716463925156082222497824) (lf 117654187327540) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827031) (lf 1004417078730031164) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 765693303332306964) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 7674593213570546450452) (lf 1204357)) (node (lf 2214797329) (lf 963862685005709336) (lf 909824989048946738) (lf 2214797329)) (node (lf 1728707) (lf 9150548936441364922432) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3277139) (lf 8117513229723985657876) (lf 11476770955)) (node (lf 1053944579064422562) (lf 1135026961187029016) (lf 8117513257211776352326) (lf 1053944579064422562)) (node (lf 1062963874826322060) (lf 860268902083624972) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177963) (lf 630578717038575624) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 105564055535640) (lf 936857579513495588) (lf 5570207763)) (node (lf 1499191) (lf 7600923341861002149928) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 105015977410596) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 7453331357280361742344) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 102264245534736) (lf 936842188766707754) (lf 12550627475)) (node (lf 103916399583387) (lf 16107044960) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 108864469516336) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 6936777489418304241676) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 945837291111579668) (lf 4630618117)) (node (lf 1400995) (lf 16643981336) (lf 7453376419664914595896) (lf 1400995)) (node (lf 8486466157489704943750) (lf 1135020364117311566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 1004423676470984774) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720901) (lf 3440993) (lf 91267250044964) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 945870278742392912) (lf 1071961176664227982)) (node (lf 131405666967695) (lf 936825694683004940) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 666607519426314248) (lf 16040943791) (lf 16040943791))) (node (node (lf 46730922074131) (lf 13825761358) (lf 115456506216484) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433429) (lf 122609640030244) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 936823497069035528) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 819734300642934800) (lf 1062950674377408560) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 8855301942174068244526) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 1004410480989077554) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 7674692288364302270476) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597689991) (lf 3326269) (lf 7453313349478921994260) (lf 9597689991)) (node (lf 127005875314855) (lf 119852807651352) (lf 945857084602859576) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 107764958093380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081637) (lf 111063493148746) (lf 16712081637) (lf 16712081637))) (node (node (lf 13892706439) (lf 3375473) (lf 7785021476) (lf 13892706439)) (node (lf 32439284441139) (lf 981870487116922908) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223377) (lf 860285395295158292) (lf 6510223377) (lf 6510223377)) (node (lf 16175177937) (lf 7231871349203642138632) (lf 16175177937) (lf 16175177937))) (node (node (lf 954848892909928580) (lf 1116994973108994106) (lf 7305739406784581795878) (lf 954848892909928580)) (node (lf 35737953542185) (lf 113261912113206) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839151127) (lf 1004411579695415334) (lf 5839151127) (lf 5839151127)) (node (lf 68726792364093) (lf 7748299120674179547148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 927820694518611984) (lf 1062958370958917680) (lf 8117288054694580748428)) (node (lf 138551351550108) (lf 927847081589604404) (lf 138551351550108) (lf 138551351550108)) (node (lf 14832853149) (lf 891817741928415288) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 909804098328018956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 8117450179329202356244) (lf 92918464454791)) (node (lf 26940786647049) (lf 1116998268757737496) (lf 7674737355146901635140) (lf 26940786647049)) (node (lf 13624713357) (lf 1004410478170505224) (lf 13624713357) (lf 13624713357)) (node (lf 16846266603) (lf 1062964968028782655) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 3506557) (lf 945857082320945188) (lf 114908697059469)) (node (lf 33538661834789) (lf 783718697629237288) (lf 33538661834789) (lf 33538661834789)) (node (lf 102158438020455122562727954) (lf 1004423673115541524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 7231925392399170682888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3825410069) (lf 819734300642705424) (lf 8707809049979369701414) (lf 3825410069)) (node (lf 105565532897448) (lf 119860592590926) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510272537) (lf 882798991828877354) (lf 6510272537) (lf 6510272537)) (node (lf 1056887) (lf 747674507178983436) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 9298239956233342550032) (lf 6936804531906789441586) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 138546787385396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471084095471648) (lf 1062954528037240892) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 846758097832935444) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 6789167512429386874900) (lf 1335431)) (node (lf 6509830161) (lf 1134999473395925016) (lf 990889782341763122) (lf 6509830161)) (node (lf 14295801989) (lf 1135012667535917120) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 1062957277017636932) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3359067) (lf 990873289667346452) (lf 11476885643)) (node (lf 1433647) (lf 1117024657037197336) (lf 990900777458040902) (lf 1433647)) (node (lf 1695823) (lf 765688908842614796) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 6936606350433440595976) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 13087014936) (lf 108859436351524) (lf 10134659219)) (node (lf 30239992635415) (lf 9150449844055423057960) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 122608700391460) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 117657408552976) (lf 891810587452260400) (lf 14698373275)) (node (lf 138001260109979) (lf 138554572243056) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 115461539381296) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 8707664920497642422284) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 6789203541226405904404) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 864786790262095896) (lf 8707755016679445807160) (lf 10773348921001831055364)) (node (lf 663623) (lf 8855401042256591503444) (lf 663623) (lf 663623)) (node (lf 1958119) (lf 108859436556358) (lf 1958119) (lf 1958119))) (node (node (lf 702640716170477700) (lf 3539297) (lf 1062942977795899428) (lf 702640716170477700)) (node (lf 62125695688745) (lf 864776894657495068) (lf 8707854110164899299410) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 990868890211549196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 828737101985251336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 1597536) (lf 7674611237864660615206) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 129749620613156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 1062924286635638792) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 79171280076816) (lf 936852081955274800) (lf 86322065875085)) (node (lf 68723839311901) (lf 963865984212058158) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 936846585403932722) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8707691946493453205524) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 138546787024920) (lf 7305793462074738245692) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 105012487553032) (lf 15772377291) (lf 15772377291)) (node (lf 136355549855972) (lf 945870277333106768) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 26939175854093) (lf 3539313) (lf 891810587452260388) (lf 26939175854093)) (node (lf 102816619585683) (lf 11274715176) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948559) (lf 882810540257738772) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 6789167505832317108232) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838921751) (lf 113260637192270) (lf 8707691956389057855526) (lf 5838921751)) (node (lf 66524279119913) (lf 105565599039546) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 1004423674323501094) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180221) (lf 747674506507878412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615890572) (lf 8043735258429244735504) (lf 1062960569982206000) (lf 8117414157133615890572)) (node (lf 1581247) (lf 1080969471201902644) (lf 1581247) (lf 1581247)) (node (lf 139103053717661) (lf 105015709433912) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490065) (lf 936825696092291084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 8117459186528457113620) (lf 756683911430455428)) (node (lf 101716168335497) (lf 963886874261880856) (lf 8117504248913009967172) (lf 101716168335497)) (node (lf 14832771269) (lf 909832137216704520) (lf 14832771269) (lf 14832771269)) (node (lf 16040943787) (lf 115456506323026) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817677) (lf 3506559) (lf 882808885621522468) (lf 114909770817677)) (node (lf 64324987412517) (lf 819747494782468136) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211795902611) (lf 105013293514772) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389300) (lf 801715508247674888) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825410057) (lf 1080943082922508304) (lf 882798990016774186) (lf 3825410057)) (node (lf 1116998273120780456) (lf 119860995244116) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794709) (lf 909820589593149482) (lf 794709) (lf 794709)) (node (lf 1007711) (lf 8707610877302113878028) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 864776894657298456) (lf 7231970451485188653106) (lf 1564827)) (node (lf 869299194305118368) (lf 9150449851752004452406) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 827459) (lf 891820484734795844) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 936830091722522644) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 6272640663966070390804) (lf 286725)) (node (lf 1826959) (lf 1134992876326060056) (lf 7674728338052042227762) (lf 1826959)) (node (lf 565315) (lf 927843784262795322) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3539279) (lf 8117477200926966628372) (lf 1006739467)) (node (lf 1400875) (lf 981902372551442456) (lf 990899677946413124) (lf 1400875)) (node (lf 15906513037) (lf 1004423672310235144) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 120959097798748) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 1080953530431176720) (lf 1062952873400696868) (lf 936836693155233932)) (node (lf 31339638464533) (lf 1080956277062271016) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 122606686879780) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 756683905725431824) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 67623924949035) (lf 119861129461846) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120868889) (lf 1062954526829281322) (lf 8120868889) (lf 8120868889)) (node (lf 2105583) (lf 891789696731316236) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3309867) (lf 801722100888240148) (lf 1089541)) (node (lf 12953329809) (lf 12885426200) (lf 7305793459875714990136) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 9298113889528636407886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 122608700784708) (lf 7852630117) (lf 7852630117))) (node (node (lf 1206973497100812292) (lf 3244381) (lf 882796790993436708) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 102265050841116) (lf 8117513259410799607882) (lf 96218744414351)) (node (lf 43435743043599) (lf 1004406080392364044) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 666607514057605128) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 92369915904040) (lf 111058459639844) (lf 14161207443)) (node (lf 101717107957927) (lf 963862685677174824) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 111063492804644) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 7748515291257270468616) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 138548129792016) (lf 846777889042399280) (lf 51129505521677)) (node (lf 9224227824150619963546) (lf 954858784151732270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 12818743344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 7453313345080875483148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 7674647256766074994708) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 1080959575597105176) (lf 8707773031077955321912) (lf 88859811120685952419553314)) (node (lf 565257) (lf 9298140915524447191126) (lf 565257) (lf 565257)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3309923) (lf 107756703318052) (lf 9731956875)) (node (lf 62126769446953) (lf 9297996768450533867548) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223439) (lf 122604942688268) (lf 6510223439) (lf 6510223439)) (node (lf 13577312605488510795824) (lf 990866690986508296) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840616371656237060) (lf 864791194952532022) (lf 936839987327270950) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 12885426228) (lf 66524279136309) (lf 66524279136309)) (node (lf 120960574963908) (lf 105014500917286) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727732084829) (lf 6567707499954620760076) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914654638229) (lf 9150404794865009737744) (lf 936856480001851440) (lf 103914654638229)) (node (lf 139100906021021) (lf 864791188308672564) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839366271999406669852) (lf 1004423675128807474) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3350935) (lf 8117459182130410602508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7674692292762348781588) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 1080963973643681816) (lf 8117477222917199183932) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 105012487651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549839528) (lf 1062972121565462608) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 44533509398541) (lf 3342709) (lf 1062947375842476068) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 116559507521576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728595) (lf 909808494965243924) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 891787497708060680) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 117660831187030) (lf 7674737338654227218470) (lf 14429905047)) (node (lf 66524279021593) (lf 116561118134336) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798001593970114710) (lf 122606687518758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 891789696731217932) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 9150548910053085855760) (lf 114356994572336) (lf 221199)) (node (lf 35738222010417) (lf 1080977167783411764) (lf 35738222010417) (lf 35738222010417)) (node (lf 778327) (lf 1004411581171810364) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 990868891620835340) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 864783491727163416) (lf 7674737345251296985138) (lf 2214830097)) (node (lf 1614019) (lf 7896161332227578953792) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1004417079266902084) (lf 1876131) (lf 1876131))) (node (node (lf 5033517067) (lf 3162451) (lf 8117504222524730900500) (lf 5033517067)) (node (lf 102816082649227) (lf 1135024762163740696) (lf 7748569368537659473990) (lf 102816082649227)) (node (lf 15906611341) (lf 105012488208392) (lf 15906611341) (lf 15906611341)) (node (lf 1639378441399517284) (lf 129750157590623) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1543675923) (lf 10939170840) (lf 1062957271447273508) (lf 1543675923)) (node (lf 64325524299813) (lf 7822239234749645635624) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929188018558074372242) (lf 105015306240036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 828737106011947016) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 95667175669776) (lf 7674728333653995716650) (lf 10537361547)) (node (lf 103916399648939) (lf 14630518874) (lf 103916399648939) (lf 103916399648939)) (node (lf 991257) (lf 105015977410608) (lf 991257) (lf 991257)) (node (lf 2056431) (lf 990868890009862156) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 891794094777827348) (lf 4630585349)) (node (lf 352291) (lf 14630469656) (lf 8117450199120411656248) (lf 352291)) (node (lf 963883583311200390) (lf 9298140911126400680014) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 1004417079401119814) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 3318163) (lf 945847186716147748) (lf 86321394720907)) (node (lf 855780147877691534) (lf 117658213859356) (lf 1062960570519355466) (lf 855780147877691534)) (node (lf 131405666967755) (lf 891817738975625228) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 6936642379230459625480) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1335348) (lf 114356994572324) (lf 1220629)) (node (lf 135802102669479) (lf 11677368366) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820693) (lf 114355585286180) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 7674737322161552801800) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 783705506442493968) (lf 936849882931986480) (lf 51131384569869)) (node (lf 35738222026781) (lf 8855256906177794457646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1004406082942500914) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 8707691942095406694412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 6936804515414115024916) (lf 4764852231)) (node (lf 96218610196615) (lf 105557411659800) (lf 8707800052675719594040) (lf 96218610196615)) (node (lf 12175256455500754599946) (lf 1080983764853325914) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712081639) (lf 1062960569982378058) (lf 16712081639) (lf 16712081639))) (node (node (lf 11745222795) (lf 3309933) (lf 115454224236580) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 927827291588378652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412305) (lf 860278798225293332) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194349) (lf 6567788562548890320904) (lf 16175194349) (lf 16175194349))) (node (node (lf 954848892909928580) (lf 927843788759089210) (lf 6789203551122010554406) (lf 954848892909928580)) (node (lf 31339772715033) (lf 16107044916) (lf 31339772715033) (lf 31339772715033)) (node (lf 120960574849172) (lf 882810541465698342) (lf 120960574849172) (lf 120960574849172)) (node (lf 68727329366109) (lf 7305577262904345001996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 7822347307946563190800) (lf 936857579513495600) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 1116992771199516724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766869) (lf 860290895269298232) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178765) (lf 7748542315054057996300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751602697) (lf 3342661) (lf 846758101591228436) (lf 2751602697)) (node (lf 26940786663433) (lf 981890277923356696) (lf 936852084371357756) (lf 26940786663433)) (node (lf 14027415693) (lf 1004406080123928584) (lf 14027415693) (lf 14027415693)) (node (lf 8255266891) (lf 990907379560972370) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 891813885987192868) (lf 82209907429036952849072140)) (node (lf 31339638579237) (lf 131952670539816) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222141603906) (lf 945860935041040404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1126035163082014898) (lf 74774575710216) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1677910025) (lf 9663873040) (lf 7748569350945473429542) (lf 1677910025)) (node (lf 136902151184567) (lf 131954281152576) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839167513) (lf 860288695306485802) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513899808129212) (lf 990868890009763852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 1116971880478933008) (lf 1062970465587003440) (lf 1319067)) (node (lf 96718788228421268288241712) (lf 119853210615860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827023) (lf 1004418178241675324) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 81367081975828) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8117315071340380995604) (lf 1335429)) (node (lf 4362346521) (lf 92365419511832) (lf 7748569357542543196210) (lf 4362346521)) (node (lf 1613893) (lf 981890278326222912) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 990899682979577924) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3293523) (lf 8707809040083765051412) (lf 13624254603)) (node (lf 1053937981793255562) (lf 131948912312344) (lf 8707809067571555745862) (lf 1053937981793255562)) (node (lf 1062970472298791052) (lf 105012755988492) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484331) (lf 630578717843881992) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570256915) (lf 117658683621400) (lf 945864778902454308) (lf 5570256915)) (node (lf 31339772796967) (lf 7822284270745919422504) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820755) (lf 122608163455012) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 7674692286165279014920) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 105562780467216) (lf 828760191729549360) (lf 14698111123)) (node (lf 138001394393259) (lf 16643981408) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 122608834625584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 7231925394598193938444) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 990873288056373268) (lf 2483200005)) (node (lf 1466531) (lf 16912449560) (lf 7674737348549831868472) (lf 1466531)) (node (lf 5436399685) (lf 9298239990318203011150) (lf 5436399685) (lf 5436399685)) (node (lf 15906676933) (lf 1062958370959122502) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 3473761) (lf 828755793682972708) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 138548935098396) (lf 8707854109065387671632) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 1004417075508805644) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 747672307484622856) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 14362632278) (lf 1062970465587003428) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 120959097602084) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 945830696323792904) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 864770297587728400) (lf 101162854842416) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 1004411580500721714) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018097) (lf 7748479264659274694668) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 7674674278363839266836) (lf 10134560903)) (node (lf 100617059360903) (lf 6442876952) (lf 8707854095871248138296) (lf 100617059360903)) (node (lf 14698537163) (lf 122610311200831) (lf 14698537163) (lf 14698537163)) (node (lf 16175112361) (lf 111058459811914) (lf 16175112361) (lf 16175112361))) (node (node (lf 13892968591) (lf 3457393) (lf 828760191729549348) (lf 13892968591)) (node (lf 32439150206995) (lf 1080949679992864796) (lf 32439150206995) (lf 32439150206995)) (node (lf 7583965201) (lf 1004400583371014164) (lf 7583965201) (lf 7583965201)) (node (lf 17248952529) (lf 7674593206973476683784) (lf 17248952529) (lf 17248952529))) (node (node (lf 116558702747780) (lf 105564055797824) (lf 7453313359374526644262) (lf 116558702747780)) (node (lf 35737953542169) (lf 12214599734) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003847) (lf 1004417077253636134) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 8117234002149041668108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 8855364976076177129488) (lf 108859436351536) (lf 8117414157133615939732)) (node (lf 532543) (lf 954868679756480564) (lf 532543) (lf 532543)) (node (lf 139103053766813) (lf 909832140437930040) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 7748569336651822268428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 882786898610257940) (lf 92918464454789)) (node (lf 31338833158153) (lf 1135012667535654936) (lf 891820486144081988) (lf 31338833158153)) (node (lf 15906611403) (lf 891817738707189768) (lf 15906611403) (lf 15906611403)) (node (lf 15906726091) (lf 1062964968028889170) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3539325) (lf 990893079265738788) (lf 114908697059465)) (node (lf 33538661834773) (lf 7084333443002902364200) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020456222074355730) (lf 1062930883168165908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305913909) (lf 7674647250169005228040) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31338296188937) (lf 864770297587499024) (lf 8707854085975643488294) (lf 31338296188937)) (node (lf 1116998273120780456) (lf 13825212494) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991319) (lf 1004410480452206634) (lf 991319) (lf 991319)) (node (lf 1056879) (lf 6789149493632830849036) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 10469212184) (lf 7231952437086679138354) (lf 1826977)) (node (lf 106115557171361) (lf 7822284278442500816950) (lf 106115557171361) (lf 106115557171361)) (node (lf 843877) (lf 105015977869372) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 882786895388770324) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 6936741465019331723284) (lf 1204363)) (node (lf 6510092321) (lf 11677319192) (lf 1062947376379822130) (lf 6510092321)) (node (lf 1026937276495052932) (lf 9150666030031676768320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3391835) (lf 1062930883705405460) (lf 13624500363)) (node (lf 26941189349415) (lf 1135039055815114776) (lf 1062958371496099910) (lf 26941189349415)) (node (lf 44535523139655) (lf 105012756086796) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 7231754255613330292744) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 136350381572120) (lf 936859778536783908) (lf 10403094675)) (node (lf 65424633258023) (lf 927833888658145320) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 108856349286436) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131065) (lf 846751504521461768) (lf 8121131065) (lf 8121131065))) (node (node (lf 8043618171440365453450) (lf 119856431841296) (lf 936846584397054000) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 138555109113976) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 120959097602096) (lf 138003542139083) (lf 138003542139083)) (node (lf 1827007) (lf 801717707270930444) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 6936777493816350752788) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 927837185984806936) (lf 891813889074315320) (lf 88255274414891845003001860)) (node (lf 5436399625) (lf 9298122900026426048596) (lf 5436399625) (lf 5436399625)) (node (lf 2023655) (lf 122608835002438) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 3162467) (lf 93466273333284) (lf 1171471)) (node (lf 35737416622097) (lf 85768349843484) (lf 990907374527807570) (lf 35737416622097)) (node (lf 8781650092566125297806) (lf 1004423672578670604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 846751500763168776) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 16107462768) (lf 828753594659766310) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 129757338239012) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 1080943082922737680) (lf 990895278289027120) (lf 103914386186389)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 1004417078058942514) (lf 53332555767837) (lf 53332555767837)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 828743703081713684) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 864791188308672536) (lf 7674728343549600366652) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 74773166325768) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664420122792) (lf 1004418179583852624) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 26939175854089) (lf 3178869) (lf 909824986230177828) (lf 26939175854089)) (node (lf 133603213631667) (lf 100066832859176) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 882786897200971796) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 801715503818473480) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 113262784675918) (lf 828753598686363686) (lf 12282159251)) (node (lf 66524279119897) (lf 116560715481146) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951430) (lf 1062940778773078054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 76969035464716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 954842292282884112) (lf 111058459639856) (lf 270363)) (node (lf 1564859) (lf 1116998268757737524) (lf 1564859) (lf 1564859)) (node (lf 16980353181) (lf 101162855161912) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 8117513225325939146764) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92368171745412) (lf 3342667) (lf 8707754996888236507156) (lf 92368171745412)) (node (lf 12416524455) (lf 981901273039798296) (lf 8707800059272789360708) (lf 12416524455)) (node (lf 15906513093) (lf 909801897895477256) (lf 15906513093) (lf 15906513093)) (node (lf 16846250187) (lf 122609640308818) (lf 16846250187) (lf 16846250187))) (node (node (lf 114909770817673) (lf 3539327) (lf 891816085010481188) (lf 114909770817673)) (node (lf 64324987412501) (lf 864783491727261736) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361361107) (lf 81371645861908) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582258228) (lf 6936804508817045258248) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 84626873552489231146975240) (lf 1116971880478343184) (lf 909820588183650346) (lf 84626873552489231146975240)) (node (lf 136352328261800) (lf 14227865684) (lf 136352328261800) (lf 136352328261800)) (node (lf 8120967253) (lf 936842187357421610) (lf 8120967253) (lf 8120967253)) (node (lf 909407) (lf 6789167508031340363788) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 963856087935844376) (lf 7674692309255023198258) (lf 1826971)) (node (lf 1153027620231151800) (lf 963870382258569270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 1004411581708681284) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 945837291111481364) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 747678905225494548) (lf 90119)) (node (lf 8191210140627507527822) (lf 11274616856) (lf 8117450195821876772914) (lf 8191210140627507527822)) (node (lf 581699) (lf 1135009369001033786) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 936856480001851455) (lf 1925349) (lf 1925349))) (node (node (lf 1812045835) (lf 3211601) (lf 8707773011286746021908) (lf 1812045835)) (node (lf 10994736881380318601250) (lf 117654187327512) (lf 1062957271984472132) (lf 10994736881380318601250)) (node (lf 15906611397) (lf 1062954524547579912) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314408036) (lf 120954064461916) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 936836693155233928) (lf 1335320) (lf 103361878130724) (lf 936836693155233928)) (node (lf 64325255864357) (lf 1134999473396023336) (lf 64325255864357) (lf 64325255864357)) (node (lf 133605092909203) (lf 105014769303588) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 7748461248061741924360) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 7084306408210998558736) (lf 7674674290458467172394) (lf 6107144219)) (node (lf 67623924883483) (lf 14362083414) (lf 67623924883483) (lf 67623924883483)) (node (lf 991329) (lf 122606955954218) (lf 991329) (lf 991329)) (node (lf 2105567) (lf 909804095509233676) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3326251) (lf 828743699055116308) (lf 872488965)) (node (lf 105563922071696) (lf 13825064984) (lf 7453367412465659838520) (lf 105563922071696)) (node (lf 127008023109831) (lf 963883576398102606) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206980094371930122) (lf 3277149) (lf 891803990382395428) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 105563585773596) (lf 8707809069770579001418) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 882782497342480396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 666607514862911496) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 819747502097350696) (lf 945870276460675108) (lf 12013756563)) (node (lf 101717107957911) (lf 981877084186689576) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 111057050353700) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8117450172732132589576) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 783705503489703952) (lf 882806686598234160) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1080959575597154350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 7785406512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034801) (lf 7674674273965792755724) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3326265) (lf 8117369114535909539860) (lf 882786900221427845)) (node (lf 88859811084653856798556166) (lf 1116988373152940056) (lf 909828287583830072) (lf 88859811084653856798556166)) (node (lf 663561) (lf 1080981565830070358) (lf 663561) (lf 663561)) (node (lf 16577781959) (lf 990902981514461258) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 3178861) (lf 108856349163556) (lf 9731956871)) (node (lf 62125695639569) (lf 864776896805077020) (lf 62125695639569) (lf 62125695639569)) (node (lf 7583965263) (lf 105013292859412) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 1062924286098178056) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670547) (lf 927841589735833654) (lf 990883183661023270) (lf 117108525670547)) (node (lf 35737953558569) (lf 13825065012) (lf 35737953558569) (lf 35737953558569)) (node (lf 120960574963860) (lf 860285396503117862) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926889558125) (lf 6789068428839538032652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914654638221) (lf 864770299735310352) (lf 990899676335603760) (lf 103914654638221)) (node (lf 139101174472861) (lf 927841584031383604) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788973043740) (lf 1062972119552196658) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3211529) (lf 8707754992490189996044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3227973) (lf 7748479269057321205780) (lf 1122313)) (node (lf 31338833174565) (lf 1116992771199516696) (lf 7748569363040101335100) (lf 31338833174565)) (node (lf 14027415749) (lf 860285394489851912) (lf 14027415749) (lf 14027415749)) (node (lf 1925227) (lf 114362028032080) (lf 1925227) (lf 1925227))) (node (node (lf 26940249612297) (lf 3252619) (lf 97864319909924) (lf 26940249612297)) (node (lf 1089973376418857106) (lf 117659019165736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033618231379) (lf 936853735786283028) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 936823494652854280) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870385950048390) (lf 131952334995552) (lf 891803993469665318) (lf 963870385950048390)) (node (lf 94300641405253634983526424) (lf 117660629778496) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510272597) (lf 105014769352746) (lf 6510272597) (lf 6510272597)) (node (lf 1153060609606910172) (lf 909804095509135372) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778267) (lf 981863890047156240) (lf 990907372917112880) (lf 778267)) (node (lf 35737953509409) (lf 116554675683380) (lf 35737953509409) (lf 35737953509409)) (node (lf 778319) (lf 936853738470637628) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 1062926485658894348) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 7305658332095684329492) (lf 1106053)) (node (lf 4362346525) (lf 927833887449874456) (lf 891810590539431986) (lf 4362346525)) (node (lf 1630403) (lf 954868680561950784) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 945863686705791044) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3195219) (lf 8707800032884510294036) (lf 9597722763)) (node (lf 129205167055019) (lf 119853210615832) (lf 8707800060372300988486) (lf 129205167055019)) (node (lf 1062970472298791108) (lf 74774576095240) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1639378441600868452) (lf 129757338304620) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1812111379) (lf 100066497314840) (lf 107759924707364) (lf 1812111379)) (node (lf 64325524299797) (lf 819747497601056808) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206032956583854226) (lf 122607492284452) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 7231970428395444469768) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 9664102416) (lf 882798993238163498) (lf 12550643867)) (node (lf 103916399648923) (lf 131956025983066) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449786155032) (lf 107764957872176) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056415) (lf 1062926485121531916) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 909808493555744788) (lf 1409392645)) (node (lf 417827) (lf 786456) (lf 8707746009480191049784) (lf 417827)) (node (lf 1035941177349128326) (lf 1080977167783559246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3375457) (lf 990883183660941348) (lf 9731940491)) (node (lf 1071961176664260774) (lf 119857237147676) (lf 8117513262709334491216) (lf 1071961176664260774)) (node (lf 131405666967751) (lf 1004411577950584844) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 7231790284410349322248) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 12483584058) (lf 990907372917112868) (lf 15944596496403)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433477) (lf 122609505796132) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 8117504215927661133832) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 8855220860888101011472) (lf 945857082320945200) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 9150404811357684154414) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 882810542271004722) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050873) (lf 828739305035202572) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 127005338443943) (lf 116553870114840) (lf 936849885348102200) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 1135026961187078234) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175128745) (lf 1062972121162809418) (lf 16175128745) (lf 16175128745))) (node (node (lf 13892706443) (lf 3342701) (lf 120952453464100) (lf 13892706443)) (node (lf 11216124835161333628944) (lf 8855364982673246896156) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843434513) (lf 860280997248581652) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194321) (lf 6789149491433807593480) (lf 16175194321) (lf 16175194321))) (node (node (lf 116558702747794) (lf 102265520914490) (lf 801732000922091558) (lf 116558702747794)) (node (lf 66524279136297) (lf 16912449588) (lf 66524279136297) (lf 66524279136297)) (node (lf 5839151175) (lf 882796792805621798) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 7453151215494289850380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730829) (lf 7896134284241535614992) (lf 945864778902454320) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 864793387331960884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 121510733455517) (lf 882810542673657912) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195149) (lf 8117477196528920117260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 7674728321559367811092) (lf 2751668233)) (node (lf 31338833174537) (lf 105559559241752) (lf 8707854098070271393852) (lf 31338833174537)) (node (lf 14832722117) (lf 882810539452432392) (lf 14832722117) (lf 14832722117)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 909828284765110308) (lf 82209907429036952849072136)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (node (lf 102157552558725185994768402) (lf 1004418175557320724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329415253) (lf 6789203534629336137736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759285257) (lf 783705503086870544) (lf 8117504232420335550502) (lf 31337759285257)) (node (lf 136901614297257) (lf 136352327729216) (lf 136901614297257) (lf 136901614297257)) (node (lf 794711) (lf 860290894329774122) (lf 794711) (lf 794711)) (node (lf 1139548160517701820) (lf 1062926485121433612) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1319063) (lf 1134986279256850448) (lf 120954064437296) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 131948912312372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321745) (lf 990895278490615868) (lf 6510321745) (lf 6510321745)) (node (lf 3424537) (lf 801722100888141844) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 8707610881700160389140) (lf 1138823)) (node (lf 6509830169) (lf 1080956277062172696) (lf 936846586813218866) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 1080969471202164800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3342675) (lf 945837293393559572) (lf 11476787339)) (node (lf 1053944578863022218) (lf 136347495694360) (lf 945864781184254022) (lf 1053944578863022218)) (node (lf 1062970471896088716) (lf 76972189581324) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 6567671468958578475016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570453523) (lf 117660831105048) (lf 990900775847247908) (lf 5570453523)) (node (lf 31339772698647) (lf 864783493874843688) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933445) (lf 107764957872164) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 7748479262460251439112) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 113259361976336) (lf 846774590507466800) (lf 12550627467)) (node (lf 138001394393243) (lf 16912449632) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 111063492804656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 7453286323483111211020) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 1062930883168043028) (lf 4630683653)) (node (lf 10773132748219717271556) (lf 95661001654296) (lf 7748524324844804292664) (lf 10773132748219717271556)) (node (lf 581701) (lf 8043744303011894837332) (lf 581701) (lf 581701)) (node (lf 1892455) (lf 1062972120894373958) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3490145) (lf 891806189405683748) (lf 10537279629)) (node (lf 35737416622121) (lf 783712100559470620) (lf 990906275016179792) (lf 35737416622121)) (node (lf 113813078204559) (lf 945860934504169484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 74770012209160) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 14631067738) (lf 120954064437284) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 119858445107246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 120952655151140) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 8707854069482969071624) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663780156267462668) (lf 927820693310439440) (lf 882808885621522480) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 8855364992568851546158) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 1004413779524010034) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018049) (lf 8707709956493916209164) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 7748461254658811691028) (lf 11208302727)) (node (lf 127005875364007) (lf 131948911951896) (lf 990893080876646456) (lf 127005875364007)) (node (lf 15772278987) (lf 860264503768612872) (lf 15772278987) (lf 15772278987)) (node (lf 16711983273) (lf 122609103437898) (lf 16711983273) (lf 16711983273))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 846774590507466788) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 1134992876326617116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192721) (lf 860288693830090772) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 8117315064743311228936) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691192343) (lf 1116998271643877440) (lf 7674674288259443916838) (lf 3691192343)) (node (lf 66524816023605) (lf 131953610063926) (lf 66524816023605) (lf 66524816023605)) (node (lf 47834326425623) (lf 945860936248999974) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 8707529812508821061644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 9298086833846011674640) (lf 936859778536783920) (lf 8117414157133615939724)) (node (lf 516155) (lf 963875879145439284) (lf 516155) (lf 516155)) (node (lf 16980353237) (lf 936853738202202168) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 8117504218126684389388) (lf 3326221) (lf 3326221)))) (node (node (node (lf 756683911430455428) (lf 3244363) (lf 7453376399873705295892) (lf 756683911430455428)) (node (lf 31339370061833) (lf 963883575726948376) (lf 7674755369545411149892) (lf 31339370061833)) (node (lf 14832722061) (lf 891787499385962504) (lf 14832722061) (lf 14832722061)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 3383707) (lf 1062950674377408548) (lf 88520417976457)) (node (lf 64325524299827) (lf 783718700582027304) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953392339) (lf 1062930883168428052) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 8117369107938839773192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2214797321) (lf 963849490866044944) (lf 990883185271996454) (lf 2214797321)) (node (lf 136352328261814) (lf 131955220676686) (lf 136352328261814) (lf 136352328261814)) (node (lf 712729) (lf 1004411579963850794) (lf 712729) (lf 712729)) (node (lf 1056863) (lf 6936723446222775697420) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 783712100156669976) (lf 7674674294856513683506) (lf 1269911)) (node (lf 141300197728441) (lf 864791190456238134) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 122608163913788) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 891794094777729044) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 7453250299084138692628) (lf 1335435)) (node (lf 87046201075363972785569808) (lf 426008) (lf 7231970454783723536440) (lf 87046201075363972785569808)) (node (lf 1630279) (lf 8043735292514105196622) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1062972120760156228) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 91262686642212) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 92369446043676) (lf 7748569370736682729546) (lf 26941189316623)) (node (lf 61028331806795) (lf 860285394758287372) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399416036) (lf 7674476113383164837896) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 136352529055768) (lf 945866977925742628) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8855364989270316662824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327672045651) (lf 108864469516324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130745) (lf 7305793433487435923464) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 9664462864) (lf 990889780730806320) (lf 1286173)) (node (lf 7010609527555859234970) (lf 819750793317351470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 122610311200816) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 6936804511016068513804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 7231925398996240449556) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 954858784151683096) (lf 7674755362948341383224) (lf 10773348927598900822020)) (node (lf 581641) (lf 1080980466318442580) (lf 581641) (lf 581641)) (node (lf 1892551) (lf 936859779543466058) (lf 1892551) (lf 1892551))) (node (node (lf 3154255887) (lf 3195235) (lf 97859890708516) (lf 3154255887)) (node (lf 62126769446959) (lf 1134992876326256668) (lf 1062964968565866578) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 1062926485121916940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186161) (lf 882780298319003656) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371656237074) (lf 16644333688) (lf 846767993437683750) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330785941) (lf 12818743332) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298289549712696230074) (lf 6124985642184786214924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 1134986279256490000) (lf 1062952873400696880) (lf 121506572230805)) (node (lf 11658900736126696718364) (lf 1080959575597514798) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68725987057693) (lf 1004418177570586674) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 882782500563746828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7231970434992514236436) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 954863182198259736) (lf 882808888842813500) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 122604673597448) (lf 15772246155) (lf 15772246155)) (node (lf 131956832239784) (lf 990906273606893648) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 26939175837705) (lf 3228021) (lf 936846584397053988) (lf 26939175837705)) (node (lf 133602945163411) (lf 102265856147496) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595473) (lf 1004410478975811604) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 828737101985349640) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 1080977171206242382) (lf 7674692302657953431590) (lf 14429642899)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (node (lf 999917328870719638) (lf 1062972118746890278) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224653533) (lf 801717702841630732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 8855391997673941401616) (lf 945870276460675120) (lf 270351)) (node (lf 1564855) (lf 1135012667535654964) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 882810542942093372) (lf 1826911) (lf 1826911)) (node (lf 3391763) (lf 8707809035685718540300) (lf 3391763) (lf 3391763)))) (node (node (node (lf 92368641532038) (lf 3359055) (lf 891794097865015316) (lf 92368641532038)) (node (lf 11342766217) (lf 116554675683352) (lf 936856482417868868) (lf 11342766217)) (node (lf 14027366541) (lf 936853734980976648) (lf 14027366541) (lf 14027366541)) (node (lf 16846250155) (lf 1062970471157170268) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 10939924496) (lf 909830483788398628) (lf 720655664502898824)) (node (lf 33538930286629) (lf 927833887449972776) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410819158163) (lf 122605479559188) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434528969722038816768052) (lf 7231952413996934955016) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 85771570872336) (lf 936842186350526506) (lf 1269787)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (node (lf 6510256153) (lf 990896932791222314) (lf 6510256153) (lf 6510256153)) (node (lf 115457138689183988937637950) (lf 828739301008605196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 981870486713761816) (lf 8117414167024857743410) (lf 1237135)) (node (lf 9445602264933595545760) (lf 9150666024534118629430) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942183) (lf 909834881834975295) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 990873288056274964) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p34608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81a9fdc0630c9610ca9fcc0d1019a008a9fbd035237a069c7c653f58a3214cc29790708a1b104c28653f38a6614bc80653f1830a06ca9f7c52725014fb63188660a7d7084445d81b30ff7218c3fd53e993020b2457653e78e660e8220ec03f08394f9632086608ad716142be856b150d4f8e35586a90c412c269f18b09141a0d2c5054b0986c60d4458453e386ca0d3c1b08a5ca7c3190432e53dfa0ea146c94153dda1364a1429292bca7b71e0c3c587668a1b1bac2864b1b96364f6a286c12b0a192fee20886810c410e8e1ee83a2904f21544134b1b96360d7c1a48b1096372c6c1a68bfaa7b7299c50c834714e54f66090850ea7ab4f549eb4077803201da9ebc05704bd4f5632486450f3d0b5e11782d6976b0b045da53d38826048428653d18e660e8a9acc7b126b14f3e209850c8f9722b43e553cd8672058403e48d3881e18fc21748298462190412d42a3817e0f6435287a909ae0a8c36488d310510e961ee83a4a7971a0404e829685670f8415953c987b6088c1fd53c7855e4f1635b86b30c414f0e116808905154f069e08edf01c23dfa9e0c0e501d23a625eed02702e23b7a5e6d2d927822f745e2836317992f761a4835117b94f0696c8a5914960d2c52653bf8f421d52412c4090cde20949dd53bd80664ee29ddc22d011a0a2a9dcc627082d21ae456886aa76f044c01a83110a4e4c4c9dad30d02811f9e45687e6a7670d9437f47e990aa1fa239fc60f0c221cfa9d8c6070c121cfa970c64b25c14ebe318864126e54eb645a93ab91ae235436453a9819204129d3c3c7274b1ecc20053a38f4a0fba9d0c5e10f52135c2f9539f844a10029cec62500564d3297ac62525e94e6e4108808a73318c488653979e461b047715395a18a1b0488547e38dbe14cc088814105ae04243f15393a6e61ebc3cf539182f605c4827538f8e3e1c843cf538d82e214cc0a0482f811a0a22084c8eb105d040e08481f1020526ae15d82c513554e2e0658100a7134e243168629250d4e268868625221d4296139826d21494e1e862826922814e169c2927d0c564ae29c2c6250c4e49fa9c1c12b0a210c861ec8320a703103c02e80d508654dfe19292e085bf008c97382df066d4df62f592e90046062c103536387aa1ea49b182a310ae23dc414537b9fda09a480341b18bc217cc0d8937991624dde47887f4a6eb234c43f53738e5e1cb43105371844a4dbe0648106a6db432c8a282691dcd0976118825ca5c308c4970440387b61edc1b68402a6d70f6c2015369830e165a151c6a504860a8a25ec5ed01aa12f29b3c73509fa169a9b0c5e1043a4d842f9936590be22de45c88b6a6c70f641a39361843a0fca9afc04125f6008a9aec72b03120e229adc3dd0e764d66354879ea6af1bac09582e483b7032411280fe83b307640f681daa677180c99d868ca6ab0bf429d811102854d4e40587c791da1f1a9a8c0f900f54d3e35786d6a69b08a4186823ea69701040e4814aa6931ec43b35347a59e1a2c9a2c8c910194d0e0cf814aa6831d34346533f8c161814217533d8c064cee46388eb11794ce63a685390e014cde1148031047d4cd63348688a66719ac3445331817606ec0e18206a65f0e4c103532d8d1a4cae43388c991ce2322994c1c701ee02ea993c19f02991efe3df88e10e014c9638c8165066d21ce43988eb10c94c8e0d480a8a643005c0088078a63f21cc4758808847700cc116862f04754c7600b801101f201e298dc62b006e14ec20b53198da21b343cf53178dd21cf417353158a4e044c0a153138c5a0c4411f53118e3205942b0530f82864c3640787e591a21f92985c87311d61f32984c4db260f1ab436b530583e207bc159879306714c0e35782b282ab1cc42d3414f82aa004c0a74081812602ea03fc081001e01fa347c64104fa0cac02f825e8d171a3c2fb868aa6034bec0a552ff8cd21a3297ec17b0e3a25f297dc11d0236081a25ec6b909790ac61f082b08ee317b435c84c08edf1dbc3c08770903b17b425e47c58f8a2072469c8f711a54be646e886f91d621ca3dec7bd10dd4bde245847f225520864758820800b0014000866b05114bd63a7868c908f1f14423518b8cd619a48c548938f7e224a41ac7bf106920c643b88e71121205e40b88ed1061209622787c310494bce34692f190e623ac46352ef91da205a43dc633221d0ab61f082ac8f871f0c43d481591d62052976c40d0839208e4738822a5d722d43ecc8d70fb14ba60af816300454b9e0b0815d004510061ed8400a5cb1cc40c885a6a5c718c436b52e180c6097a96fc3c1044610021f8c3d507e14b7608f82e4a5b701cc03a8022a5b34b6496d835d068a297296dd2d917f60d0c53952d986ae0cfc1aa8a66a5af15fc2be856715154b560f781f703ad4b4e0f881f903ad4b461928376a59f08a411d51f78462184416e8260a3e74b2c96791f285d747dc96882eb05fe437a968d1fd05da4402967d2cf220e0bb490052cba5960c0c17582ff21cd4b26964830305fe434a967c2f1060e435a966d0c305f6465a8f9d1f325974b2c17b830d21a94b2e87c82f323f14b26860830d236947ce87491f305f6488a8fbd1f721e20bcc91052c780b6017c10349b1857e0b244d852c58082054a748d2c51d22009c0158f3c9d234b1475280311d214b16014802f006a3a4a961c21d07dd) (ReplayFast.packedGroup 6 0x61c2ca546583f216a240fc24b055e0ab43c9881e970315ec5c0546384960acc40fc1ff067109e640f8278a8c3192c0318430a78f03549e3545f8fae21b2a2ec6b909c5516e2c48a32a71702dc9c55459807a4d8c0115457807a1f72a2ac1f9020d514e9bb81b4a7cf08749f35451823e054247ac29505221a0447a544fa5ce0de2a26c89d1161512e2a1814ea893062c0c692daa6fb02cc9be438b830a0e2aa23c18b031a008a1c5c3b507154e9611293a497e301b45f854458316051c0ea54438d1a51063eb88cea87f1c443cf543d8d4e129a372c6e50f3d50ee11194398f721002a1bc033015150d602c8078a86713dc2d3878b0ac150c63dd8809047d50be0c283ad036950b62df87a30be550ae3c683a487171ca41c554298cee0a4aa13c0b90292074aa12c449094d508e15682b30d660a5aa10c81310d9507e06184a8a83b135c16493e687e30fc4a0780ec91eb066c2d447fb8ff623d2a0dc05704b94e1e9c385f2a83318fc25c54178c524cdca0ad3450d19504e22c809e8eeb066c39e85a88d971e4c2b146c58d961dd43625411842217caa07c7db10bd503606482b0a8131eb41f853ff8d3a1d9a9fec0c927994f9e3d683f127bf4d942f953d9a6f217ca9eac6a3084212a246dc86111b51f769b1807a81df1f7407753cd8d5e0ac29e3c6b905614ee632093d6a76f18cc31f866097e303bc3ee86c894b329642c48bf0a75f224c43453a3911a50229c6c7270b294e1e3ab88c311614da6111936aa6c7014c02a8206a6c3003440048bd83d622f23eec7dd11b54d6635684bea6ab431431590d2a6831abc1575339909e22ea998c12b0dd60b9a994c3e127f94c4e020933085bf0f7c16f530587be4f32961c3e1278d1f8e11893d4845f08bc3f141b1842206c2852c23127fd2c6e9fa93de85470b1c1514b09a14a4e1a4d5c029271923f6162936291f7189499c48f98c4a4d021eac3d526c123de3979358904b023441248f196122c6a477c2c7135523b611893ae91d70f549d148e984524eda473c405277120be337882e91c31ee436b48d78bc64da246ac1f32609234601a9312917300ec99448ad806e4d52450c03b26a108de114823687e70f541f94287845a0a1a145c22d05150a26116828888a7102422945f38bc217ca191c3d9064509261158248848b08ac12242478456091a227c409089d0c7e1ec831e847b08a411e4239845208e211fc229047d0b6611782d890c70f5496143ef87aa0fba1f6c3d507d90fae1ea83ea882f101420b44f1881613c2212c407084913b620584ec89eb102c27a44ef881613ba2cbc5e30b2d129e2f384a68ffb218c3fe486190c62182427c863109d210643188408fbb218c3ee41eb917207aa3fcc8b90ff1220e45c888290ab22e445047db91721f6a429c85510a5204e42a88128faf21543eb483990aa20e2006c8ad001922a645688a8911722b444547d5915a1f5244ac8ad1129231646b88d49103235c440411991d204623e0c8f10f81230e47888ee913b23c444e484b91e2212a3efc8f70fbd226e47b889a90ff23dc43f484991ee212241dc8f71075087e468821e9183234447048a791a2229a428c8d110a121164688844914b239c452487791ce21da416c8e710591f4647387d0913323b444c488791da221a421c8ed108520ae476882a900723ac40147bb91d61eea446c8eb11191dfe47e877e917f23e43bf48bd91f61dfa301c8c30c05201e4608602900b22fc3014803917a180a400c8c50c05087e403821e83d7200c0f547fd900a07aa3f0c80103d51f7e3fe81ea82331f8408c47c18fbe0462006c7c100191eee3dd800c8feb08442f085f3116223c43fa8185036623bc3948755115e23dc42482fd07130f5c1c4438b87ae0e2a2cac5e30b2912a62f384a8889b1024226445188121142225c409089513ce20584f2883b0f749f3440d881a10720aac5e902a94f5e11893d697f708cc5fd53d187ba4f429ddc41327b14e663199398a6ff192c9bf53a184364e829d4c66f27754e0e11293a8a6cf1bac9c1531b880a4c6a99bc629266d4cfe02c933ea62f08d498b535d87ae4d72981c5e926cd4b961f093028bab175497242af87c20aba15ac3e1056913062f684c0852308cc148429584660a52149c2330525168e2f485a288cb104423252dd846a4b7225dc5ed097512e62f684b8897f17b425f433587be0cd219cc3df06710cee1ef833a8a13104c28443a787ba0e9a1d0c3dd07410e7e1ee839e84bf08c412f425b8462096a130c23104c10a5e119829685c308d417042e5846a0b92288c4130a21142e209850a84b308c412c4431881e10c22b2c5eb0ac9158e2f585628ac317ac2b0433387be0cca19bc3df066d4b7e1ee92de85d308d417442e3846a0b8a173c23505cd0a6611982988867103c219442f881e10ba215c40f085510b6207842c8a1f104c287455d8bd615722afc5eb0abd0ff61ed83fc87ff0f6c1ff43fb87b60fea2d5c5e90b55169e2f485a68b4b17a42d245a98bd216a29fdc40f27f54f2e11993caa74f088c9d353118bd64c429abc23526ad4c961ef93248d1f08c4347540b820e016c12e540991ba1bfa3f7c8e90fdd501e09081528fff1ffc0f553f3a7e6406240fc8e9103d20f6474883ca80b1bfc43588e2a807088c20054018fce238a9ffc05b27f209729fec79f0556)) (q (ReplayFast.packedGroup 6 0x19041308019001e20444358e012ae6105a700c80d119220443ea802b0c5a2f14a9b8df91b1e10f47048e011952037cab080a49c03121423684831c36380470a957f8e9a4bfa656ce39195a533e3c4879707be2f141f0882904fa1c8c100827f2a6e158c635871d0252533a656d57f0f121e5c1ef8bc507c220a413e8e390e4607cc13f9537040611fc07f8caca5fb1d34a984cad887e374c6c992fd195955fe5e295372afb10fc2238e2aaaf72f141ef83e1105209fca9b8d1f087e316aabcc7532a6138e61ef8bc507c220a413f9537191a10fc71c55778872110c7155575807200b462d55738a260542ab8c617053155be089956aaadb0bb4aa68cd2aad7547c73c556987be0f84414827f2a6e347c21c8c5aaacf0bbcaa68d0caacb04440898d0d2a3e34c2ab1c71b0dfd5586044808b1ae25514700555f9a16037c64a555d80e210e4aadcd9301be32b2745c98f165a0af45a24e7f9d1614d473f55598d7a1a22a99c3dd07be0f84149953305211f8641e87e0aaaf2b6415e8ae0aaab03e4a49555390d21b7c46086fea9fb53f457d5551801e00640a8554f85f636baaa6c3dd07be0f84aa5c2e305c2184400c8260aa93024c14c554781120292aa2c3dd07c2550e340809d05315506a7b88faaa7f19bc227553d805600a4663553b8c5a0bec11e49ed8af2162c4f149e593ca25f42b989eca5fb037c97e5353a6a64b3aa9cc895102154de1ef83e12a6b192c0318260aa67183c00b8260aa6318a411f952fa68a4bfaa96c8091022203443787d51192113c05284cf0d1154ae0459520aa5301642185527811a19bc2285525811602a2a91c86b082d548640887d50151547e1ee83df2a3b04ac37582e8aa3708dca8ccc610149545e26f8106aa2b0f741f0950eaa270f741f09428906f1b7c088951305ae20dc08487e711ba05041b186feaa270d2c1a49510a7671b7c088951305ae20dc08487e711ba4ecc0a05513869a0d3ca88c14128021bfa680c4e102092f165e28d009ac307241e44d4b97b60af45d34bd1875a2f426a3c8f9288202a26a2c0890151333600e8150978b35146a38bc505f63582630c7d110192f166a58bc5050231840158d451a8e098c66695110e36358431686df29f208f2a88cd4b2a030f7c1ed83769a9b18cc9764ccdaa2235346a58bc5050231840158263199a204411b4ccd8a2618cc3f39507178a0a046308ccd2a0226ac6b055119a962f14140844518c12aee0e592c495732aec55c83af157d0f363b283ccaa1f024c148530d806a0504986823caa1b18fc21855038e3a2962a7ac6e1022e13c252dc12102a1294e52a8a530b62296a6a5c3df07b6352c5e68d578f121e5c3914d45978a098c1ee83df07b64d5ca458d57199a35842938311006a18b411e880f1182540c38d8377179a352a5e2cd451a8e53d45e2550b847e53e637f94f79182203a6a2cd0107be0f6ca7b8bc587be53e41ed8bc515f60f846a255098e82067c1e65507808a4bb26a2cd45173d53e61ef83db06e653e2a82c6df0dfd540e1ee83df05c61b6437f8d60aa030f741ef810b02220b846a354f9a9f20f6ca7e8d4aa9ff18cc20654fda9fa0d1c1a68a4ca9fb28241a48afca9f70f7c1ed8372a9f33404a7a8d4707be0f6ca7bc2ed06e6352a6a2c2b71a8953d61ee83df291633346b083111a0153ce1ef83e100ae09629acc4df26b10fc63d5821905920fc2a78c23304620aba4e7d4f109a613144e754f193c6132461346e58dd21b92a77d055249e0c4487854ed806a08daa3ec6a509aa51f2a75c1f70b5550f6061943ca9d302dc11081d6a9cf4d4c11e54e583361cf42d354e38f5e1c8aa70c0c5018e008aa07d40f07e5537e0c2872907111c1e38b833a82b71c1c0ad8322a9bb0894a69c37129a5536e15994230f0a4b7aa6cc3b516bd535e2df81b4a9ab441478d8273237d534e3db936a8fef23143fb535f812608cc9af4acf89a2131456754d186a2055c3828322a99f532c54b54cd8aea2a1aa65c5770b1a3122a64cb950b1a28baa33c72728cd531e5578b910b662ad2557c5b10b7e2aba094c58902512a2e0b28564940b16c450241298b0e15bc54541258252049410354c5807e01f2a61c4f70ab95306008801700f952fe2dc8450a97b0f740c78206a977063c1d254b98322116c2d454b78f021cdc39d92e30c4152d62ec9427291a008aa59c6b901aa12faa09c18d019e504aa58c1c525f552bea4591f2a95b212c42c54ab812652a633b8294a8130874a044665831e4f42331c6630c0a1992975d2eb01d9529e06882550565529627b8560a9471f843f7817ca943012c124547f8d7251faa4fc2ad293b07fc19d549b8cfe0a5aa4cc1b303c605f2a4bc135041606ca3abc7270ead525617d8eeca92700f403c5491855a0a34973548f85b64fe2440c881116952360c5814703a552160ad9484a917047c170548982ca158a5c0cb811729521e1638aeea90b17941eb870705a60c84420877ea70f1e8c9c35483a7f20acaa3dd47b09ee1e2c2d354818b12291a208c41308221692a3fc0d5056551f616086c8a8f713dc2d2856108ba4ba2a3cc4bd27964f1aa3bd45b172951d622e81990b51221600c814a8ffb1ff4442547382b61c1c45e547183f22072a37c36b26d61e0c3c29462a8db0b0459e546b80820202a34c04101751fd62df87f4a8cf) (q (ReplayFast.packedGroup 6 0x484285536788264d9aa9ec3110479533e02c842c94d31cf40cd83a4940b0eec1da8a6893ff19a431394ce93db27fc5028a0093cb27b44f255378fce22540a0857909e154b60288246aa47548c17d82fd1d49548e75483111d714ed630084f2a5e7022c334952c8fcb1f943e94e39a61e4cda718c87d10de204c46392cf0d12098c35e865e9c030c2c0d3930f047d37e604580a48817102c08a80870f7535a60458d689beb16442764d698cd2113a6b0c66b278533b6192825e99af0c941724cd38fd20502656d3b5266d2a2e38c8a8a995300e411f4c93811619a4979844e991b00c40158e9c990f091c166882d10312e963178039259d20ce13292ce904716649dd45f5902221ac16cc0390c5e105a143c8ad050e2e9409e82d90a262ea216ccd6119a60c446e44287974a144c456813d1b5e32a466d828702220be42fd8e210dbe380467642879b5e17ec66d85f5062a373c08882f9006a377c646823f0bee17e43148e1b190e35c41c094ed05b2090c4198823050d32366d78cdb05f2144c1ef83db101e230471083770c5a1b7cab145f58bf6380401a82f9022217ec64685f4974b22b46498ba4902f18b436f823d05ae1e7608488088beb1e74404823d0bf217d416b881704891e7640a81090f393236a8a8cac974b32a409e8daf19b60be41f08cd7174a54546b88c8d0bf533b601a862d1bf208f266bccdb0a663882649c8ad027a35a46498531027a327c17c862f007217ec66b8ced047935a66b485310a5e33ea6b4d5151bea333ca8a8d6905f22d226fcc3dd07b6204440787e71182050ca8487009beb37d42fd8cd31b920c441f08d89053a2e926facd61175318bc01c8ba89ac30bec17c8cfa9a7f045c37084f29a632d0c5a283ad1545343618a83669753335c11f4ba1875e2d12456c13d115a34345d08d1305ee34fa5d0c3dd115a344c09e8d0d192a545468383810bf60f845d48ba09a3f230446548ad827a343468b8c9507ba0f6c4568d61198d22b664a8d1f022222b44718d3f0dbe0bf46984dd98cd61a32456c7e71a7e0f741ed88ad033e0f22698c62b006e0f741ed87010e820f3c0cf8d2b82861f9443484169a4b548c4714d1f87ba0f6c2948d35039e0f22641c59309e52ade19e878907be320a3cec2450bfe0b5a09ec13d192a547c1ee83df07b60b84a4582e3003a2adc1e58d311a2e331c292879107ba1e743c483db0792073c2ea8d350a961d9c23c8d250b262dea55bc3dd0c2e0f8414c8d071a7e34c468b8cc70a4a17ec689830f156e2ea614e8d0a956f0f741f083db174a2e845d1854b075e0eb45d485db156d32de40a8246827b04f4317862d1c4104f66d58dd9027a33046ec8dab027a324ca8f8cb7007237e42fd8ced84ca327209ecced1a3e1c6c01c951f0bf604f429d8311263621b44348813118208f437f82650dba366a09ec0390bf614c420b886510da21a444687e91026229c09e82651b4904f6a8f8e792ade0f741ef83db047a0c2c1718df507921b641e5819f039e13c43a0813d1d0a15cc2e44d1faa3e347c292853b1cf1347e01c8e391a5638c469580391a3e0c146ed4d2b9a5617eaa67c41726561a2271cc3df07b60dd401c82631c2933b6a8f8ced19f6148c66880390bf6099470a4e31862208f4408886b2635385666b92ce9bf30c446fc823c9bb336aca8f85fb1c1e336c01a8dd91c4237e411e8e0184ca363a6fcc6dd0a4e044c4048811101e22343f388c109e205042bc86fe9bb30c447104dd38cd61a341da93a89b570f741ef948a9a5709941338d8a9a3f335c11e4ce18a46376266bd523102132b66b88c8d853a363a643c3dd07c219dcaa44c7b8cd623e263ac08b0b261142637c01d05d131ae11c8c67a68a1a2262cd519259d315e6c7848b1b412f1602b949294771f34437844e91fb030c47e47c985820b2451d45fb978a54dc1ef83e11052190413f827d04c60984007804918ea17ec68f8c5b1a22331ca9e816f2aca559c62b87c90fca050462c95691a2d31662898d4c98af01c421c843d2abe345c23f8d2a8bf731d45e283df07c2190413080491052098c13e827f2a6e32b46708c8d0c5e08dc40885fb19b631647008cd68bf72f1463a83df07c220a413e8ce1191a18b463586290c5e17ec13f8cad04521904130804904c654dc40488111bf2319c6378c870f76122c2388c57011631ea635c3df07c220a413e827f1ba631aa670d54d19c2335c17c8daa99c30c14ab64c8d87be2f141f0882904fe31d46568263191a08f2656c0352a7a3162646ccad178a0f7c1f0882904fe33846464c678222044cab58c6699c3204443587cb18ea2f141ef83e10c820984024882904c654dca9e8dd31c2a105c21c957719c205bc29b955d090638c270acbc518ea20446e983df07c220a4a9e864104c2012413195371bf3380421f8df89c031f2cabe817b087e11fcaad80709ba70f7c6e94cada99e32b41ef8bc51ba70f84414827d2a6e10fc6e94cad87be2f141f0882904fa1e24641c79707b61c8c5e64c7587be2f141f0882904c609f413f95370f36080c0f98e392af618b46568e0118de31d46359575060e08f4408880d10d6232420b84350a6a31fc6418481090611a464380ff098231ec2718e098cd25562700ce392af618b41ef8bc507c220a4131802b259e55ec0158cad1c7218b45e283df07c2) (ReplayFast.packedGroup 6 0x2dc4afacb6f0de62d12ad2c18f04424b741938206a9b30ee41dd898f2c3a02dc55153a1874a07e415648b5965a0ee459f474b8f1a1e143b4910522721d2c5cd88b516da4cfe1dc8b4c916b2bb4200822514622684034807f1d8d1d2e882874b058a5814578474b8c66443488287850d425364858933f080208943a5826d2bc63b1a3a5caf115d626043a587512742135c361c8b5118a1b0a99fcae1057609b45998ec70d7210dc99f9118a9b31e343c295f92176536420081ed074a57d4ad254d995c21114a6c562bac5658b41ab8355153558b652c836314ad58ae60e8bdb06ba29c2b14c9a12c4f0af459d5625969a1bcc1ab9222ac3358645b0d62507720eac5b0562596b60ecc5b8562396de29641aa8a32ac4303241108106ac3f4414b0c82f7061e4394ac29000ac3b076c0648b4501fe0eec1108aa2ac3707b40fc80feac332d3c5a183af076a2d14a018aa2ab4b569456f838121c9585e11081d0ac2b016421756138dee2d32b08c0e5134157de30486070f1a57e4afb83a5064a049c172560f8d72577ab06c4dd0d75582e25795deac134464b03c4af267d57e630386052bf158161dc8adaa9b3181c30287851d8e015ca0d8ced054e57dc87290bb29b257d41c082c516b5580e0a180090151580611080feab830444ae055ff95e22a7c1dd8ae0ab630c94ad88ceca6a300ec02b9350abfb0b0c5b654d997362d7ca6c83af28062db2afdc74f173557e6153825d002e0a52afbc78d07420e8c153809b052957d6200940329b20b1c11295d992fe264c1da89a4a9b32acca6c8b9aab4b1824302832519da006417453e9816e4fa4a018ae0a6a700ac9a94c6b8c5231aa71cc0311c7132b60188caca7670c249d94837861220daa5bc78d296d0b7e30e82dea9e70224ad354d78c4a569240bc2fb102d38060188e0098930844a6b47f587661fd23f1d4f30fc508be17e822e8ad715ac62440bf843602faae1c5b32b85537e01892ce984700d46114c838a42320aa5cc033082d4bfe31392fea84f1764a1353ff8bae4ffa9eac4c727a9507610d941ca85b1ee49b5416182c257629c5c4dd2715323601c8c8ca77b0ed4a6f45d38ba652e2417c2112859101620293bc845b08b441748d184522342431c7ad10c54d6606593588bab17a42ea55f383da07e408249339266131449c55f1879657be1e9818f074d56062939580851302243358288abdb508c14855eba5f6054aaf4c03d02a1522638c9488abcf18ec31e879e9a1b099c1768d0c8b9f173caf343218e0a0c82440c093011e0ac2254c5f3110212a2af3c4f70322169a4e8c9d109a6132461549d193ce13144e855e5860a0c247644c2f8f261e3437693e293ab018421649d393aa274c26484d5185d274e4ea89d3098e27aa4eac4d309a213144ea55e3850201faaf0c5d90ba6143aaefc643085d57763cd87930bd6058c2b195db80ba081aaecc2510671575e11080c7040d4c3e088930eabab575417c8311242d575684882fb2089410682082fb05f241fa820d0410622483a93ad27505f6480a9a9c26926a601c2ae9c5fb04d2099463255d18dca0b9a48bc5ed0196081a48ac915122e1882a66c71b2996533296bc8a51121312696b8a9725ae15b462455cfa11a44a418892b6a5d71ac431040bf858202fc26b92eb27410f563d683d4ab9b35a4334849b0ffa1a22ae5c093052d57263c2878d0ecd4e2e110938aab8f14cc2988e24ab8b138436b55c3830e08440da542f841e50ba680c20503ea3402ac0c035062256026c3ce570aaa361aae0c6df05ad56fe18882fd1a1d320e0898c82ab7b153ca7a546b839251aa987c035261e08f264ccc99035234e2611c3050479277e6118c3f099a277a9dac593276a31d29cdc22911a24e6c41755938bd617b4ac955bb878a1daaadcc00f25d956de2628beeab6b0724a3455b38a4e1bfaad8c01905c956bea7b823cab5b00d40a04c638bd617b463c93fb18c54b160498294985b07249624c1f983e16ec6165559ab5a556452a55ad8ae2162c52855ab80ae5312ad4c1cd029d393e72785931ced569e0d680a8ab4b1d3437c55a3853a321aad0c6dd0dfd567e08f814aab3b11ec716559b8dba200aaccd5771a45565e33b8296ab2b14fcaa455939a0a4fec69147fd8d7a138a3e1c7fd094d002e2c9840918ea21e43e188931002002c2795591807a09ecaae558f8bd617b46b293fb1c7956362f585e92ab5562e02295898c6a4bb2ac3c6770d3d34fe2c98d3eab0b047c1734ca98c5e32a2a2fcd4528be239aac1c58915a1560636e8a8f262955f643988e6aaf7073c3b455778bd617b4a6755758f7e21a2669c5412a91155e669886c8aab17a42f684a5813a1a0423244a38aae155425284a3117955ce00b80baaadf230437c55678592559aab6c38d0795294e2f48a52aad717ac2f49366aad317ac2f485ed085610b4307801708c950061c683c89c2b00e470a4a9386760dda547d4010e0127b64f69569151e16fc54955698b6616e454c55638d36138a614cc292ac54eb69d685f2939f17b42f589ceaacf1eac3518219099e4eae9d583f2aacb239ca2f8df8aac717ac2f68c27098e311a614c4d10bd617b42628c2887db1eac1f653aba7562172ab0c0d909c5557e38d85eb0b16532aaaec05700f9091e14e8246aab7048428855598af22faaaa4c5eb0bd2)))) (q (q (ReplayFast.packedGroup 6 0x58de03e96338f361e6400b93632acb597cb0f432b8656097a56cc98105822b6285ec06b2c652a4e31980812aca181c302964b050258dc85e960d04fa195c1408793152542f63609666952742f405a8a92ac6f09f432b82810c0e18143c993991d8e10e42219119225612bc46986bb001e58dab25c6332aca0364b1886b92cc2582436087f52cda03e4b37964b1eca442488d852f0066101443687d71bf2029c888819f08d257241e9566fa9120dcab36d3952cd710dc8895609ac124e62b30d6310c661814b3286c12cce5984b359669acd23afc21b8ec0acd310fcb34566bac3e032435c879311a6005c0309423071a0cec1b95661ac621ae43c9868f2cc2158cb258ec12cd3111488456679d8611149ca5665a7321114763566382525322b30c4af00c610bab2fc39328455596b0986572c6a1634ab2565d92da0b0450e561d93a65872b27d0eb1d7643c4b2784e2acb7289415f8a1cacb33b0c9ca84392225595e31990f721d61b0487896512c0e10dc87656518c6643ac1418ebb2ca21b0487886070c0a1aecb27c4af2c9d5936b268b6eacab12bcb29c06311a5594635c824d11a6593e21c90ecac9b0afc59e564bac860b145b1842116cd590eb218ae2ac9300a475f5609888210dcb04912aac8f0e4c04d9422ac8b0e4c14b564388422b9ab20c587172558fe4b682c7140d58f650382c5144958ee3cd879905ca0b8c1c78123040d58e62c58b4aac6f2a4c85e5635944a0b244b6563380de2602a43d487134558c6b1882bf058a2b62b18cae105762ccab17ca59168a0d8c50f4b9d94b2287c1a88b409527182c303878d0f321e143c980c9152657645ce562d8392053ab12c79b0f3207249805619931e0b245a24819903257ee0ff80feabef4dc408395f581961aea549c0c92c3e041cae5838d03de2a4a9b2d36510c557662418766ab4b08949b5556596de500616489a2a74351b44d1539f965a0b044c7533f89ba041a87fc01d017542f6b0f80c901fe0ddc0f7822128020cea851c5d70ecd2e761e583d3015a071ca5e92e706ed2e3e5c782c1057e26525c7cb330592263246bc0b707a521ee16489a48157049428840818f0a020405583fd0f1a21ec5b688d707ca1da4afd90f891af1e141fe8b6d0f1a1da45cd88d715da195cb128b9891af43a43c283fd16da0d4c5a6487b8f0a02ac1fe878d11ae1da443d87470cae2e3a43dc6c10c0e18143a9874f226e43e4896887b07ca120c2348f71224a00cc5ce8263214626549d08df8a1470364160945d16652e76360912d0c0e1814ad2961315c237e426e826b05761f3435d90b310420a9c14490bc91af1e1405583fd0f1a43a43b48b9d0e8e2dc432b88d6973b18cc87d91070f0a0ff45ce86572bea1d3488186c122020b242418f63006611a487f8df90fae21b42978404973b441c3c283fd2ac925fe5a2835d1449235e5ce8357169d04e609c8aaa916b1f546fc4855858e25fa40cc6070c0a1e6cb0d80ff122e032435d47d18fa220623a1caeb140e15cc57340ab8f1a1e143b4874310aa02ac5cd874f11ad02ae3c687850ed21d0c42a86c101560dc42008225116a2e3e5ce8a350b162e5a45ac74f225a21ec1408ec909c612bc21c911a81571e343c287690e8621545c7874f050222d2053c0ab0002029a5c7c85511af0a04764844510f521563c2885517362bb43a7933f16da10041128a31134201a403f8ec890ab1e343c286c10e8e1d4c3a79137225a21ec42a8401280607b4112848300fe3dc476480df1302576413683a52bf242ca42ac6c10f0a1d1c3a7912d0ea644dcad2885507720b1456d4855890611a47b88b6b224a00cc6fc87d710da15ec20247438f1a1e143b48743220d1fd602c88d28e8718cc87d87430502111475e47438f0a1d0c5cd874795e21d2c162939f16e11d0e319833d0f0a1d1c3a687430fea2bb442a8b6d0802089451889a100d201fc75e485585860adc4d08b3b019221542618b9310c608749ef4855a20643ec8518493020a1124104822107de28c45598b9310be15fc42a8b7f11ae172c5c750a3a206188c0508477016e43fc5598669041e1a241f788cd10be21ac3fc931b03711fd63a691030e8e18cc87d87850d824404ab28401280608942418f6300fe3af406f897f1302263c4cf87f504da264cafb90a2aacb1b04880874d22065694b0c82c52aca2b6ab0cc74d22062d14ab2c6f7090611a47b190ff00665592b09d5a5132a0b144c056058b12281aad2c2c705922b8245acb4f16e20afc16483b7116a269455a80c929b3088405b80fea7431f3c26e882b0d760a6c165532b91ce4cac97f510d8216052a3a5caf1058e2692040d105010243dc89c830307ca1e141fe8b44810344143a582811d8e195c89c878d0f0a1da430480812c0a44345cd87512c260eec89a8b7f0bb22aca886d1050f1a1e143b4874b227218cc886865705023b1c30480812c0a09f43cd8799057e0b249d0962f0d720aa4b16961929b22d3c1db830f05ee2ad480095a521c958663c687850ed25862b17c6070c0a1aec14a898d167e032c04983bb01fe0884550562d88865876271912aa7435874a5d93a115420eec59f561dac3a587c59f83af1661587e06482acac3b26941d7899281031e343c2840128060dac0f682252c3e0e941d182e525ba004c8008081061e3dbc06f898eac0b) (ReplayFast.packedGroup 6 0x594445788b1006a21fc9bb92cf2b8631244048ae903ca05fc0c081830952129c3dd84490092108c2d58ae70a0a02bc256415b82b62baa0d8c1b703ba06e20adc0eb0142056c0408aed016e2a7c11281b10e8d1d2e3c687850b5a1d9a0d8c78508020f0c56f81850f522b6c50395c9026a16b426881b08e8f028454f8785044a10041d483e315da036430586090c0e188c302879b0f260f4457887470d764b14065874b09ba02bc05a8107289e506c48b838f291d1d2e57885bf04221ea456d878508020ea43c6836d2c76281c1d3813502fe06440db965115d21fe436088f30ead1d1e108829b0d720b2c571882b0996202cb288035259d056e19e8aed01d62b84b1887ab0d722b8c0ad83a903162a7c10783ef10be22dc1918aea831703243058221015a02cc0be837282b71d1c5768ae10f560cf40c58a9f041e0edc1f7885f116e2bac5708a9f041e58c435c8ae30f561e343c284cb02b617cc2d6876c8e8f58345764323899617cc41785ad2b922bc20c5c78527d105f63cd879925ce52f4103942303160954011415b953e2b843a395ff26ca20ba075c08102b65814139826504e22a4c35c95fd0c121e143c989a116ee179c060817d07fa4dac1d48b9303de088c2668a3115662d3409a949901d62e6c5ab83c3066e5614271905482fb056cb02827304ca09c43a58ab3169a57f44d08a930d722ddc5c980c10bce1334518813501d62d5c1b6877881d708341ec815702fa1fac3f887ef10761f7c3ec88b3064603ac3b981a30be51d2e549827304ca57f43c2940325be2d345188b930e961de62c58b988e97268435c8b77172613345af82230c1218143cd879906da591c5ab82e328ad056eb028a930d7257f43c28793290e056c391961282b70b1c132898f10aa09cc138963f2cbe056c4c8836d2c25056e1d4820b026a055c0be87eb0fda20ec461831f02b60c8c17d82d313361de44c983c30e964efc2d685b90b8226744cc84f729c9597e42a963f04160b1c4c78135132e1e343c28769133e584c3a584cb105e0db445989910fde055c0be5487ac0a0b1c13982652c7e57f43c2940304464dac96f8a930d72265c4cf84cb2cbe162ca43565f931e264c11186b90c1218143cd879906da591c4c892dd28af06f4a2b82d326523b32a4cc20d0b7e20bcb2888b31162037c3f7937729315966577964f140d5816b028aeaacaf0c44b0753298f1a1e643c2879306564ca2b28c5bf105e4de40dc564f8b162baab23c60906da0b8c27195d4ac270b1cb1f94870b16267ab07c53b1751215642a8a9e95272a4c57689a105722ceaafed61315da57f44d05381a7f64e0415655f5885e03441564bffaae6018cb0749c597ca26f42668bee9367064c96d4973938a26cc4b8834512e526ce1a8835d136527164e28a59068625f254dca9b14b22f2c1a88a5695372a6c1ae834514c92a6e5ff83431535532e02f825e9d6b09dc1358eb4a707181c30293832bea0412094c12929962a52b20d11b1fee0bf486d4ad981222b62b1bd331067558be02a8564ac3b2a042c48c3eabef03241fa955d2c6d57762e88766942f2ca42c48a16aae7018c12e4c0b9816131460b432b80be0caaa66d5231d9152460fc9647055906460cd819107a1523e19d8378a90b0e3c17353a1a74207fca4853a18f361e643c98207291e0cea620c5cb09ee15122b5c56b025253346204b89a90a2e2296cc05700aa0cea040c081217b28c42c48b92973b003cab946f5ac822e62256c0b50045057623f81068103020431187850f261bd485e815d26d656940f781f100fe195c13f9321067222e42569651173a1ae4156942313a6138c1c6912d05e2437a256d0f721f23d8436090f109c612b424d86b921de4e7c9d086f31925057630487932c9a195c13f96572c5e577496c881f06720cd41c6815d05cd42f637a86330f0a57dcad290bd0cae0a0cb2796510d72138cb0e5651a73e4e841ae965cac3b1ae412689d32c3a577cb2c564fa1ee1b04b2750bd8f0a5694b1f8a930d72274c27190bd1d8557de37a965f0cae0a0cafb965121ed597e37a964d8cc6592e3c296338f261c8ab06cadb058a2d12b04c35515c157deb178bcd04965776b2d835d2c994e66163899895b3070405d4a9395b20aec163898c8deb2a4c04086330dea0a04b0493992acb5174a33ca1d0576281aa2ed45d0576162459c545d8b122baa9ccc6c10502198caf1878d0f0a1e641b687e307ea1e6c3c986b901921fd4b1996370022004c01e942329b655941e1820702ce15749cc889b89ca517451a8a1f145e27d441785bf027622bc514889b09ee519c516545d8b122ac409a8b4aa7333fdc21b8ff48deb020454983f50c0e1814aee837104fa1bd4995960d10324cac07986330c0e1e6c3cc86b92c3e572c1c982072cd20184aef532b8c0e1814afb46f58c66181c302947727321bd499586bb095e59a29cac587133d4cae9cc945d0deb1b0431986070c0a44b4b2c93951d8600b4b2586bb273e12d437986f526564472b25c79b0f321ae4469801701a20184a11932f05594e669cc8ec7088610e48959119095e138aaeec63307ea181c302866306da592c40c96650d8259a4b3392e1095e03cc35d95df0856005cab295dcac9718cc30386052c7e59a4b3290bd25c21b0476184af0d76577c215801701a25774a1183930559)) (q (ReplayFast.packedGroup 6 0x281c15b8a1c859f1fbc55780d901021ab435786230c0a08946308c490c660c7c35e8a27145e131416786f3143d0c7e38d858b29910b3e93f912d22e200e4132831f059d32de2628b4698c32abc27080809893506ca054c3b943a0af45124c0996d60af459c4b89871a0a4a5b4c589133d2d8e2c38a46967716345e04aaf955e2bb632a808095d3162c52c4ae7803a006406b4ae395c62b9c4ca82b713192b9e4c08ae3aaae0b0c15c8b3295bf059419d4aaf81021abcb028aaf01021abc2c4899f05722ce2557c96d05722872554c98f15b60ae45964139955204e45514aa9826a04dc5a44aa1a7d617ca54fd5d5225a3fec17e90de83bb0774a664a6980b212ea506c99f05822ce2040c6310101266e0ab832090c71eb49ef886292474104b2048f3971e2684b138b6c8307060cb188b6d056e2cea475ca251187287415f8a309167524410348afa9ce01c244ec5731875226e01c841690ff131c604485b816a4b9a42cc127040d215626384d116e920f6517858714650206412860d0cae020241dc33f143d20ae2c68b6e904b53242c3945a90330c8c51247f996d61fc615f8b388fdf161c5b547ed886e3cb23f5c6390849064e0cd81930a1d1f8e512858916d51f6601c80311f791e8e0b283388ef313444cf4773807208f23abccb710111d2eaf48747803201e2394c58b16711416a3b9639143d12b69ca82c109532ce42c48a1c86471624a6440058cd61a2446388cf1042204c00292ce859718e4a9640eb84960dda059c4d5098e265a040c08101d602cc0c58225270613741658265044a4e0c40c80f50f0a1004ad286070c0a1aecafb8011002600f401f86070c0a1aecb0384c30f0a1004304878d0f321e4c1918a1f145e161c2bd856f146628a4515836d27fe15743f1963b0a9a4104af0843711364032191c785080218243c687990b122d2ca64836d0fc658eca6d9041156210dc09a900c8597089440c8aed0c460b2c19144a7824e5212191d45d140d0b2e3c28225080256941f180d9053657dc1658025063f20ac40592ce83cb083c1dd88ea831758140c590bc836f227442c418b858a2dac2c4963c830758c45764181941a162458b417f8062056caa3417d8062029c0adcc61259d02ce0be80eb0102056c132818b01661d2c0bf86070c0a1aec0658785044a10041e38ab3169a1e6c3c68799016a4ffc26e8b7f2bd64cac09d941b202a12249f9417f8f0a089420095a5016a06da059c18b0102056c132817d0f0a03ac5c98225080209c45cd87a301662acc2df817f07a20dfc30386050d76032c24d92c50f0a089420080b509ba4caca0d8b4d1462589409a9015200a11dc412901082ff062c5c980eb0102056c138817d17361e8c0598ab304e6099411281832656130c0c040b38f0a0894200860b0c0e18143cd86a125be02b405981c116be2d340bf87290d76245c97392e917122d5a0eed5231d660be477d418b8f0a062c0ad82bb0f1a4ffc0ee8b39166a15fca3341dd83161e1407580b502fa089420095a5036f57dc112878d0f0a5764995418b8c0a0204075817d02b60aec05b8785044a10041d482650c0e062c35d92c515422cfc59c84dd2656506c26882110b7e0284b28916f227611dc8b4939b22e1062e04080eb02fa056c05b8785044a10041d4827304ca02843c6818b03064cac261848308da06040ee8b9717221ea410885b327b2570a0c1c0b50f0a089420095f72b4906063c2822508020f4406480b507525694302878d265611fc241846d036e060c0ee8b8d0b723b5c9948181071e0c4417d96251d5107760c885a8836f02845a585bf04223c9cb288ba90a7606020c5c08101d605f40ad80b70f0a089420083d10d7202d4ad2827304ca2a8c5588ab51552132cafb81838f0a089420095a50c0a1e34995848308da060c99485a9155e3b5a0c1c38f03362abc77b82fb030105fe11287852b4a032499494da82fb062c040815b01d61e343c2879302fa2e4c0bf94e327fe0c8a0bfcb6d056e2cec35c8b7704e609941388b9b02fe0ea4431885f116e02dc0ee417d858a2dac0be81e511ad05f616296310d722d8c265826503062dc405b817d154d062e040815b04e20284075878d0f0a06dc18f8b6d17260adc10e87ad1676060c1d4818b07de2acc42f87f90e9606c49ff8b4d02762dfa191cb7f0afa2e6218fc2c516d607963c6878527fe2d942bf963c836f02040ad827304ca09c407581b716da2e4c5cd82b7043a1eb459d86b916ee05fc1d483ef10be22dc0c581dd95661314417417f856e2cec3d6821d17360284305878d016e2acc1dd85bf07de216c42f883d0ff250bc6248b5f03c605fc1d183a5016a0b44afc831f1da22d5c07b93a0836f09941628b6b16e202dc55383d3036d06e698f8450836f58c435c8b63099605f60be83bd2c19060679c80f9256d05f641788b126ee22bc43f80a10f1a1a8462495c303ca05fc0c28b69094e2d6c53484492bf216a4241915e82b703ac040878515da056cad296310d722b8c57087ab01422bac10e818102fa2a7c3a58323116222ec9bb886103060ea40d88863060a58320bed6310192182c302879b0f32088405680b302fa060c0e083c5040e532ca1141838f1a1e143b44181ac621ae45718aeb09962b8410e87ab12460284114860b0c461e343508af1016e2a7caff85bf105e) (q (ReplayFast.packedGroup 6 0x2ffe02c962e8c8b19145ff567384ce590a849c6cd212559c6009801900f93aa67548a28acdf016403e566d8c7618cc32f5443a88614bc298903892131884484893b0ae624d2b33c015003601f29fac0592bbd2c6e58d93f50a62145c84b489d913a30fab32d3cb092159862e1965f914a219ab2dc1a9028600240515651806e00e47fd564fac9e40e429a902aac9f14e429b91caac8f032407f4a818c8a096a44ec89d15022efe2b38a88913b15fc44e4bb197620adc1628bbe8af315e460c4af795ee2c5ab20c56d16491b0e3d486c30be54cae99585770b062de237dc6010df52bbe5708a0706c62bbab1fd64121ee58fc7635641ac8258fc1338ed8ac833c2c134915aac7f09d413790b0aa7f190c25786ba96db0234a9f477f8efe2db29b0c05126c1415e827905d0a46415a765c2751d9558f62448766abb318b48f855238c8a09729aad3550c5a18bc8e5522ba45614ec2929252a45748c4293922aa90f1b7c3805443a39614cc8155423808214fca0353ad91824d4e36e870095672acc8e293531dc52ace5599353086a3b92559cab31dcd4d4e21e844323854ce699c844708823b8a99ccee7088a4712849c63b182f18c432f4bb1982e0aec5d84af796520afc57b4f3580964d4a6a5c7a92759307643588e69817145c2978f3493d71bac4f54c07806a3aba5e1c66b0112510c0524bb5806a54c25d6c62727112ace21c91cc841f083caec95228eff1dfc5594b5f8f26190c8af95569587087410a8918921f424c291907290ff302c268887e90b71eac1f94579982215e4537484f8ac6598a420c3630696243a3bfc3ad16bd1c16057885a883b1074a1193d0871707bc0ff8100841f576410a820f14010e261c483af07762b0a1c4cc07075a2b5a190c82f26720e2a0f1c3d70e0a0d14169877f1082213c19081e307112eae2e6876695933e9c06f8f04948b132456649c380a209224d4c9c313510ece1d883b31591272e60496629387270c16489ca93e3047c9f949eb8256143a4e1c9eb17f11fae02887ea938300ec03c49a9938226a44e149eb85822eaa4e5c2bd175926a615f89a8935b26b44d34065885201924d8cd4b05920b045d149ad937a0afc4da497b8d9a521a4bac97b12ea0b24522497b935a27aa4bacc17057a2efa4b7c96f12ea307415e8bc292eb26c45da496f939627c23e4c97b0f9225d415f896e948b0b045d8497b94e225ec15e8a44ac7719a499d49c78b9614442a449ad935a0afc4e349cb9362272a5dec573177958e62c58579177558c60908544ac4f4dac0f78338ac4b428c19d56138cd231aa796c0311e5958362708492ac0f13442638a7890b31e6c3cc812310b157fe0b296629367065c4d94c01958e30041da8c1aabf7485c179912ca3fb44048fe82fb24d957e615f8bb88867190c21955f7a0020bf487255eb819612ea824c2fb2091578627d8560abb30874108821713f55756a449662ab8718cc9ec55578c8610aaa96c1ef2bf5094600d8017001e0944973806485bf058416f4c09a2763022562c3ab076e0ee4562541b83de506aa91ca6f04162b1aa43c63127b10246048808f040d22ce3cd8799054e0aa4459532f8f361e64a438755265d539e093838f05c1536e02e842ea99b19ec14a4c2d824230b2a64c09b040d51560f69454a93f1514a4cc1210295523e0fc83a6a91b172c2d150a383de428a5cfc351173d521e33d8292a90b1e343c28769091a1daa96fc233046208d4a4f46ab8b122422191c34316a1020619186ab0d5a1aa4040879325be5214517893b22ca4032a42d2df145e4b7c2c18b7ca5bf0c8c35586ad0d524b7a191c32321793b5676a8273215551de31d865ea8df134c394545d803610ba1f7c20f076e0fbaa2dc2310505515e59782bd1321513e30886170d7550be2ee869b2b912a965528aa3075a2d0a552c3b707562a92a11c197052930ee3c687851875506e0ff8106a81702dc2ec8103020a57cca4681d3007a5382851c1ff020930ee34d90a2955f2abc61d896ca7072bb45b74aaf8b162aba41ec4f90ac11fe62c48a1e8d6f1a6c3b341b38b8206ca191c6b70646596c35b938306461fe441e415583ee05522bec57d14651fe6a6e946686471adc19185890ff10c8e35b832327065374a2e53f38082052a9f5c6710d3d4fa6118823506694f7e33d92c4a7b318ec32d53bf966a0afc5b253a1968a4e6e15f8b2ca7071adcb2e858914194bae35a92eaa6cb1e4c8b2532b945215a45155329877a2a9a5c0cb810b1a160451446b78d661adc35c80810f264ca449d8a2f0aee160c5c3916516f94ca635986b70d724b7e04087930b1215ec2b78a2b12124594514516f86de0a0a8b4cb5106862d128b2c4f922bf15842ae8163085d44ee209840f0ab9410611a84130dd61882806c577170d40161b5946f11ab092c46a4909920e2424310493b927224ec3104f39807601f2796c629259d1fee3fd8ef78b063aa62c48b7c98c31bac2a44c49846608c4b0f41398272287c514813b13e93026974856295db268c15e8b3c955f30244cf497fa22609948b24729898a265a040c72901021e343c28a3527fe1ca43fdca290af628ba3aac09705290b3e393818703671d543fd81b281030b3c04087290ca628ca394c0810ca60c8a18fc97f06c60d5c50f42cf95da020435782cf063e593c15b8728863f) (ReplayFast.packedGroup 6 0x1e3425a94eb0ac15b5626194712daa07fcb6b56d589865b4ca3885610f165b54b6bc45510395b560fc84b70b555b4e2af855d03fe1e4c25f54718bc2178c5c645d1898651c42f285e10ba2312a4f1c4b92bd61ab44f184d5188d519625c84bb0f1a5192a38c5a30b4a1e34a3856d1a5e64cda39cc5e50bc2258c2f38c270bc6310c4b2878d25d613f4a4647358e6a1ce431056cf8c5a147c3a8830d26a55b3606584bead93204c79656c7a7b2196c31f84be829b0054010814cad8b18f43888620ad8700fca1a54db808a150497653af807a50d29bfc04325d94c9e44a88e288a7179c2f1808d0cde114a27ac63309e94436443910d19f94b5e25b94da9cf7324c37b933693e307244f844f589ea1362370c5e70bc61b826e8c1cb28d1353e29f93ba904714fc4114cfd8bc6178444548758bc6179436e84ec89eb110427a843b1bf5188e2f185e50dba147c31192d709d9188e2f185e10e9a147c2e144f58882346467e8e1109ea337429396c9112e204c46844f5888233f470886311c3a3464311887518e200ac27a8cab1cf6018c6a782691ba220249674dd18dba178c2f2886f111a221c2768e030a3e11dc70b44f580561b742f185e501c237444048811111a1f5427a80090149374699b8f2d060e0bec13182691ba236c49bf8d4e9cf700ac36e862300824c9c404939d1bc207249f9811f1b620bec11f48758dba18c470e8d1918a6183430585e30bbe17943fa8059007a21d465593af0046042c27a889110ee221c70184b71cf64bea9d7c059015e2702993c60d0c16178c2f2886f111a221c27a8e030216025604a802290eb00f436e85e30bca00c443a8809102222343ea84ed09ea144c004810b264e02a267ec6310882387468c8c530c1a182c31186050bbe5a442238c7100b233f466e803d0242008c04193af195600c443a92f31022203470187d5119202740528d7309aa4cca43ac03d10ea3cb29d7c0911cf703dc4e04cfd8882346446884410c62387429985e30bc2204467e88a91116385a67ec4411a3200d418886311c3a14cc2238c7110122044406886f0faa23244438e0308ee32ac67e950b0b1a1c746568dd100120a0405280d900fd33f622086311c3a188c30086890d823642444c5e30bca148c36e888911cd222e3a685c291134ebc27648878bce178c334844a90eb098c03e46e18116113226cc4d90882388a26cc6e11112330c4458cfd007e5b0c74685e70bc6178421d8e3b2d8e11cc72a8669089621f443a8813110e136406c967904c60a046ee8d410c52308a444d4ff111633f473d8889111633f401f96c31d1a179c2f096c49cf7144c2f185e11126229cb648e7b0a7a3a1cb65c1a90b895b262f185e5022613bab61c5e70bc6178431a848b25da330c24384710a263a1c72a81a901161714226910d90de228a445c4411c46222c72a96c30f9a4434746848b1986022c6d38d4101ca00c4052510d8882388c319888b1caa011497685e70bc619a4225887911265b0c45180450bca178428985430a823a1c73d85c509de067c88656c38bce178c437844b089a19a40458e8d0916330ab37c1210045222eb618e8d2d8e110471196c31d1a11cc66196c9088e323c2208e23008a179c2f0966f04c635046d38f2d01ca204444584d8ad9310ec71d56c5ad8e5b1426c56c78d82369ab62c0e51b4d5b0e22084711c451b862238c8e85af1b8416b56c18f660ff2228c66908a120ce31788328be71ea42f94863843a218ab5fc3df0e1e1e7ab5dc6530c9a1882963d2c704c140feb5d831105f640fa4b8c06f00da25c2b5ec7150ac5526e1ca949aad773fd417e90d8ad5b1abc97296ad055d5ae630786070cc15ade37282e2ad6b10dc772550b8c5a542ab59c017019a097c97256b18dce1b8c3cf56af8e221e7c3738564ad5b033414b413180e204c4a7656ab91a618fca6d806325c95aa6320825ead4f09f49f256a58e660e9ab51c14702924fe2b50c7b5269d5a7e318865aad3b1c2c38486208d8f1a8c26786c6a61737e49858d68ad371edcad256998f5e1d9ab4bc4e109295a5611096170eca074ab49c1d301420a1ab48c55b00c210c258cc70d0ac52be60218d4c9307260c57c898b057a2c62b47d1ef0a52472ab46c67508c95a2e21595572d13191c3cf4af5abce196a4d6c6410505261e4d889ac9307261c16482bf1305261e57a82c1130d5a1ea3082b30d72555ab42d4f100464fe402b82b2856b08c415a49c5802a006c03d49b7938a135426389b6a81f503c0765619ac322d32b41c2830c82196ab40c99916ca0b245bf545d8c2a5172b3fc61129b5593eb2791c723de14ec81a567d8c0a183c34f567b80f6014c02c84be87e3133c1f84ba1931e2d341638ada937f01b44df4b61885610c402e881c96872d845a18ba1169d59e602c807aacef19cc34f5675858a1a8c26386c8ac6f175c3b7562f82ca522498895372c6d5606329864d26e50516327865526e504fe0a28003027d55ce31f865e983709cc7964c15835206b48144c0186be0d1c5314389871230025d8cc1b0b72305257bcbb115ed508e3169580a83f072ca114bad8d0a2eb241ec7111079266e1a8899a8d4f1a9ca0f47a38e321e8aa9bc64b2ae5174e39c85d28ccb0f143324e318c5238c2251c5e709451f0e2f387c2a8f7044ca9b4411882251ea5f8c4d517e1))))) (q (q (q (ReplayFast.packedGroup 6 0xd24518483f87c20f6c5c7883f0cb258a2211c5fb07ba0f7c1f083db16662d44211831505260a446d7861718dd20fe1ef83e115da0d2ca2b472b8f361e241f083db0306571457145df89d6363c1ee83e107b6177c9e595150e56060cb068ae28e570f746c784eb1c36177ca8a84e90e560adc15e82bf07c20a4c30b83df052200741748daf0cce080c0f982811a2e03fc635899305a62642395c4e91b1e177ca8a85fb040607cc1ef83e107b62d441218ae10e562e3c14080fe8e570f6c2758e1b0bbe17ec27483df16a2090c1ee8b5b07c20a4c30b8291003a0ba46d782d30cce31ac68b45df89d6363c1ee83df07c2108c5988b2f0bbe2cb4a4582d31b5d177e2ef8ddf07be0f8459783dd1662336c3958daf05a62cb2395c79107ba1e241ef83e107b654747078e2107960f2429387670bb62cd22efc3e107ba2cc41ed8b330f221e241d483af0ed22cfa2cbc01d0022052a275cd8f2a26108c274c3e11a2e38842748cdb06222cb2274c3dd07be0f84596948b2a9d108e2fd829d1ae10b563da86d685174becaf4420b868e090c89e41eb982a3d0c0d58f80834308140fa85ed020a274a08cc343135101360268d38809f08ac9b0404d823201340278e1908e6392c2f6847f1cc20564719849d09163a0c6cf86c116ed05662f585ed082504660278e19009a122c0278e19009a02ce23f87990f0e1b5a027c04f18a63212027c62f007201342f68c3108da03e427186d31c961af46cf8e830cd21a244678813259e20cc13193511ab5013665e8c71190a013c70c8c770c5e00c40268263016603640ac81190cbe18c47418e89080a2ea4436831105f61f5c6798dc5014e00f408f934282330464026415981b232f410281f50d7a056474186d30209056620289ff10da392c3eb85552a8e360a059c5ed02b202cc271415998623862059c6bd1c3232f43698e83092e10142aa88671b062324999404f8bda31c4642804d0fea38cc131803f009e02cc730847d02b25a5c6cf807b04ca015c6ad4159809a18cc131865f023319046cf82651ab502ce65e8e4b040a07d4261849d016604142f68996816703946cf404f98e2321465e8031009a00fc2f687f51c66101c13182290bd211242aa847108ce360c7418e61011218a4335804f266e02cc35e9333118e233441087d50516029405480d9030a273c03d89d100921cac3dd859712ea0b540ac84e90232227a059c5551b0611c4741866b0c5232f40448c71190a00c402684671cc218cc2f687f51c66101c13182290bd617a432f89d30c1e184431b864101b211946ad80a5003a01443e6851118521eec40184eb1ce1013e04485ed102220343ea88c9014a4ccc06c80b2809b32f46c88e19009a392c2388e831e5a203446485551b0619ac31484670d1239843608d9e809b31c46428d911c3255dc719804d0c523a0c23e843b1cc1013665e8c71190a364470c95771c6600c49678811101a1f54464804f0342013474441a18a2653fa027c08b2aee38cc2f68cf319a639c42a780a501b2273c730847d09c63824741404d938a00c4967880f118220443f38809111a20840458407045231542ef85ed12ea0c440068e01261a050c380950b00a2013c0268df1041606843ff81eb109620fc2c594d1102e37149de956b275239c46c184f1071a108c6024dfb84fe56aa6c8ccbd006218bc967881110d6105c63bc52f1d1131c665e8e890c5a31dc7258d9118e215546c1846702fe03847304c779d1218b465e8c771b2309cc6cf4c77811600c496788110faa029406f8d9e98e33864629c5eb0bda10e42098e32986317b47308435088638cc3fa8c8493c718b4ad7935292eb044c0888974938b1b7c36e89759b8a55ac73849638226149c4aec6dd09e51d5e3ab92ce8ba354dc06a96528b031c342ae45039d2e3a8c17d8e92882718fc21541998332104a04ac03b012913d613f866289b308941fd44618e6a188423085a8896b18fca944413832a008a206d47109ea179c2f285e10826309c4ad895d096a25d42818581081a172c27b87150e6a1364310845b0b45160621d844718ed140e2f085e7082612d42f28c2728e2530c610858314f113662818580896b17842f384130bca309c31f84b509b21606388915e89b317842f3841312ba256c2f28c2728e213d439a8621096a457c3868c3109b2116ca4644d98bc2179c2c08c20896b10bc007961528e213d427b92ed09b1104e25a94710ba2140c27b841309ea130c4b1897525da115400a92eb097125d621d84411bf5258ea3884550ba2109c25a94710a0613dc20984f50986258c20692ed002a009497587350c42207433381f90b52121c22385e70bc631f462e8c891c62112a4b1c4c3097a174421384b50ab251c427b841309ea178422084d90e7220740f880cb12ea196c32f89631b2125d662985df17021ed432c879f138a1cd24b1d4d312e91ce63c286ad28ee4f6414087228ba351c422a87390ba218fca9484d88e7317942f084c313c51746a388455096a13d4261843b088e1744a328c770a7a10322e8d47108aa13d4261863f0862003c02e92ed0e72207225ad47108aa12d226cc447088231c225ac5e50bc212d4a3884f509b2130c2e889630b5607e440e873918721bdc5f54963898651c42f285e1096a258c4b284f50f1a506439a44b5a8e2130cb6996d50f26) (ReplayFast.packedGroup 6 0x2406485954f2aaa240448155559216553c26b84cf12b55076a0e93e71203132c48042b5846a08cc1cf83a103f21e3415a554f81aa1ae415a53b98502197a4a0d27122060bec8ff490b928216244854983873e07b49dc83a08337066c4c152bf8a824afa9ebc64104fe4f5aa8dc67f2589545e0659516a63b555407c931d00aa014c989551197ce135c4dc53f798aa40d278fc03f00f51fb678f93f708821fb2a75d2cd238153460d987370e765aeaa64c2fb2a153c7e9fb8f1f08763c8a9fbc43f088e111493952818a5e146494045158a5614a428a9282989f16dc2e085bd189d07ae0f593f697bf0ed45ef54c39f6649a40d49064930708d4119873d074d23be4778982a7571eac9d554b7886a248a4e2c4c109c5210e4e789c4809f18e4089804e9017210c40547f38f1a1daa3efc70f067106be3ef87f3035d4fc6432931a9b1f1e2c3b54bf18bb6152a4b5c7b32b4925961ac836514b1247e064899a92370b1c5f84915876a4fc230ec2c507a9182e3d582bf0d9106ce30594b70365182e2b781b38c1606cc30e85890b1a25aa30ec1b31236161c48f460b8c16259230cc7b72805184e0188d8e8c17187430586190c26162448a54b78aee246aa56c70f0e4552360fe879e8ee718bc3b954818e1e0cd29d6d3ad119550c61148031011650c270ac62f1c292f464378c74958b2f44562547b806219a42ef82c91bf1319e0158c66a8e319a4633c62918ce4b3aa32c7b707f9515e3c587810e45270e31c89c29ab712140834ac19ab62b02a26c32d04bd50fe11194d2a84b1aac49d53b98f021002077c6c500da03ba89dd19f23de0bec86741b38e1a44ea09dc13b0dee06ca9a1c6ad09711dc606a8770a0cf52b49ae4dc5a0c641a42c990668e4f0db41fe464786da1c3c19b81ef0805103e970947e83171c9c0c58b0507c255dc9a192e10c8e103c3cf87b51049103e58294250cfe2c14a1293b929e20f84abb840f1b8950969a085d1056137162e8864b25c20594a608297296e0e746e2540180b23ce25e8c3bb0fb52b163ed8ac517a14fd6927912d05fe49b29dcd46128fe533a0c5c07f0cc61c9c3fa947f27724d340c553bda21e48c41829074a70f4e1c1868ac0a70f4e1c80182f71fdd4e1e17a830f21cd4d86581858914114d463cf859f0a1d4d361128402a6871c9c02c947f2bbe0acc064807e8e4f1c9c03f450fad62143a0c8c191072e1cfa915c3390c8f191c38c9528954308442d98aa09677032c26f81048e4f1c9c331863f0fea2c1433084df25c61ee4b2c8819056e2cec2c3948096772cec52147278e4e13743fa4a1b8b12286a839c5bf04224e1a82bc6470e1a54a281fc05929892bf630084ec8e4f0164393818307b6089479c95f32146245c3fa472780b2103c3da8b050dae18fc3fa952901961c9c33a8afc960b1ab49fa4afd8f6a3ce4b3390a3020a5aec4e381f30dce34e24bad03f12e92bce57e8b05057e2bca208c5cb082140f633886730f3d0af657e8985057a2bca4e4c9c908013b2e5a2898f05862b6a751d3c50c4219dc1584e978e1e538a749c4750a993a26338867728193a0ea4d83f70f3d299656f812b2621295e5328a5706920d0c5ed4e718afe311a730c15f138d392e38695e088c7033c2314a5794ae0cfc5384e3388ae2072718c4570d052ebe1a18bae9c432dbca008b989807300c82f852f20d9300e298853324bd2fe61de8c0297971c3438c837894cb2f2c532835517f11f2683a852b20e5046608c87c89c33175c2a64bb38e1e0cea4e3c70d0ac126be33b8e1891df23bc4e389ae939307c415949c785720adc4e449af935e0b0c5d94169938e1532086c169021a56b270dc51b28f53866acb8293012e0aca231c4631039383e07280310116546a704d331264938069ab919c9be3479429791c49bbf0324159472781961ab426f881c8b2b1c9c0c385949b9f19dcae549819b9e2604037896c9b9f01b40358a0695bf1c6456f49eba3460be481c497592ea443a2ccc59913d5371610380fd00fd36be25596529b3f1844304865a9b23097c414805b0561363e36e950a9b0712ac2174d71862232b26adc2fb061a0c4481e4ac195820be41859200958341b4179904a9337092c15947e182ae1f844cd41b5830a0ed40da4595842216cc2f9944d0b2900163148265053a1b040024ab9853a0a223edcab9158a0ecc56046c78116569a1e6c535297103b60e683cc8183217c44184cf0d460304a1280c1099e217c42e87db118a03b436380a10d0a125269cc5eb287d345e30886090cc133ceb31883d1701336e37282e8997b144c0a7964e990b1b740899510832b065427f85a498ef4bec0a84c718c5a4d32637c62f2971316e01e966e98ab14b4295903898a717ec62d826d1a150fc606083f098631ee41fe4c29aca6522260ac2fd21a530163dc95a495db08942018b8085230a4404b94c8939f099c1348ede938b3b2c89e48b58c5222d216bd22b20ad045e08b82d684170adc10549a98ca2195c31049978c2a183432d4975a07e482c17c9074916b00c4b68465d8c1e181c32e489f8c1e181c32d42b584660ad2433d4892a6e1e8a425c70f066d20fe25587f48e57037c05245df8c52319c79644eb916a2042274c7d7119e4bd2211cd8f0bbe373c21184eb0f361e24395883f09d257146c785df1b9e108c1ef82bf16ae)) (q (ReplayFast.packedGroup 6 0x16dc2de84c71855307e4f48b7907e2131c5c3c5e90bda2b342d78aca96f3307c5bc95490a5633fc7358537170d307e28f851d1cd62e1e23e8e2496f339f472e853508fa384a4f4c3f115562df42d985e916f116ee2108bea89cf18aca02889a87e3139c4f48c1f0b6a2e1c2dd83a90b5a1e3c3c381f503fa17b40e980a1016e267c5ba8b97078e2dac1f886b71725139e5c389e92a92139c2958e7c984b27a460f85b5170e2e5a60fcc25170f27a42d78b87172317ac2f48b84970f159c4f44b798bd615bc61b49e996fa17ac5bc857314511db66df854f1b6916ee2f4876d13d216ec5c185b116f516ee2dd85af172127a64f484e78bd617a45c38b8d09ce2df24f4c9e90eda16b40fa81fd03aa55240eb8ded1cba309423684851c9e1d4c5cb49e98eda16b40fe94e913d2309460f8b7c984b17a45c64c1f8bda16d461984c913dd27a62f689e90b5e16c461284cd13c127a62f485ed13b6133460f49db93b616ec4f4476d8b5a07d40fe81d52a92075ca74878f0f0e17b43b6848508f21a6c24589d30bd239047068e5d0b2614745bd54599a52164c69954499cfa0bec6df54479cfa0c446994cd5a83a33fc66582fb19a95076adf8dcb05f2350aa08c54d2b1a1512502c5d727b527e650289f9075e27ea824d5f70622412234cc6930d321882a05c6950d3a34b29fcc4cd099e30fa9f1c3db0f725ac29e2c63b0c66555c217883d2b714e8e184816f19094df617893a329e9460631585350e9a55d447347118e22057c2af515d90ba23143d086a509ae1b228a6c0c1046a08c49be9181053a42848ae82fb229940ee188903aa7271cc4aee538d8e1a1c8a8c0c2350466460485a82fb23114e1e11a9381a33a479417d90caa6fb08d449fd1b521820bec8ca493b927e187c306861b0c2a24ea9b9c7a90d9106de2dc81b6a6cb3adca4a8edca6bf52dc4ba52f19bb24bc4a93534fa072409417d8fec927f24fc2c58906a65f07ec0f99692a5d733a4974c6310d3d4b9e03095daa5bf1ea4a0852db95d2074a961c221016e1764940cdbb03a5460e04e86810529435e88382fd21ad4596069802282ab13dca5285cd02a906de0c3938d036e0792852d537097a594a78fc0591e3d13ae06f802b09d6306a388c55d29121c441724ea38a7e4f4a734c045024215040a84e638c865a220d9c1b31d45397e0d9948298b706cc62d49a9836626a204ac1b3012911860d984608e6b06cc39a4e5b83665b120ccc1b3033138fe0d996849c1706ccb514de983664df26ddc1b3288d05160d981449afb06ccac04d2d83665a72674c1b32d7524260d989088e0b06cc38249b3836626ca659c1b3289109460d9825098e306cc9754c538366502a617c1b3185d31260d994e0982b06cca5a4bb383664d7a5d5c1b327892ba60d99458958b06cc8524ac383664f8a4e7c1b3258523b60d988ec92d306cc9c9496783664dca4b0c1b325cd257e0d992e892b706cc96d40238366008a310c1b30c412566aac8a5892ab1d3434549538e02180447c4951982a42fa4a7cc7b1a3e535a4a6c03512971b7ca64494983f652324a3c23504622eca4a1c52b2501182e352860a927b0f8c562493987524e1a497c265139d22ce3988baa906700e441947a791661e9a16fc61f05bd0ece38483b28e4f1edc393492baba6314a494c03118e10f3631583cc924f1ee49a749258126526a231c6b108c510362068ce892431034705491d881a397a48cc40d1b7524462068d7c921b1034696490b881a32ca482c40d1cc5240e2068e3e9203103472d48ff881a39a2420c1b3053603049fc47e1805e596a167c5b9059d1e9e33d932e85bf1c4c16f46ab8c224d921d9c61122c90eae1d583b287b34f1c9c0426f9086427c860826f1d6d0e9e065881c870f21044a58349069624721c2c23504620dbca404383881a37a218ecac312aa085c489431b8066351215ac9390c3e183430d86150d55086e30686150cbd084e1348ee08183242c11882332c3e03020f1c785033707c49b540c19216553c06095ab09c5030648581e3018231244808213099a56ac48240c19216030462488fe818355544858235046208cca7882ad0f261e340fc92df074e0304494892703362492060c90b018253c43c992df046608c415681f10f1a1e643c2934107c2183410d894529a62bd210dc90b03c6030410d85891225086e11a94f10f1a08cc11882ad03f20e9c0f894d304362ba4486421b846a086c0cd8952843708d42c5891103370b4c040919c8183078c10d80d90bc2242caa7823104661eb40cd82b505920c74a0e9409018253c415687930d4202f496f831b128d0c76485819b056a0b2411a8233233a0e048bf42b5ab5624f20cdc90b03c6066c11a8231046653c49a082ad0f1a523c4a84213aa9e08c4119934112bd066e3d6821b2a9e08d4164821327ce5024060894d033625642d985b1124219944b040c18b5a0b24060421387520ad449741e39216553c4ad9555125656ac4b386a30bce08d41188233189253c4156890312021e4c3c2878d017a07e40f892df074e25244a783d90636255420094d3075224644b4894304261e9c0f182d323060e1c3f0431b87b208d4118823305921eac10c919d22fe45141c1838506360c7445e55ab846208cc9a05555921608c411993412aa9569eb5283c8aaab183430a82630cbd) (q (ReplayFast.packedGroup 6 0x13444d81cd2b52150c68d8b91110b003c442489b81660134aca82d105f65124ad480b3009a150c712862f0a26226c432886d1b52223440995bd1066563a3c7c78f1a29307e6488e25087238f25c8c79517212fde059804d0a86389421b81591c792c9e437888d2769294e015827513c5045e18a8116948b0c5417681168f2b17ac2f6842c816702cc52246b7816e23ca2f4c62f060a30922aac34317ed0fc632c966283fb09cc63340b381661e1c3ca872281670fc42d685eb0bda02cc12093fb0d6e09f43208a530cbe07f43698e2d0aaa111c6314555ab2231120fec1fd0d6e17ac2f680b327f638f43168c4d0e360fc428985e91c6e1d342aa88cb11821be45c386dd1b6a4d9c71745558d6e17ac2f680b327f638f471b874d0c8209f4529865f0d7a07f431686870aaa19a47144801807a052a3c7cb271bee0bcc6e546b798be02cc320827d14a6197c35b878f2b2210fc4008c1f08fa23ea62fc0b30f1e5644627c43f086e31ca529c3f10b5a18245294c4d816609f41f885ad27ca345c529c63328211e3e1f885ad0a9a02cc320827d07e216b42f584190cbe151c27289d10d6e294c2bb858917d51ade2d6878f0f0e1ada622c54d04f6106caae4c1f99221d346454abf8c82197a0fecc4d183e346c05982412b2631146658d430b5a1e3c3c381f503fa10ec697847d08fe1d9c69e81d319321d3455f4c4d87e216b4622854709ca2742622c0b30482564cac8843f18bd307e0598241086e564a5c8c4371a4529162f596628c6f3cb498f8c74883f0c4c17240b3816618dc522841f0c620fc42d68545282204843088b91008202dc0a54b91840a07d468093b901fd2de6018950a964f0bec1868dac8aeb18b417d8c24883f107c31b83f10a2616b42f684e313a6578c5bc8e6b1c1a34bc6aa854504d218acab58b271849107e31b8575083e02cc36995e30fd92c9e17d8db31b7a110c6344a458c6e16b42a683f093a317a42f58cd526ce511c67746378c6e02cc23e857511f710fc21d8c808c6f02cc23e848b040a07d408295e28aeb02cc31b8159091611c423e8e3d1a46354c7148e2d0bde15d40ac8e2d040a07d42f485ed11f60c446718cd31c5e164c59389d10502040247dccaf006218b42f4823d10221f9c3ea88fb19a638bc2c98bec91f732bc1f885130b5a07d40fe85ed19c6074c0d48a450fc118de0ac8d231aa638f43168dfd07e2144c44d886d102600e42d685452ad636d4a9d857584ca3652059c5eb0bda23ec05984131c7902ce47d863701661e1c3c785ad0ece0fc4289862d1722307c0ac8ce31c6e334c3a68e2f0dba15d437c88dd11be21bc44688c90aaa38a42c98c2188a200244ae45558aaa31ec6bb4c1f8bd617b42098dfc972323ec2f585ed17221d342098e36972318dc31683f10a26226c43488c1082a23ec2d68b870a8a17ac2f6956b082636d25c3c62d05f6521a47dc637016623ec5c38b91080e0fc42d6854528221394ab586d9183e18e46af8d511a9200e417d9180983f18b411483f10a26307c44d8e1f1b660bec38088dd100619a43358e050aaa35d260fc62d04522194434880311821c0417d8c4d0cd219ac6db85551ad52e46059863711f6101c11483f10a2616b46b28e8f1c4a18e45d6889b10ca504436c8b90970f02cc31b88fb080e08a41f885130b5a504436c8b87175a1d346b28e250c72226c4328b91900619a43358d86970f02cc47d84371c3d23ee47d8cf919a639dc2a78b911c9e119c21d8e6491f71e1c3c785ad0ece23ec67f8cd31cfa153c5c885931cae10ec2338e6a950b310c2c48a8491f71d34400c5eb100222566258589151920062f6856f084230ca2bac5870bd615d4625463781661e1c3c785ad0ece17ac2f48d431a0a34f4665874d0c6e056469184371a36334c69994590a9e311231bcd431a7a1d3461086250c6e55a46914637983e08ac40040b38166350c6828d3d0c4a08ac3a68c1f112a18dc69495691a4620062038639267518de6a18895045634f431b8800912b1b7436f8b871a6518de2f585ed0c6e18e42158d229003102460f8d430c4a2004401889511ba320c47d8d332ad6507260fc6690cd634a42aa8d08816702cc314862d1d1d02ce09680b3183e55ac66a956b1b96044401a83f10a262ea411f8e25102205643f38e3d028606a4662847f087639aa60fc12d183d02ce09683f10b5a02cc272854681670c4401a80b31ab2357cab58d490dbe371c47d40b3825a0fc42d6854d06220fc42898c4f04c609946d1874d1c8223ec38186010dbe1c6ca0b8663016632e4ab58ca09b6f17ac2f48db726ce3912720c311006a371e4728813047d313e1f88311006a144c11e880f101a23044648c4f0e9a313408886df261a36feaaf86fe989f0fc428987010c021b7c3468c4d8bd617a46e393671ced30ae1868239101e203446088c90e02180497a4c25913650843b94c218db21b74ac68d32983f0fc42d68546970f55ac6874b79840a07d42f6810713a6320256bc6df11f52b4e11586df080e18e4312874d2c75155e98d80370aad17d62fa877295970a3c1e449e9a7f230821f8c7870f1e16b4612876707e217a44f48b79183e2b2c56b8ad3189e16f434d8c4c95a717a42628ad295af16bc2da85b715ae1a6c56a4acb970e16dc2f485ed159616f46154c1f93d22de42f485ed183e) (ReplayFast.packedGroup 6 0x82e5378a63142a082c52143c7878e15bc53b8a891482284c53588fd14c10f1e2bb858917762ff4592820b18210646a62803f09c259b4319865f01fa119c23e847b08fe06421cbc9f50aee2ab20c8c01b00ae006472f8663002e0e5c0c88182872f036400c8017184206461ed969b0f6e2c8c55d8401072e06441e393930339308600d80570032397c3078017052a18f430887f500aa2c6461087810f5e1c849828d491a7a0b9467583cb23e5352686990d1219e1d346a1cb970b1228d269ecd3d1a8634cc2f5808922f9350e8e991492ce646ca69ecf731f0a59cc7bf4c218c7a30843914d33811617aa697c2290e9a201c33494171f1534a686990c921a2427c86790cd0456201a610c61100ae015400c837307be1c1c6128b2307360b9a403c6250cd210242c986dd100e180c43b88931841349621d9126809f1b74312808b005e19a40274d23a23a10ec8884d1b9ff6345621d8ff688bb31240118511015e066422e809e97af2f642b78bd69a1f0c2c18690389a133d8487a81a91fe134160828489015e151c09280229a0325f45a54b1f924610ec54f407b8c6633fc01f8b1f08ce137426080d300f533fe356947699f35af458c8cd899df175ca7f472b804e1caa26fc4df260d33aeaf783a099c708845d94ac19582435c7f94b1fad9a59ea58ecb1f09a2131c4c496cd16392c7e594898b098a5b3458f4cdf9cb6302266dcbfb0cee124a0cbc28d032e50ac1584cd98c66198266bc6312ae533561c6933099a71e7c645960a822f0bc408b4ccb80be016c1034cc582561bac66b4cb985fa570265ac1bb040d32be2b0815f02a1329601e89d8921f243c65290970a6a41c2652c51d0a3e41d2487c90f2135328604d8206993318b417c80352a0a4ecc472881318451bee07b80f10df6081a648c6290471013602693e2991701349734c83809a398a640c04d25b531e6026931c98ef0134b5b4c73809a40f2636c04d26a1143e026850e98d301347414c67809a31da148c04d0521318e0268cda851701341454c5f809a5aba629c04d2ba12bd60268af4812301340484c4f809a5ac2626c04d2d15311602692c68fbb01343ee4c25809a5afa60fc04d2bad2fde02695e68dcb01343724bd3809a52c25d9c04d29792e460268bb2824b01340924ae9809a2ba2591c04d26c52c86026931291ef013447b4abb809a4e3a4b4c04d12d12a86026931894f701349ad49d9809a4c024bcc04d25f51e7e026879e840f013410347998442314a055c04d2d6202aa2b3ca6f0ace29aa3c3c7870f322c8c2b98b208f3315fcb2047879422284c2b38a148edb34b439146fb809a06ec98045ed809a4b9c217451b8d8207f20fac009000602920acc74d0df61a320a0c031005e3fc2080c6770526460c3ba404d8282110402640b38dba013a026c141086e05040ac80b3009a17b43fa8e2d03ea146c65784811c6e040420241f5828210544bc410182b217b43fa810110da204c99b8d2283430eec4314141816601340fa848703ea1db43cc87870dae02cc02681f5028212243b681a0828307d43b68e6b1cca18940a089d91cb905060fa876d1cd61b74059804d091232d40ac95771c5a153c28c94ff0a8633ac089802f028213c24ecc1590166013429e94fe93a34d1499a45eba66e00c4a8c41f582b204042f585ed299e37f40fa897d8ade162452848fb8c22182432f478f8c72200a28dc0b3090601320acc51b02b21e3a0a0c1130dba144c0808897111a1fa446e8dbf028105660ac876d11f631e20c3c187154125e6059804d2b8e25e47128cff0a2e565473e4979ab8e02cc026852f0a32337caca8e128a3702cc026843f088e146c0ac959c92ef349437f47958d261b5a3c7cc4f0a3516ee5eb842117a507d608085eb0bda16ec5f141018f1e04040ac8d22820304043c7815919c60c4471e410183ea1e3c08080b3009a56a42a1851a8f1f07d4059804d11f611ec627476d816611ec026451b82b231e42228dfc840b073440041f58a3607d44bb876d13a233fc28c878f0a9208123c7c5ed0fea338c059804d08f610ec675476d82021e3c059804d0bd617b40e6803d2b52567c2a18db3086e533c6da451b92ee04043c780b3009a17b428d81cd007a567c3fa876c8a3707d42f689d10a9e1fd467141f592ee17b409694470fea07d42a4851b0a9e38f41888d228a3725dca23851b040b17ac61c858914f507d62f687f50166013423d81f5087638f4188959883eb39ac1888d2e82a717641e941018f1e02cc02681011a86372c6fb830b19fe047c1028abb198a57a464881f50f2a054c0cf84451c4a121c23d8e8f1cd618a4070817c8f2b003c0228795183d08160808d431bee0c2c5fb8cfe83eb04046a182731b5104064be878f1b5a34541888cd9023e02cc02685ed020200f43fa8de502a2150c21b8de2820325e428c897d1a2a0c4466c80b3009a08142f581f518da2e446f1854302b2122423d8de5194a37ac080854f01c227625c8c97d088a31b24bec30d061e25f46658b91001e00f43ca966897230c341878ccb0f1e343c059804d17221764acf4b91861a0c3c665878f28a2343a4bec30d061e332c3c78d0f023e02cc0268543008a05424bcc9771a6639f41868dec92ef02cc02684e52b2a27423c7c78f05ee0bcc6a1489b92f225dc2b8897c8f1f0b443c78cd50166)))) (q (q (ReplayFast.packedGroup 6 0x2de44a5880f101a0a6c14e8601208a230446490210e0623e43a8908f1a3641920cac9fd04fe098ca7f85130fea036403984ff20f2404c7fd81951ea200c447e84e50a7a1084846862d0e3a05fc0be92cf129640840d68809208a419440a838d13860c4ca8e48fda9fe098c7fd85130a8e121c2d2c46f21221c7447e4195891203c4057847301ee3fec67394ff007e065427284211a0a0c1c4964195a102423483c908b0a9e164c49b81950b4a008c0fb855f126924de5c2893712be157a542c65929ba1f7c52b887f17c60d54b0344ff964a2a1465684ff060e2f9227fc0d9021227f413f826329fe144c3fa8fff20023fdc7f48cc70d8208ac02886392b463fac11984ff1e7a03c4057847301ee256c7fc8125100e3ff227fc23301b2098c0508495190e027425286810536256c27f8298995b2c9454289fd01b209fc13187f529fe122c2388cad1a29346e33b8b88995b0c1c31682391012204440a87d5195a41dc7a79011006205fc05282cb203e020c14d94a8995b0c1c316823910221f546258f3f1e9a3d5440788c1101221bc40a83070c5a144c24e8b6d1e82270c16583151e8a1c7433b829b17121c0c3a88f48989700c46fc4b2581b227f413187f5200641fc592848b08e23d648448031093a022c05287cd0faa21bc408844f0bee4b3a592c9fd04fe40643fa907f0c7201448018a8501b2042413194ff213a1b040029023190e08cc14d8b25013a1294aa1895b09ff13fca724b2593fa042484e827f2032400c0029023046633ec542807329fe00fc24a80f101ee3412542c9fd04c653fc28987f5090e14f4244846f2146157c68d96630e3623f421d907e91fb18b41838cad037308e436e94f8821327f413f82810fea53fc01f8b2500e606e41318c4b11fa042421d914282132a14568854104c6144c21d90c7239e475431683070dba1bfc46e88e50212204c08b823d233600c411a811f1f0a2a360578022950b2a1438e8ad0950b10ec8ea48fd84c62a3462541b993fa2c9403980d904fe0a043fa94ff007e11fc23d847d08ce03d407e84e111fa06e47f690391e8640dc81783071a6506e613185130c6615046ac865128ae168c6b28d291aae25e46b58023010606e48f491d323b647b42a78593150906e669791ef23ba47ac7c885930cd206e47964d2f860e34ba6b5c61b0c3e2422694d0c7213e18e46944d2f8bd63e1c7c28f731f1a18e46974d658e1a457a6acc65b2cc618f42ae4b25a9fe1fd44fe826305022c94625846708fa11ec23f827f09c61af432c851311fa356484f8fed0a8234a431c90c69ab335646afc3072a0523f628990270a8223f26acd1dd1f2247c433485de9aa701e4b3180550abd312e28990cb235a4734818854123ca477c38e862d060e153c36e86ff11ba2394446881309e230ee001823c91fb46a489e91b3045618e48da88fd2361309e33481b897d74b940298078964b27f44e9865909860ad43fa8633007e4c8459287950f06272a592c9d3056a196466f9662963f1e543104ad1887646a254cc2df179927f603f94c500360644a7f8799110a27f2500c29515a25ae24fed4c50fea015467c96631532122423989fd0fea28048169035205e17bc24e8b74940353fc3fa8191298a015c02987a500aa33e454c848b09122c94390871f0c6603dc4fe8a012cda060c05583db164528062a387210c9a1e54820843b163e403c7fb826514012c96b4d8b2503061ed4b1986d6964b401c8168fed2ce6409a57fc43b23711e56354879495a352a414a94cd0c1e0b5432f4a99a98a1fd402a8cf92cc6531400d94ff03221e644428053020a08943fa89fd00ae1e9454c818315192a66a62801b29fe06443cc888500a6041411281f313fa19343da8a990dae121c34c8c4f0a8d2a660408c3b17ca3fb481c83d3061a40a2546c43b2059280657f84c5160527f6a62805700aa006c00b81910fea00fc03f89fd206241e48098ffb04ca280458c9642940318cc330863d139527f6a62801b29fe06443cc8884912b22542bb856f14022a641dd8a6e912b27f454683bb11292a365358589182127f6ac189fc94a343c48d6826522ad25fe61786d68f4b4b94b3682b288434acc2a0909083cb354c3fa94c500aa33e403f94c500ae06443fa81e50aee15bc53c8a15084225fc8e641e5a98a598c02b8053003206445288a87164a2b446258c27151a30443d2835f03ca21744629675188e4b945dd82b7219647944428beb062240c2546c05300320f6c11287b708022c8c08283d1071e4fcc54f8bea94a316244fe8a13151a16fc6ac8a6b044a041424493f32b9e29426acc86327ce355613582712155354ea62801b032253fc3cc807e9aa3550ca7284a4976f21fc57b82b7058a13145db4cb788763f22656d09521163d4c45a908297cb32dc5a54bd78dca0b924fcd091249e3f6c89692b92566044c1828cac87130e242c4856f13f22a32566c3a9127a21fc1758bd6898f131c5664be397c6131cadb4be397ca13445f14d3d8062252a2d0c67d08c902ae0fd94c500aa014c3fa94ff19f2151c05585a1129133ae89591290ea644025c5cb8b0ade2e5a3f2c08b035200bc05487e5027d308618a822e97fb1cd42d44aad8c4a1d349d6895494ef19a420486250dba4cf499a4191832201fa530c3dd29a21e7a47ed1ab100e46ba027c407009d) (ReplayFast.packedGroup 6 0xc1c0ac843b083e4a2438e81b8883f0c1c31684710472102e40788c10e3a0a7e37f87030dba4a4c3a6929482b3002c08a83070c5a53fc0ca85410a8627f4131851302b2119c2388239101e230438e86ff0e061b74957874d2561056618394ff0a260a7c38e862d02b2102c23f929f25421b74a7c8c90881718b47e78fd11f9a1d3464894f726a505663168031047a542c407880d0dba230446492a502b24a9a14fc30729fe144c23e848b1f96045c94f42498dba153c276421f860e4aec7f181178dba1c745bc4115801653fc0ca85410a8604244fe827f04c6144c3fa8117022a4aac233843b256d045e94b9167251611cc23384711f924a4494e80e51e5a001436088091022045c8c84115a9fe06542a081152552119c21d8420822f13fc2ef4115801608a4a7f81950a82150c08489fd04fe098c2a7843b022a045c314824922d6394495180510c7211fc7e980311e5a1d5c404880f05420a7c3de8815081610944e18317043d092623984671fb645c401880510c721d5c14d829d1aa2464a08bd2ad08ce4ae208ac47d08e24a8a005c7f50016045488d912508ce128a08ac7f529fe06542a1800b022a448488b8467087644a208ac7f529fe144c0ca85410016042408a911522221c7436e846708e2444c88c86c129ae347c4aa4115a9fe06542a0800b022a447c2338d24822b1b743fa94ff0a2627f40058115021209fc131871d0a9e10ec08b824908ce44ac4a794d721722374252888d1be9092636e90a91ece448ca6b88dd11c6237c40a888d0faa2324165824589e217c44aa411788fa11c488e411588fe11cc691400ba9fe06542a085430212144c3fa800b08fe0454251911a822b11fc08a847f0916045c88c9113222a1c7436086690c4a1d3436e94d71a3e1a1a08bc47f022e34920fac639100d045e36e85930e3a153c276888d11ba535c21d92f6801753fc0ca85410a8627f413f85130fea09240058f6d1eb63dac7b2822b0c72201c7b7847d08763da2005c195049253fc2a08543021227f413f82630a261fd4005811703ea446488a871d0cd21b74a6b92f918e907d620481f5226242b433486250e9a08ac31c88f92676231c36c86df102a43844e1811f083d07d636e859301161c742a7883109da4df444b8891111a1f1443b88dd2a4e114437c90bb216243943a889c3220a0c4c3e141178812445c89790af226a153c36e822b0c7219a43128803100a180c53b87cd25de224c16585f109e1002e0ca824929fe15042a1810913fa09fc13185130fea11f40058115a25210ec88b400b921a002c8539113222a03942f785930cde128424f811505360a7485b8677022e34fc4ae90db171243f418183e5035a1d440fa83bf10a21f4a08bc677112e224441c88a5022e170c86d8751171243f208ac6dd0b261c7468e8115112e223c448888d0f8a226443b88a511ba31d42e185c50bee17f43368749034a068c37f824528e60d0c2c741158dba164c68e84ed12ba154c2a8811512a621f44558c750b8617143368749034a22f24a9c7d703e91f0e1c6948a8cdf164c072808b089a21f443c87d7112607d44ae400b9a4a002c21d90aa8017321c31c85930dba002c333866f0dba1c742a7937d09da225c44687c511ba0b2c37c829b08761d4485c90df17124402124d4ff0a82150c08489fd04fe098c28987f5223644dc8998f712166164c2a78831049211f4251c43b225909267b8808b227211445c287c2832b04244fe827f04c653fc3fa819508fe11ec23e846709463ffc7fb8fe91ff2400420380510c72092480147c390fa21e43e688c70f8a224c99a82cb09de17c616081f4849319a411585130e9a23e440386252676231c7fe86d90dbe20547f782490256107a251c513094642148438f4f0c523cb4407880d1182232484483070e9a254a10fc7c302f2038c0d285f107ce087a251c51309463d643a2c5a50e89321e2a788308e8b022c01892cf10122044406881510de1f544648c4b01524274334933508a21a3416085b91959128e204862d060e08e44048811101e203440a886f111a1f5446088c9190e00c404586e1189602a406d80e3198e426483e901719ea068c02889c328620c5c18a87ff0f82164c36e935309da11343a487450945331e334933511f20b04656d07b05964052643cf552afe3d5a49bc15b0bee24da27fc88d0faa02740fa84fe964b1b047968a3ba68a25522d2c6290c5a427227fc6010cce13cc2c88464832b04244fe827f04c653fc28984ff032a28ec8098ffb2116014431c854f0b4a4234592848b08e23d4484080310b262bf641892cf101221bc4468afd18e920c62c985f70bf231d441884ec964b4234845908f0c522c9423990810b262e1440492cf0002000c228883109dd2e16437888d08a200242774b25a11e18a424a8f5100621d5c14d829d1aa240822d2cffb29fe144c24384890b4928ee21d819482b70394018815b189524de072808b1476312a0cac4ff032a27f401f87f520f223f46a944ff832a27f43fa84ff20f241fc7fb88fd1abd24b6360961289ff53fc29e84e513fa098c27f848b08e624b421d8421211a423c840862d060e24d63a6952f047113fe27f892d88763fea27fd4ff0a7a139408489fd04fe098c21d84fe91fb19644e944ff8a26404c210908d1ea2014431c862d060e1c7401892cf0eae)) (q (ReplayFast.packedGroup 6 0x13e005847308e211bc000810929fe119c224851317ca013c8788fa7022a067c01a815900125482027cbe516962a8c92585b3009d056e096831129de43040728f60809f43c49258fa7249a05640d4874d102222a42e3400b809e04246fd8001025a1fd4005815b21de43d4878847f08fa3d8468490f7005e022c3348d4682b753fc289803502b220443ea819502b611f4245924b03463e9a0adc311006a056c8d892fd2365056e0ac880d119220443ea803502b6493492a847f1f5a068e045932282b718b4334868d02b61d34925847f1f5506560ac880d119220443ea87e710122054188923322aa490c91f91ab059611fc23e8fa5248a1f8416089548017042400087f50876002a0acc62d006a54f2005d23321da46a4188800b1c1e122c7d1404f821237ec00094ff0fea121c29e848908f6013c21d923321da3e8c91d83111169013e8ab923f1f4e48d4926804f249102ce04586690c4a02ca084c001021211cc233846f08e2056208ac1151f4e43c492681a91c71056687c924f24ae46d47d7925901ca045e0d4862902f904260008109022e43e4927924724ae00d423f847d1f5e49640458f2d0352548208bc47b249d04263fa8ad10fea042421d923282131fd4084923d21f205647d7410980021fd4245843b001743b491d80350d8251c2000d4ff0fea27f4131828104fe0424000800b022d056624e8936822f045c927843b2479045e23f847b08fa119c08b90531fe21d147a341178a26150491e90f924b23ebc929924724ae153c7968593170a2022005c001021227f413f828104c653fc28987f50016045c0ac819520aa455c91a90f10a86150411586390c5a492c924854f0dba164c40384ed249a225c245881329be3e9a0cac51308fe11ec23e8195214243b47f890f521ee08ac31c8541100e43ca0cac1951e8e056c82d41958c5a144c2a0819524a23eb492a923b0dba164c2a7803109da54e496741958452056c7ba8fa31f5207d47d5415b8cd200c479685df1012204440688150faa23246fc88f9058248e4165915882b3144c0ac8115247e48cc877915520a611fc23e862d00a218e42a08fa5248a49040188f2d0a9e1b743ab88091022203444687d51192091208bc2630a2611cc23384711f4e41548ab923521e249340188f2d0a82014431c862d0eae2024924829d111a153c36e918709da16442524115a496119c921400b800204244fe828104c61fd4a7f800b022a045c0acc54308de414a08ac115087648cc23984711f462c9491d400b800227f414087f50016045621d90ec8017000408489fd0502098c3fa94ff0c5a056c00581150a86045e21d9238822b3d1c2449058801700044fe82810fea53fc00581150a8210ec91b411588764142005c9fd04c60424316815b00020a04a7f85130fea002c245843b1f45002e2c9843b0c5a48ec2f786c10e9a4cd42e188a91199000608489fd04c653fc28987f5032a150c2a0800b022a045c0ac80010c5a0c1c49681a303721b742c9821f0e3a0a7c46e88e5111a204c61d84f2843f164c22484c3093a2f842d187810f1a1b5c5f141b988764a520d1c43b253100063fa800108764a6a000c263000210ec94b40018b26068c3608629266a231c467886f1026114400092ce834710ec94e4159822e045400594ff032a150c08489fd04fe098c28987f502b2068c94e92b9257e4b0423f854f0b2606e47f341a38a82150c33481a3252e4a6c948847f0c6e3f220d1c5410a86144c0d182ff049200040018031043e0a842c9845110f2224c2a784ee854315047f0847f084109263348629259e2024408880d10de09243ea88c90116177c6fc868d08a202a435f80e3059d068e6488809049200c40d142498a26087c150847f04921082150cfe10493153c2c98b84843f4adc23f8fe4834718a43348c91101a232434688110faa2024437881518d6022c699845101520b042dc82cb22ed056608b8115001653fc0ca85410a8604244fe827f04c6144c3fa862d060e056412480310116127c11e88110faa029406c81a30cd21ff42ef41a3811600c4183862d047a20443ea80a9101221bc370880f118220540508409043e068c20591731ce61c7402882cb13862de44a5870328620a8418c83170db61d243e088be88170c1c316823d101e23042054249860e18b411c83070c5a2024407888d1182107c124847f08164ac2124c21f1fbe164c124441f901a232440788c1101218b420482290cd21a343a6841f08fe3de47ee86392b35107e183862d255e102e38e95a082b30c1c3168159081611fc947871d053e53dc648440b8c5a3f1c49a8fc482b30c1c3168031081608f208bc115001653fc0ca85410a8604244fe827f04c6144c3fa847d0916056420f830709424a3408b8fc089430c1c316849f1faa3f5c38e854f0dba164c37f932709d9127e183862d0062022c11e88091022203c40a886f0faa23043708c4b0152036c071849f255e39648b681a30e3a0b2c4e18b790e060a8418c83170db61d2445e449f860e045a20fc51308424adc7ed92910b26153c0dcc03115f905660ac8cb702b6039449b85f7189612743e6929717a24a6a0acc62d060e056c38e851302b210ec7e141598c5a1b7437f88dd11ca2234409823d000625742c9843b1f89045600594ff032a15042a189fd04c6144c3fa81150c5a) (q (ReplayFast.packedGroup 6 0x13628980b3009a020415988f2809b087c18290ca801b07d4005833d1bf6082c006804d025e30c4a169321117104be01f8633067a11fc097404d801a11fc105810900160cf4000812d29fe00fc03980f701e230145e683df12763412006c109041607d4131800b067a37ec00087f50c660a7c15a815b18621ee4a16932103e2013456186d708f6119c16f95ed071a003218bca59173e28da006d4ff0a2600fc00642df8c66002c19e810903ea082c32782b502b61ee40268ac30dae119c310942d044630c4341872f0e760f42026c20b00160cf40ad942d03da00040968dfb03ea0a7c99094ff0fea185c05580b32606119424a86cf0099056e6fd800b03ea082c14f803f17d600040968dfb001604240fa820b053e0ad4327833d29fe18cc01f815b08f6119c367932100f22f3400c87a302c20b7c3c586210d0623d4167c5110a8d056e6fd800b03ea082c14f82ce8157056c05542cf867a18cc01f812fa64204bc5e6429f867a138460290a3179a012419c420b9bf6082c005833d179a1e8cb31421fa3c6432c8f08f891e5a06a41248810841718cc32d863d0c2a002c19e87f50416136418b420b8016570c0fa810904c637ec00087f504160a7c0398ddf043e11fc23d846701ea18cc32d94ff007e0f6c5fb83f90c1e144c1678b8900190b3e319865b059e185430881250046117404f81f72d790b3e0968546843f18cc32d860f0fea00fc10f8109053e01cc1ed86330cb6082c5fb83f9000253fc01f80f1059d0c664af8564859f185409683db1a090a7e319865b0c7a18543fa83168417002c19e86330cb618f430a87f5007e1e04ad282ce83eb07d434d829f2d3e18f410587f5056a0c5e01f82cfa642272a14fc1f50d2a0ad4005833d0c660a7a0fac20b08e2121c245847d0212002c19e8dfb000204b4a7f85130c660b3c18b93eb2cfa1a7c32d867711fa0abc47990cb23c2475c7c4830503e90c5e000812d00160cf4084820b059e0ad401f865905420cf49908a98859f0ad4238848729fe18cc01f82cf0d9a0a84026c04d0a8d0b3eb3b967d0d3e196c30b87b729a61c8c0f680790a8e1c342d480190a21082e084800b067a082ca6e8c052b4a08941fd969f0ec259f2105c48b08fa428c084848700160cf46fd8001025a1fd4a7f8633059e0c5c30a82350cb60ccc34d820a862f122c23e90a30212121c005833d1bf6000409687f529fe18cc18b820b0672068c31e87130d310c5e6fd8109007e53fc3fa8001025a002c23e848b090e0b3c319869b0d2a087a167d0a3067a1f7c1058695056a0b3a175c1f304060412167c33d0c662f3414fcd2d29c5082e319820b0c361a7c32c838712ae244c1a889448417428caf986330f320a7c19e8bcd07a62c6432c96770d3e185c33b83a505c62b34175820a8543193c34c429fa1460cf45428bcc8417530c551419198020d1c1a984c5178d0426005833d00fe08dc0c894c5003637ec02987a50fea015467c8001007e042431e9305041508deb4d8c050cc502ce244846f0165082e0b9833d11e2082c39187b5078d04be15a896106720914024c7830f261b5a006c00d060a0c2417790e6801b00340b9812f1fca3db40248f98825f04bc01a823710221f9cad681111f3a3e6c97e8f96825f3dbc7ad8f651ee23d9c5698f5e801b003409781a90492204447194ed21ba449456b9122849300bc3f387d52c0504be89092ab2422012638e8c98801b00bc204808b03ea092411b8811101e1f9c3ea88451896580c06c800d022204bc90d919f24321c74a3d8368801b08a4024800c849300bc8718249226e05cc6104049809201e2124d0a9215e07d60b987e48167144c29e847b03ca07d401782a10492348c89590ab2226449c20480b2849300bc14f824885430cf4096817313f10a7e0b988e884934ac4946916d25664a7c8ef86250cd234cc028863904d6177c160875683eb05cc0fa42458346015403c421f8cb6598c30a8cdf2d7a428c99041f59ed23f6c4748fd483cb0c14184912c8373548411b41a38fbe0ce431e865a833b2edc58e41958ea61d4495c404f85720b0c5d1400b80160a04027807e82b751bc2648b7481571ca44cf404f8c6637ec0058281298a015402981910156041411281f329fe006c3cc87a5002e1fd467c80190002056c2438cef0a7a172c0278721033a197c0c18bf70e7e1fd4a62805519f20004096889503ca065421d839112462f8a0cac7f5032906763908633050253140c8801b0c9a1e5436b8621185e02041b983d305ba1fd4a62805519f20e240cacaff03c9013e027866282b718cc096854706fa1c7c390815b0cbe1e5431084fd0dce1194550849482b718443268bf70a22167c3989677092902ae0058281298a1fd402a8cf90032000409694ff0c66122423980f702b6198c32f966d0e3e1c8430885470156144459187910b51056ea7f848900160a040c894c501ee122c00d87990c6637ec02987a5002e280400c8001025a013c32687b50dae1e542a3878d0f362b0cae49041164613f40ce83a1075207940408be51a92045618889ea809f198431d88e106f9002e005826303221fd46fd804f08762942084c63319b2197c3da87950ed9013e876915304ca46a2005c001025a0424005847308ce11bc238804f062253bc0ad90f521823d8468490f7014e1b043eb88cf12a9) (ReplayFast.packedGroup 6 0x2e7c5a24115825a0452012c0252c090ee61dc932916e1216642c82e094a3210c8608ebb04da4282109d0c3042644fa497c6af1501210e421892f04e609c47674923924610dc4ba494f87220b8a498ca9915f91aa65288d5515ad13864988ed704ca3b1226fc39118a5009641284e10f6a098c012894f09be1aa4b2989328d53098c012894f0f6a1b5c3548aff2836251c67484df0e1e0cec3758b5f15692bfe1318025129e1ed436b8b05156b24cc012494f8e1e1ed41ef86d30d9a31cc4a781032836122c23c894719d21b9419d90a50fd9253e3da870f07be31cc36686d30c9a194ca60966719d22bfc372959725b24ff412e8f392c49252e1e98ce3079524cea448a2a804b00941318b21004a2ad440c48e184862d02012c4e10f6a1c6c55a8263129e194c32687fb1456144c38687e307b6089459d915f07664d5c4998025010223846399424804b098c865936d23ca4674a6096670fea252c0128c08926724cc58f4ab5904a2ad45d7494f8f6a08c441493fd0d5e5a8474492e315fe253a55ac26307c60dca515ca2b156a28ba59dcb3b26b25004a8b4baf8f6a2ebc517938d15692ebe3da938d14552eb61af834714410ed61da8b5a973f0eec5514ab5945640321dcc3b9076e2ad2515c56f0b1228aa542cb9f088e2a125cfcf15171310fc9304b85ab4e0f4a592c38b06712c565708a0706922b724eac9d516292a2e56f953715152c56a9b870708552c3e0fb809f12c114362868b1a95070f7c4b08023040e049c19d489b983e226a53eca7d14fe16c45414b0d942a2c5c1a48b0e8e0b2c541a48b0c87f72c8c1fd438b8e0a0e2a590c7b906f2569258ecc5f2d7a18821b0c96506c20d4c1ad8a7286c329641b2836114992bfe6968a6095fb473421b91c495af432c8a2826723592b4e86291cb05f64662568c3dd040d2b365848ee29533110421d91c2915f00ac45749cba982272a547c029274529a65349113087e3b0a542c43b1e2129de253833a94d3111c21d8ec0948701149768543092928e621d8441221128deb35910a940319fc3cf49fda36e111477049f998522b7a4f5d6b30525279681483112381276e75b8443218927368dd8ee1088646da4d7cc492c0123c631495d888bb03dc47841e588ba0794183909085fb0bf486a495d8dca33a24abd15f03fe20724aad1830921254e0ff868f0565254632987b50c9a1c7c4b48a610795026e04d9644929f0a5cb5686412d652016a4e92e4851f0a3c1c685f70675155e29d8556862f0c5c402835d175d20164028a468ab315643cf49458f2a0a0a49ac63107b65a6c3db871f18e61a7c3ad8bf70cbd24c6139826d215d244e318883091f3290cb1c8bc091eb4f9438348f181e225e44ad48e98c5618bc5d6913891bf152458d8a28918714b484d48bf924625d421c81dc917b18c4b4f967d0ec21d6c57a489b818a305244cd64b1bbd225e62d828702491cee39b873b13512256ae48968911f18fcb5e487787ba1e7c35fca7b0d7d21463cb82010ac50e4e0b88f0885230e4c14848398ade29aa418cc730d3d201e0568de8900b0d1451c48038e9230923fec69d0d2a17da3fcc61b0c1a1a7a2a7c0170a9d1f4e22c881c8f8b07cc10180fe8f871ec41e947c19c124c423d2cccb04b11e6611081d28f2b190462246038eba180a34bc0fb01e6081a348c6910f621a5c3ad87638bee1e7a3a4c78b07220cda3a2c2af0562016cb54473f80b6097a24fc017093d1ca687c90d505fa3fc238bc31124ad1c4e3d78c24865b0cb43cf4711a6ae1c4237cc537121d1b6e487853b27b915565ec855514dd1afe39b8620893f003c24f46879a721c54310466f945230342b98c0e8acf159c2bf856d182116be4ed85af0b622782336c6ed024a13e40b34637939a132c4ee46038ec61e7a2fec5d7092d14b629885330a5a4a12217cc83085d17de38b87130c4116a64f2889a83331cd40cc85a88be319f43cf45df8836008a2e2c4830a99168e59388648b1f15145c04553935e0aba2a8c6770c41153e00e81668a7b1d941e944ff853603041f08677054e12921c9c393040d13f63ad87610f3d13c60f98203020d050e547814289df257c4ea44edac36585a264c649289912961d0869e89471ebc3b444a184be36ec4b08206893f006471f41d583f207c40ea440b8126102ca34449daa222fa222ec1e51ff5116ea3f84e2809b0134a3f842184fe107e000818b00f5102e0498b210386017c5c843fb82ce081a1fcd223062241321e3c3e1054e190432d83a19a5a25a2082c22502090e2661883fd0f6e196a1c3c309220d0cce02c89c085bf20744e942cf823e008a0adc74d0ea6470208ac11512a104260298a68801b1ebc005c9670ecd0006084800d009a53740398659001637ec00094ff007e0b7c167815a85bf04b44988a25168a4b0c09a8aa6859f02046ef82cf06aa230a167d39b16990a7e1aa833f1441087e43f8be306aa082eb038a3083eb4e845a6415b816604be3fc8b4a81670c1418490d2809b0424006865903ea002c6fd8001007e4c8403c88fd009a122423f8473017650fc0598019056a1adc0408e5e8167478c86591e123ae00d418295310e9a4792026d4ff0212003447e87f5007e01e402a8b1900a6006432c81f504c6002c6fd800109c602cc15a833d025a18cc02684950f6e1db430b845b059d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d444e818b033a0d8419e807f21462c6463694c10ace592cb6641a39876064444e819d0c6201fc8518361067a062cb38865f034618443208a5f0fbe0b920cec89d031606445af837d126a0dcc1ef871f0e4217c444e818b2912067461d89172982159a48bc18b2966060a0cec89d031606445af89350cea18c461d82b50cc634b41b9807f21460f7c31894c12ce2424c0ce865f15765a343208cd8913b0644865889d238a47946f88307175122760c891c5219618bc8d6837d06e61c3c03f90a3128e57cc7c4803323ca37c420b886d10265304b388acf11a240c20c8ca4b03211e1e1ed8801044633bc9e442eb97aa293c1af8b0083232b5444e8ad5187601fc0c882eb03165934b6642eb80fe0bac85195f30322245c11096711002036456a8bd117f2510c05984410f0d2f4603f81911876067631890932ae65b320c8c07f03220674a60818b214630ec6568b190cde159e5e88566833b062c06c8c3b033931b633c868119b5064603f90a315aa30ec63689310322594c9154c6d95aa2fe622091a695ab2fe403f8ce32cce59c456a803f07b6428caf98225122e5304574893518762f8c67c87b706da31b44988cf5088225d2636d05718d933e65c08bf980fe338cb33967115aa00fc1ed90a32be6089448b94c115d224d461d8be30416509c263813519f2062c3318b1917f133e6220902a99730f6c0408cb88be319e42f84cf587b602045eb4cef837a3202673c0cb0209338e1be83730e1e24d461d807f2cce5304b3895f321462b3c671818b19ce0204b664ce786e6062ca44807b2ce253045fc856699c7338c03d893099c701fc1be94c106e61c3cb3396712be6428c567903f025e11045f04c5f98be2c725fcce9317f1337e0408cdba81a060a66cd317067531b602c95df299e31b44e34acf87be2b3a62fcc5f006e00cc7a140b381663fb4183903883c712ec0f184b88d530c3c86941a38cbe19040d186a929f92f6e87881e52452493cb079054833b18c4849865f0c82377c0ce4ba7ac12281a24fc081093e060a586c2f7061a437a382cbdb056e2e9a0c8c87f03221c12567d591159e0cea57bc71306e524d6525893494833094b544935926a124a44cd3d706e6226249ac07f195a30ec52082250f6e24d42004a4199b201fc8518cad161a062c58c8c3b2126377c509caf70ade16245098a4114d5336661d8631157d2c365868930996f0ad44b44b0d987632dcab94acf807a2b3cacf470594ae1c142658b0c93cb27948614cc78fea24c265cc4fd274932de3188492995b30ec3314c318f6e1c3c6184a4ba07e01ea1a7c34f14952c2e585899899231edc9c64bdf87be1c3c6394b1da6aa2f7c08ac115269d1b2e3658b1c97eb00e45fa4c87963228aa62cc7af0ed51d8e1ef8762962b49a47eb81a72119103e20794b29557510c2a681eb03b22aaa174d57105d115b62b68b1497cb00e462c4bbf8c1e181c5f2466f8c1e181c32f45678ace19ba0b4cc6102d12eb603f80d91efe469c0198bad086e46a25d6cf7f23661fd441f849b261646aa44ec23700fd1e1e8e48f83218a472c81585eb02e600246b8456d975a2d441a68a248acf144c2b38787058a15b45df8a948adb15b4738466f913a19bc162878697eb00c401a8f4a97bf2f7c5d4841721a6554c85f4b13a06214e48f24b0b96fa135c5bf4ad598920412507c7930f1a1bb4638479d8f3a32e2382ca0f16160d2458943478e0a0d1c5fa834d14512b3e1108ae8898f2b3c2638ad4990b3214b474a41856e2902642c52f0a56471a62acc5527ee14cc8f74c758c121a7a635cc71097d31a65d582b298bf3e0c017902a98b300cc7ae4c4589ba0e9a03bc01300ed0f66a9b864b07b130ee012807e8a1b144c2864c3186da589a205d533081529863da8a6094a70c1c5294a8f8a4e2a3a163c2c922b903be16380ee83670ad40d944efa8ba13ba150c2b5054130be3148dd8985353c472f4c21ab56051260fc03328bd273e15a89ce929f1ba44a7407b80f600020cbc0cd032d1a6615a869882bf057c72540ef89aa03ba09dc3bd027530461ed8c68981b149c64247398f261ce2602c7192c5d30065b28ae505862662577d32504ae4102461c30b061a41721b0c36115dd1f2629488c28a5b14b43e44bf997a2185c0b44beba282099c86248c38a5e230a5f2c61719b52f868e590c5062240aa5efd1cb233243144a6902a83cb0794a774bd1892611942e58498979f4b645414b17861a0bdc8714b03960629bc5ec8359162d2c0e5818a1586aa0d4c50a4b0394aa0d7c5814bc9866e4fa44b048f591ea198237cc5210df24a0a5e3d1a7175243025dbcf0504e643c24aec7b5046a1b344ae41938dd6064c9984baf806231622d5c5ab1d462ff2531c43f244915566278560867f15545d78a55067e298a5d7c34906aa2f22508c127040d1c163828a10973f37e4a20933494bf297c51b82ed240a10dc9064a5f9472110421d82ed24050d1e1af834714bd2d7e91484372469272e03e805913952cee776844523952c86537857718212c7e5ef8bce87570eac5fc4b0592be158257fc5890af628a2270c4e11dd2451c13490ce8db74f7436d93ef121d0c7e18f9622804b00944124afdaca618fc3d1842a95af03f407a8206804b196401246878d0e1e7a55acd7d1575015e12085fb00ae51546654a99969e) (ReplayFast.packedGroup 6 0x28668fa90eb05f648c21ffc3ff14c63bfa509c26f2cb1159e2b3834684ef09c413b8ec294233c2c8ad826d2365282e319950693f318a451d92ce93e710c4209805d1c65275e28f8aac92cb259476f49cb81024ce24b8cf0502e24152405c369101608f237dc6fb17b9259622291a68f9318fc2604787a5921e1c3e491c0928f432c77382752359210e05a8a8c84df09bc52888431d6924e69e08ac9235924d631993e0922f1c34218490f8c823642381c5490a9a172c9b346fda94e008a37dc17b02e63a9a324c633157d17e638185f90df9187618692208acf159c50c83451415159e1ae85668b9f4b84a658b18846f2094b028a2b0e1a08dc1a6c7b50e4508de515870d29c60d342d690bd28ae592c39182370f6e173c5178a2509a218722e7c7fb00de054c37d455fa6224b842ae855f0c92532a1ffc445086e3c021a6c8251aae592ca2b83ff069a243ca2b96990b9e26047868f091e161d3457889171469173e01294572d32243c1ff960514561fec38687230f6e0f4c2e78917144a28bc5188a35145a134416285b107a9245e2c4806f172e200678686999e121d3478543598c6655ca1a6c8010c9a2a84384869886830bc485f4237846e1edc612834d122e0d641a08a20922f281c1a18adc921f08dc44ecc911455200633786310d3e197c31e84fc8e0b03243aa43ff904a0ffc400870490cf25c49b0434d943e2b6c1a68b409003519411b43ff804a198ca2b83ff18b2200443380b5016e04bc8f983b92b3e0fe61fc90e890cf200437d88671133287c0378ada90cf0094337945718b24ba447d91f314561fec0af82e510ce24cc3d1931115fa2bbc26e8633093120061ff82368f930c1c861435f82460b9a11bc35f046e2e9a3c3d2c92349167617293571cc10ffe11287b707fd0d6e4b2835b0b391c164c086fb9d763bf4786830d025d1be663884b8883f107c53e452d8f9214b220fc573083d1b6e30b8c74899f082c09a84c6849306a412444cb97d24eac5ea41bf837e132c4f784cf1865132e26584d713ad1aa67ca82fb1f7d19f694382fb241119e65b283d516f9197694282fb240d06de55e8bed17b206dc5f9438f864e0e3c10345f18be20c34179920a8be3443c17b90d8899b24e456044338d7210ca24fca6b0ae229ca20fcc3d0b6230da03ec07f004a133420f83db093e01f2266c41f00fa3ce402c807f01f236646c9843500f6108a20fc07d1e72015403f803b0df6107a262cb93098a2dda20fca4b083d127e24f8f38883f32b403e807f01ee3ce459180590076557420f87b718621004a738923025d107e03e807f01f2009479c849f00b224c21fdcc7310625214252434f8e1e2a0a0e3c025069e060a0e0c1c70382081a1a8d58709fa4f421a3ca59068e296457d835114110d96173944f18a506fe4f98c51099a30d20c9c6a91fd905a6a338a308247048c5084105abfa4b94571407d820a05a40c5819300fa0f6c0df94c51cd201fcb3394c12ce2015444280fd15d206f42af84010f6e598a0dfc07d07b6064c01e810500fe599ca6096712aba03d407e83fb15d220040a881bf037a063c20087830f6e0de45e793310a8901f60c9803d020a557403e80551876198c0b482b500fe03d407e94c111f659c44008bb32b0a0d943ef818b16322264509436586e61c7c5e741938326107c0b441a38db6243c29c86f883271fec1b2882500fe064cb4d8169031630ec2f881a30a924d5c49145f186ca20940c9807f2d3622621b2c169031624ca0c9c82500fe05a461d8193269a4f5c1b2956521790d9603f8169069f02046ef41a383462bca0c9c1690316064a1a3c365069d0bae2a4854d024a172c2884169a98201fc0b496672ce20bac1a383fb900213640e68786868f04140b4803d2aba59c40a8807d00b20bac656880100aa01ec3ef807f01ea03f45d985131aae2c8c0de94af0cb90bae0b496711002041403f80fd007a01f4b3382eb07b62c8c0de84010f061edc4e542eb82d200f403e8059032724cc1b9416994960bac0b48cad00fe041426e8193020a510c1fd969b068e2eb21fdd443032659c438d810501fa03d41b983db0f6e10042f883fb29ce317a2f8d4430e3617c20c9c10503264caa2f8c7f518be4d5c2c042eb82d230eca2196710c62197c30882eb05ca168e08a85f1149d0bae03f8105195a05a426e8c3b0c62197c3089671090211aca2183df269a064c9e786790b3e0bac2d14679820a32b461d86310cbe184484996670cde120455d92eb0eb62aaa0c9c3df02ca4c444fc819315ad168e86090271efe469c8d591b1235e168c16c435f968a287c1af8ada82d359c42898cad0e3601fc08284dd18be1fd4630816929120b9232ecbc729fa2fac5d48437218d168e08985a2824f049c0918ad105c5167e05990c1204e0c448da459d8682299a2b3c96506862c420cec30b03390d4e60f9178846f0d641a98a24833b0be48cb419186b20d4c1a08a5c820b292c03f819d046e064461d819d00fe159c49a8105018a12640408ce707b6167c232859d1576198a2cfc6790cfa2aec32e4191833a30ec03f81912d36198a0c8c19d126a04140628ce72d1a0894af9856707b6064461d96672ce2198c8498ae90f6e0db455d8cf51d26167c54f8b1b11be17c62c48be68acf067403f8ce7198d068e38282c505762e8a0cec1a31876)) (q (ReplayFast.packedGroup 6 0x3cb2641cc830861336e28c8f2499b3110c9054ccdabf2303a663c02519bd25269df8b7e873b25241ce8a00995b412490e913905f24272474c8e92711328611880630045324635d8cb698eb33846ed4c6d8ece159c3b74c698902318615a896718b1236e46d82f3061a3bea54cc3b91531317ea868ade96b73ccc76182fb1de9281650294e2954f2d1456d82c516990ec65ad83b1154d31465a684d1169530ce77c8ec705f63cea3d2c3db2c36076c3d24b0987a60f242eb87332d3105760ae80fe929b238c3f395ac90ef49c48819069129a47fa31bd4c70c6d0ade43b8a72809f013c15b4acd959a2c2475f82651da513ee00e84fb16091c46a44871098570bcc812499b8102266c4794bdd849651fa5ebcea717332f747764acf9732268a2f8c5f1159d2ede04088f307c21e7a5ccd46d17312e5e10481d3041d0676814819d21852d8e5b18bd695af06f40a549b5a79a1cfc15740d7811e035a4d3d39916fd261691882fb23e9251e4a3827784ee2eda3efcad716310af69698c32809f013c15e42b7930a26d415b89a68237054452d811a86c70d8c3ef4a378e9e28da5c6d4af070d28e615a8c6889bf1e0426f467b8162504a154c67b05510b3e11a82ce8aa308cc2a8466d83fe19b244bc021112d128611884a08b571cd42d543c784620f1a147c233051d28de3128c2a93bf28e451b44df8f1a137a31bcb97171a16e455844d793be135c31b487b96e221ec5cd4c3d870e567c8f94c3b870e4b748f94c37967e26941608b9a95af07dc0ff8ad6986b1fcc9f549e98566154c0fc93d089af135c4f441b9806206e2619c09f183d2a8e5a78aa30b7e2d2a618c7832805307e0a4814700452c5633a92e893cf279c58a4c19a73e2d3254dcab1076e2daa08dc11b0ac925ce18b8a9b058225ca5fcc0810aa623ca20ec677083a50a25f9c081055e23ca5f7c99f11872e4c1648b6a8eab05cc0bd8eb085530aa43aa42f785ee42fa1fcc24b0f450e1e1fc82ff85fe230c1c38ff291870c0c180900287f30fe4187c8c321f20c3c7f8461d8c3a4fd418183072201184e89492b71fae184c957461da7ea187487842ff860a0bfc183906c8ab314fc2ac4bed82460b820c6d0690a6649c204fc18d013d2fae40e84bb0d6a10c25eec3111d6d04ae375812b17b92fa6a1191de979f2f3c29c851f21150966970877104b12c4e58991e095e712f4a9b8af297bb2bbc638881c97ab08bc8ce49e793ce530a293cbcf255e149c8464bd1a3ce40d429391ee979f42449598521256d17de2c08d6508521f4a2dac5f70fb516be2d785b4978f0a0403e4bbd838a06f4591445bac3e116a3a3c0130e8d2eb657784be96b3417c188925e937b01445ac4525974640c48ef8525238926ee4dd89bd09a62fba4ddc4d509a226ea5d3d0cf1c2a471a5d1d1c51c2a432a5bbc93721112d8e1ee82e096bf497470a91008fa7008c57787d291f323e42d482c10251190e3219528812b2bbc04a84ba96b30a743ab4b21805601c258fc7372a692b7e56f84452d692b7e771843f2385275652c94892ab1273e13e8abe93072b7c4ea45118a8a21642884737a78e273a216d68701a2035421643a593060e9439b82e4939f273cb2986052be92c5e79582fb1de52c46869914b04d23bb21adc1c306b52c3e4478b192d3d23e647c8b6311f258e45de426d84da0994761405d80ba035a4f7c5d925a9279e0d581ad1ea12166b18854c8557552c63b82ab10b1277679580df1f7d210642082ac8b6b27744f785b513cd15666278558805b00b401b8ea4927b586c49e9616961b0c94aa542f585ea067485f4b01a8c24c44a9a4afba00e069c7b94af3897612e40699522939f4f1cb2989cf2cfe0ab2540c26106de09724d7c1f903e2074249ec147029226ba3edc94302a2258408f833a87370c9c194839b1292081a1d5caf30fb624f41d54259aa6e0964540805b09812bce49e8b1f0fb5262e26984d113152bc63a889e28b37166c3cf4aef819e4592574c05b097d1fce3c287f293731e0c6c744cb97aa132c10c89b8957b2af48fe4add86160c3483a4943802233322cdc6410d7515666a7859b0ab2250a56bc09f12bd2b5629785171cf12b464b3876a959f43ec8fd82fb24bd1ba6a4592dd0dd252ea1cdc20707360d7a564c9610675250e62793d28a2b14544a146c58d8a216a343c7830d0d2716988856a9287250c94285172579250623589c48d0f1e2c3c9868686bb0d744a048db9d920bdc75c46c591b61b12560c54926ae133255ecb0d2bf50d7658b913705e6486a093c12705c90d161a2834306ba2d62556c0172b2d061e3d6818695570064a86476992ce1da254bcc8b040e17b4067802286972ccc1a58b2e951b025c6504a83802643fa53ec755052129ce08f8c5294cf020436b4917828a4d22385c70b122d298e3da82b514c2314a0b1d1c1237e1d348de406582c60192519cee923a210e48e34345944228cc1a28a1e94bf462c28d406581a60192500d5151402572a1b1c1ff161d0d5e1b18a5f06ae29ba52fc35d06aa30622b3c73307910d8e52c8bd906c629521abc357152d0d6e0a381bb1916008a1a3c56706b60d1a52ec283046d20e659085891071155644786211cb61552528cf0d06223aaa284cc4f0a11293e31993e494774364178910e945b28b418382f11d7128b677d82ed1d91) (q (ReplayFast.packedGroup 6 0x28f2059c0f100fa09fc14087a3104a52041c280c1003e03e432b94dd0ca201cc03a8025090211ac0cc836326ce19dcb2585450a2a377c2da8b7f01662f9a078c0c100fa2094a6e833e8183007c26e801f0fea01f4140827f01f2098c06c80f10182020c07b90c11ec2428487690eb216a00cc10240f7824a05045d78f7c8183036403e826301f203dc07e80f5018204940a08d6d1efa46244bc817d13b2256c0cf8513029905060bf8f7f1f423dd47d180390c7226f2060c0fd01ea01f468890c1214242d44bc829d0182256a07bc0f721823d8485090ed216a0504102d5470c7201443e8824681ef03dc092817f04150496316862f246103de8c4901b2cae4612078c01f00fa0a0413f882501fa03d4039807504c6036411980f101ee04bc102834f00460c641aa81251a2243e47f88ce105f904961198319174a385440882d70faa04921aac42319c225d2092c125112e55146258dd4863325e462d84231a2231d470a420581f2020c00e809d092e0814474802501b20c645fa92cf10221f5443580a51f423ebc98d8f46863343dc7b090f921d643bc7f8814110ee4c6a105cfa11f5e595c7a34123876626a207bc0f10466007c3fa807d050209fc07a80f900ea03dc4d9812f070e47ccacf94510bb253a207bc8e900fa098c06c93cb2bda020c09180f712662e32091d0f71ec243e487590ef21d200cc33484e9014903de11c8811101a1f5446480f71f5a1f6405240f78bd63ebc7d28f9f0cd24bd2078d51300fa098c14088250ca2195c00f80250902273433b82330102129200fc0f1104a007c3fa90a3190d03c605b801f0fea01f4412827f050203dc078807d29ba009418c83b7041621fc5f180af06aa0f248a683dd12b61174091935e876f0c6407b80f1014201f413183b713e24d2c652810b0bf6108c4568e671bae36e401c8816876f01f4a6e826303ca0edc8f290cb238a40c429d85f4876f009433c4319815e0ad407b80f1014201f4a6e871b00e601d4131802512b6225c18c8507041621fc2638be306aa0edc1c38dcd08b9141e52a89790246141c29243198e1a0c62283cb1b0c3a141c53b90f12226442c7fd90df0b7618ac01b88368a0f1874948924f0a0e49b253bc62d0472203c46086ff2a0a1b7490a4a558c3a1e5c1008e2b1b32375c6f385650a0f0f942dd401f80fa2094140964b00fa209400f80212d9a12d452a85071cc1205e18a881694ab0e9c22b89a8803f01f403a8073003e118e15a8022803f01f4412865700e601d4140801f08c61f4c69687850e4529362118e151159289e31e884e93b33854316918502fe3e821a2c3450a0927368d390c1236246d429a8e14869300944ec8349146228744e68a2693b32d5c5a98b2f139b182c9ba943c939706a40dc4997a3963854869498380fe08da49ec63107425a7a46bc63f1b05227e39086d50cc5046608c89868a3b147416c489b8f3e0ca463b488f854a102a43bc86510da21bc3eb8d691bf2126cab048598bba0762418d53515d20982276caaf2705109e2138562865b51fc35c832c836754dc4c1418d831a054c0d98103016e13b20d9c153104a1c7c3908c730cae19440c6802509ba03ec23e952d25d232dc6488081019206ccb00814f110a20f462f4765823e2d8a2b3c5dd0edd054e0a985670eca0ad449e87fa8ecb159c412818d110a54b408184dd0bdb234c64341538ace20940c685ed04424e2c0de865102a517b641294dd031a2c240a74567904a53740c68041016e03ec0a5814f110a057c58496371532543454244ed891a122c0a7885927e503ee02080b701f513365268a55042a2f621fdd52d2c36088444d960081f703cc07d89d8836f19fc14a418d867a009413e8567104a1c6ca6e86510cae0dbc38f8721031a040c276952d036e31a441841b789860ad419e876915320fec3fd854d0a92172c56085ad09ca06dc4318b4487f711ec5cd8876831b1c6c15a802507f602dc15a876915321d94a2a818d0bda2b04097418d95320ad4239848926fe2ff42a384e526ae13340c694c7036d1d96241847f0a9a300c53b89fc8cf302046ef81f48bdb300c53b89cc8acf02b4a6e8824815b09f401280ad0e36194432b871f0e4217b42b384fd18e61d940408c550cf2040c748961b2d2a137423e83c91922587c1c68b1c8cf3121424593388acf1c7c19e888f0206586c26185670b5a11ec2eb86030102510c33c45678f32159cb4c488f8e4202dc1e48733170a5a6455d8483139517b61e983cb044202dc9c5818f02a754b42f68c86815b009445e80ad2a5a227c056952d004a2e04b31888f0cb618cc0a9854c815b235c056941b113f00945c096631c32223c319865a8fe32dac3f88b92815b235c05a827d004a120c4cb8d9f113e4f6cae48ddf258a02b25cdc82514560dbc9ab89c6899f00942674b5996b243ea5c2c48b2c7921de2668aa3031b063443b4527979e149a526c217043a29325b8c78d124a5032552cb3f16e20afc5cd45c588fe17121d8caa5076234c259ac35f067529de0128b34815b0ddc05681f714ed02b634b832712c202b45c2415b8ea2056c8f84ccda3da1d3c8f748eb804a23aa61fc59325e116862d085fc96ff333461f4b3581022d945bf8ddf057e2cd22d0d3930b421d9a673c0250de9338e2ee81d699c30e345f6426d84da3b5266fc629282a) (ReplayFast.packedGroup 6 0x1ce4a1a82b5007a1d1c5d6411780f6007c01e82c1242e10d4a1a920e80f7412c03d8513022e3beca7f85312415045e160921719b20cb48a7804b21ce09a482582c1242e045c9098133243612247ce80e1026104ce825811724261024196914f0096439c134807b0a2600d4160921704522be47ce80e1011606a405187cd0f9e1eec3e381331641045e196914f21ce09a4160921708e211cc08b407b80f6468a08bc46f1f3a487490d80e1022d01ee196914f21ce099403d8e15241501ee03d904b03c6092600f96c283c70cb48a790e704ca0b0490b8efb01d2012c0f1921302623e74245921d0cd2146a098c409006a08a40458c4b0f9a1f3c3ea87bb0f8e204409841e3865a453c77d82c1242e03a4873826508e63e74238921d0c523cb479a881102fa04d4124407ba1ce0b0490b920f234610d4905807b0c5248740f1843d1df5078e196914f21ce099416092170002122c238849b1f3a24dc909407ba1ce0b0490b920f23460cb48a78265086a482c0288639209600d4967875710220a6c21e8efb003e01ec000828123f20c14124934303c6261a124c47308de3e74124921a85830b048d144218c52274441942c1865a453c87382650992482c70a82c1243a120421042c1a1ce0cb48a784c92416099470a82c108d21086294921a8583439c196914f0992482c419880d1192099470a921325fe0b04241921b0a6e1d4c2e0904b2402072409142c1a1ce0cb48a78833101a23243179213266a20443ea880910de20541328f9d084213ac6b482c11df6126c16587f5241d1326196914f21ce099423f847d08ce11ec7ce921d2426486c21ccf2d0c5219a4045841f1012337c43794be865b468c1968f9d0bda181477d44219f3a1aac873432d8d4610846e48439241e018cb2986c30d1e09f4264953725c2174432282b1038222044928c1115760cb43e186628d8710e490780630c8210c4b2984210462439c6e491f9264a54d458f80d501261b0c82580412b6a2e44011895f044a04844e38bcc8d870c140b78a1e887310e421e920b08fe485a210c4210d473bec2f6c27f00f91086210921d0916482c22185ec884348048d190e70c521a8c905847f0842122490b8efb24361b0401582730ea64d1a351c6c304fe1a8a361c07d0d47111477d4605a1ce09cc06f8605243a1a8c9058ba50886204490b87d508d61aae62592128d47181490e847d0cf3111c90b460581be439c139802b09d6306c9098811101a1f2c3ea882d014a001c038817b23f209f4302829b059a1af4324844524151816a9b920f087210f49058467242d17ce4c7896d068626422f6c485242d0d2e1a593828b773c7c03d427b84f601f22a8c1c715c5064e3d987b12bf903f64f28d0f0325019603e85bb0aa21ee41ed82b5004a020436983791576193433994d119d226044ae812f189e2d6c05587fb145651e441880fd00ca20f43e981f703de509c1e894388bd7332cb5445bb86da20922dac67725d11546b3e8c168a4b1584b314507856a1ebc32886570ed113a656e8b58898f572c26340f9807603e43ee44cd8ece1cbc39689a8898f026c0e94463a7761cb43b3445facbe105a1a9d1b31efe0d4c8d34449863e273220fc0312a56537a154d49b05521e7a1f4cd45288237620f5c1eb02450f9e2a68b80876f2a4c0c587708737144c9e7851486c723ac1aac5890fe10d3e659807c869300f43a5431d8736049a18cc6090c0a56c217ec2b512a109b6a3f96aa842f2ecc59a420b86f202c44b041df84da4db20ccc65911e505e604095df15bd0536387946282871b7c0888142824b01f411b412393ea1624558411b80fa040a07ec15f15160de207bc07d020d03d67de84451d4103062f6882480eb0054010815080e72cb44708ada803f01f403a8073104a007c00094ff018213740658473015e2fac0af8462818301f441280750cae007c00084dd019653fc039828121460ad406084b501e3592c25f40c182be20f463887d2803f03c400f80c100fa2094a6e9169144903c600f807d104a537413f82810f4620e2059c5dd0791007e515801f09ba209403e827f05021e8c07a80b30182007c07c865729ba0cfc07b94dd004a295c26194dd01e2241c07e88eb06924dcc22488d9092e22dc2d685f281fb377c5d586ab0ff503de03e94dd0b120cfa07ac0c1003e130c03e882529ba09fc140802503be137407a80fd042a0f9c1f48a9514f203c436488d911064f5407b8a8681fb03d403e882529ba03040bc8a6e81ef1e8c19f40f5803e01f441294dd09ba0c741078cb3016603f407a80f900ea087441c807d0fea214418e870d1812083c266871101ee125c5cb845f0246046a07bc5d90516248a059c01f01f201f4412865729ba194403a80f7063a083c65984dd090211ac3fa8b970166087410b856f14d61c3408d83b30aa21f7a07bc6850182007c261807d104a09fc05980f7024a053407886c3056a16b407e80f501f201f441286570ca201cc03a8281004a137423587f5033208144f68cb32b0e1f7c04f857b182a107a102c7af28161c8a0a6c07d29ba05060128a56824b162405940f78166007c03e88250cae194413f807300ea0a042c487a3004a03dc2b78a8881ef1c3ca4087a3070a0f7c34284c301e21b0c2bd85ad08d606649b3964b0a8a25a420f40f18d421a943518ddf09ba)))) (q (q (ReplayFast.packedGroup 6 0x32d22dac2010cd9091600f8244812b00ec04a435b80820d6a03ac0750fb514f631f89f28a17088440342ab85422c3a11ad54d055504ae11a812a85eb0ea417a44cb8c7e2d8220ec1f1284e2bba1e3c36f1d2d0d4615086d6854f18cc3b4800108ce058a14ac0450a82501a147ce19022a132a12bc69d040a2bd2080c01f0cee1c141a8841d2a2608cc35a81ef0442252c29e869d0eb61d8412b94ab052a04040818011002e007426e847d0cf210bc365850b0a2a252462f425786a219dc382841d0d6a07bc4a5869d04420f241e38257054e0a3a1e3c6770e0a1074a8984ff046e0d4433b8705083a1ad40f783c71295107611286b486a316d49d285b5083a19dc38283512a2613fc1e3823689ff06341b9441d8cee0a5400e942929561c141a885b502061074399848105ca31646cf43518b6a4e9434e86770d6a07b41108351020611f42408c3504ae0a54a1480110e6619e462c8b8084af0acc12b824b09fe0df411b435184661ff434e95132956373c04980b5290a0d4416d86fc8d6b356c07f43c787c219dc0c682830c620f1a327cdcf2cc916ee8f290cb238a46b42d2c3070be9094e8fb862104a60b92267c6772a2629f2262c0c91471066e3d9819a862b215426242ed95fa5222174c4cf17c5087e012821e859b00ac01a8eb0848f1ad4a0c41fd83aa12344d740a5a8fe192ca594005800a41d42228246800b400c0028467211211ec84d847d213a11fc7ac80a50b4a07f2002c0051d66111c84840a5800a3acc31980a504c609a455f901883fb022c7968c270cd2107c2dc8cde814b0014759903905d23d6406f80270542427435e900304e6169460d8811101a1f5441682cd053607f40bf80a50cce408c041829485d3400c0028eb3207209cc15085a500564b3c40688c9213a1af4174933521110ba6174847320e90ba60028eb3207209cc15085a500564b3c40688c9213a1af42219335212211b48444247800a3aca08ccabb046d02a6131807c800b001483a80a908824242002c0a92122007c00085bb0936098c13f8281200640e4a3f901920ba091c84e85a5000a0464811823929be0e1c1768f5900f60e34a874247891611c45bb8f58823320344649039200618a43608005266a408c8c190888153007c054907508fe11f400085bb08ce3d6484e849b04c642246b490032d9221f2054c64f003e01f4131827f0502400c81c901920ba20cc40488150e8e4c84054907f00a218e416589c3048e0a6c1898315204601ec174838d12e6519408c40a980fa400c81c827f203220cc408886b0faa2024437862f0072007c02c883f0fea2704844849b1eb2022c6b494b9089a02a484e85b70902426a327c01f0c9e09fc03f464f803e1b5436790390da642743b490750e9641fc80c807f0c72014435e8cfb04c60a043278655200641745d284211012422440a89c3048e0c54811807b0dca2fea3b4c4db00011d2e369909d20721af40c5883f200609fc844842120311cbe176807a83d707640f546e9862217d2366c1d9015618164f381228aeb076409145558c0a154a0b1d3d90f92196a0adc16302b63332292c1cb0edd14766d285231b3503de29280a101ee22b42fd82650a3a108ca0f8ad51c29149607b84230a4a14bc6d24525814203dc4568da5014203dc09e8d8901ee108c17d81bf0be9147605080f7027a108c0df88ad0a3a36946c48d9d0a6a15d228ec51d1d0a028407b81bf0846010452685130a461b3228ec0f7084606fc05088ad0bf620cc408886b0082293428e85130a6a296c73c41bf84c601f449540f78a4a06fc10181f308fe03da0dfc55507c20f6c29288ef08e6369420a87910f36080c3c48b8508fe122462b8d99103a36743a681be8a4b149437482010f36080c0f98e69138e11fc140865108e605745b0881d11fa31fc21f8e2a8dd3355c292cb8104021e5c2a085248aab0a842aa83db0bf609041f085511b4a342c3cd878901421b5c6d0847f084604f401c8d890dbe0bec8c084831b39155613186bd0f361e2405085550dae11fc21188ad11d22e9440688c9090611b470a8e7f266a1a2c729874d1c8d1b46a7d83df07b615b42fd824107c20f6c2a88d8a8d9b296c73646c9806e34aa361c79b0f0a1e4c36689128d57025c154418f831e1ba41cf46a3885a52ca08ec11d15ad054e0a9837c8d0f3c3417d8eee8cf3527c70c458f82e2303218ec6e5063915762ed85468a9f153c54644c98f060ca45b143f18f6e0db4a56432d8dba56ca150c58f0992155436986d10d9a18c415a82a10d26313c1f88687065a15721f8c3f10991163e31884c90aaa1b3436882b50c9e19d43108c4f08e2196423a858e8c8b1a1c2ae44c9804a01fc2644605ad522ab448744c98aaa1b443668631056a1a4c11b84c914565224343855d189e33a41bc45d18876111c77245558da60f842fd824107b617442a88d99004a18142aa84411e3e108a302c3e10bf609041ed85511b3210ec6c945d18402196467982a089931b4c01284c907b60f84571855598ca111c6cc44c98c7e18c433082370e3e1b4c36886cd056a2aec6398ce90dce0cb42388475081315143fd432d8c7e2d844ab855485830204614422984fa19220f1c165163d04ce1898366822f18b4015830704ea08f203dc07b1df60b0433c407b80f60b0400f803d022e482c31981318002) (ReplayFast.packedGroup 6 0x66631f904d071240a42228ead031607440cc834a841b402c14d947f05961fd483042038a6a00120e8c1d120be007c2228eac83e740748c1906283a340a40df906501de41ac00f847f1d5a3d24233906309d63fca0dfd029037e009404084c3040211cc1d3831481df03bc0e8848120c907460f9905f03a203bc2468f4903e6417c814847520c610d483087f50406062a100c01f020506fe0df905e83e7121c077c0ef03e6022481480ef09163d241068ead0c6a0ad426181030446126c2389063048e022c39587cd10de113c22686671b8a188437186e71542305c13182008447130c366420d89163d24814847d08e2292c000906520c6080e131849b040324dc7f941f388fa41920d2c49b126d03be150902903e603bc83281a508f23d2407281fb8ef226820d2c1f301de41944e9849b20be40a48318491097a52ac80e8b6d10fa209c409822d053a402c0fd8af281df07cc82f906920521a14242846b09c63d240ec90630936022c09181a5040211342d985b7133e2e4c06d80ef1c2a3fca100d063011640a443e87d710261cac75683b703f7098c5d28ff283e7417c83480d9020240740f984851e9200ccaa387d710da0f3400241f3a0be007c83281d188863ab20dfc443003e3ab20d5c0452b3d05fe8f18f89219645fc09ec0310c520fa207bcf8920624784188862d027a21b4a5c91c501ee478c23891d702e21f9207bc74d01ed04f60d483110fd21f5c40987e1027e01a40ac40f7a0620c443169337282e203c300866911821c048eb846f162502ce1118372811302242fd82410f36080c36880b301ee04f414196c302ba000209ec0f701661b441ed80890f36080c1ef83770cb204f4b6184e302bb119c260413d87b61b441ef83770cb204f207bc01f02b902ce10181f30166007c08340b381660f6c1f0879b0f1203da0aec089040607cc0ae413d8166022410181f307c20f6c0ae88f281ef0d4447940ed8502292a059cda51a1602cc66883110c5a2adc6c583df07b614cc0df81591022203c19687e71182366ca8f8d89022254144d5871b18ca0a041bd40b39a1636ac6c480f7193a0224059871b1b4a0bec36f8b790a26282a059cab72a02362a044c0b3011203b41f083db027a35bc0bf8025003e13c43d080f70d6e120c6678123035635fa0bfc3e10bf60f6c211879b0f1223cc5c78d0705421b5c4198d85101a10844648d790d1611a43a98d7e827b0f842fd824107b61544a8a87a10227066427640ed811202cc21183dd07c236346b395431b2e50a4a8a82931b423274333862707ba0f6c0df8d0b083e337c1dd83b48113022407680b30bf60f740f981fb07c20f6c14380a103a2048c089829d16622ccc1d6813c811303b4059842307ba0f6c07b81bf040236346858be5193a3684150862f174a05fc04488110faa53cca1b8d9d033e1dfc24084d51b31080607b85fb07ba07cc0fd83e107b60a745988b3304020eb41d7812319c62cfa100c0f707c20f6c09ecdf30f420a8447940ed8166080407b812d084617ec1ee83e1037e0c6c14e8b3101da04f46518381193d03b61ee83e10bf60a7459883db1666189c019820d01da344c1d783e88637108c685820d19390806059842303e607ec14380a103a2048c07681138e2a3342076c5fb07ba0f841ed829d15722ccc5988821075a20244198d12816703b4089828701421e841f083db11e60a84100849707ba0f6c1e583dd07b602ca100c3e107b623cc3cd878906a20f74234932f0791044e0768cd10402108c1ee83db2a3e366c28e8da5022618ac98d886911820c6c364950926a50c6e1888d0a8403108c6c48d0b05f21da45d440ed81da0f840f98201080a36842678d6701ee32742118d0b0c5e06fc01992cf10221f5418d819f07ba0f6c1e44405884603b4685862f037e03dc64e8033259e2034464812d07ba0f841ed820d1ace550c6cb841f2a124bfa106c62f00664b3c408886b080a203446487d5101220840bf820d063503b63c883dd0f120f6c07685ad0f2e0a842e047978f1203dc3d083db0f2e1e445db40ed81ee1e841f083db1d1636ac07b80ed193e325417d8cc08f43007c3e240ed837e36ac211820103e60f841ed87a1099e03b469a8e851b8235fc31782fb02fe0a844d840ed87ba0f6c07647a187ba0f6c3d081cd07911f1e70a85132b511e863c883dd0f120f6c2e0c76707950a262948e14834f069c091420d841a4ccc1448d61063637642e087a1122a1fdca3e47c3803e01e23ddd61b0f3112ee57784ba81c33e3c07091e2834f069c8358f57035a4262074c0df01d23f621ecc55f07b11e3e78c846f1e25069e3c781ab034e3f8a3c7cfb7035249ba3b4c53108451d2e66b8ab28e2b069c6c64407880e1e3a166c47b20d100a61668ffb00523b0a382ca1b16551bf6412870d145501b6131806d14963a9a036c63304c6334437e90351fda4dec13a82310c824f9455f90270e3e00941508895206e001462a874d0e0a151c03689e08e0b00946628115137d1bf623d844720611b96001823e8d970c1413a930c865b203c4608811006a0c4436e8e1b0659117607b845c8d57080c35540fb81ee03ea27dc01309f504160e381048d6b03dc63c467981ee2e42264c793099119b61b7807c884f1c5421344df8f22137a026c01f0099040601281008177010405d81c301ee)) (q (ReplayFast.packedGroup 6 0x1ddc3348d6910fa21bc3eb8813118e1a1468c8c4b1e5a246c344468588f6179c6b48879114e33f444988751cde34dc2f38d6910fa204c3eb803111a254946788295833e0a522f2c44b00a2179c22985e50a5e385c2338d370bc639222f2c44b00a214bc23d85e508d2380a2f2c5e71a32178e6b4887d1026189473d45c38bce17943f544538a560142225c13b00a2112c70e84530a2611ec7408539141633da229c13b089638742338e4d0c66022c09d844b1c3a01442f385e3089a21e444988a710ea39d4a6d8cf708a611ec740444b82760144315852f0e52393421b8e35107e1114644423b88d2385a09dc23b0ef204ec02883cd0c621a142e1862b0a5e1ca465d86d308961b8616c8c968b870f3431885e30bc232ac70b852b0dc221f443c8813114e170c3a08d190c5a1b4c34f866f04c6537a342c05102761de411d8481079b242c490862b0a5e1ca211dc7790eea04ec0288cb11206380c11d84811c9108ee29a86850ed2349c1e6886d10261d0448186310da618fc32f958704c608ec6bd44538bc61784b65444b90ca21a443788a708a6112c64d87412b0d1de63ba813b00a211f431a890b12061de4243891c8ef3178c2f086e110f2224c4538779081a14e4b654779aa0e1504289887512011dd609d805108d6242c3ba847112411dd633a877505424ba23bac7410ed211d448e47698bc617841e685352cc11ca6370887329711a163158033082e219443786e1086e389a1dfc3e5077d16662cc8918884b204c455413b80a204ec212444b8bc617842e14425890a11e4246848b1222240c490891d08a614d4437886503cf0b64486413b890a52ac2f385e308f212f45b98dcf091a1dd2028c0511d1a23fc23e8e231a8204ec72a8481090a3a1c66186e110de21942948c6e82770144746846b11fd01466a0805102761114711413b8276330c23f88fe8277014447f84671caa13ac6d34051991e109466180310c5223fc3bd85e703ce07843bb844b1c4601442348e551ad2324c43e886f0fae204c4329525195204eca5c40518896388c212868511fe125c41f8e3b01520142225c425198623fc233847b1496395474382630871109647f842508fe388a212c8ff084a11b472a44258bce178c334844b10fa204c0548ba480a3189c47f85e70bca2f1c6ee85ed1ac6014431c842510e2204c7968c2319861ad40024715ad360d1a380c74d0a562e1a373c01f2c8e10d2371c219281d1b5e1f088d28da301f456f44fd89fa5802366cee70d9310fc8e646bf831a0a0a35bca3f0b122ee234bc3b7007a010407f4691804a007c0c686628d1718a4a0a92ce84832f4412090330a3e0012333c081056223ca32ac7290caa001417cc2f900f5195617d903a8a431884a4d424197a2148429c91ea835f0904774416b82d605bc0d744ff9dce479481890cb23be18b45474089811213fa12bc08904ad153e044854e85d7022417541538112054a322c089177918860448a8c81f3022407c42178112085a301c0890c890bf604482fc8bd702242f540ad811202b20c6c089031917ee044893c8b83022444d45b78112320a18ec08906390e3e044838e87f702241fd45b3811233822cdc089112915a604489448ab302245f642b781120ada2a8c0890d210d6e044835a8a6f02242cd451d8112156228dc08914c5143e0448a728a130224284450b81122a5a1afc08906bd13f6044850a86cb02241b241c181120702278c089196d133e0448ab4894b022427e44a18112180a231c0890d2d117604488bc885f0224217443581121e521d0c0890741108e04484a48843022466544058112334a1f4c08909410f860448c8a87bf022464043dd811231da1edc08918e50eee044850e876f022463343b58112318a145c08905150ebe0448c528123022404843ad8112313a1d3c08918990e260448bf6870302245e9437b81122c8a1a8c08911ed0d2e0448aba863702244b4431781121e7a103c089040d0bfe17f85830aee30e217fca870ad229fa137c07d04dd0846934926524de440c49691bc836b16fc108882f26f206d2101c53704050b6e1838004859b2b844318aea8553262c4c484d516510466044811885271e2c35f429188ba01f2066c0890f721abc97289c9019a0aa20d0c5bf03410a1e3d780890e1a1c8c00f818c84d7004c16d8bc8848f196441242418a563bb2111c7670e62118a106c0890f4e0acc14841f38a5e14c400241d186264d5a0ccc199087e10dc7874199a4b6111478840efa8c2057c650404d81de41ac0cc905f1fe6013423f906503a207cc83186690bda3ab428d902883e7066482f84730099074680590290332417c026847f20ca03bc8358ff30c52099436081d11d5a00ac967880d119211cc99a906283a3066482f804d08fe4194077906b1fe603b4239904d20c60bfc496404d9fe6066482f80ef20d63d240e88ead0002292c24d902904c609fc0268f2d20162024410886f157235a40f941d183a2111c83241d19fe60744139902883a3066482f82cd0332417c077906b1fe610e423390628333066422285ed1d5906662228ead178e066421b906083331114756900b205241341358ff31066202440a820d03a203bc83584b5031618fc3d18199053a40741118389171e460c21090628447195432b8972833340a42228ead031641340cc8657062d) (q (ReplayFast.packedGroup 6 0x2664a04885710920fbc9b28069145106be036807d0ace07340d781d713010b360368567039a01f40eb93a71d962d2443381ae84331d6c849834b06f9064615283e8820b0454192859e80db041403681d7274e57f40c98ecb01022b8c1c183c507520ad410c81911afa0954b4c83170232415c1ee85db29fe248a0c8d5fd0326299c2618ae306c206442d693db06a25ab452783e683230b3443182c3133d04160eb806d032602049d395fd07060f1415a8b6b020a4cc41d783dd032209566be8c2483232dbc2b88b670abe2992082d3a715c201b40eb95fd1d9602045718383078a064412a81052d5a20140ff86070e1e23d212ad3a70706075c03695fd01023b2c0c98ae115c6064415a825505a20d841be865485a335f452041918322195417e8374843315442aa406d879a04541c183c5266210941c183c526620f340eb93a704322d945708bf1130201b403e8b9884334e9c0eb838307520f1416893310baa112c1e6821907d6215c424855d07dd0fae1f594091429112e4ca899f132626748339408884b177412043ef878a2d741d482d126624d742ea8b7a879b14140eb898f0bba2b6c3a0871b00fa287c0348ea71dda3adc77485390bf253dc46843838ace0d3c1bfc0fd025d0d3e0eb93a70d3657f214ad0cb20622fa48f241d7816e075a0a1c0350285075e2ee81d70442007cb00961b018e03140e98295183e282a14ac01f0442586c0e981d71cd254b409b86150c36183430f847d27b6158448441d78bba088414a82b525a6075c1a79600852b0a5404083c5004a4e9c1bf8497279650341b1437f81021bf42524295803e580406580c7018a4b4c14a87610eb610bc56f42c5990e209214ac8250ff61ebc2d0423b8392149209bc0b7040102b609b80ad0afe267a056c0ad0a262bb4056851304760dbc5c0423b804a04dc2bf8aeb17260b145b541b1804a0204553891f03e904de0568a2f12da04dc9a6857c826f00945188081144a23ac162891f140d02b628980ad047604dc51785bd12da067c0128a3100fa05a496f82c5116228949bb822503b604e41bc80a103621edc1d48400826f02b411d8513010201f42bf899f004a2e4c16282bb16d62ce4112940d03b60de444087b7080230445e5932a815b0a542bf899f004a04dc289819f0102053c5a58585172a0dc43f88a9b1bbe013413d80ac852b28bc2de8513067a25b40128a310f524b7c45d8861143e0fbc5128371170108ee503857f15d507a61b78b6283cf26940358a3483c318fc6b284128277010400c814b00c2006402081bb0386142a028c29503d2078409d823b197e079c028847b08ce32ec8868cb0852b07a40f0823b03ce014423d852b197508ee0f4847f03cd07a60f381e1027601440f4823b052a144c1bf8cab1c3a385c29c8cdd1a320e0c404939d2c5a37821c1c86f08da221c7014295852a0dfe222823a852b07a40f381e1027601446558e1d06fe385a11dc1e903ce078409d8051047632ac70e8e17052a0dfe886846d1c050a5611d81e908a6385a11dc0510a5e0dfc0f481e702760a547408d37007208ec1c1429586fe04ec0288425006e0a54644813b00a200dc14a85ed1aba00ec1e68e350b861ef49f843cd879a50d2212c3cd06fe109409d80511a76332462e8cfd29262f1445180591a061ef42e18d20884b079c09d805100720a5467b86b51911103613385a486ff01440f481e1197614d41bf8039192d0f360f385e70bc213745ba438388da392214ac62b05290dfe028862b03c204ec65f8cbb052b117c67e423baafa221a0f4c1e703c204ec2418469197e32ac658888710de2194370852f00a1079e0f080511216079c0f4823b12020a54490853b283e103214ac1e1121612240f3423b8a4608ea0f4c1e703c2242c0f4823b891224820f4c1e700a204ec482862503c2242c4868039082e2194437888708ee240a0f3c0510276241448e845303d2248467e88a710d2079a0f4c1e112162474229813b120a0144239910d1205078609d805103c2241411d891d121a07a4480852b19fa22ac45388a91026232c471892918f61c041c1891119aa246211dc1e100a204ec482890d0476248429780330c4a105c436881301420f3448181e91202234499b840d05f614fc2cc423b88de240c48685e71ad221f440987d703d2240401888d12a4a0a5420641e983d2248411d89030c4611bc48e423b8bce35a443c889310ea178c48641e9806622220f0c051089618942f281e10066222420b872910d2229c67e81e91c8611a473741e98bca0784028844b0c4a1ca40f4823b08d233940198625082e21b44098729088a10dc63e8e27007a007cb3c8d2704c62e9211dc0330c4a105c43488a719fa21b44098865104234dc99b892905f637bc6e1933119aa0dfc6b08d8083d3014422585e503c200cc312841710da204c4688869114e33f40f484691a6d07a60198625082e21b440988d10e52349a0f0c5e5089601440f081e908ce11ec11d812d084908ee0f081e908ce08ec7348ce4884b349c7248ce519fa1094468423b83d207842f2844b00a208ec72188751122229467e847b1c9108ee23381e983c2380c2f2844b00a234640f48e110c4608ea0f4c4691c2e1d3467e88ab114e22a440988cb11c624a463d8b871bc235cc66a8db083c31794028844b0c4a1df42f381e103d2) (ReplayFast.packedGroup 6 0xad403495c90ede4f6c0b383c5013e03ac6cf82e281d7033c00981d700da4e9c15a80692b921dbc9ed816711e6167c04f8741033e2f348d891b52182409c8ca862d0a72050a067c0cf01d61dbc1e2823b03ae01b49d380f711e61d040cf84e3092a4f2c0a340cf81d61dbc0e281bd0476075c03480132b924f6c036817f039e15a414186410292033c33d862108b213040b28430829301a4009806d01d61dbc9ed817f03ae0ad404f93a701ee23cc1318149008a11220e7c2b5039e1d1c1ef41cf8cf601543104149859e2f22075c14901ee004c15a845d2c9603aa0bfc1c5037a19140b0856882931fcc0a482b502fe0b4425f84b908f24b4a0bfc7f302920ad424292d308d60b7a0a4c17f00da075c9d380f7002601a413182b5033e07540a481cf06920a0a0a4c8f30f0e26dc0a491e50a5647820eac1d701ee138a0e7c6950ec206f40e2875b0a6e1ff421a417f80da075c9d380f711e6004c0348263033e144c0bf84e3029105fe0eb89d2829316ec238848b06a103de03482b50542245a036c5dd002601a403687930f0a572435786b30fe6052407b881f11aa092cacb84c7066a0044ac282830c12091207bc06d0026020435c86af03ae4e9cb258bcd01ee274c8d640f78d721abc271406d8bba01a407b806d02fe30849a4417f81ee1a6c03641498e6656ea07bc5dd002601a4a31824b27b626e41e2855280db209403685dd00d20ad404f80eba816129204fc7af099901b62ee80690ede01b4308824f13d20acc96e81fc80db17743b780692d3e195c6304013813e05fc0a480f7002601b403493a70bba57240e781f101d60aca0e7c1d301d652420d1c1fb09a613545c9409f8292004c9d3837703ae027c47983c500da068c08a933106520c9c2b085dd0a8e15aa0d1c0130a0905fe0a483c5002601b49d387610eb605fc3c985c1034604541bb871912b1068e0a4809f078a004c03481d7274e2fe407588f282ff0524009897b0949027e34d809f029201a415a942f02cf128448b414981ee01b442c40f780da075c9d380f702ce0f140e7817f03aa4cc40a488f301aa274c2a39681034611fc293414982ce0f140ea933102fe05240e793db01ee004c03681d70e82067c1288bf10516138c99881ff096215942b5428ba6620904585829484a34cc42a38af883ab05240b381cf01ee01b4034826303ae067c0ea811504a211fc4dd8115219646748188b1311e24c3a128c06d03aa059c0e7964f1c32168a0eac17f01ee01b40eb93a711e6586406a89d309c62a7a0bfc16700264e9c0e095ff06ed059e2b3814981ee004c036806904c6075c9d385dd02ce1d840ea814913360dda0b3c1d701ee4e9c036806904c6059c0ea876b0e66373c333814981fa122cb278485137605220b3c01301ee11720a4d1e5028b40c48e286e9219503de34d87b100d20ad448b81452af5004e034814903ae4e9c1b7806d067a098c15a819f05420a0432b86510e3e0c6c35080810bba1fcc62a83c502ce11f424580130aba547408a89bb23ca432c07b8ee68027122c23e84712b12004c1a882e102fd059e62a8167051e05fe08a89ba82cf0b8499880191cc2317a0a4c069056a195c328871f0bba166a04fc5dd27b501b603482b500da027c412414793a605fa04fc5070cae194438f81cd0b35015602a949280db17740b389b90fe601b40a4869d0d36027c0eb814700d20ad49d3828b06ee0d3c1688d9f04a2522460f85110e6251d21a7c2b526424ebc4b0884e85171944630416780da1a7434a869b013e075c0a38069274e0f140e281bd0eb6081c0b383e106f6017c5fc8ade82cf0ad422e89a906de34b4a4585b480db1a7434a869b013e075c0a38069056a4e9c03683c5038a06f43ad83810516081c4a195512b2e199c22e89a906de34b4a4581670dda156c56f406d8bba075c0a382b50fe601b4235956305bf0b44260406d828e01b402081c3076d01b62ee809f09221a6c0eb814700d2098c9d382df0cce01b46428b0a85bf17743f993a70c9e460c399866505663164968409fab16122c2438541013e4b544dc85611455027e2a08147090e1a6c245847108fa027c34a863500d20ad41e281c5037a1d843ad95972852081c00b9479085e180c2a7824b064e1ff43768a38813f0114034826303ae0ad49d3819f0cce027c1a882df038a06f41c0802313a60f8425d42df8fe60b7a0a3c34f090e075c9d3869b09164b4c1e28761028d0d468f290cb1f12475c316841e828f11f402281f9056a56240a38e0b083a23cc4e98365270204ba1a7c1d7056a4e9c34d834f11e6382c3fd434f8d3617740eb81ff00d2098c1a783512ac612c41624351892201b44e980d3096e524c559434f8d361774034826303ae0ad40e48479090a521403689d309720b4634a869b0c7e17ea036d1c523ca478429a8ba280d301a403e834f00da122c34d84850e950b364c09364843326049b2812e80db01a409293a706e60df438787af07b601b415a86310bba0864252876307424b54396873311da561438342198fe601a49d3821880d301b42b381cd2b92049403e823b03ae0ad49d380690a26051c1b9837d0e261c6c3d7825509be2604afe82239dda3adc76e8d3d1d2901a60368567039a075c9d380690326300411181af94161452034c2cd0ace0ea403e81d7274e06bc5728b7d16ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc3c6807d080a2b7a07bc01700ca0acc03483f50f6e0c74005809b04c601f41fa80cd01fe03ec08a812e81c7026c131807d00ca005c03483f500161edcb36847f063a0acc07f80cd84c601f416680cc81370194131807d002e01a41fa800b020e077c131807d07ea23ec4dd8127088e4d92034c26304dd0196131801700ca0fd441480690d5e17ac07b834a80d3098c00b806507ea002c04d80e3001e108408e8c550c9201a2071c2632d51026e131801700ca0fd404d882901c64b8403e800b02ae4dc44db86cc82af0fd404d882900fa120c0ed84e281ef07e40fb878d0a420ac2071c26300fa08dc131801700160fd407b83c101c6539c2f540f7802e0fd400587b7046a0454131801707ea1edc00580f7037a17aa07bc23501c7045444296a8802f005c3db94030016098c07186412d52173c44280fd1a01038e131807d04262c4409780fd291601ca066c98f16822d2c59682a3169901ce18682f6802f1edc20081ed002e0e7c1d293571cc228aa00bc26300fa002c07182130f6e500c00b8119139203dca8d8072802f098c005801700fa038c10987b728060334a6693df00e7165c07e812300e62bea066d4650f6e10040f781ed0f1a0e8c9ab89c704c6002c071871f019a10ccb3682630da1005e07187b7080208941049403002e22145ce80fd01ee1a84a6686af28fe26dc0f585ad169a352c5a540f780fa1edc08c89c9036d038e3db94032d5222141bf409b84b2026c9e3882881371a0404d85ea8017002c032c2630249002e032800b0f6e098c1b680f301c651fc207864104525aa42e78259003211a422a88fb073614444d340f385424c22071c26315260196005826300fa032c112933e80171edc00583fd01e64da403240db81b6067452840db9d7657947524065856a098c03e8081023235f4a6883d0801703cc15a864d04c60db438f800b125e0d2c4878a610cfe0902005c71f06da0cf40798653004a0ad4032864d04c601f43db808114ce002c4c0811914c21cd41ee80cd15520774281812d01b626444c6899304860b4c76640db8572038c06d8b31143a2cbc59b83d702ae062407b40cd819a4d02079c26300fa1edc07995a504ba0702079c28f04c6020407984e31bbe05a42c48b3905762e4a079c28f04c6138c3db829707ea01f41b687a501e6036426194d9015e11fc07d8123015a0b6c386870905d63aa216dc0811822243a14bc401044a138a147c36d04c601f418a81df10522afc9b88319174226045ad406584c601f43db806505420a3c18a81df0c62273a147d5a50383274c13b406583820ad403241c18f6e1b4c12e406584c60194a0581c084bb569427141c19972558a09dd2b50e9e4ada082d45301d503e6080940c81d30c3431686dd2d9e164c46e88e5111a204c37284f281af18d4a6d40bb84e20c14a76406189864ce403085d080b7130c0c58ae3296602aa027c08100b6013c24180b701f632f4034c54d1d51016e00f80252a5a016c348866305061e4cb2a884e80b7009400f964b031a19bc31d952d009e1e4c26e86bb03b6022402d806906760204082812e80d30324b258325055a01a46b28cd501020dfa034c7030a1a3aa202dc01f0c7600940c6866f09ba1aec0ed80c929b251dc027878d0f0a016c44293ff2c162a6403440b9816e0fea034c3d30331016e0a782210d2d013e3c98785004a570c00f966d031a1c8a005c48308fe04ec3da82b5048e1b3c027800b26824b940fc81f101f2297408c871f29a22802005c2a10f6a0ad4329864d0016091c03e81190f1653441478a0103e2016c39f8403046e194c32682470f6a33b40748b430331013e15087b50906009415a86530c9a136c12386cf001611fc09d829506961c7ca8d94d10e6a097405c80b118120b44284851500fa0a5c1958b0d121e035c05d81c106da013c03442d18a8a0eb42884297848e142428a86b715ca009427085af05722b7a12ec2b506961cd40058a83173a228412e8297076a0f4431b835d09c22b6a14bc36d180a0f4c57183ab04261d0a14ac247004a260a149c24700f9013e45f804e81af016c06b428f8f6a0ad435782b114c22802145cac906e504ee26d9653090611fc3da8025056a0ccc52e864d0ca61b3c469841306961c7c8af873500320eec09d854c84a31e2c38685b6848327ac14b4061856a2b0c35688d300c24f1211dc0530981015699080552926014c05d4205856a136c3e94203963e0a0a0d3c1d9034d07f61018e1483f7203c30087be83af00ac60340e9856a0f2c14995f081c303a407041d5806a056440887e71012223418889e312c616e498a41cf807a524c322814a833b0c1416d417f910a09820b5c5ab2ab5059e5ff89c080db136c24c403b80764c8456c88b900d905964ed90ca8037006c3198359276e1ed4b259457271a1db41d384db0a79052619483310505051e22b86f880d301a45a441438af2127c2b9858b18250146028816a81ef0144a5140eb80a21ffa067c9c506ed01b61bd89c080d3067417a8c2b1fd9004e2ee80690d36033c0eb806d274e004c03482b5040a23cc2cf850480d3004c03482b50ede027c1e280eb01ee4cc4992966281ef4f6c034801301d6058406781d700da4e9c15a95c90ede059c479859f013e1d040cf82411692152c4dd829508ce138c20c847f08364a040f8816281d7) (ReplayFast.packedGroup 6 0x3b4085803f219618b40249031062200d429991ad0e3a05cc525863319323034123827f048a0832085d0cb0c5a012481883111dce05c408591ad128e308c38e8a09101e13fc102884502664d5a085c0492062432c773863302e218b418885330422077c21f8159261a4734196810b022218fc8ef919d015a4d5c998904109921c848b78a7b0cdd08460249031219605c401a864104fa084438d893505420864189832517a9086612d892706e90846024903102e2432c3168311006a14cc2c791df198a4674088894d2a09012610c91df0092144c28b8210809308648ef90cb009246b412c91e50dba18b438e82410dfe3b9c472803d003e04c440991c50ee624c4131967884b30c1c8f24049978e4ce402491e104ab18cc121c5432a0d01268658049238a08648ef91e50dba090c8d683070e3a139a121cbc72672012610c91df219618cc02482a123ca04c436e8ee7005609048d6822903be090c9c086c9023e132431980450c7e02b4390959f07b6004c34f4243a3ca18b44f1823d0e822024238886f23ae561c2c9952722fd090631683070e3a53e408b4049a3ca08648ef90cb23c61d340988ee714a646b401586330b5a090435e8247009227e44eb81df27025a9c192811f125e146a120c21923be432c0988ee714a646b401586330452077c4f19381270e047c264843f239a18fc08380ad0b36079a098c633008a007c0984235848e027639c809c843339a499c801f26724ebc498421194164712106ce0123bd082631f80ac840b432c773816f233a0bbc0888263040a4c3429991e4840b432c31691e483ef1d544b841e3928212fa0edc6310159070634d81c0838f00940e0c2b50ebe1d6412b41bd804a0d8a0dbc3030602001204dc09d2c96026a04ec09d0135046608c969e8363190405641a5aa1a0ffa0c9c1e328c1062e3438eba831306f40e28206805b00e40164037806e00d4b2441698c1e181c0564157871202b2093c7af11650476a968b18823326b43314107804a06341ac4101aa82056207bc38f06bd038e185830d0009033601a830b2af1032e57b837c81830c1c39740ad8cc2091c32d4069856a00fc3a38068814b49ac8808a371e2a0844931802b25f9027625c881d0996057c577409b8c66570ca0c865a80ff5184141407799fe12e2036c04308fe000408487c280d318cc5258001048e2bbcb6340658d5e0ad414a834b0c9a091c03289b50cfe1c7c530824080cb1abc01282b5052a1c7c53084cf048e0db403e804705fa2d0c4c08ee0806701940369055006611ec827403380ca00cc82d806d09024152019c06500da415401984831e8d00ce0198627082a0194036905500d21af401282470d9e1b54813846920a6022c5cf933513fe037c46385131d5621bc03b84510b220eec16b406980d211147554069803e01f413f9009204e3fc4419880910de0194036905509c6126c2348d6920a50196036905500ca416c23e809c80cb01a475590271fe2026c7a3806d20aa13ac032846720a501a600f807f014a414404d8f4720b201a482d8ff100da4154131843920a6119c21b904e814b01a482d90271fe2026c7a3905900da41540c5883f04c610e4829409b8136027682790590a52409c7f880651c2a3aac13285ed2011026e036847f20a901b6036904f088e10ec755824920a101b620a806c80d3409c034807d04c601b404d406980d2098c525409ba0aa12047f890590512413a036c441209d01a623e848b08e241547a39053000206947f84065888a413a030c4c3026d011eb02800b808e002c412405b89ba594c162404780b601f411b80250306331c0e3808112a6019439081190e3e19fc02395cb073a2dc4399873d0732118c32496210fda18dc85292e108ee0d740d8404780b601f411b8065010204643908025038e060c4a98cc7054a018406c82012c02130c1148123015a3aa4034806d051a0b1421692e11b5e03bc98884970a3a011a036c05b038e0094663864100c24f2c24b85cb2762197a034c05b198e018403e808102321c7c0e3802503060a94b008201045201a406c8123098602b4b1b8ea880d30204a4d8395013a0f3c250849680cb016c03e8691046d018e0098c6c80b72094031819300b657f457182b50102004c36986530c9a35f412a83a10e8a2b2c2514063810201f411b95fd00c61ed415a86530c9a0d2c38f94d116860f2c4c08ecb1e3a3af417d83111de20adc7564063acb2018c3f782c32729018e4d182c316dd016e57195fd00ca026c052804900d20ad404086610156345c02d86332966103ca3f84bd0d46018c0368b8108ee4c4427d8823008e0812036d5fd0136019457180ab01aa4f1ca3f8069014a1984319806d081614b42a68c00814b0294055409b95c6026c05280ab00c9026e9f68069abfa01a45714065abfa2b8c032806985425a82032c07f13020d841be8f0480c30404663401784c6005c03e806500d21c7c03087b701361aac00580e302320abc4a780cd03fe032c06380c081c7098cb3680e30966013c27140e384c601f499c406180ca098c03e80170016194c071894f00c2046204dc06504c601f400b806907ea002c3db809b0ca6038c18e80618d9e01840ef40e384c6002c012807d0431026e0328263002e01a4005871f07ea026c07180f7020e0ab447d804f024e0332083c7b7041a)) (q (ReplayFast.packedGroup 6 0x4dac0f8863128b6074c30786750ce20f6c40e870d08561fb20e9c7b70ed9073e15092e90d8619cc1a5816880ff12d403f41cb844207e406280c7183e074a0e1c7090dd906ee0079450835f185c16e82988323009415a8247008e0a840c887b1261202ac08586cf099e20920c8c247008e00941508bc713023bac7708eed0e9e350a0a1c47d021504a63a381ce80db11cc03640bd856a2b42058c1891109024631f81da80eb18f40ed40498caa0a24183828e808301d41028075048e02440208377032202c4154804909860ad40dd81c30082028419e835b12c2033ca448207025216a40a180bd0571064652d89c4819f07ac12c407580ea024638f80b1056a01043fd8a2b06b6302203ac1c906fa50ec3314049816e01245e38091048e068a024c0b70162012403a8041038606ec0e482b5039651145e3809106e62584103841d015502460ec8049031a023e137810a80930814024807503920ad404880410386072ca228c4915de50e44e9404983920ad402081c3039601d4a2280911892382c047835b019e2af43888619287623e402440cf83920ad403a8091011e0d6c30c89d506f102460e181bb056a01041038091041501d606780750123072430c40758386010410c80cf0e3e01040e181af00fa0ad4048828b14b655441b98075150206441ec8a0b0fd90a2e38f94510c820a2a10cc1ff076d06be4a182b5035e0a440c641af819e010452d81511cc2072410c945103960ab40d7849d06ba17bc17f41af8082296c0e581ae85731eac37142ad83920104a288abd0432586408540cf8082296c15680ce856f00ac57842ad8ad607240208c31195d086612381c300820edc0a8821905420b540e181c928720df2154c1c9039606eca7441679816059a152c247046d09365d985588047008c1268c2881ef03dc172407380e64b320d3c2a3034d0276050809c820f007c08341d58a3e0752135c4c3040108ae1158406836f06dc18741d78072075a00ec01d04d500fe01f87c2854703e44754021804213ea10cc0250431002e131800a84a708c41294297856a0af2060c0c113090a3e17883091fdd0a26002807b05de19520aac70d02a90856352821527550a161e580130791094631686292571093e2988032834b094402388f3049e092c0d2424f8102003c614811f13d1069634a869d2c32004c47980470102003c15a959f13d2093c211837723e5059e66d8f2a812b138c04a401599ae2b7a008c93f01820d04869400f807a011400a800f008e020400882470512069cb0c828f0cae1944106887b050a259c3d7816706964e341a181a4851f00440238247051238842c681a68513011c123801101f200f44758081002a003c106818d050619041308aa5050a20ac07c8ce7057e2cf42c387f0850b1c3c32b831a84df091c0e8425190f608340d3401181020044128882484cf1e2c3a4850f066d09463db87270c8e30941c8850e802300f4023825b050619041238081008a010400a8011001e098441286570f6e5194a6981f10562526c18b876d04a21a04260825d177d096e102804684b32b3c25686f4848b0aa4085423b88ae130211cc7af28160c5a099c2b50266138a11ac0471dbd086635786ad15cd08460a2969a841b2094023820d287e1d0402dc5890422267c012805b0fe1084610c8046841b011c10682110b12086612388c284230ad402380810e820dc43db946507a21bf439d8316841b2da40238741004a016ca6e835483d7011c0f5820586e220920f5c0f903a3069c2c48bee82cf059c4c841a7ac6a28c207cc05b0102011c07c82b5104a1fec052c5d7013d016e4128081281a016c51a8a2f0ff60294049828d1446007c064960101025034142812303a20c82052c05b146a1fec5158a2f008e537451281a70102377c12680c9056a057c4ad84fd0246074441d81a080b7011c00f818d00b60324040801f008e591c6ef824d281a3bdc9b786790b89016e05281ef0102016c6ef40a59dee007c11081d103de144c02394dd0102032407c8263014a252c54c8b5e814b040c28984730912010c4a58a99187a029493641d18102377c26181031102130c01283152d9a02d407741a78102011c48f8a210b122d520b3cb5105922d5a0a2c82529ba04261b680172c09027609685ad035215d204ac9d3021501e6000809d012a00fc23384dd00b201e204ec739083253fa04ad4ff056a02740b38419007e11cc2448c71021202542a3850109f22bbc5f5409588e604243c9803f0a82283c0a2811f0c8602520b3c09d007e11cc084820c828b2c140578166813b53fc20c807d040a11bc098809d03d607440d386c101da007c0a282472c210816a7f82b5040908366228078840b00fc11a807c813b53fc15a82a101390766023810a813b11c423e8635007e027400041d183b218120a2c07d1ec609fc0a2415d85360b2a0a2cfb91f3e1c747bb8267060e057474d811702f6203c4228445088e34341b38fb11f663e4c189814526ae11ec29585191fb905767dc8f9f0e3a0c1c52c8f7704ce18b411c880f1182057437f85130a5e53fc7d8415d9f721b747da801f2c963ee415a86df1f264d5c998870f07e22984b0c8f80828b099c08b8241101217fc36e8815294207447da405980b208ea099caef02b9042e8f2810b267202a40858049206214cc0a2410b8216) (q (ReplayFast.packedGroup 6 0x11c404d926d256e3f6c95992a3035a164c2e388a311562c9c3eb80030d8d026e04680450c6a562c28994db0916025c098809b0166187408940b38e3a02fc085409b854211c415a8f15087e498404d81e103a5023604b808d0ede04c430e8283160d025e046811b0276144c2a1854102d200545e3810b016605d4534809704dd05d60ca8ceb256e28dc95a409794d200ac04b830d146e278c958416980f23c5408580b3171104ee0228b811cd20544a288e61157a0a2208dc015008a35342a19637023649b493592690e9a1c1208dc705022f065409d408d811a282c2a0811a811b09f404641139e0a43c49279249056e492a05dcf152202488493692670dba0902046c61d0216044c08480bb048e0232089c61d0226296205fc30307ca17e4472884710a60da41df817b041101b60288065017e01b2089c71b018502fe41280bf1cd2046c085959106e2063432c81d0817f08c402286331a9a02eca6d80bf1455030e31981b081770a5432440ad8c6602b2036c06d00a1006e00d81d280db02ec0368a4b046d02fe328964b02be17da036c0bb017e01b414140bf840204a414180bb83b202ec0858e6901660ad431981690c06598a05dc0ed031a0dc404740b381da06340e981e106e251fc0894097887e4a42032c05104c6019452581df012e18ccb5380970e42098c734868f0c8208c43198015008a02cc4bf86488167047c192959f158a02cc12640978216098c525827680cb025c13180510152077c319864100c9025e1318051012e01f4085827304c6251c0ef8eb110523ccc189832511a21e7477a409784c63fec525894703be3b0c0148829225a0c4c1928171045e437a032c65f00ca02b2049d45526de15a2046c1f52c3101460858047048e42f402880bb012e09f4914827f2cba05ec7914051812e042c023910b011a49f4314827d245209fc7918117101a2324049918d1bb220443ea880910de20840158e0701b2080405b9547024602fc23b927716da08b46e993a9018606140da8a2f02ea014205fd27b0b7e05ec517408d8126463405d810b008e025c885827d245209fc7918117101221bc32082470462023493d80bf162a49dc24895270b22086405b8636843342f461b85b1141902fe023824701021a542fd408d812646340858047012e442c13e922904fe3c8c08b88110faa11d424692771f76023439540938176042c023809704fa091c04986312b0e070414840938176460c24780bb0216460c24992c50126025c023910b24ee09fc791927d09d609f491480bf02f6011c15194dd02d102fe2d680bb0216011c04b827d2452091c85e827f1ba208645068a1d017e25b208bc11724fd02ee0858081017607c41588097008e092c07c827f1e4609f4914828f0432223c7dd80df0be50a3e085808103e20ac407c8097008e09fc791827d2452442c4b680df1f76223c8378305143d02ee04b810b008e092c13f8f2304fa48a4123817b0216011c0d394d30689025e085804704c602048b0910b05520a6ca3f82af056607c40ff80d1012e02ec00a8281270a3c8c025802b0eae18e44699272817751fc14d82b522164584131810b24520a0c3fa92730596206c40a8835101202ec837800f051e316c9028a4524f10aa60858047048e0a941549229221649fc1838c188553042c0238247054a23cc1b88258854b007c35f423989a2042a0a0c2390281006e1ac801b0e160d32106c02504190a6607c836283eb009407c81f4852352ac4aa428f823e0b3c3108840817b1ebc05e428b808e0dc4067428992fa0bfa00bc0172c09010602093f284df3ccc51b8f30821351941b8810884af0ad40228e69160a32bc2b089ef0b2d09162cf89f1002108fe223843f246908e6268833e806f00dc7fa42199e4605bc8374135826a00ca0b1c47b08ce3c240b18f02839f1b0485e416388fe11f474c8f0b046e098c21c8eba81a74d1411f40bdac961c8ca2b823927b5005600a8247043202f40e880d3021608640d140d3802a0a0410c846b08fa138c00a827d0c6251fc09281cf11e6058c048807503fe034c2b18c5e8433005400f818c841b0a8c1068aa4817b00541b880bc84133a7c0d68f2e8237157c3a1407786f2005e00b8372802b005403b86d303b101de00a820b08fa076200ac4c3023618c415089d300ee11c400a420387621ccc54c411b804a080c08d848b008e01f4012874a802b011c1508014840711f410541d38c6608220e7c1d30c62082c0e78651178e1c7c278808115bd074e318820b06de074c0e78651178e1c7c35f84f1095e558a0e9c2310c96595458f86770845049609281d30542080c1b8820b808e005603e801480ef335c03b4203824a05140e9837106da0a8423e8047002e09120e9c2a1017b04940a281d3019e025434e82b5017a120423a8d9f01221be205ec125028a074c06780950f661a7422e8401041602f20e9c1cf024b049434d96c10f661d6c15a8256824b049410181d2841707bc2139662840f31c44a08c6a84070a84b3e41d383b6195ca6981ef056a1edc10181d307b6415c1624203840618c415282072d8205a434f4207854a1174101c63128b61edca6981d303de07c430786750ce20f6c386820308fa207421582c484071edc9b581f12b4a18c4a2d820b03a6081c33886930cee2f7c101894084170ff4150845c840f) (ReplayFast.packedGroup 6 0x18bc01c8f1b1c2a3c7428380ff10f61bdc07d4107820e044e12380471dc1041e0268ebd0cc6098c05d8f0f02263bf4770827d1da220cc408886b1e3a18bc01c810682273af4026866304c602ec787862f00723c741838773102221ac083c52f082d03fe30084170dde1a3207dc04d0042460478c848309c63a6c24d84691ad23c4a026c04d1d7902760058ee0809b013478784411e29013678a80fb009a3c6c10080b8809b3c7407d8e9b1e2a18a401880ff009a2344979809d0f1d03fe07d8a2b0dfa095a07dc48b1e363c5477086c10c523c5424484731e323c4c99a88cd119e22a44098f1d11a20134734852b1e2e17bc2c9888a813b027474d40bb88fe11f423d84671d363c6c05d8f1881f30b9402440d98542078a06bc46f1e05032e91781cf234d03260108136818f02cc01282e8818b0224010826b021502fe0108089004a0d5c11c962a81670084059404f809e2a6205dc4391e2502e615081a28167022408540ad848e0762050c01902be10c204bc2e50b3a2aaa046c767129e1dba044c0f9037a01be0a2969b1049018e01095cc80b7005408c404f8752080c2514021811a004c02780a10986025c010833d07aa16b4046806f00b6007c0c6889f18d90086046802109ba01bc02d8089140a018c99540218142008400f8964809f02b4027808d17020bfc031c7af2719013e037805b003e054c037801f011a1ebc0c680ad00c61774059804f019502ce0a7808d00de080c3ae81390099018e02d808d00de018a056c08d00de016c2eb80ad016601bc02d801f02a502b604680a100de016c010801f015a2592059c7af00c502b6581833f06ae0e1405240a3961258da050c02500de0a6204dc7f10b12069a046c06f011a03e4106409780de1f8a046c12f00de007c15a8097011a0ee204bc06f056a007c01089fd07a6023605c87fa80df084401286631702025c00f818d050656943c1822500421374b29806f090614fca96961b0ac61b9c381833680df008403780fb0a9901be00f818d011a0a0c26e945b0172181cad28783044a016c010952d2c3603fc24b84210dce0314232833718821c0c037959e812f00842a2801f031a0a0c26e965328b602e4ad28783044a0084241952d2c361b9c2b28421066e317c2a4800f2b3d023600f8025028a5a0a02dc08d00b6025c51582ab050e024204bc485003e54b2046c05b0c621fec010801f004a121458a86db2cfa1fe426e848103b615342a282a52a5a586cb298b1902d501be0078c5e80b70084012820a8043028400f847f2a5a008438f81070ac628aa010c47f09ba007c012805b044a0974b4d80ff0f06598c5c0893b018a031c01085de80b71fec515882500b611fc233847d09ba009420d83b3056a1f7ca2b964b06b21a0c4d4405b80b601bc2c488391032016c119847d0af628a45028a7508360094538847f003e130cb0d952d017210444e389fb14da13942ca406f80b608cc00f809b012e1fec05c80ad0f5a0874046806f08fe119c23e801f098603642c380a3148e27dc50281a11491028e15f80a2815b023423e84c3004a339c5018a0503422a72051c3f31efe46ac76f885f004e10fc44186a72615025e57f80c9003e536423f952d2c36023423d847d012d026e2c4805b945e3bdc0468a2f0136028c059847f08fa007c26180252a5a281402d86fb015a15044e340b38986339c2c68bc1057e0852056c5771776085462340a3945e08cc23e808d1032160c6078a05107211ec23f801f2c3654b405c9433138e2b1c2a08bb1072600ca04dc01f08fe0324a96961b29b228bc046847b08fa160c754809781f228ac41291b12866281431b408d811a007c23f84dd054a025c515408d811a1c542b6408d89ba0bb45154089979a2bf4aea406f88fa11ec037833d0112007ca2d80a1013e137404680a1003e11fca968b1908f601bc19e808928b6119cb0d86330ca22ff404d847d01463cdc21f929881470e5c5c589ed0b7e16e42bb8c428143007c23f952d015a074c513409bac3602e45058798812f594c08e80c281130224012866306b211fc00f811c81131d0c037833d08fa007c01282630c9258fa037c097004a01bc04d81450c66192447d8089041e028426281828143009450b84c30d8a0602037c09708fe11f400f80250c9201bc7b78ea104d23dea037c097004a192423e801f00de3b1c76c82651dd501be04b809b01120094324847b08fa01bc89a826922e902263198025043623ec348871f0c9211ec23f801f2a5a1eec11081452a0e072c10b808880df013c04d869106961c9404b8145008e02840378a248143083c26186c5098600940378a03152a06a40d690730b7a061c2b78a9d2c3a2a440aa8a888137025c23e801f004a19245088097004a0d6433186330136536c2c087428137036400f847d08f6119c922847f1f5a3c2c013808b24aa496401981a901461f54408815921ed025e00f847d031a3c2c04b843f2475025e26e808daca60a92032c3c1031d000e036805100ca000c12a808d012e026c9348fb30e9a122c935409b822e1d442458fd6812f023412a8003012e028430e809b022e1d4431a958b2496536c289871d0c25026e03c92690a561d3405d80d724d5023612a8003012e49b495b811709163f6c23881ad2546022c30e81b92259000e12a808d0c6a562c24594db0a26)))) (q (q (ReplayFast.packedGroup 6 0x1d3c8694055888e00e201dc305139500c604c805c805f006c017803100a2469c02382470012032a018c031001248ba018d0eb0062469c023827f22a2098c7d086291e5a20244068821102a21bc4648ab9230a00ec0319226807720fc912815d230500c602a803308da489c242922f090648b401d80cd243d00be000801a804b1d341888030803b0c44019401b813a3bfc00d81631e09006e75d80b9005e3c3434c801b00b63c2478580251d3214ac00e8075071a4f2c0128e99014e027477f80b90c66130c52140a7817200bc78686991e123c2c01980db006314e400e4025813a3bfc05c802f1e1a1a64785801b00b60324239803301b62ed4781401b805e3c2404e8eff01723c2c76d8ebb0c52006c74c8025006611cc7818f0d1cd21a6461f8f06804b3aec01a812d01723c2c3148edb005e3c3406d86990049006e05c8f0b1d763b6c0178f09003600cc0d488010279006e75d8031013a3bfc05c8f0b0c523b6c335805b075200bc7848f0d0bde1a642958c7b1786505c66f88c7119a039417d8263104222a4734801b2786222c7838f0126ba1b7411582791099016e786809d1dfe02e478580a71e0600bc78480391d760334019805b1cd23c1a053c039013a3bfc239802f1e123a640d680b91e161d4c2618f0d0a5617bc2e488ab0fae24e4053402f813a3bfc244802f013a3bfc022854301aa514403a40d59d763a6404e8eff01723c2c45a80d6805f0354019809d1dfe02e47858f0d0c4a130c74c802f08de3c0c76f89390d822e7a06ac09d09123bfa04ec4151d7608d477f82631c2a14bc786409386de0532048c7810f1a099a044c311020101d6516818a80b7147c074405982de1b2a00ec629266e07eca0b40098542031400e800905420164044967d021612043fd85452d2200741508059012a042c2588009090a120404492e90cee1b6c58a854d00b606242e982970852144202dc0590216002409283d30012120402c8125002a2a648de87871545007600482a125d2016404a80890db659f431881db0206046424081ff003a2c64288932a80b3002415092e90cee0494b3e86310cbe005404d80d3018a4f1c39b827f00ae014c0fb81a6803b0a8408c81f90139002602c82a1002a11746cf81db00ea02444bd86410012025408d81ff067230ec282400980b20054150845d2d820244084801d018a015c004805a803b02041508015003a046c0cd809a811302e40a14059802a070405e4053862a015c00184150fd9007635c80d5003900fe0079498806f119c3b8805680132f1c000805103ca07cc5d4800100a200dc0f28009225900de0008bda801314bc315871d082a594401b841710da211c409803f00a605cc004405397523fea004c62b2ca2105c432886f082a155c0048ba90db218044ef87f50936113c88e8457015e076201fc0ad0cc613d4131810b047a3fec4ef81730fea0da4a3f83e3012500de3158976800300040768249007e00dc029805908ce03c202cc037007e0004076964b00b101a6a128089047500de01f8053054e01a2016c02d03ae00da00ec01d01b102e600e80b882530074276408f803a023a08ec01d0515033e00e80ce823700740f1405d803a017208cc01d056a081a08bc01d03a102f615a80bc822700740944023856a008a084c01d0349025600e8094820f007412c40a5856a0292081c2b5028d03fe00e813281a700745f94069803a01a202ac01d00a9032600e946a8077007401d40c7803a079a04fc2b5013d031600e81a2801b0ad400640bf803a1d1a05dc2b5175902de00e84d6816b0ad458240ab803a02aa059c01d130102be15a89a8813b0ad42304093803a25ba044c2b518e101be00e8b8e80c300749904057803a138a027c01d044d013600e8998804300744c7401f92da0076064801d003e063400e806f00420df2012c0d3185d008600f8047003a01bc02b80b3004a0dcc0308021009a2a64109832529d62f8a026c02100c201bc059804d029e013c06381be809f007400a804e8043018400e806f06e600540278047003a031402b8015003e008401c94d50426430c1928af3005653ac8cb847708e6470436f91bd230246da030c06f07a6031402680b50042007c0238d4d2671015e0128a1701661344575404d803a0054051837c803b013405d80b3003e0084044822512d65694081945b00c20a9404980570f06210c00e83d08113027405f809d0176537404480af0176537407f40af803e008405d838507165374026938b10960e141e983c90f5e0b7440186b11351013606480af009a136404e80bf0e1e0ad405d86570ca20c6c3f981c70a0d02be04e84d90111013626c809d009a02260a080b2809b02dc04e84d9017e007c01c80b3088610f43878089056a00840268103237246dc05a80af01de2be207fc09d043e02ca05bc4d91531027604e80bb003e008408182830186010c0598021004a11cc57c8315015e03bcaf5409d813a022405d8263003e0084062848d016e05948d380ff197a17d204ec0b3004a032c0598089003e027207dc0fb234d03fe122878681f7431413a8ee28177007c11b409d88863b7a026c01f00422c9201ccebd009a00e4787809d017500e67708107022604240268021007200540d280db2c3100e675e804704c62e9440688c9102221ac404886f009a008408381090226) (ReplayFast.packedGroup 6 0x19b41b882e1071a009e09780b90139005e097819d0152019c017805d1c290046046808a801b1c6c04c4003805202b4001810b002e011a001c82508fe11ec01480150002000c00680470086009c05980e0801b0044014809528fe11ec06780150002000c319826306e2194403780f3025e00340298027018e2f5a014c0110002297200bc0ad011e096c0854011814e000c04480490022518400b93110186271c0c981ff03de16ca00bc003014e012400880c30dd6025c3198003014e030c0089461271a1edc051824b011a0392008c6330146030c053800300020044233847b08fa027c067964b002e00ec37d8a35009e10fc0254017806e025403784c103e2534a008c6330146098c061871b014e000c00084150022005ca5980ab021603c401481f7019629a41f1800904a2202a00bc0a70c66030c05180170c82098402f82c4802f592c1f88093011a0362008c23f0035000e3198003002e028a001c825000618cca6d85811455000e31994db03a60784a3f80690e3618fc50580a1016a144c121804500021054097800902960044a1f8283015a034c07980410006088c89d80c7004d01a60e9863f1416028431994db03c202d4034872103d20dc425780d301b101a605a80010505005e505863329b6090c022827d018602f400b965300fe03bc58083f9271a4f1c14687b707962e340974017818609f4b258069008a000408f8017018a02ea034c63304fa030ca2b94db0002070c05780170c82115c034877103f207c40ff884b086903c6078861c818f1d3406340f3811a0062078c06d03c903b61918a24818328640608a3a8093012409740e98de61bc4a6b40e58b3e04ba044c387025d00d63a680350112180434540d7802600440a74073a78e022a010c20f01ca033c19e814f00e600445a2802110b6559c42e8b47118a4f1c59680d70c1501ce07283d3153201ca072c04704fa02e2039c015178e47044fe944b0356056c0398b4e81c33a9c7748eb7004a3a5206cc0ad0215014e0298ee9015a042c23f8445238d014e867808b0936002400c8f8d1e5a02b4404810b10de014c6b491d880a711a425584671465005e00b805281af005c6284037802e00da06ac01708b5034e00b8116819f005c85e40cb802e069a062c01701fd02e600b80d2816f005c05b40b5802e0d62056c0170189029e00b8228814b005c6cf40a3802e2afa04dc01711f5023600b809a80b7005ca9f4057802e2522027ceed0e9a3ba2025d1d50e9a474201fc03f009603f409183bd029e00446a1404b806230f400781b6807f005c009804b007e011c040804f27924b2c0db809b1686047c0078023832e008a027c04b007e005c02381eb022e50fc083404b8026350a01fc0fd0032056c02d874f0096176408f81512bd2011459d4031802e00c2008c017009e00fc00485d70026004405187af06da047404681148023013c01f80110bae029c05681150a8e4d9c0e98710809f005c01f8011083200242cf8047014a0004b41403f8022150420d85d700124f6c0098597016a28aa008c5d70a8a032c70c812126960042018c11d022d004600485fd0bae1264ae480a7002600c405e803f26ce0b443d980b9002100fe0098057007e013a02bc0170956015a027c711002100c600b80090bfa175c24c95c90196029c0098031009e028c5e3811d019b2b4c2229364809f02b42eb8015093217f4065808b0956044c56f40318242004c9b3933119aa3314375871107860abc255804f006203da065c0092c6d02b600b80ce814f173405380090edd029e00480a7015902e600b81a702460c7c01f8134815b1cc42e694e50b4e0a140f687b326d6005445940a789ee049cb31409d813a2f842228bd6813b2f1c2cf4027802e434c000822908fe11ec2338b11004e3e4203dcb11159a105c03d88690c0255ba04cc0170cc5025600b80568117005c04a407b8c4e4cb4473404b80e653ac179807a804f477421c91ee80330064775802700024722013d1f100323bac0138bc72365009e01391490a5e10348684027803217b47754019803211148e4802708fe111c00140279f1e005c8688027003211148e491f1088e10fc08591d31416119c23d835903a6144c2a091db23da098c0f091e90116164c24d84af0dba1134120887d2366204c390836f0eca54ec8d0401980323bac02184452391010e868903700323bac0b88017206e00ec8f8831111e218cc00c8eeb008647b423d89cf09124524070804b04d222ba021c017206e00ec8f88539062223c431980191dd6273c8a4826902b20754986881123d204443f391a1027e06a47c7847f008611cc085812b17c500ee00b80191dd640dc8d98445088e10fc8e4810b23a6119c23f847b06b2476c7c791ed04c6022c01d90d0803340dc03e8263050200048d990d1239214c42f44017848e01f404e8099002e345c32080a706f20d1c12f94cb0e7e006c00c80b101f22262053c247013a01f40538047052a0c940599364814f005c282409d813a0a4c00b824714250276123807d048e011c00b8d1706f202641be87b907ea03cc04e8adf0dae09b425381b2813b005c0e995d48133005c1238191008e1e1c282401781320a541b68247002d026604c809d0d9e02ac056409d8526091c11b82fd032102663da80f280c7236c01c405d849e00ba02dd0d12186)) (q (ReplayFast.packedGroup 5 0x38c2748445007100360718c02801704bc0058009279202343c3400b825e00240448787001e30f2004c00b00124d5c00681cd08110036006800b0012522c1c6959f001e01ca006c00b0012522c1c69357075212a4006833d0022004c0e680650a8a145402b8b65019e2e0c02683ed058e2df2008c009001a004403b960480230034005800929160e3496e8609129e00841fb837102ad0036005800929ce4b74000809b0ad20714005800925ba1844000817f050500260058009003623a419280110002011c00c801f03920734b028c8d190a1384588874d001a01ea00fc0110036002c09780d707a60db404c401b8022000411b40118016000400d8013002240145ee824b05060c9c0c4956d01a205e415740118002002c00d81c9191a0734009819f04c604bc004801106d623a4967880f118203cc046956d190a2e9c70a899701d245ec09e8f828023002c00d81c5000205241418161065e0244008840307821f04b31401180020a0c00581cd0392004c0cf8009023e0a14ab68011011a0c7c64283528023002432b964b002238c4129401b904a0f1c1f883d2801704bc00d809d03e6002c70a401b803604bc0188be0803b111c028401b8012007c000802d003a098c00d80470b3e006406c8ca909062044b278c1c803b007400f8025090604bc0ce803303fa1c5a012c01d000204bc06d844303c9007600e812e803f009400f812f013a011c131802906d64d5c0134029804a007c097809d008e098c13e80b919aa009e58d8e14804b007c097802517c2011c013836b26ae152458d88df00d60132013c12f17c2011c13e80b919aa152458d805728fe02dc04a8050804b000475783111e55006e00080fb04e609c400d401d833a00749de401f8012007c0128263008e0392012c8e9000200b4967881110d607cc16c401f800200a41d480e511d2000401692cf10221f9c0129391003e037c07389dd01ba03d47a58ca71f4214cc188803500b204fc086810f020900964748001005a4b3c40887d50036036c74e8f291d5e3cac01280270e3a11a40b9880b28f63c82014c263008e03ea013c0011e524e5c067402580023a747948eaf1e5600947934001804e00040978bc723e5009e0048001025e009c01f8078804f009c01e94510a260024000812f0152019c01f8e1524be0c1c5e3802e804f00040978089004e03f200bc31105f100060008016804f0a040234017802e044c5e38048802f044c05f80a92c0a005c013812f07ee0dac5b180810139009e0898017005202fc264827b00c20ddc0138327071a33541738611035e51fcb0a85650a9215aa014c113002e09ec05f80a92c0a) (q (ReplayFast.packedGroup 4 0xac064865d003a11b48c580d50d1612a43a69163053a463a003c015000604bc003800d001200042228c32801b002433e4007800a098c0978003001a003c0048001000e2c5c70a851314b6059a003c263025e00540018005001a23a4009812f0f8e16b40008c8d259e20443ea87cb0752004406f84eb0e56111c0be8007010e02140368071292e11a40b6817726ee37fc07540138006098c0978015000a003424c8497001e23a40008c8d259e20443ea8009088a0044395843f24ea18fc46b84ab25ae02c404184ee80230024354400d801200040664005800604bc13180090002003400b897503ba00140fe844305f6411c2419044801b04bc006801504c60024000801712ea32b40ee800503fa110c17d9047208a3d142758469208500360048114801717c422280628013000c004800b008e0034097400b802604bc005800904fa004408f800d001e0b02008c011025d004e0008237001204bc00580010506092c0448787171a047c00780810045002e0058047025e0024006c00113fa0c3459d400b8026144c097800b002a0024000800d037600fc4fe400d801a04ba009c00b025e0054004803f04c638540048013000201540cc89fd001609f408f805100324b7430b80a500b61c840f44019800245bc1b58128802704bc00480118002) (ReplayFast.packedGroup 3 0x300020814412889d00030004001c04700fa02cc004400181a60004001828100150006003812f001a000c0008437088a001400484b504fe1e8a006c29f01d9002e00084450011000600090c48013000475b400780024302002d0c7000300140238009025e00049b28003088a2b4a002c005000604bc004800100ea11140604005825e002400080050006002a002c015025e098c0018005000e0044007844500190046097800900022c5c70a8513185a059a007c445000e00140648003025e098c0048ad304fa003c241847714be01b2007c00915a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34608 : (runProg 6 (evenMask 217) (s34608,get4 s34608 0) p34608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R Z7051 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z4917 u76 76) u112 112),(R Z7587 u122 122),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z5659 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),Z6538,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3684,Z7145,(R (R Z193 u76 76) u100 100)⟩,⟨(R u116 Z1016 116),(R Z5039 u76 76),Z7755,(R u116 Z1016 116)⟩,⟨(R u102 Z1964 102),Z6004,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z401,Z4018,(R Z7241 u82 82),Z401⟩,⟨Z1300,(R Z5228 u90 90),Z1300,Z1300⟩,⟨Z2119,(R Z6170 u82 82),Z2119,Z2119⟩,⟨Z2990,Z6820,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4768 u22 22) u86 86),Z7411,(R u15 Z619 15)⟩,⟨Z1452,(R (R Z5401 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6335,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3248 127),(R Z6948 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7075,(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4939 u22 22) u76 76) u86 86),Z7636,(R u79 Z786 79)⟩,⟨(R u36 Z1770 36),(R Z5819 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2540 113),(R Z6566 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z247,Z3739,(R Z7176 u82 82),Z247⟩,⟨Z1136,(R (R Z5073 u22 22) u86 86),Z7801,Z1136⟩,⟨Z1981,Z6052,Z1981,Z1981⟩,⟨Z2806,Z6729,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R Z7268 u82 82),(R u65 Z441 65)⟩,⟨Z1364,Z5292,Z1364,Z1364⟩,⟨Z2143,(R Z6199 u82 82),Z2143,Z2143⟩,⟨(R u116 Z3115 116),Z6840,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z676,(R (R Z4796 u22 22) u86 86),(R Z7499 u88 88),Z676⟩,⟨Z1495,(R Z5419 u90 90),Z1495,Z1495⟩,⟨Z2340,(R Z6394 u88 88),Z2340,Z2340⟩,⟨(R u63 Z3266 63),Z6972,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,Z7098,(R u65 Z66 65)⟩,⟨Z917,(R Z4960 u76 76),Z7661,Z917⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5848 u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6604,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R (R Z7203 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1192,Z5127,(R Z7851 u122 122),Z1192⟩,⟨Z2029,(R Z6098 u122 122),Z2029,Z2029⟩,⟨Z2875,(R Z6755 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z483,(R Z4354 u112 112),(R Z7310 u88 88),Z483⟩,⟨Z1396,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1396,Z1396⟩,⟨Z2171,(R (R Z6231 u82 82) u122 122),Z2171,Z2171⟩,⟨Z3177,Z6886,Z3177,Z3177⟩⟩,⟨⟨Z705,Z4827,(R (R Z7521 u88 88) u122 122),Z705⟩,⟨Z1529,(R Z5504 u112 112),Z1529,Z1529⟩,⟨Z2367,Z6434,Z2367,Z2367⟩,⟨Z3325,Z7002,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7119,(R u65 Z129 65)⟩,⟨Z969,(R Z4985 u76 76),Z7698,Z969⟩,⟨Z1911,Z5966,Z1911,Z1911⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6640,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z366,Z3847,(R Z7221 u82 82),Z366⟩,⟨(R Z1282 u90 90),(R (R Z5197 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2072 102),Z6134,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),(R Z6795 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,Z7355,(R u79 Z555 79)⟩,⟨Z1412,(R (R Z5362 u22 22) u86 86),Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R Z6290 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3218,(R Z6905 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z730 15),Z4888,(R Z7548 u88 88),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5561 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6495,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3405,(R Z7026 u122 122),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7056,(R u1 Z12 1)⟩,⟨Z758,(R (R Z4923 u76 76) u90 90),Z7595,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5728 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6542,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3692,(R Z7151 u122 122),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R Z5044 u76 76),Z7770,(R Z1046 u22 22)⟩,⟨(R u102 Z1968 102),Z6023,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6700 u122 122),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7248 u82 82),(R Z405 u88 88)⟩,⟨Z1304,Z5236,Z1304,Z1304⟩,⟨Z2130,(R Z6176 u82 82),Z2130,Z2130⟩,⟨(R u127 Z3045 127),Z6825,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4780 u112 112),(R Z7433 u122 122),(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5405 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6350 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3252 127),(R Z6952 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z7084 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4945 u22 22) u76 76) u86 86),Z7645,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z5825,Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6572,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3747,(R Z7180 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1171,(R (R Z5080 u22 22) u86 86),(R Z7807 u122 122),Z1171⟩,⟨Z2002,Z6062,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4206,(R Z7274 u82 82),(R u65 Z450 65)⟩,⟨Z1371,(R Z5307 u112 112),Z1371,Z1371⟩,⟨(R u44 Z2147 44),(R Z6204 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),Z6846,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4800,(R Z7503 u88 88),Z689⟩,⟨Z1500,(R Z5430 u90 90),Z1500,Z1500⟩,⟨Z2345,(R (R Z6400 u88 88) u122 122),Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z6976,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7105,Z88⟩,⟨Z941,(R Z4965 u76 76),Z7667,Z941⟩,⟨Z1871,(R Z5858 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R (R Z7207 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1202,Z5147,Z1202,Z1202⟩,⟨(R u36 Z2037 36),(R Z6103 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2884 u52 52),(R (R Z6763 u82 82) u122 122),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z503,(R Z4454 u112 112),(R Z7318 u88 88),Z503⟩,⟨Z1400,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1400,Z1400⟩,⟨(R (R Z2186 u108 108) u122 122),Z6244,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3189,Z6890,Z3189,Z3189⟩⟩,⟨⟨Z714,Z4856,(R Z7529 u88 88),Z714⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5517 u90 90) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2374 u38 38),(R Z6446 u122 122),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3355,(R Z7008 u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z158,Z3637,Z7124,Z158⟩,⟨Z973,(R Z4991 u76 76),Z7714,Z973⟩,⟨(R u102 Z1952 102),Z5980,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2706 49),(R Z6651 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z372,Z3861,(R Z7227 u82 82),Z372⟩,⟨Z1287,(R (R Z5203 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2096,Z6143,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z6802 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4714 u112 112),Z7370,(R u44 Z569 44)⟩,⟨Z1420,(R (R Z5368 u22 22) u86 86),Z1420,Z1420⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6298,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3225 u122 122),(R Z6910 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z739 15),Z4897,(R Z7555 u88 88),(R u15 Z739 15)⟩,⟨Z1625,(R Z5569 u90 90),Z1625,Z1625⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6507,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R Z7037 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7060,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4930 u76 76),Z7608,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3701,(R Z7157 u122 122),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R Z5048 u76 76),(R Z7781 u122 122),(R Z1070 u86 86)⟩,⟨(R u102 Z1972 102),(R Z6028 u122 122),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2781,Z6713,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),(R Z4074 u76 76),(R Z7257 u82 82),(R u1 Z414 1)⟩,⟨Z1308,Z5245,Z1308,Z1308⟩,⟨Z2135,(R Z6186 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4786 u22 22) u86 86),(R Z7460 u122 122),(R u79 Z648 79)⟩,⟨Z1480,(R (R Z5411 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2295,(R Z6363 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R Z7088 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7651 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5833 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6586,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3759,(R Z7186 u82 82),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z5084 u22 22) u86 86) u112 112),Z7821,(R Z1179 u88 88)⟩,⟨Z2010,Z6071,Z2010,Z2010⟩,⟨(R u127 Z2846 127),Z6741,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z462,(R (R Z4270 u22 22) u86 86),(R Z7281 u82 82),Z462⟩,⟨Z1382,(R (R Z5315 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u44 Z2151 44),(R Z6210 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3153 127),Z6867,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,Z4811,(R Z7508 u88 88),Z693⟩,⟨Z1506,(R Z5460 u112 112),Z1506,Z1506⟩,⟨Z2351,Z6411,Z2351,Z2351⟩,⟨(R u127 Z3292 127),Z6982,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z7109,(R u1 Z104 1)⟩,⟨Z951,(R (R Z4973 u76 76) u90 90),Z7676,Z951⟩,⟨(R Z1896 u38 38),(R Z5870 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2682 116),(R Z6625 u122 122),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R (R Z7213 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1235,(R Z5179 u112 112),Z1235,Z1235⟩,⟨(R u36 Z2047 36),(R Z6114 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z2896 116),Z6768,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4502,Z7333,(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R (R Z5341 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u44 Z2192 44),Z6256,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3196,Z6894,Z3196,Z3196⟩⟩,⟨⟨Z718,Z4878,(R Z7535 u88 88),Z718⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5531 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u102 Z2382 102),Z6455,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3375,Z7014,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3651,Z7131,Z162⟩,⟨Z981,(R Z5009 u76 76),(R Z7729 u122 122),Z981⟩,⟨(R u102 Z1956 102),Z5991,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2727 113),Z6660,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z380,Z3875,(R Z7231 u82 82),Z380⟩,⟨Z1292,(R (R Z5207 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2107,Z6155,Z2107,Z2107⟩,⟨Z2972,Z6807,Z2972,Z2972⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4737 u76 76) u90 90),(R Z7382 u122 122),(R u44 Z580 44)⟩,⟨Z1438,(R (R Z5372 u22 22) u86 86),Z1438,Z1438⟩,⟨(R u44 Z2248 44),Z6310,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3229 u122 122),(R (R Z6916 u82 82) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4901,(R (R Z7566 u88 88) u122 122),(R u79 Z744 79)⟩,⟨Z1630,(R (R Z5582 u90 90) u112 112),Z1630,Z1630⟩,⟨(R u44 Z2467 44),Z6520,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3436,(R Z7041 u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7067 u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4935 u76 76),Z7628,(R u15 Z766 15)⟩,⟨(R u102 Z1755 102),(R Z5748 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,Z7168,(R u65 Z233 65)⟩,⟨Z1075,(R (R Z5053 u76 76) u112 112),Z7792,Z1075⟩,⟨(R u102 Z1976 102),(R Z6036 u82 82),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2791 102),Z6719,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z429,(R (R Z4106 u76 76) u112 112),(R Z7263 u82 82),Z429⟩,⟨Z1350,Z5265,Z1350,Z1350⟩,⟨(R u44 Z2139 44),(R Z6195 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),Z6835,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4792 u22 22) u86 86),(R Z7491 u88 88),(R u79 Z659 79)⟩,⟨Z1491,(R (R Z5415 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2326,(R Z6374 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z6967,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R (R Z7094 u88 88) u122 122),(R u1 Z45 1)⟩,⟨(R Z886 u22 22),(R Z4953 u76 76),Z7656,(R Z886 u22 22)⟩,⟨(R u36 Z1822 36),(R Z5839 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),(R Z6598 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R Z7195 u82 82),(R u102 Z291 102)⟩,⟨Z1188,(R Z5103 u90 90),(R Z7832 u122 122),Z1188⟩,⟨Z2024,Z6080,Z2024,Z2024⟩,⟨(R u127 Z2852 127),(R Z6751 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z475,(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7292 u82 82) u122 122),Z475⟩,⟨Z1392,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1392,Z1392⟩,⟨Z2155,(R Z6220 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z6880 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,(R Z4819 u90 90),(R Z7513 u88 88),Z697⟩,⟨Z1513,(R Z5490 u112 112),Z1513,Z1513⟩,⟨Z2358,Z6422,Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z6991 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7114,(R u65 Z118 65)⟩,⟨Z964,(R (R Z4977 u76 76) u90 90),(R Z7687 u122 122),Z964⟩,⟨(R u102 Z1901 102),Z5958,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2691 116),Z6629,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z353,Z3831,(R Z7217 u82 82),Z353⟩,⟨Z1260,(R (R Z5193 u22 22) u86 86),Z1260,Z1260⟩,⟨(R Z2054 u38 38),Z6128,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2912,Z6777,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z525 15),Z4630,Z7339,(R u15 Z525 15)⟩,⟨Z1408,(R (R Z5350 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨Z3211,(R Z6900 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z722,Z4883,(R Z7542 u88 88),Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5538 u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2392 102),Z6470,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3395,Z7020,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3666,Z7138,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z995 u52 52),(R (R Z5032 u76 76) u112 112),Z7748,(R Z995 u52 52)⟩,⟨(R u102 Z1960 102),Z5996,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2738 113),(R Z6670 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z392,Z3882,(R (R Z7237 u82 82) u122 122),Z392⟩,⟨Z1296,Z5219,Z1296,Z1296⟩,⟨Z2112,Z6164,Z2112,Z2112⟩,⟨Z2986,Z6816,Z2986,Z2986⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4747 u76 76) u112 112),(R Z7399 u88 88),(R u44 Z584 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5397 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2252 44),Z6318,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3237 63),Z6928,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4909 u76 76),(R Z7577 u122 122),(R u79 Z748 79)⟩,⟨Z1648,Z5605,Z1648,Z1648⟩,⟨(R u49 Z2511 49),Z6534,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7045 u82 82),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R (R Z7052 u82 82) u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4918 u76 76),Z7588,(R u79 Z754 79)⟩,⟨(R Z1657 u88 88),Z5662,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2524 49),Z6539,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3686,Z7146,Z194⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5041 u76 76),(R Z7758 u122 122),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1965 102),Z6014,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2750,Z6696,Z2750,Z2750⟩⟩,⟨⟨(R Z402 u88 88),(R Z4034 u112 112),(R Z7244 u82 82),(R Z402 u88 88)⟩,⟨Z1301,(R (R Z5231 u90 90) u112 112),Z1301,Z1301⟩,⟨Z2121,(R Z6171 u82 82),Z2121,Z2121⟩,⟨Z2991,Z6821,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z620 15),Z4769,Z7416,(R u15 Z620 15)⟩,⟨Z1464,(R (R Z5402 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6336,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3249 127),(R Z6949 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7081 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7642 u122 122),(R u79 Z787 79)⟩,⟨Z1783,Z5820,Z1783,Z1783⟩,⟨Z2541,(R Z6567 u122 122),Z2541,Z2541⟩⟩,⟨⟨(R Z269 u38 38),Z3742,(R Z7177 u82 82),(R Z269 u38 38)⟩,⟨Z1154,(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z7802 u122 122),Z1154⟩,⟨Z1989,Z6058,Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R Z6730 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4191 u22 22) u86 86),(R Z7270 u82 82),(R u65 Z446 65)⟩,⟨Z1366,(R Z5294 u112 112),Z1366,Z1366⟩,⟨Z2144,(R Z6200 u82 82),Z2144,Z2144⟩,⟨(R (R Z3120 u108 108) u122 122),Z6841,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z680,(R (R Z4797 u22 22) u86 86),(R (R Z7500 u88 88) u122 122),Z680⟩,⟨Z1496,(R Z5420 u90 90),Z1496,Z1496⟩,⟨Z2342,(R Z6396 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3267 63),Z6973,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,Z7099,(R u65 Z68 65)⟩,⟨Z922,(R (R Z4962 u76 76) u112 112),Z7663,Z922⟩,⟨(R u36 Z1831 36),(R Z5853 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R Z7204 u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1199,(R Z5134 u112 112),Z1199,Z1199⟩,⟨Z2030,(R Z6099 u122 122),Z2030,Z2030⟩,⟨(R Z2880 u52 52),(R Z6757 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z484,(R (R Z4406 u90 90) u112 112),(R Z7311 u88 88),Z484⟩,⟨Z1397,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1397,Z1397⟩,⟨Z2180,(R (R Z6232 u82 82) u122 122),Z2180,Z2180⟩,⟨Z3182,(R Z6887 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z708,Z4835,(R Z7522 u88 88),Z708⟩,⟨Z1530,Z5506,Z1530,Z1530⟩,⟨(R Z2369 u38 38),Z6435,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7120,(R u65 Z130 65)⟩,⟨Z970,(R (R Z4987 u76 76) u112 112),Z7705,Z970⟩,⟨Z1913,Z5968,Z1913,Z1913⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6647,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z367,Z3848,(R Z7223 u82 82),Z367⟩,⟨(R Z1283 u90 90),(R (R Z5200 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6136,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6796 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4678 u112 112),(R Z7361 u122 122),(R u79 Z556 79)⟩,⟨Z1413,(R (R Z5365 u22 22) u86 86),Z1413,Z1413⟩,⟨(R Z2240 u108 108),(R Z6291 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3219,(R Z6906 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),(R Z4890 u112 112),(R Z7550 u88 88),(R u15 Z731 15)⟩,⟨Z1606,(R (R Z5562 u90 90) u112 112),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6496,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7057,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R Z4924 u76 76),(R Z7596 u122 122),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6543,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3694,Z7152,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z5045 u76 76),(R Z7775 u122 122),(R Z1048 u22 22)⟩,⟨(R u102 Z1969 102),Z6024,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6710 u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z406,(R Z4062 u76 76),(R Z7250 u82 82),Z406⟩,⟨Z1305,Z5239,Z1305,Z1305⟩,⟨Z2131,(R (R Z6178 u82 82) u88 88),Z2131,Z2131⟩,⟨(R u127 Z3049 127),Z6827,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4781,Z7445,(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5407 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u44 Z2261 44),(R Z6354 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3253 127),(R Z6953 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7085 u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4946 u22 22) u76 76) u86 86),Z7646,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5828 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6574,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3749,(R Z7181 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1174,(R (R Z5081 u22 22) u86 86),(R Z7814 u122 122),Z1174⟩,⟨Z2004,Z6063,Z2004,Z2004⟩,⟨(R u127 Z2837 127),Z6736,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4238 u112 112),(R Z7276 u82 82),(R u65 Z452 65)⟩,⟨Z1375,(R Z5309 u112 112),Z1375,Z1375⟩,⟨(R u44 Z2148 44),(R Z6206 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3140 63),(R Z6847 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4802,(R Z7504 u88 88),Z690⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z6978,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R Z7106 u122 122),(R u1 Z91 1)⟩,⟨Z948,(R (R Z4966 u76 76) u90 90),Z7669,Z948⟩,⟨(R Z1892 u38 38),(R Z5859 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,(R (R Z7208 u82 82) u88 88),(R u79 Z335 79)⟩,⟨(R Z1203 u22 22),Z5167,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2038,(R Z6104 u82 82),Z2038,Z2038⟩,⟨(R Z2885 u52 52),(R Z6765 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4462,(R (R Z7319 u88 88) u122 122),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1401,Z1401⟩,⟨(R Z2187 u122 122),Z6246,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3190,Z6891,Z3190,Z3190⟩⟩,⟨⟨Z715,Z4857,(R (R Z7530 u88 88) u122 122),Z715⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5518 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u102 Z2379 102),(R Z6448 u122 122),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3639,Z7126,(R u36 Z159 36)⟩,⟨Z975,(R Z5006 u76 76),Z7716,Z975⟩,⟨(R u102 Z1953 102),Z5982,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2707 49),(R Z6652 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z375,Z3866,(R Z7228 u82 82),Z375⟩,⟨Z1289,(R (R (R Z5204 u22 22) u86 86) u112 112),Z1289,Z1289⟩,⟨Z2099,Z6144,Z2099,Z2099⟩,⟨(R u113 Z2958 113),(R Z6804 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z573,(R Z4716 u112 112),(R Z7376 u122 122),Z573⟩,⟨Z1425,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1425,Z1425⟩,⟨(R u44 Z2245 44),Z6300,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3226 u122 122),(R Z6911 u82 82),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4898 u112 112),(R (R Z7556 u88 88) u122 122),(R u15 Z741 15)⟩,⟨Z1627,(R (R Z5573 u90 90) u112 112),Z1627,Z1627⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6508,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R Z7038 u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7061,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4931 u76 76),(R Z7611 u122 122),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z7159,(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R Z5050 u76 76),Z7783,(R Z1071 u86 86)⟩,⟨(R u102 Z1973 102),Z6030,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2782 102),(R Z6714 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4078 u76 76),(R Z7258 u82 82),(R u1 Z415 1)⟩,⟨Z1341,Z5260,Z1341,Z1341⟩,⟨Z2136,(R Z6190 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z6831,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4787 u22 22) u86 86),(R Z7473 u122 122),(R u79 Z656 79)⟩,⟨Z1481,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1481,Z1481⟩,⟨Z2300,(R Z6366 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z6960,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7089 u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4950 u22 22) u76 76) u86 86),Z7652,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5834 u112 112),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6588,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z284,Z3760,(R (R Z7187 u82 82) u122 122),Z284⟩,⟨(R Z1180 u88 88),(R (R Z5085 u22 22) u86 86),(R Z7822 u122 122),(R Z1180 u88 88)⟩,⟨Z2013,Z6075,Z2013,Z2013⟩,⟨(R u127 Z2847 127),(R Z6747 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z463,(R (R Z4282 u22 22) u86 86),(R (R Z7282 u82 82) u122 122),Z463⟩,⟨Z1388,(R (R Z5316 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u44 Z2152 44),(R Z6212 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3154 127),(R Z6868 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R Z4813 u90 90),(R Z7510 u88 88),Z694⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨Z2352,Z6412,Z2352,Z2352⟩,⟨(R u127 Z3294 127),Z6985,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,Z7110,(R u65 Z115 65)⟩,⟨Z952,(R (R Z4974 u76 76) u90 90),(R Z7677 u122 122),Z952⟩,⟨Z1897,Z5915,Z1897,Z1897⟩,⟨(R u116 Z2684 116),(R Z6626 u122 122),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u79 Z344 79)⟩,⟨Z1236,(R Z5183 u112 112),Z1236,Z1236⟩,⟨(R u36 Z2048 36),Z6118,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u116 Z2897 116),Z6769,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z510 u90 90),Z4506,Z7334,(R Z510 u90 90)⟩,⟨Z1405,(R (R Z5344 u22 22) u86 86),Z1405,Z1405⟩,⟨(R u44 Z2193 44),Z6260,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3197,Z6895,Z3197,Z3197⟩⟩,⟨⟨Z719,(R Z4879 u112 112),(R Z7537 u88 88),Z719⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5534 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u102 Z2383 102),Z6458,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3376,(R Z7015 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z173,Z3661,Z7133,Z173⟩,⟨Z982,(R Z5010 u76 76),Z7734,Z982⟩,⟨(R u102 Z1957 102),Z5992,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2731 113),Z6665,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z383,Z3878,(R Z7232 u82 82),Z383⟩,⟨Z1293,(R Z5208 u90 90),Z1293,Z1293⟩,⟨Z2108,Z6156,Z2108,Z2108⟩,⟨Z2978,Z6808,Z2978,Z2978⟩⟩,⟨⟨(R u44 Z581 44),(R Z4738 u76 76),Z7386,(R u44 Z581 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5392 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2249 44),Z6311,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3233 63),(R Z6918 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4902,Z7567,(R u79 Z745 79)⟩,⟨Z1631,(R (R Z5583 u90 90) u112 112),Z1631,Z1631⟩,⟨Z2478,Z6526,Z2478,Z2478⟩,⟨Z3451,(R Z7042 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7070,(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R Z4936 u76 76),(R Z7629 u122 122),(R u15 Z767 15)⟩,⟨(R u102 Z1756 102),(R Z5749 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2536 113),Z6562,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R Z7169 u122 122),(R u65 Z237 65)⟩,⟨Z1129,(R Z5054 u76 76),(R Z7793 u122 122),Z1129⟩,⟨Z1977,Z6043,Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6720,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4108 u76 76) u112 112),(R (R Z7264 u82 82) u122 122),(R u65 Z434 65)⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨(R u44 Z2140 44),(R Z6196 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4793 u22 22) u86 86),(R Z7492 u88 88),(R u79 Z660 79)⟩,⟨Z1492,(R (R Z5416 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2327,(R Z6378 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z6969,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7095,(R u65 Z62 65)⟩,⟨(R Z887 u22 22),(R Z4955 u76 76),Z7658,(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5840,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6599 u122 122),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3764,(R Z7200 u82 82),(R Z294 u86 86)⟩,⟨Z1189,(R Z5104 u90 90),Z7838,Z1189⟩,⟨Z2025,Z6087,Z2025,Z2025⟩,⟨Z2855,(R Z6752 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z478,(R (R (R Z4300 u22 22) u86 86) u112 112),Z7300,Z478⟩,⟨Z1393,(R (R Z5324 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2156,(R Z6227 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z6883 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,(R (R Z4822 u90 90) u112 112),(R Z7515 u88 88),Z702⟩,⟨Z1516,(R Z5495 u112 112),Z1516,Z1516⟩,⟨Z2360,Z6423,Z2360,Z2360⟩,⟨Z3317,Z6994,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7116,(R u65 Z126 65)⟩,⟨Z965,(R (R Z4978 u76 76) u90 90),Z7688,Z965⟩,⟨(R u102 Z1905 102),(R Z5962 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6631,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z356,Z3832,(R Z7218 u82 82),Z356⟩,⟨Z1273,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1273,Z1273⟩,⟨(R u102 Z2059 102),Z6130,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2917 49),Z6781,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4634 u112 112),Z7341,(R u15 Z531 15)⟩,⟨Z1409,(R (R Z5352 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨Z3212,(R Z6901 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z723,Z4884,(R Z7544 u88 88),Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2393,(R Z6490 u122 122),Z2393,Z2393⟩,⟨Z3397,(R Z7021 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,Z7141,(R Z190 u100 100)⟩,⟨Z1004,(R Z5036 u76 76),Z7750,Z1004⟩,⟨(R u102 Z1961 102),Z5998,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2739 113),(R Z6671 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z394,Z3885,(R Z7238 u82 82),Z394⟩,⟨Z1297,(R Z5222 u90 90),Z1297,Z1297⟩,⟨Z2113,(R Z6166 u122 122),Z2113,Z2113⟩,⟨Z2987,(R Z6817 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R u44 Z585 44),(R Z4748 u76 76),(R Z7401 u88 88),(R u44 Z585 44)⟩,⟨(R Z1445 u76 76),(R (R Z5398 u22 22) u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6319,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3239 63),Z6930,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4910 u76 76),Z7578,(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5606,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2512 49),Z6535,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3458,(R Z7046 u82 82),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z7053,(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R Z4920 u76 76),Z7590,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5683 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,Z7148,(R u1 Z195 1)⟩,⟨Z1023,(R Z5042 u76 76),(R Z7765 u122 122),Z1023⟩,⟨(R u102 Z1966 102),Z6016,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2753,(R Z6698 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R Z403 u88 88),Z4038,(R Z7246 u82 82),(R Z403 u88 88)⟩,⟨Z1302,(R Z5232 u90 90),Z1302,Z1302⟩,⟨Z2122,(R Z6172 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6822,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4770 u90 90),Z7424,(R u15 Z621 15)⟩,⟨Z1465,(R (R Z5403 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u44 Z2258 44),Z6342,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3250 127),(R Z6950 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7082 u88 88),Z35⟩,⟨(R u79 Z792 79),(R (R (R Z4941 u22 22) u76 76) u86 86),Z7643,(R u79 Z792 79)⟩,⟨Z1791,Z5822,Z1791,Z1791⟩,⟨(R u49 Z2546 49),(R Z6568 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3745,(R Z7178 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,(R (R Z5076 u22 22) u86 86),Z7804,Z1167⟩,⟨Z1990,Z6060,Z1990,Z1990⟩,⟨(R u63 Z2815 63),(R Z6731 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u90 90),(R (R Z7271 u82 82) u122 122),(R u65 Z447 65)⟩,⟨Z1369,(R Z5299 u112 112),Z1369,Z1369⟩,⟨Z2145,(R Z6202 u82 82),Z2145,Z2145⟩,⟨Z3124,Z6842,Z3124,Z3124⟩⟩,⟨⟨Z686,(R (R Z4798 u22 22) u86 86),(R Z7501 u88 88),Z686⟩,⟨Z1497,(R Z5424 u90 90),Z1497,Z1497⟩,⟨Z2343,(R (R Z6398 u88 88) u122 122),Z2343,Z2343⟩,⟨(R u63 Z3268 63),Z6974,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7100,(R u65 Z70 65)⟩,⟨Z939,(R Z4963 u76 76),Z7665,Z939⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5856,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R (R Z7205 u82 82) u88 88),(R u79 Z328 79)⟩,⟨Z1200,Z5137,Z1200,Z1200⟩,⟨(R u36 Z2035 36),(R Z6100 u122 122),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2882 u52 52),(R Z6760 u82 82),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z485,Z4426,(R Z7313 u88 88),Z485⟩,⟨Z1398,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1398,Z1398⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6238 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3183,Z6888,Z3183,Z3183⟩⟩,⟨⟨Z709,Z4836,(R Z7524 u88 88),Z709⟩,⟨Z1536,(R Z5510 u90 90),Z1536,Z1536⟩,⟨(R Z2370 u38 38),Z6436,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3328,Z7005,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7121,Z139⟩,⟨Z971,(R Z4988 u76 76),Z7708,Z971⟩,⟨Z1923,(R Z5974 u88 88),Z1923,Z1923⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6648,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z369,Z3849,(R Z7225 u82 82),Z369⟩,⟨(R Z1285 u90 90),(R (R Z5201 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2083,Z6139,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6797 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4680 u112 112),Z7363,(R u79 Z557 79)⟩,⟨Z1414,(R (R Z5366 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2241,(R Z6292 u122 122),Z2241,Z2241⟩,⟨Z3223,(R Z6908 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4892,(R (R Z7551 u88 88) u122 122),(R u15 Z732 15)⟩,⟨Z1617,(R Z5563 u90 90),Z1617,Z1617⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6500,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R Z7033 u122 122),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7058,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4926 u76 76),Z7598,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5732,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6544,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z7154,(R u1 Z213 1)⟩,⟨Z1063,(R Z5046 u76 76),Z7776,Z1063⟩,⟨(R u102 Z1970 102),(R Z6026 u122 122),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6711 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4066 u76 76) u90 90),(R Z7255 u82 82),(R u1 Z408 1)⟩,⟨Z1306,Z5240,Z1306,Z1306⟩,⟨Z2133,(R Z6182 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R Z6828 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4784 u22 22) u86 86),Z7446,(R u79 Z646 79)⟩,⟨Z1478,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6358 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3254 127),(R Z6955 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7086 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4947 u22 22) u76 76) u86 86),Z7648,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z5831,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z6576,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z275,Z3756,(R Z7182 u82 82),Z275⟩,⟨(R Z1176 u88 88),(R (R Z5082 u22 22) u86 86),(R Z7817 u122 122),(R Z1176 u88 88)⟩,⟨Z2006,Z6066,Z2006,Z2006⟩,⟨(R u127 Z2840 127),Z6737,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,(R (R (R Z4258 u22 22) u86 86) u90 90),(R (R Z7277 u82 82) u122 122),Z459⟩,⟨Z1376,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1376,Z1376⟩,⟨(R u44 Z2149 44),(R Z6207 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),Z6849,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R Z4809 u112 112),(R Z7505 u88 88),Z691⟩,⟨Z1503,Z5440,Z1503,Z1503⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨(R u63 Z3274 63),Z6980,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7107,(R u1 Z101 1)⟩,⟨Z949,(R (R Z4968 u76 76) u90 90),Z7671,Z949⟩,⟨(R Z1893 u38 38),(R Z5863 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2678 116),Z6623,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R (R Z7209 u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R Z5168 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2039,Z6106,Z2039,Z2039⟩,⟨(R u116 Z2886 116),Z6766,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z507 u76 76),Z4482,Z7320,(R Z507 u76 76)⟩,⟨Z1402,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1402,Z1402⟩,⟨(R (R Z2188 u108 108) u122 122),Z6254,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3194,Z6892,Z3194,Z3194⟩⟩,⟨⟨Z716,Z4876,(R Z7532 u88 88),Z716⟩,⟨(R Z1549 u90 90),(R Z5519 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2380,Z6450,Z2380,Z2380⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3641,(R Z7127 u122 122),(R u36 Z160 36)⟩,⟨Z976,(R Z5007 u76 76),(R Z7717 u122 122),Z976⟩,⟨(R u102 Z1954 102),Z5988,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2717 49),Z6658,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z377,Z3868,(R Z7229 u82 82),Z377⟩,⟨Z1290,(R (R Z5205 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2104,Z6146,Z2104,Z2104⟩,⟨(R Z2961 u122 122),(R (R Z6805 u88 88) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7377,(R u44 Z574 44)⟩,⟨Z1427,(R (R Z5370 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u44 Z2246 44),Z6302,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3227,(R Z6913 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R Z4899 u112 112),(R Z7562 u88 88),(R u79 Z742 79)⟩,⟨Z1628,(R (R Z5577 u90 90) u112 112),Z1628,Z1628⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6512,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3433,(R (R Z7039 u82 82) u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7064,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R Z4933 u76 76) u112 112),Z7612,(R u15 Z764 15)⟩,⟨Z1712,(R Z5743 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6554,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,Z7161,(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R (R Z5051 u76 76) u112 112),Z7785,(R Z1072 u86 86)⟩,⟨(R u102 Z1974 102),(R Z6034 u82 82),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u102 Z2787 102),(R Z6717 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R Z7259 u82 82),(R u1 Z424 1)⟩,⟨Z1343,Z5261,Z1343,Z1343⟩,⟨(R u44 Z2137 44),(R Z6192 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),Z6832,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4788 u22 22) u86 86),(R Z7489 u88 88),(R u79 Z657 79)⟩,⟨Z1482,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1482,Z1482⟩,⟨Z2318,(R Z6368 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z6961,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z7091 u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4951 u22 22) u76 76) u86 86),Z7653,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1819 36),Z5836,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2573 113),Z6595,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R Z7190 u82 82),(R u102 Z286 102)⟩,⟨Z1181,(R (R Z5087 u22 22) u86 86),Z7828,Z1181⟩,⟨Z2015,Z6076,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6748 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,(R (R Z4290 u22 22) u86 86),(R Z7288 u82 82),Z471⟩,⟨Z1389,(R (R Z5320 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2153,(R Z6218 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z6873 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R Z4815 u90 90),(R (R Z7511 u88 88) u122 122),Z695⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨Z2354,Z6416,Z2354,Z2354⟩,⟨(R u127 Z3295 127),Z6986,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7111,(R u65 Z116 65)⟩,⟨Z960,(R (R (R Z4975 u76 76) u90 90) u112 112),Z7683,Z960⟩,⟨(R u102 Z1899 102),Z5938,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2686 116),(R Z6627 u122 122),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R Z7215 u82 82),(R u79 Z346 79)⟩,⟨Z1241,(R Z5187 u112 112),Z1241,Z1241⟩,⟨(R u36 Z2049 36),Z6120,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u116 Z2902 116),Z6772,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4538 u112 112),Z7335,(R (R Z511 u76 76) u90 90)⟩,⟨Z1406,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1406,Z1406⟩,⟨Z2203,Z6268,Z2203,Z2203⟩,⟨Z3200,Z6897,Z3200,Z3200⟩⟩,⟨⟨Z720,Z4880,(R (R Z7538 u88 88) u122 122),Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5535 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2384,Z6462,Z2384,Z2384⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z179,Z3663,(R Z7136 u122 122),Z179⟩,⟨Z984,(R Z5011 u76 76),(R Z7740 u122 122),Z984⟩,⟨(R u102 Z1958 102),Z5994,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2732 113),Z6667,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z386,Z3879,(R Z7234 u82 82),Z386⟩,⟨Z1294,Z5211,Z1294,Z1294⟩,⟨Z2109,Z6161,Z2109,Z2109⟩,⟨Z2981,Z6811,Z2981,Z2981⟩⟩,⟨⟨Z582,(R Z4740 u76 76),Z7393,Z582⟩,⟨(R Z1442 u90 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6312,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3234 63),Z6920,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4905 u22 22) u76 76) u86 86),Z7568,(R u79 Z746 79)⟩,⟨Z1644,Z5601,Z1644,Z1644⟩,⟨(R u49 Z2509 49),(R Z6530 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,(R Z7043 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7071,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7632 u122 122),(R u15 Z768 15)⟩,⟨(R Z1762 u100 100),Z5750,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7172 u122 122),(R u65 Z239 65)⟩,⟨Z1130,(R Z5055 u76 76),(R Z7796 u122 122),Z1130⟩,⟨Z1978,(R Z6046 u88 88),Z1978,Z1978⟩,⟨(R u102 Z2796 102),Z6721,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4114 u76 76),(R Z7265 u82 82),(R u65 Z437 65)⟩,⟨Z1356,(R Z5288 u112 112),Z1356,Z1356⟩,⟨Z2141,(R Z6197 u82 82),Z2141,Z2141⟩,⟨(R u44 Z3087 44),(R Z6838 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z669,(R (R Z4794 u22 22) u86 86),(R Z7494 u88 88),Z669⟩,⟨Z1493,(R (R Z5417 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2329,(R Z6386 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3262 127),(R Z6970 u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7096,(R u65 Z63 65)⟩,⟨Z888,(R Z4958 u76 76),(R Z7659 u122 122),Z888⟩,⟨(R u36 Z1825 36),Z5842,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6600 u122 122),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z300,Z3765,(R (R Z7201 u82 82) u122 122),Z300⟩,⟨Z1190,(R (R Z5111 u90 90) u112 112),(R Z7839 u122 122),Z1190⟩,⟨Z2027,Z6088,Z2027,Z2027⟩,⟨Z2859,(R Z6753 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z481,(R (R Z4302 u22 22) u86 86),(R Z7308 u88 88),Z481⟩,⟨Z1394,(R (R Z5325 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2167,(R Z6228 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,(R Z4823 u90 90),(R Z7518 u88 88),Z703⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨Z2361,Z6424,Z2361,Z2361⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7117 u122 122),(R u65 Z127 65)⟩,⟨Z966,(R Z4980 u76 76),Z7690,Z966⟩,⟨(R u102 Z1906 102),(R Z5963 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 Z2695 116),Z6632,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z359,Z3842,(R Z7219 u82 82),Z359⟩,⟨Z1274,(R (R Z5195 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u102 Z2060 102),Z6131,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2920 49),(R Z6793 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4636 u112 112),(R Z7342 u122 122),(R u79 Z550 79)⟩,⟨Z1410,(R (R Z5356 u22 22) u86 86),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z6287,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,(R (R Z6903 u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),(R Z4885 u112 112),(R (R Z7545 u88 88) u122 122),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2394 102),(R Z6491 u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3399,Z7023,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3670,Z7143,(R (R Z191 u76 76) u100 100)⟩,⟨(R u116 Z1005 116),(R Z5037 u76 76),Z7752,(R u116 Z1005 116)⟩,⟨(R u102 Z1962 102),Z5999,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2743 113),(R Z6672 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z397,Z3886,(R Z7239 u82 82),Z397⟩,⟨Z1298,(R Z5224 u90 90),Z1298,Z1298⟩,⟨Z2115,(R Z6167 u122 122),Z2115,Z2115⟩,⟨Z2988,Z6818,Z2988,Z2988⟩⟩,⟨⟨Z586,(R Z4749 u76 76),(R Z7403 u88 88),Z586⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5399 u22 22) u86 86) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 Z2254 44),Z6323,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3244 63),Z6934,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4915 u76 76),Z7581,(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),(R Z5639 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2514 49),Z6536,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R Z7047 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R Z7054 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4921 u22 22) u76 76) u86 86),Z7593,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5704 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6541,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3690,Z7150,(R u1 Z199 1)⟩,⟨(R Z1045 u22 22),(R (R Z5043 u76 76) u112 112),(R Z7768 u122 122),(R Z1045 u22 22)⟩,⟨(R u102 Z1967 102),Z6022,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2774 u38 38),(R Z6699 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7247 u82 82) u122 122),(R Z404 u88 88)⟩,⟨Z1303,(R Z5234 u90 90),Z1303,Z1303⟩,⟨Z2125,(R Z6174 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6823,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4773,Z7427,(R u15 Z622 15)⟩,⟨Z1467,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1467,Z1467⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6348 u122 122),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3251 127),(R Z6951 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R Z7083 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4944 u22 22) u76 76) u86 86),Z7644,(R (R Z810 u76 76) u112 112)⟩,⟨Z1808,(R Z5824 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3746,(R Z7179 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,(R (R Z5077 u22 22) u86 86),Z7806,Z1168⟩,⟨Z2001,Z6061,Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z6734 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4202,(R Z7272 u82 82),(R u65 Z449 65)⟩,⟨Z1370,(R Z5303 u112 112),Z1370,Z1370⟩,⟨Z2146,(R Z6203 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6844,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R Z4799 u90 90),(R Z7502 u88 88),Z688⟩,⟨Z1499,(R Z5428 u90 90),Z1499,Z1499⟩,⟨Z2344,(R (R Z6399 u88 88) u122 122),Z2344,Z2344⟩,⟨(R u63 Z3269 63),Z6975,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3587,Z7103,(R Z87 u82 82)⟩,⟨Z940,(R Z4964 u76 76),(R Z7666 u122 122),Z940⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5857 u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2634 113),Z6614,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R (R Z7206 u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1201,(R Z5144 u112 112),Z1201,Z1201⟩,⟨(R u36 Z2036 36),(R Z6102 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,(R Z6762 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z492,Z4438,(R Z7316 u88 88),Z492⟩,⟨Z1399,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1399,Z1399⟩,⟨(R (R Z2185 u108 108) u122 122),Z6242,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3188,Z6889,Z3188,Z3188⟩⟩,⟨⟨Z711,(R Z4855 u112 112),(R Z7527 u88 88),Z711⟩,⟨Z1542,(R Z5513 u90 90),Z1542,Z1542⟩,⟨(R Z2373 u38 38),Z6444,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3352,Z7007,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7122,Z141⟩,⟨Z972,(R Z4989 u76 76),Z7712,Z972⟩,⟨(R u102 Z1951 102),Z5978,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2700,(R Z6650 u122 122),Z2700,Z2700⟩⟩,⟨⟨Z370,Z3854,(R (R Z7226 u82 82) u122 122),Z370⟩,⟨(R Z1286 u90 90),(R (R Z5202 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2084,Z6142,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6799 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4710 u112 112),(R Z7369 u122 122),(R Z562 u76 76)⟩,⟨Z1418,(R (R Z5367 u22 22) u86 86),Z1418,Z1418⟩,⟨(R u44 Z2243 44),(R Z6294 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3224 u122 122),(R Z6909 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4894 u112 112),(R Z7553 u88 88),(R u15 Z734 15)⟩,⟨Z1623,(R (R Z5568 u90 90) u112 112),Z1623,Z1623⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6506,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7036 u122 122),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7059,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4929 u76 76),(R Z7604 u122 122),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5734 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6546,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3699,Z7156,(R u65 Z221 65)⟩,⟨Z1064,(R (R Z5047 u76 76) u112 112),Z7780,Z1064⟩,⟨(R u102 Z1971 102),(R Z6027 u122 122),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6712 u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4070 u76 76),(R (R Z7256 u82 82) u122 122),(R u1 Z411 1)⟩,⟨Z1307,(R Z5243 u112 112),Z1307,Z1307⟩,⟨Z2134,(R Z6184 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3051 127),Z6829,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z7452 u122 122),(R u79 Z647 79)⟩,⟨Z1479,(R (R Z5409 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u44 Z2265 44),(R Z6362 u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3255 127),(R Z6957 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7087 u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z7650,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5832 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3758,(R Z7184 u82 82),(R u102 Z277 102)⟩,⟨(R Z1177 u88 88),(R (R Z5083 u22 22) u86 86),Z7819,(R Z1177 u88 88)⟩,⟨Z2009,Z6068,Z2009,Z2009⟩,⟨(R u127 Z2841 127),Z6738,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,(R (R Z4266 u22 22) u86 86),(R Z7279 u82 82),Z460⟩,⟨Z1381,(R (R Z5314 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u44 Z2150 44),(R Z6208 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3152 127),Z6865,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,Z4810,(R Z7506 u88 88),Z692⟩,⟨Z1504,Z5441,Z1504,Z1504⟩,⟨Z2349,Z6410,Z2349,Z2349⟩,⟨(R u127 Z3291 127),(R Z6981 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,Z7108,(R u1 Z103 1)⟩,⟨Z950,(R (R Z4972 u76 76) u90 90),(R Z7672 u122 122),Z950⟩,⟨(R Z1894 u38 38),(R Z5865 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2680 116),Z6624,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R (R Z7211 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R Z1208 u22 22),Z5169,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2040,Z6110,Z2040,Z2040⟩,⟨(R u116 Z2891 116),Z6767,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4498 u112 112),(R Z7331 u122 122),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1403,Z1403⟩,⟨(R u44 Z2191 44),Z6255,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,Z6893,Z3195,Z3195⟩⟩,⟨⟨Z717,Z4877,(R Z7533 u88 88),Z717⟩,⟨(R Z1550 u86 86),(R Z5521 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2381,Z6454,Z2381,Z2381⟩,⟨Z3373,Z7012,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3642,Z7130,(R u36 Z161 36)⟩,⟨Z978,(R (R Z5008 u76 76) u112 112),Z7728,Z978⟩,⟨(R u102 Z1955 102),Z5990,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z378,Z3874,(R Z7230 u82 82),Z378⟩,⟨Z1291,(R (R Z5206 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2105,Z6148,Z2105,Z2105⟩,⟨Z2971,Z6806,Z2971,Z2971⟩⟩,⟨⟨Z579,(R Z4736 u76 76),Z7379,Z579⟩,⟨Z1429,(R (R Z5371 u22 22) u86 86),Z1429,Z1429⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6306,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3228 u122 122),(R Z6915 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4900 u112 112),(R (R Z7563 u88 88) u122 122),(R u79 Z743 79)⟩,⟨Z1629,(R (R Z5581 u90 90) u112 112),Z1629,Z1629⟩,⟨(R u44 Z2465 44),Z6519,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3434,(R Z7040 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7066,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4934 u76 76),(R Z7617 u122 122),(R u15 Z765 15)⟩,⟨(R Z1737 u38 38),(R Z5747 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z7162 u122 122),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R (R Z5052 u76 76) u112 112),(R Z7786 u122 122),(R Z1074 u86 86)⟩,⟨(R u102 Z1975 102),(R Z6035 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2790,Z6718,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R Z7261 u82 82),(R u1 Z426 1)⟩,⟨Z1349,(R Z5264 u112 112),Z1349,Z1349⟩,⟨(R u44 Z2138 44),(R Z6194 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),Z6833,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4791 u22 22) u86 86),(R Z7490 u88 88),(R u79 Z658 79)⟩,⟨Z1483,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1483,Z1483⟩,⟨Z2319,(R Z6370 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z6963,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z7093 u88 88),(R u1 Z44 1)⟩,⟨(R Z885 u22 22),(R (R Z4952 u76 76) u90 90),Z7654,(R Z885 u22 22)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5838,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2594,Z6596,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7193 u82 82),(R u102 Z288 102)⟩,⟨Z1187,(R Z5088 u90 90),(R Z7829 u122 122),Z1187⟩,⟨Z2016,Z6078,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,(R (R Z4294 u22 22) u86 86),(R (R Z7289 u82 82) u122 122),Z472⟩,⟨Z1390,(R (R Z5322 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2154,(R Z6219 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z6879,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z696,(R Z4818 u90 90),(R Z7512 u88 88),Z696⟩,⟨Z1512,Z5485,Z1512,Z1512⟩,⟨Z2355,Z6420,Z2355,Z2355⟩,⟨(R u127 Z3297 127),Z6990,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7112,(R u65 Z117 65)⟩,⟨Z961,(R (R Z4976 u76 76) u90 90),(R Z7684 u122 122),Z961⟩,⟨(R u102 Z1900 102),Z5954,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2688 116),(R Z6628 u122 122),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z349,Z3830,(R Z7216 u82 82),Z349⟩,⟨Z1259,(R Z5189 u112 112),Z1259,Z1259⟩,⟨Z2050,Z6122,Z2050,Z2050⟩,⟨(R Z2909 u88 88),Z6775,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),Z4546,Z7336,(R u15 Z518 15)⟩,⟨Z1407,(R (R Z5349 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2204,Z6270,Z2204,Z2204⟩,⟨Z3201,Z6899,Z3201,Z3201⟩⟩,⟨⟨Z721,Z4882,(R Z7539 u88 88),Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2391 102),Z6466,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3380,Z7018,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3665,Z7137,(R Z188 u76 76)⟩,⟨Z987,(R Z5030 u76 76),Z7741,Z987⟩,⟨(R u102 Z1959 102),Z5995,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z390,Z3881,(R Z7236 u82 82),Z390⟩,⟨Z1295,(R Z5218 u112 112),Z1295,Z1295⟩,⟨Z2110,Z6163,Z2110,Z2110⟩,⟨Z2984,Z6814,Z2984,Z2984⟩⟩,⟨⟨(R u44 Z583 44),(R Z4745 u76 76),(R Z7394 u122 122),(R u44 Z583 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5394 u22 22) u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6316,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3235 63),Z6921,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4906 u76 76),Z7571,(R u79 Z747 79)⟩,⟨Z1645,(R Z5604 u112 112),Z1645,Z1645⟩,⟨(R u49 Z2510 49),(R Z6532 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3455,(R Z7044 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,Z7074,(R u65 Z29 65)⟩,⟨Z784,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z7633,Z784⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6564,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z244,Z3737,(R (R Z7174 u82 82) u88 88),Z244⟩,⟨Z1135,(R (R Z5057 u22 22) u86 86),Z7797,Z1135⟩,⟨Z1980,Z6050,Z1980,Z1980⟩,⟨(R Z2801 u86 86),Z6724,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),(R Z7266 u82 82),(R u65 Z440 65)⟩,⟨Z1362,Z5289,Z1362,Z1362⟩,⟨Z2142,(R Z6198 u82 82),Z2142,Z2142⟩,⟨(R u116 Z3106 116),Z6839,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z671,(R (R (R Z4795 u22 22) u86 86) u112 112),(R Z7497 u88 88),Z671⟩,⟨Z1494,(R Z5418 u90 90),Z1494,Z1494⟩,⟨Z2338,(R Z6388 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3263 127),Z6971,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7097,(R u65 Z65 65)⟩,⟨(R Z889 u22 22),(R Z4959 u76 76),Z7660,(R Z889 u22 22)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5847 u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6603,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R Z7202 u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1191,(R Z5114 u90 90),(R Z7842 u122 122),Z1191⟩,⟨Z2028,Z6095,Z2028,Z2028⟩,⟨Z2874,(R Z6754 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z482,(R (R Z4306 u22 22) u86 86),(R Z7309 u88 88),Z482⟩,⟨Z1395,(R (R Z5326 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2169,(R (R Z6230 u82 82) u122 122),Z2169,Z2169⟩,⟨Z3175,Z6885,Z3175,Z3175⟩⟩,⟨⟨Z704,(R Z4825 u90 90),(R Z7520 u88 88),Z704⟩,⟨(R Z1526 u22 22),(R Z5503 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2364,Z6428,Z2364,Z2364⟩,⟨Z3324,(R Z7000 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7118,(R u65 Z128 65)⟩,⟨Z967,(R Z4984 u76 76),(R Z7696 u122 122),Z967⟩,⟨(R u102 Z1907 102),(R Z5964 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6639,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z365,Z3845,(R Z7220 u82 82),Z365⟩,⟨Z1277,(R (R Z5196 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2066,Z6132,Z2066,Z2066⟩,⟨(R u49 Z2921 49),(R Z6794 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4638,Z7346,(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5360 u22 22) u86 86),Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z6288,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3217,(R Z6904 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4886,(R Z7546 u88 88),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,Z6494,Z2401,Z2401⟩,⟨Z3403,Z7025,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3680,(R Z7144 u122 122),(R (R Z192 u76 76) u100 100)⟩,⟨(R u116 Z1006 116),(R (R Z5038 u76 76) u112 112),(R Z7753 u122 122),(R u116 Z1006 116)⟩,⟨(R u102 Z1963 102),Z6002,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2744 113),Z6694,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z3986 u22 22) u86 86),(R Z7240 u82 82),(R Z400 u88 88)⟩,⟨Z1299,(R Z5227 u90 90),Z1299,Z1299⟩,⟨Z2116,(R Z6168 u122 122),Z2116,Z2116⟩,⟨Z2989,Z6819,Z2989,Z2989⟩⟩,⟨⟨Z618,(R (R Z4752 u22 22) u86 86),(R Z7404 u88 88),Z618⟩,⟨Z1447,(R (R Z5400 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u44 Z2255 44),Z6334,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3247 63),(R Z6947 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4916 u76 76),Z7584,(R u79 Z751 79)⟩,⟨Z1655,Z5650,Z1655,Z1655⟩,⟨(R u49 Z2515 49),Z6537,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R Z7049 u82 82),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34608 ok34608)
