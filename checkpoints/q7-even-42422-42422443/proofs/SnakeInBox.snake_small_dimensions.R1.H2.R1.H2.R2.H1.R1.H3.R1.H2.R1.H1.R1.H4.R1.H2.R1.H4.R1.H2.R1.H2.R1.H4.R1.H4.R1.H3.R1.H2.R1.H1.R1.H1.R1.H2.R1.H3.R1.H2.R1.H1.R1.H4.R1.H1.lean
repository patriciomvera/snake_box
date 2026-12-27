import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 6936804515414115024916) (lf 57349)) (node (lf 1466531) (lf 954848888547082268) (lf 1062964968028782672) (lf 1466531)) (node (lf 7181295691) (lf 9150666037728258162766) (lf 7181295691) (lf 7181295691)) (node (lf 8389533805) (lf 105015709139000) (lf 8389533805) (lf 8389533805))) (node (node (lf 11342585993) (lf 1134996726765027356) (lf 6936804524210208047140) (lf 11342585993)) (node (lf 10994736881380117200906) (lf 1116985074618204200) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 105012488110088) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555109966036) (lf 115455096930384) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 8707854085975643488294) (lf 5570453523)) (node (lf 31339772796967) (lf 136353267253326) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 990896931314827284) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 7453313342881852227592) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 954842291477413904) (lf 8117414167024857743410) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 963883575726948404) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 122606955397162) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7231952416195958210572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3195235) (lf 7748515297854340235284) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7822347314543632957468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 9298167937122211463254) (lf 5436432397) (lf 5436432397)) (node (lf 16175194319) (lf 945860937725395004) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 12483584058) (lf 8707745998485074772004) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 8855446054063609479208) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 860285394758287372) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 122610311299164) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840616371454885892) (lf 8264843985735028801552) (lf 846774590507466800) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 138554572243056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 1004403882979688484) (lf 53332555767837) (lf 53332555767837)) (node (lf 1827007) (lf 6124985642184786214924) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615939732) (lf 8855391997673941401616) (lf 8117450199120411656248) (lf 8117414157133615939732)) (node (lf 532543) (lf 1135030259721961524) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 105015977410608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 891789697402585100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 8707854076080038838292) (lf 11074084997)) (node (lf 57727112241189) (lf 9150666010240467468316) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628045) (lf 1004379691844468744) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991998988336) (lf 990899682979577924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301723143) (lf 16912769148) (lf 882796790993518630) (lf 5301723143)) (node (lf 62126769446929) (lf 12482723892) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832803989) (lf 1004418175020449804) (lf 14832803989) (lf 14832803989)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 119856431841296) (lf 909830483788398640) (lf 12282159239)) (node (lf 4362543145) (lf 1116988373153087534) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 1004423674189283364) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018081) (lf 6936714439023520940044) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 7600815248872875294748) (lf 882808886426894396) (lf 1269911)) (node (lf 680003) (lf 954876376337989696) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 12818645040) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 6936714443421567451156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 89619861766160) (lf 765702101975515172) (lf 11208351879)) (node (lf 101716168335525) (lf 8855220874082240544808) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965263) (lf 1004403881100640264) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 990900776048754758) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 1080966176089964602) (lf 882796791798988838) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 116560715481146) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 991319) (lf 860288693830090772) (lf 991319) (lf 991319)) (node (lf 17249050845) (lf 747672311913824264) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107389979) (lf 819734300642934800) (lf 1062960569982206000) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 963870381587218484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 765688909446594572) (lf 3440913) (lf 3440913))) (node (node (lf 532513) (lf 123155772080156) (lf 990899676335702084) (lf 532513)) (node (lf 98531217821735768159698950) (lf 1117015860944044096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 945860937054306354) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 846758097833033748) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 90119) (lf 3490139) (lf 828743700665794580) (lf 90119)) (node (lf 10773348921001831055364) (lf 1134992876326256668) (lf 990907373722501202) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 1004418177973239864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033271307) (lf 783718705078321192) (lf 8117396144929766834212) (lf 5033271307)) (node (lf 837765199679471754) (lf 7896161319033439420456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092925651) (lf 1062924286098661384) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986667575) (lf 12818645072) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1008926174237950042) (lf 93463857463338) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 136353669906516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 122605479460884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 7231970428395444469768) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 1080943082922835984) (lf 882803390479368242) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 1135020364117164084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 8117396131735627300876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3178857) (lf 891794095449096212) (lf 872488965)) (node (lf 127005875314855) (lf 8855364982673246896156) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628107) (lf 9298276025712291807322) (lf 7315628107) (lf 7315628107)) (node (lf 16040911055) (lf 105015977771068) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 14228414548) (lf 990882084149657636) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 9298275998224501112872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 860290892316508172) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 129749620686943) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 954848892909928580) (lf 6715371526736136437776) (lf 1062947375842476080) (lf 954848892909928580)) (node (lf 35737953558581) (lf 95661807009838) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1004410480049553444) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 6936642381429482881036) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 8855401004873196158992) (lf 909828285167910968) (lf 270363)) (node (lf 1564859) (lf 1008906378532094006) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 122608700391472) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 8707773006888699510796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 6567788577942053109796) (lf 13221601413)) (node (lf 57728185999399) (lf 102265856147496) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 738665112055087112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175186156) (lf 107759119622212) (lf 16175186156) (lf 16175186156))) (node (node (lf 11745239183) (lf 116559171977268) (lf 1062940778772693030) (lf 11745239183)) (node (lf 32439284441139) (lf 14362001460) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 1062954524816015372) (lf 5839151175) (lf 5839151175)) (node (lf 68726792364093) (lf 738665108900970504) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188425) (lf 138548129792016) (lf 1062952873400696880) (lf 188425)) (node (lf 136901614297257) (lf 8855392014166615818286) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 1062954526426628132) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 738667310071709708) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 8264898035527627112476) (lf 909830484191166524) (lf 1237135)) (node (lf 1728707) (lf 1080977167783411776) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 129749620613168) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 7748371182666264117268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 828752495148138532) (lf 13356032135)) (node (lf 828755251310133384) (lf 963862685005807656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 1004410478170505224) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980582643) (lf 1062972120894373958) (lf 16980582643) (lf 16980582643))) (node (node (lf 82209907429036952849055752) (lf 123156241842240) (lf 8707745999584586399782) (lf 82209907429036952849055752)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (node (lf 991329) (lf 1004406080929234964) (lf 991329) (lf 991329)) (node (lf 16980484317) (lf 801715503818473480) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 963849490866274320) (lf 129749620490288) (lf 14698127515)) (node (lf 138001394393267) (lf 1135007169977434164) (lf 138001394393267) (lf 138001394393267)) (node (lf 8657838173) (lf 105014501179430) (lf 8657838173) (lf 8657838173)) (node (lf 3277077) (lf 846753699786522636) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 783712100559470620) (lf 8707809066472044118084) (lf 6510092321)) (node (lf 15503909063) (lf 8265096221399022469198) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 105015306682418) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 81369229557780) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7231970434992514236436) (lf 1106053)) (node (lf 125355601207458) (lf 8855274910680699322396) (lf 125355601207458) (lf 125355601207458)) (node (lf 1053962173398212802) (lf 9150593983432754987092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 122607895380024) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403029131) (lf 1008898686447255592) (lf 7453331372673524531236) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8043744278822639026216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 1004384090159480844) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 129757338239056) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 6198808649475800924176) (lf 7453367404769078444074) (lf 14161240211)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 860278799299035172) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 8707709954294892953608) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 7896134284241535614992) (lf 97863514849330) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 1080980466318344244) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876131) (lf 1004423674591936554) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8117414146134136815628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 8707773011286746021908) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 9150539909450900865052) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529797) (lf 105013293342740) (lf 7315529797) (lf 7315529797)) (node (lf 1974385) (lf 1004411581708681284) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 14631067738) (lf 8707809048879858073636) (lf 79174300680324)) (node (lf 26941189333009) (lf 11677466670) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785989) (lf 882782499154460684) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 6124949611188743929864) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 95667175669776) (lf 909828284765110320) (lf 116558702747780)) (node (lf 4362543159) (lf 819750793988456494) (lf 4362543159) (lf 4362543159)) (node (lf 105181121531399715726983196) (lf 1004413778584485924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034753) (lf 666609716033650700) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 8855446040869469945872) (lf 990893079265935416) (lf 778267)) (node (lf 96716463925156082222497824) (lf 8265096208204882935862) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941733) (lf 122609103093808) (lf 1941733) (lf 1941733)) (node (lf 3195187) (lf 1062926485121794060) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7453232293481722200100) (lf 1105927)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813078204559) (lf 860280996443275272) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1062972120760156228) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 927841589735833654) (lf 801731998506172454) (lf 11745222791)) (node (lf 92484965266054652776169490) (lf 16643981364) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951430) (lf 1004392886789505044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 738665111048454152) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 466953) (lf 783705504295010320) (lf 990899676335603760) (lf 466953)) (node (lf 136351858475176) (lf 9298122879135705120814) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 860285396503117862) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 747674507178983436) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 10469408796) (lf 1062952873400860732) (lf 1826959)) (node (lf 14295801989) (lf 1080980466318344256) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 860290894866645042) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506497) (lf 6936723450620822208532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751602697) (lf 10940022812) (lf 990882084149395492) (lf 2751602697)) (node (lf 101166412513416) (lf 819747495453573160) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192721) (lf 1004413776705437704) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582613) (lf 1004418179181199434) (lf 16980582613) (lf 16980582613))) (node (node (lf 720655664502898824) (lf 963883580894396494) (lf 8707773021182350671910) (lf 720655664502898824)) (node (lf 29140480991253) (lf 14630469696) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278171) (lf 891817739512496148) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513899808129212) (lf 74772159791112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 1134986279256490000) (lf 1062970465587003440) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 113254932676660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709958095008) (lf 990896932522786854) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375389) (lf 990868890009862156) (lf 3375389) (lf 3375389))) (node (node (lf 123156108116112) (lf 7895990175650529263644) (lf 990902974870585418) (lf 123156108116112)) (node (lf 13356277897) (lf 8855401038958056620110) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 1062972119552196658) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 1062930883168043028) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 846758100785922068) (lf 1138823)) (node (lf 30239724216359) (lf 963856087936139292) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1004410481660166204) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 11678277678) (lf 8707709969688055742500) (lf 13624270987)) (node (lf 61026049810471) (lf 9298122875837170237480) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 1004393985764278284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 122609640210514) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 702640711002193936) (lf 909820588586516522) (lf 3557007381)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 122606552743972) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 1062924286098538504) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730837) (lf 9150512881256066826256) (lf 846777890384609336) (lf 121508719730837)) (node (lf 16912982202) (lf 1135024762163740724) (lf 16912982202) (lf 16912982202)) (node (lf 1990891) (lf 105015306240048) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 882782498147827724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 8117513229723985657876) (lf 4630683653)) (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 12818645087) (lf 7315529741) (lf 7315529741)) (node (lf 62129722499121) (lf 107758515519556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 16107044931) (lf 765703201487142950) (lf 1171471)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 909832137485139980) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 630578721601978376) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 9664200720) (lf 101162049536048) (lf 3691175955)) (node (lf 4362543157) (lf 927837185984954414) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 945860936114782244) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050873) (lf 8707529812508821061644) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 8707809059874974351416) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 954865381221597242) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876133) (lf 115461539381296) (lf 1876133) (lf 1876133)) (node (lf 3375413) (lf 1062926485121990668) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 747687705076613156) (lf 9597689991)) (node (lf 31339370061833) (lf 136350717116456) (lf 31339370061833) (lf 31339370061833)) (node (lf 999912930287337614) (lf 122604673695752) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023667) (lf 108864469598278) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 1135007172595253302) (lf 7231970444888118886438) (lf 1187857)) (node (lf 133603213631667) (lf 123157516910646) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 105013292957716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 747672308155727880) (lf 16980598973) (lf 16980598973))) (node (node (lf 1946378251) (lf 8264925050528321617936) (lf 1062958370958917680) (lf 1946378251)) (node (lf 33539064487979) (lf 9298276001523035996206) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 860290894061338662) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 747674510937079820) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 113260167282716) (lf 909834882237677636) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 1080981565829988416) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 891817741525762098) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 6936741465019331723284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520455) (lf 927831143905607708) (lf 6936777502612443775012) (lf 11342520455)) (node (lf 58827831894059) (lf 927833887450071080) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 945830694914506760) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110080740) (lf 122609103339594) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 87970662154376) (lf 1135020366734786638) (lf 1062940778772955174) (lf 87970662154376)) (node (lf 33538661720085) (lf 16912449600) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139091) (lf 81370236452884) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 801715505831755784) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 837748699823554576) (lf 8707691962986127622194) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 123151745286196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 122606687420454) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 7231925394598193938444) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 9297942725255005323292) (lf 990902975675990090) (lf 417827)) (node (lf 1622152) (lf 9150566958536455831630) (lf 1622152) (lf 1622152)) (node (lf 9224444023324234301610) (lf 1004410481391730744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162451) (lf 7748434233061047418900) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3293529) (lf 7231952420594004721684) (lf 90117)) (node (lf 1351717) (lf 963856087936040988) (lf 120953259130960) (lf 1351717)) (node (lf 7181393995) (lf 8043744303011894837332) (lf 7181393995) (lf 7181393995)) (node (lf 13429788193594314408036) (lf 101161445752888) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756683911430455428) (lf 11275624488) (lf 7231952429390097743908) (lf 756683911430455428)) (node (lf 102816082649227) (lf 8265069178910537269288) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 74773770788872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 122609640030288) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 1062940778773151782) (lf 10134659219)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 990873288258060308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 828737103596027912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 963849490866372624) (lf 846774593460338738) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 981897974504865844) (lf 33539064504349) (lf 33539064504349)) (node (lf 843843) (lf 860285396771553322) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 7453313345080875483148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3228003) (lf 8117450179329202356244) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 7896134290838605381660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 9150666042126304673878) (lf 6241738821) (lf 6241738821)) (node (lf 16175194287) (lf 1004418178241675324) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 1335360) (lf 909817290051633188) (lf 1155085)) (node (lf 131403384971407) (lf 9150593959243499175976) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 1004400582834143244) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710259417144) (lf 1062970465587028060) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117108525670547) (lf 8855139796094808195088) (lf 882803388063301680) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 138555109113976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 860290893927120932) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 666609713886167052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 9298113855443775946768) (lf 882806689014251576) (lf 8117414157133615939724)) (node (lf 516155) (lf 7822257256844736544822) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 103360468844592) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 909804095912099852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1062930883168501780) (lf 13221568645)) (node (lf 31339370061863) (lf 95668786282536) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285802479628) (lf 860268901815189512) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991730552880) (lf 990899676537126980) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 1080959579020197934) (lf 91264834207782) (lf 5301985295)) (node (lf 11216124835161333678120) (lf 524340) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295802005) (lf 1004423672578670604) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 666607517010395144) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 123154966773776) (lf 103359462211632) (lf 14429642887)) (node (lf 66524816023593) (lf 8855364992568851546158) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 105014367158308) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 7231862344203410636812) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 7822176177757792567324) (lf 882808888037507132) (lf 1269903)) (node (lf 1614019) (lf 963883575726948416) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 6980100144) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 7231862348601457147924) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 765702103586127908) (lf 13355835527)) (node (lf 92919941079177) (lf 9150368779262130241576) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465169) (lf 860290892048072712) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 1004423676470984774) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 113260637044800) (lf 7748515307749944885286) (lf 82209907356971112272592904)) (node (lf 1089973376418857106) (lf 123157785346106) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967253) (lf 828743701672427540) (lf 8120967253) (lf 8120967253)) (node (lf 17249050813) (lf 8707610875103090622472) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537361555) (lf 79169132593168) (lf 115454224498736) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 1008906378532012084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 8707628891700623392780) (lf 3457297) (lf 3457297))) (node (node (lf 794657) (lf 131951865233436) (lf 107759119499332) (lf 794657)) (node (lf 14430101703) (lf 1135030259721961536) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 1004418177570586674) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 882786895388868628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 8117396136133673811988) (lf 155655)) (node (lf 88255274414891845003001860) (lf 837755296893321244) (lf 8707854110164899299410) (lf 88255274414891845003001860)) (node (lf 129207314800843) (lf 9298122900026426048596) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 990896933730746424) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885902347) (lf 92369916002344) (lf 828752498369429540) (lf 2885902347)) (node (lf 1053944579064422562) (lf 8265096200508301541416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211795902611) (lf 1062972116733624328) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130803) (lf 6980100176) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 6936777505910978658346) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 138552693194836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 846751502105542664) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 1116971880478670864) (lf 8707746006181656166450) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 963886874261880884) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8707691942095406694412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 8707754996888236507156) (lf 1409359877)) (node (lf 100617059360903) (lf 7896161312436369653788) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 9150666047623862812768) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 122608163815484) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 14228676692) (lf 90166933454884) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 11677368366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 846753702135431180) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 129757338239080) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 7600815242275805528080) (lf 846777889042399280) (lf 116558702747794)) (node (lf 3825655861) (lf 954858784151732270) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 891817740586237988) (lf 6241820701) (lf 6241820701)) (node (lf 8658067521) (lf 7231790286609372577804) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 9150548910053085855760) (lf 8117477220718175928376) (lf 270351)) (node (lf 1564855) (lf 1080963973643763766) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 108864469516336) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 945832893065330700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 57727112241161) (lf 11274813480) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1004392885984198664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 122608700686404) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 131952334995508) (lf 6936777503711955402790) (lf 13892722831)) (node (lf 63225610018867) (lf 14630469684) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 1062926485121916940) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553884) (lf 6789140484234552836104) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3825377289) (lf 783705503489703952) (lf 909834881834975280) (lf 3825377289)) (node (lf 12416630952) (lf 8265105211006091182126) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 1062972118612672548) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195139) (lf 7748371178268217606156) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 9150341751067296202780) (lf 909830485801779260) (lf 1564823)) (node (lf 1613893) (lf 963886874261880896) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 129757338239024) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 738671709728833556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 1080943082922598416) (lf 846766893926055972) (lf 1122313)) (node (lf 101166412513444) (lf 1008898681950601256) (lf 101166412513444) (lf 101166412513444)) (node (lf 7584096337) (lf 891817738707189768) (lf 7584096337) (lf 7584096337)) (node (lf 16712098005) (lf 111057050402890) (lf 16712098005) (lf 16712098005))) (node (node (lf 79724190736521) (lf 131952334995520) (lf 891803991053746214) (lf 79724190736521)) (node (lf 31339638579221) (lf 13825065024) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248956272724) (lf 882810540257738772) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980484285) (lf 828737101985349640) (lf 16980484285) (lf 16980484285))) (node (node (lf 12550627475) (lf 981863889644191760) (lf 990907372917112880) (lf 12550627475)) (node (lf 102816351084699) (lf 102258876825652) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 122606687223846) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 882782497342357516) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 6862972507520915324956) (lf 8707854102468317904964) (lf 10805813393)) (node (lf 14430036103) (lf 8855392031758801862734) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 97863514972210) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 945837291111579668) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7453331363877431509012) (lf 1138821)) (node (lf 1026913085091496068) (lf 9150422815860589019164) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 9150666041026793046100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168868) (lf 1062954527768805432) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476770955) (lf 1080956280485314600) (lf 846766895268331556) (lf 11476770955)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 860277698176778252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 990907373118521426) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 85771570872336) (lf 882798990822244394) (lf 14161436819)) (node (lf 135802102669491) (lf 123159932829786) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 1004393987374891044) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 882780299124572168) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 8043708236831480463376) (lf 1062947375842721842) (lf 103914654638221)) (node (lf 11658900734477227950108) (lf 981902372551442484) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925351) (lf 105014769811498) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 846753702739410956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 990873288056635412) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 8043744272225569259548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436383245) (lf 105015977697340) (lf 5436383245) (lf 5436383245)) (node (lf 62129856946281) (lf 909834889686761540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771571798154) (lf 15033720928) (lf 990882084955062308) (lf 85771571798154)) (node (lf 62125695688745) (lf 116559910174766) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804051) (lf 1004410478438940684) (lf 14832804051) (lf 14832804051)) (node (lf 16980599027) (lf 630578717843881992) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 9664102416) (lf 101160438923312) (lf 1237015)) (node (lf 66524816023607) (lf 8855256906177794457646) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890978005) (lf 105014366961700) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969249) (lf 7748299120674179547148) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 9150593946049359642640) (lf 101162049732664) (lf 188431)) (node (lf 96718788228421268288241712) (lf 9150539923744552026166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 12818448432) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 8707809035685718540300) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 747687703466000420) (lf 2617319431)) (node (lf 31338833158153) (lf 119858042454056) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 909835989198389318) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 954863187500105782) (lf 801732000116785190) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 16912449588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 860278798225293332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498287898684) (lf 8117306057544056471560) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10330428900450144256008) (lf 7822203192758487072784) (lf 107759119401008) (lf 10330428900450144256008)) (node (lf 136351858475176) (lf 8855446057362144362542) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1004400584578973734) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 6936723446222775697420) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 990895279094595644) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 1117009263874179136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1004406082942500914) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 7231871355800711905300) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 10469531676) (lf 90166933192740) (lf 9740061023700435124228)) (node (lf 101166412497032) (lf 7600878305864728363048) (lf 101166412497032) (lf 101166412497032)) (node (lf 1728595) (lf 74773166686216) (lf 1728595) (lf 1728595)) (node (lf 16711983317) (lf 1004423676739420234) (lf 16711983317) (lf 16711983317))) (node (node (lf 79724123619464) (lf 981897979403911246) (lf 945847186716491814) (lf 79724123619464)) (node (lf 33538930286629) (lf 15033172032) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 1004411578487455764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 990866690986606600) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 819734301314039824) (lf 129749620686896) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 116553870213172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 1004423674323501094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 76972793659404) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 8264925057125391384604) (lf 111057654382666) (lf 303139)) (node (lf 1622212) (lf 9150548944137946316878) (lf 1622212) (lf 1622212)) (node (lf 16846250187) (lf 860290895269298232) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 7231925398996240449556) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8707709960891962720276) (lf 1204359)) (node (lf 30239724199943) (lf 981870486714056732) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436432453) (lf 9298140915524447191126) (lf 5436432453) (lf 5436432453)) (node (lf 7449731119) (lf 891817742196850748) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 13087653934) (lf 7453367401470543560740) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8265123222106065813544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 860280996711710732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 7600761199080276983824) (lf 8707773023381373927466) (lf 5704491029)) (node (lf 135801968418983) (lf 136354475212896) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 860285396368900132) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 990866691792273416) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 7896161305839299887120) (lf 7453367412465659838520) (lf 121508719730829)) (node (lf 138551150198940) (lf 1008926169741606964) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925283) (lf 122607492284464) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 8117450174931155845132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 945837292588253204) (lf 4630814725)) (node (lf 26940786663461) (lf 8855446047466539712540) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628101) (lf 129755190755423) (lf 7315628101) (lf 7315628101)) (node (lf 62129454063665) (lf 122608700489796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 16107724912) (lf 801731996492890150) (lf 3154255887)) (node (lf 35737416572945) (lf 136351119769646) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916693) (lf 1004413776973873164) (lf 14295916693) (lf 14295916693)) (node (lf 16846315739) (lf 8707493781512778776584) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 113259361976336) (lf 1062950674377408560) (lf 5838921751)) (node (lf 66524816023605) (lf 954858784151830574) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733455517) (lf 945846088077295652) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050865) (lf 6125057699778824273932) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 92369446043676) (lf 8707854095871248138296) (lf 1319055)) (node (lf 565315) (lf 981886979388473402) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 122609640030256) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 8707610890496253411364) (lf 10134560903)) (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 1071978770998050958) (lf 860285394489851912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056435) (lf 108858027147334) (lf 2056435) (lf 2056435))) (node (node (lf 26939175837705) (lf 102265520652346) (lf 7453331373773036159014) (lf 26939175837705)) (node (lf 133602945163411) (lf 131953610063926) (lf 133602945163411) (lf 133602945163411)) (node (lf 712789) (lf 122605479002132) (lf 712789) (lf 712789)) (node (lf 139105067180253) (lf 6567788562548890320904) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 111056043720752) (lf 3959660571)) (node (lf 33539064422427) (lf 837769590141796404) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1004406082137194534) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8707610877302113878028) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 116558702215196) (lf 8117477227315245695044) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 1117010363385823296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044840) (lf 1004411580500721714) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260741) (lf 765693305882492948) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454789) (lf 1080949679992365084) (lf 801730898994544676) (lf 92918464454789)) (node (lf 10994520702000933650442) (lf 963862685005905960) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618214931) (lf 1004418174752014344) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110080724) (lf 1062960575552520266) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1204243) (lf 963886874261880867) (lf 945847188192903206) (lf 1204243)) (node (lf 11363464596172608782372) (lf 116562057658446) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 138003542139083) (lf 122605479264276) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 8707664918298619166728) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 7822257235954015617040) (lf 7231970451485188653106) (lf 51129237020685)) (node (lf 1548349) (lf 131948912050228) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1062954526560845862) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 801717706465624076) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 837755296490618908) (lf 8707854105766852788298) (lf 1351843)) (node (lf 1605768) (lf 9298140911126400680014) (lf 1605768) (lf 1605768)) (node (lf 1941613) (lf 891817741928415288) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 8117369114535909539860) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7305739396888977145876) (lf 155653)) (node (lf 10773132748219717271556) (lf 1008892084880834588) (lf 1062970465587003472) (lf 10773132748219717271556)) (node (lf 58829979639883) (lf 8265105231896812109908) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 122607895183416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 11274838056) (lf 7453313358275015016484) (lf 1138699)) (node (lf 129205167055019) (lf 8855364989270316662824) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 122604674154504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 120952655151184) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1117010366271782998) (lf 846770192460939306) (lf 10403094675)) (node (lf 65424633258023) (lf 123159530176596) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1004423673115541524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 828737105206640648) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 981863889644290064) (lf 8707709977384637136946) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 1008919572671742004) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 860288695306485802) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 828739302619283468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 882786897804951572) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 8043708243428550230044) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 9298239994716249522262) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 990896933999181884) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 1597504) (lf 909817291662245924) (lf 1946296333)) (node (lf 855780147877691534) (lf 9298167911833444024360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 860288693293219852) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 1062972122370768988) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 9297861653864642740240) (lf 97861903990832) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 819750793317351470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1004406082002976804) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414155484147122316) (lf 8043744265628499492880) (lf 8707746009480191049784) (lf 8117414155484147122316)) (node (lf 516151) (lf 954863182198341686) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 122608163455024) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 8117477196528920117260) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 6272640672762163413028) (lf 10000375941)) (node (lf 26940786663433) (lf 11274715176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1004384089891045384) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 1004423676336767044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 10939269172) (lf 990883183661023270) (lf 9731956875)) (node (lf 11216124826914795094032) (lf 13825065012) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990909030104334484) (lf 105012756545548) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298289549712696230074) (lf 8707529810309797806088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 131951059927056) (lf 990895278289027120) (lf 14429905047)) (node (lf 8120705081) (lf 9298086850338686091310) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 90166933577764) (lf 139103053717661) (lf 139103053717661)) (node (lf 1157563659344281824) (lf 7305649320498383061004) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564827) (lf 7895963154052764991516) (lf 8707746011679214305340) (lf 1564827)) (node (lf 1630403) (lf 981897974504865856) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14966128688) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 7305649324896429572116) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 8707628904894762926116) (lf 11208417415)) (node (lf 101716168335497) (lf 819747494782468136) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 1004406080123928584) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 122608834904134) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 116553870213155) (lf 8117450189224807006246) (lf 82209907429036952849072140)) (node (lf 8929061901273685835922) (lf 131953878499386) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794709) (lf 1004403881905946644) (lf 794709) (lf 794709)) (node (lf 141304224653533) (lf 765686708812726280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 927820693310439440) (lf 120952453726256) (lf 10537361547)) (node (lf 103916399648939) (lf 1080963973643681844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 909832139229970470) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 801717702841729036) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 136349911810076) (lf 1062957271447371844) (lf 4362346513)) (node (lf 15503843527) (lf 1117024657037197376) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 990896933328093234) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 891794094777827348) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 828743702276407316) (lf 155659)) (node (lf 10773348927598900822020) (lf 7600896313666168111132) (lf 1062964968028962898) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 8265123246295321624660) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957302051044) (lf 105015709335608) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033517067) (lf 954855490918711336) (lf 8707691955289546227748) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8855392010868080934952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 860268902083624972) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 14966128720) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1080987066810892384) (lf 828755795293700138) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 123159664394326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1062930883168428052) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 8117414143935113560072) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 1134986279256588304) (lf 8707755013380910923826) (lf 86322065875085)) (node (lf 68723839311901) (lf 981901273039798324) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 909832139498405930) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 7231970430594467725324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 909808493958610964) (lf 2483101701)) (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480589) (lf 9298240000213807661152) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 1062952873400983612) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 14362632278) (lf 1062939679261327396) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 1004406080392364044) (lf 6241820693) (lf 6241820693)) (node (lf 8389615707) (lf 5460866824533992112136) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558232961156) (lf 8264898028930557345808) (lf 882806686598234160) (lf 116558232961156)) (node (lf 66524279136309) (lf 1080959575597154350) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 1004411579561197604) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 7305577262904345001996) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 9298122862643030704144) (lf 8707773031077955321912) (lf 778273)) (node (lf 1564847) (lf 1116992771199598646) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 122608834625584) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 990868890010124300) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 6936723459416915230756) (lf 13221666949)) (node (lf 31339370061861) (lf 113260972589096) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 860278797419986952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 1062957277017636932) (lf 17181843694) (lf 17181843694))) (node (node (lf 11745222795) (lf 138549404860468) (lf 7231925408891845099558) (lf 11745222795)) (node (lf 63225878454323) (lf 15033172020) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 1062972117002059788) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 6936714436824497684488) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 172041) (lf 6715398548333900709904) (lf 107757508788272) (lf 172041)) (node (lf 136351858475176) (lf 8855401021365870575662) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 105014500917286) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 738667311682322444) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 9297915703657241051164) (lf 990895278289190972) (lf 1826967)) (node (lf 11953940565910645915652) (lf 981901273039798336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 860288695843356722) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 8707601874500905631764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1140924423) (lf 1080953530431176720) (lf 882795691481890852) (lf 1140924423)) (node (lf 92919873962120) (lf 1080956277062271016) (lf 92919873962120) (lf 92919873962120)) (node (lf 6510223377) (lf 1004411577682149384) (lf 6510223377) (lf 6510223377)) (node (lf 16980533461) (lf 122609103142986) (lf 16980533461) (lf 16980533461))) (node (node (lf 88520417976457) (lf 138549404860480) (lf 909818389563260966) (lf 88520417976457)) (node (lf 33538661834789) (lf 14227767360) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 882786897200971796) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 846751500763267080) (lf 16980353213) (lf 16980353213))) (node (node (lf 14698111123) (lf 1008885487811067920) (lf 1062964968028782640) (lf 14698111123)) (node (lf 138001260109995) (lf 954865381221548084) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474209) (lf 945860936248999974) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 909804095509233676) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 783712101364776988) (lf 1062957271447568452) (lf 15100813469)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 122607492726834) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 990873288056373268) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 846758099175309332) (lf 1204357)) (node (lf 125355399856260) (lf 927827290380304412) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053955576127045770) (lf 8265123247394833252438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 1062972119954849848) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 1116985077504344104) (lf 8117414159328276348964) (lf 13624254603)) (node (lf 26941189349415) (lf 8855401018067335692328) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 1004392886252634124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 1004423677276291154) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 6420169578360718196752) (lf 882798992432857130) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 860280998322323492) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 882780300735184904) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 8265069165716397735952) (lf 1062947375842918450) (lf 103914386137229)) (node (lf 139100906021021) (lf 1008923970718318644) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 122606955855914) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 8707709956493916209164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 81370840432660) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 8265105201110486532124) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628113) (lf 107764958093380) (lf 7315628113) (lf 7315628113)) (node (lf 62129722695761) (lf 909834883244310596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771370446980) (lf 15033983072) (lf 8707854084876131860516) (lf 85771370446980)) (node (lf 35737416622097) (lf 117659421818926) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330785941) (lf 891817738975625228) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 6789032397843495747592) (lf 16980599019) (lf 16980599019))) (node (node (lf 450583) (lf 100065222246416) (lf 945857082320945200) (lf 450583)) (node (lf 3825655849) (lf 837765192497971246) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218715) (lf 90166329475108) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 8117234002149041668108) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 9298167898639304491024) (lf 1062950674377605176) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 8265105215404137693238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 6375997488) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 990868890815528972) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 7748380198661611896868) (lf 4764803079)) (node (lf 57728185999397) (lf 123156577386536) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 105012487651336) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 909835982755938374) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 1008906383028650038) (lf 828753596270444582) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 12214337590) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 1004393986301149204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599021) (lf 738665112659066888) (lf 16980599021) (lf 16980599021))) (node (node (lf 1269787) (lf 7895990169053459496976) (lf 1062957271447273520) (lf 1269787)) (node (lf 16644513960) (lf 9150593962542034059310) (lf 16644513960) (lf 16644513960)) (node (lf 794719) (lf 860288695038050342) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 102265050841116) (lf 8707854098070271393852) (lf 1318945)) (node (lf 1630279) (lf 981902372551442496) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 882810542271004722) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 747678907372978196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 89620667072540) (lf 1062939679261065252) (lf 92918464454791)) (node (lf 1400875) (lf 8855256902879259574312) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 122604673957896) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980418773) (lf 111063493050442) (lf 16980418773) (lf 16980418773))) (node (node (lf 87970662170764) (lf 1008919577168183374) (lf 990883183661285414) (lf 87970662170764)) (node (lf 33538930286613) (lf 16107044928) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 909832138022010900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 74773770403848) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 7822239221555506102288) (lf 6936804531906789441586) (lf 1286173)) (node (lf 9224227824150620029082) (lf 117653516058676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 105014501376038) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 1062926485121531916) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 8855220867485170778140) (lf 1062960569982255178) (lf 319523)) (node (lf 13289160840) (lf 9298122896727891165262) (lf 13289160840) (lf 13289160840)) (node (lf 16846250155) (lf 1004406083345154104) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 7453286327881157722132) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 7453367392674450538516) (lf 1335431)) (node (lf 56628540203047) (lf 1008892084880932892) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787979) (lf 8855446079352376918102) (lf 6241787979) (lf 6241787979)) (node (lf 16175194347) (lf 1004411581171810364) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 1335348) (lf 882795692287361060) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8855419032465845207080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 105012756086796) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 1062972121699680338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687637) (lf 7822122127965194256400) (lf 93465468338218) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 138553498501216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1004400584444756004) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 1062924286098735112) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 8043735258429244735504) (lf 882806687403638840) (lf 6936696433977169445004)) (node (lf 16912982172) (lf 1080983764853276724) (lf 16912982172) (lf 16912982172)) (node (lf 1990851) (lf 105015708942384) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 882782499758440460) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8707809040083765051412) (lf 9463472261)) (node (lf 31338833174565) (lf 9150593952646429409308) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241689613) (lf 860264503768612872) (lf 6241689613) (lf 6241689613)) (node (lf 111225898279995991999184976) (lf 945863686705791044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301739535) (lf 16644333688) (lf 828753594659766310) (lf 5301739535)) (node (lf 62126769446953) (lf 138550143057966) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804037) (lf 76972189941772) (lf 14832804037) (lf 14832804037)) (node (lf 16846315707) (lf 6051198663690790535176) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 116557896908816) (lf 882808885621522480) (lf 12282159251)) (node (lf 3825639465) (lf 963865983540789294) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 1004418176631062564) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 738667307924226060) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 756690502795198492) (lf 1062950674377801784) (lf 1564833)) (node (lf 581699) (lf 1080966172667019322) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 120959097602096) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 738671705970737172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 57727649128457) (lf 7895990182247599030312) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 1004400582565707784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990867) (lf 122608834707526) (lf 1990867) (lf 1990867))) (node (node (lf 44531361882121) (lf 927843788759089210) (lf 846767996390572070) (lf 44531361882121)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967255) (lf 860285395295158292) (lf 8120967255) (lf 8120967255)) (node (lf 139105067180221) (lf 6936723444023752441864) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 9150368766067990708240) (lf 990902974870536240) (lf 6107144219)) (node (lf 32439015923739) (lf 100059853537332) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 882810541465698342) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 7231889365801174908940) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 117658213859356) (lf 909834883848290372) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1080983764853276736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 909832140035276850) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293509) (lf 801722100888240148) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907717) (lf 1080953531236483100) (lf 801730900605157412) (lf 9731907717)) (node (lf 10994736881380318601250) (lf 1008898681950699560) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 990896930509520904) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355684057300) (lf 1062960569982378058) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 3422724115) (lf 963886879429279828) (lf 8707809049979369701414) (lf 3422724115)) (node (lf 11363464596172608667668) (lf 123159127523406) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 6936804508817045258248) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 8855274904083629555728) (lf 846774591849726002) (lf 51131384569877)) (node (lf 35738222026805) (lf 136347495432244) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 1062972118746890278) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 8707664920497642422284) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 85766202359836) (lf 1062960569982451786) (lf 1368227)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 1004411580903374904) (lf 7584194667) (lf 7584194667)) (node (lf 3277139) (lf 801722104512135188) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7453313349478921994260) (lf 286725)) (node (lf 10773348927599102173218) (lf 1080949679992504348) (lf 129749620686928) (lf 10773348927599102173218)) (node (lf 50033081278475) (lf 8855401042256591503444) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 945860937456959544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 13087604776) (lf 828752496758816804) (lf 2885787659)) (node (lf 129204361715851) (lf 9150512894450206359592) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 1062954524547579912) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896951) (lf 122610311200848) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 1135024764781297750) (lf 882798990016774186) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 131955623329876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 105013293416468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 8707691939896383438856) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 1008885487811166224) (lf 882803388868755506) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 1080977167783411764) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 860290894329774122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 7748461250260765179916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3342691) (lf 8707745989688981749780) (lf 1089541)) (node (lf 127005338443943) (lf 8265069172313467502620) (lf 127005338443943) (lf 127005338443943)) (node (lf 5033730061) (lf 9150593986731289870426) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 990895278490615868) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 13825761358) (lf 8707773020082839044132) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 9150666016837537234984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 1004403881369075724) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 129755190755432) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 92368640737296) (lf 97863514603568) (lf 85771907383428)) (node (lf 1515577) (lf 837765192095268910) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 882810541331480612) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 6789068428839538032652) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615890572) (lf 8265105194513416765456) (lf 891813886658396216) (lf 8117414157133615890572)) (node (lf 516143) (lf 981884780365217846) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 107764957872176) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 909804097522712588) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 747687701318516772) (lf 11074117765)) (node (lf 57727649128487) (lf 100066832859176) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523139655) (lf 860277697908342792) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 107764958167108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 113260637044788) (lf 91266444820518) (lf 9731956871)) (node (lf 1466419) (lf 14227767348) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 122604942589964) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 6125057697579801018376) (lf 2072701) (lf 2072701))) (node (node (lf 188437) (lf 136349106503696) (lf 103361072824368) (lf 188437)) (node (lf 8120639529) (lf 8265096203806836424750) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 122606553202724) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 8043537106642709839900) (lf 8117459208518689669180) (lf 1826971)) (node (lf 1663171) (lf 1008919572671742016) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 129755190755376) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 738671708118220820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 801730896981262372) (lf 13355901063)) (node (lf 101716168319113) (lf 92363272126504) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 882810539452432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 1062958376529264710) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 116553870237760) (lf 882796793409601574) (lf 82209907429036952849072136)) (node (lf 33538930286643) (lf 136351925076026) (lf 33538930286643) (lf 33538930286643)) (node (lf 991317) (lf 860290892853379092) (lf 991317) (lf 991317)) (node (lf 141304224653501) (lf 8707628889501600137224) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 954842291477315600) (lf 6979977264) (lf 12550643867)) (node (lf 103916399648923) (lf 1116992771199516724) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321745) (lf 1004413778718703654) (lf 6510321745) (lf 6510321745)) (node (lf 3522833) (lf 828739301008605196) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 138548935098396) (lf 8117513256112264724548) (lf 6509830161)) (node (lf 13893165191) (lf 7896161339924160348238) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1004423675128807474) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 909808493555744788) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 8707691946493453205524) (lf 77978150488493595035746308)) (node (lf 92370051022980) (lf 7822257242551085383708) (lf 1062970465587101788) (lf 92370051022980)) (node (lf 129207314768011) (lf 8855446078252865290324) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168874) (lf 101162049855544) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9597722763) (lf 963862690173468712) (lf 7231970443788607258660) (lf 9597722763)) (node (lf 1053944578863022218) (lf 9298113868637915480104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 666609717040283660) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 129749620613200) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1117015863829921888) (lf 7453331375972059414570) (lf 12013756563)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 1062972117538930708) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 846751503716155400) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 7822347307946563190800) (lf 990889780731052082) (lf 103914386186381)) (node (lf 68723570810909) (lf 1008922871206674484) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 122606955659306) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 846753701128798220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 7748542319452104507412) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 8855392004271011168284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241787973) (lf 9298276029010826690656) (lf 6241787973) (lf 6241787973)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 14362894422) (lf 945846088681275428) (lf 702640716170477700)) (node (lf 35737416622121) (lf 102266258800686) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704818709) (lf 882810539720867852) (lf 5704818709) (lf 5704818709)) (node (lf 8389615675) (lf 6051162634893771505672) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 8855193839290336739344) (lf 891813885987192880) (lf 954848892909928580)) (node (lf 35737953558569) (lf 1135002771930906670) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369885) (lf 909832139095752740) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 7453151215494289850380) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 8855419019271705673744) (lf 945857082321141816) (lf 221199)) (node (lf 35738222010417) (lf 1135007169977516086) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 111063492804656) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 76972793921548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7231871364596804927524) (lf 13221798021)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717255) (lf 1004393985495842824) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843692) (lf 1062957271447494724) (lf 17181843692) (lf 17181843692))) (node (node (lf 13892706443) (lf 100066497396790) (lf 7305712385186817523750) (lf 13892706443)) (node (lf 63225878470707) (lf 16107044916) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 860277698713649172) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 7231862342004387381256) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 466965) (lf 6862972500923845558288) (lf 945863679390810160) (lf 466965)) (node (lf 16644513974) (lf 9150548926545760272430) (lf 16644513974) (lf 16644513974)) (node (lf 1135028616763703452) (lf 122606686961702) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 8707601870102859120652) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 95667980976156) (lf 103361072988220) (lf 1564815)) (node (lf 15369674949) (lf 1008922871206674496) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 1004403883919212594) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 747678905225494548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1140924421) (lf 1080943082922860560) (lf 90165322580004) (lf 1140924421)) (node (lf 828755251310133384) (lf 1134999473396023336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965201) (lf 909832137216704520) (lf 7583965201) (lf 7583965201)) (node (lf 16980582629) (lf 945866985240674378) (lf 16980582629) (lf 16980582629))) (node (node (lf 720655664502898824) (lf 954876381639639118) (lf 909818391173873702) (lf 720655664502898824)) (node (lf 33538661834773) (lf 14362001472) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 882780298319101960) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 1080943082922737680) (lf 120953259130928) (lf 12550627467)) (node (lf 138001260109979) (lf 1080966172666970164) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668572) (lf 1004418176765280294) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424537) (lf 76971183046668) (lf 3424537) (lf 3424537))) (node (node (lf 15100813457) (lf 7600842270470639566876) (lf 108858631127110) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 8265105228598277226574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1062954527366152242) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 81370840170516) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8117414150532183326740) (lf 1335429)) (node (lf 1368103) (lf 954848888547180572) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 8855419057754612645974) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 882810542942093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 1134999476013858856) (lf 846766896878944292) (lf 11476787339)) (node (lf 25841409253391) (lf 9150548923247225389096) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 860278797688422412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 115455701016658) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 702640710196887568) (lf 8707746001783609655338) (lf 1220629)) (node (lf 135802102669479) (lf 136354072559706) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 105014366699556) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 74773770665992) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 8855364976076177129488) (lf 7231970454783723536440) (lf 121506572181645)) (node (lf 12685099164) (lf 1080981565829988404) (lf 12685099164) (lf 12685099164)) (node (lf 1892515) (lf 1062954526829281322) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7453367388276404027404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 1062930883168305172) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8855419025868775440412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787917) (lf 14966128703) (lf 6241787917) (lf 6241787917)) (node (lf 62129722695729) (lf 1004413780731969604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771571798148) (lf 16107462768) (lf 1062939679261524004) (lf 85771571798148)) (node (lf 62126769446959) (lf 123156980039726) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916741) (lf 1004411577950584844) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 6936606350433440595976) (lf 16980599003) (lf 16980599003))) (node (node (lf 712727) (lf 102264245534736) (lf 990893079265738800) (lf 712727)) (node (lf 8120639543) (lf 8855274920576303972398) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 122606553006116) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657838145) (lf 666609717644263436) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 8117513249515194957880) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 927843783054721082) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876165) (lf 14965932080) (lf 1876165) (lf 1876165)) (node (lf 3326259) (lf 8707854071681992327180) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 8117315080136474017828) (lf 4765048839)) (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 74773166424072) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 1004413780866187334) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 1080963977066709046) (lf 828753597881057318) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 116560447045686) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 860280997248581652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599005) (lf 8707601867903835865096) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946378259) (lf 8043564121643404345360) (lf 108857020432432) (lf 1946378259)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1004403883113906214) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 747674509326467084) (lf 3293449) (lf 3293449))) (node (node (lf 270365) (lf 10469507100) (lf 1062952873401057340) (lf 270365)) (node (lf 47834057990151) (lf 1008923970718318656) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 1004410480989077554) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 8707610881700160389140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907719) (lf 89620667170844) (lf 6789203550022498926628) (lf 9731907719)) (node (lf 32438747488267) (lf 9150404808059149271080) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026200147) (lf 945860934235734024) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461781422292) (lf 111057654505546) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 87970662170760) (lf 1080977171206242382) (lf 91266445082662) (lf 87970662170760)) (node (lf 31339638464533) (lf 16643981376) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 1004413777510744084) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 1062924286098276360) (lf 1056863) (lf 1056863))) (node (node (lf 33537319477269) (lf 8855256889685120040976) (lf 828760193340211250) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 119852807749684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668512) (lf 91266445205542) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490077) (lf 6936777489418304241676) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 9150368772665060474908) (lf 8707809069770579001418) (lf 352291)) (node (lf 13289160840) (lf 8855419053356566134862) (lf 13289160840) (lf 13289160840)) (node (lf 15772246187) (lf 882810542673657912) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 801722102901522452) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 882786896194338836) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1080949679992602652) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529803) (lf 9150593984532266614870) (lf 7315529803) (lf 7315529803)) (node (lf 16175194343) (lf 1004413780195098684) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 12215148598) (lf 882795693897973796) (lf 13624500363)) (node (lf 96218744414351) (lf 9298140890235679752232) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 122604942131212) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 120959097700444) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 8043483056850111528976) (lf 828760191729549360) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 136355548954736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 860288694903832612) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 6051198665889813790732) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 8265096187314162008080) (lf 7748515317645549535288) (lf 8117288054694580748428)) (node (lf 1564735) (lf 1080987063388209204) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 122607894986800) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 8707745985290935238668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 990873288862040084) (lf 10000343173)) (node (lf 22542605918217) (lf 9298167905236374257692) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315431437) (lf 630578720997998600) (lf 7315431437) (lf 7315431437)) (node (lf 111225898279995991999184944) (lf 1004418178778546244) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301723147) (lf 16644595832) (lf 846767993437683750) (lf 5301723147)) (node (lf 62125695639569) (lf 12214255668) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 122604942393356) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 666607514862911496) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 117657408552976) (lf 891816085010481200) (lf 14429642899)) (node (lf 8120639541) (lf 1008901980485582894) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 990896932388569124) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018097) (lf 6789140486433576091660) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 756690503600504860) (lf 7453367414664683094076) (lf 1826977)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 122610311200816) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 6567779561946705330196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 7231889378995314442276) (lf 13355786375)) (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223439) (lf 860288693024784392) (lf 6510223439) (lf 6510223439)) (node (lf 1990835) (lf 1004418178912763974) (lf 1990835) (lf 1990835))) (node (node (lf 44533509398541) (lf 1008908582051905594) (lf 7453367402570055188518) (lf 44533509398541)) (node (lf 1089973376620322978) (lf 12482773050) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794711) (lf 1004400583371014164) (lf 794711) (lf 794711)) (node (lf 17249050861) (lf 7231871349203642138632) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959644179) (lf 9297942718657935556624) (lf 111057654333488) (lf 3959644179)) (node (lf 67623924949035) (lf 954863182198259764) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 765688907835981836) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 119857237147676) (lf 8707773037675025088580) (lf 270353)) (node (lf 12027736550504384708614) (lf 1080987063388209216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 97862910869554) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 828743699055116308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520453) (lf 1080949679992627228) (lf 8707664933691781955620) (lf 11342520453)) (node (lf 10994736874783047434250) (lf 1080956277062369320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1004423672310235144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554707312852) (lf 1062972121162809418) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 5570207763) (lf 1008922875703066708) (lf 990883184466690086) (lf 5570207763)) (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 945837291984273428) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 7231952413996934955016) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 927820693310537744) (lf 7748479285549995622450) (lf 51131384569869)) (node (lf 35738222026781) (lf 954876376337989684) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 105014769352746) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 6936804511016068513804) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 927827290380206108) (lf 115455700910160) (lf 1400995)) (node (lf 6107553867) (lf 9150593980134220103758) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1004413779926663224) (lf 7584194661) (lf 7584194661)) (node (lf 3293523) (lf 8707664924895688933396) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p33688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105e1e3841689330f2424c44d18ac21342269c56109a5142e2af850a8a0f157c28345058abe1412284c55f0a1115c62ae85708adf15742b745758aba15d298bc3c5262d4ca62da92b0a5ef0f2497b52e983fe4ba2993c5b9042549862b09260834f08040d352678756499a91fc04d247d4c9607b806104651dbe422876e830306bc0c042a9845e08d42e482a8a647042409740d1854a034406480828efb1df40da532180720f323dfc8450f7d4c7e03081d2a63b059c0ce531b80c24c5411953198b660f4a98bc0690b9e0fba98ac0d1019a00921e6c3bb079915ce29f8572a28b3fb48a281791ee14c4e9848644892f0f2424b5311875a032492d530f83b60dfc0ad8184a61b06143bcc7d50ef14c2e35c8372a613187c30e85a0a60f0d1c1a2833714e12f765e88bd908ea2f72982c05d260700fc04147638b761d8a24bc667092d4c062b0869707d2135a5d6c56102724be434b84d6892f044c24b4a81878e17dc2d0437587520dd23d1c5e3010e161c13f88270f8e1e8a53bca8106820cc453b4a8195020cd45d652ff809e0f4a97ec10909314bee00d8082a5f3017411a52f78abe158424945cd8b9a172439142d383f20b4a5a0c2b916814bd61e48109092d4bce35c8374a5e30f2424b52ef905a1d5e4078756a5db02ec14e437787520dda975c3a90d720dda974c5f7013e0a3a973c7250d9d0aae1d682aa842b07ec2dc8214a5cb169c2ec427b83ee021c13d52e3854e4b8631586270b414b6e0fb8087050115de3a18576a5b34b6496d8f9b084a3eda96dd2d925b6108c7cf52df8b4e0f3296ec1fb04c20c8411b52db88524b667d48fa508763e5a96bc437086610848ed4b7d9fbe05347754b67a44e2df45ae834516cd2df6198833716f94b560258126a5a71c3c38286a8a5a309741228f58a59f3b8c77b82471e394306860824b22a54b36215842723d5208e0fd88228fbb203c3ee52cb8b7219e23b5c80f0ed548a6023820e9047011c10a47a58b621bac33c479d8fbe1db63e3876c8ec7013c92441398b9e48a2014c47103ce1ccc2aa8619074e02ec1ab8811102e215c41e877b0f4a21543b1883b25920a7407280e70c82190c13a85c300a6021c01485e30b4a0a043d0879d101e210c3a888230f2a003c2c3822302721a1c0da870302aa1aac1bb52c98c320e9c15c80bb05354b1e39583b4a58b155439984710ad54b0e3cc8784a5831ad439c8722a57f0f142b1856107dd4a9e0f792a6a57b023413f47af90921eba07cc601163903ce07c81bb01e5084e0fd804b04254aee15982bd12a14ae62d086690c114ade089849a86170e94185528987424a2295ac3c500c603541f752b3861e48a216dc025245e0b6c19052b1808e4922957c09508254ab60b4816508254aae42b87a4a553204c3b9c84f0ee51ad635a86b30b414a9e06480f6a54b41bc861823f1de102de2f7862e816702cc00980b6846707f411952a3812a1052914c1fd24514a868b4842522b54a7e94f91e52532476294fd29f084e10947d8529fa3ea10fc7d1529d8d6e14f4378529b82ba13d294cc42d084a3e6294bc6190566190a928c56301aa494294ac095082d116e1e282ab08b601a41f75293a526479421e8fb0a52710ec2208f98a52343e421f8f56a51f3eb4902843f23c14a362aa81e9251215ac945c7d11033206c40c528983d20ee2943c04524aa0092942c3a90d82187439152838aba15042b941a78cce044c17041a5834a06dc0d352818b52082a93fc5c500ae0f7a93ec23f24f708243aac0730f0e212c3aa52798c46192a93bc045024d49d60229273832a049a938c19b016949be12b8208a4db1d243eb526b84a20822934c1f300660832419c8431065499e34d8145064149960cb8128a4c7199436182e2a4c31a6c0a284d4a4bf04843b4c78b106a1da292ec6210c95496e31182aa82631adc283412b8262005409552598aba15da92bc3c724ad193e92a81268c931924384864ea4af17dc04f8414a4ab041408181d2a4a707ec130820ea48b170c00387918bb249143c852518c5a116a927c3ad0c5a0aaa926c3ad0551492e0338024a447080491147e98ac6116a3f3c80f0fcd1f8642487e88e931d243f0524983f6084a003c0070002170c11052478fc249164248828a47f0f0c91f479990921e62001c0070006178c13f47fd8bc61784888474f8e9e1ff2921c5c107b920ae2ec874d8e9a20aa3f1c74d0fc51ec62dd92368f271e4c42587b0a483212c3c9523f8b6e130c1e942a5875a0a9291ec79310961e6a91dc8490f2148e6421879ca46f07ec10a52358b861762074c0e92467205c918c83d0ec5184e09f81430049183e309858b0c1d48be0a0813d004948b635b81690a0d48ae05d82b501cd48a60348234876f0e841db4681820e0b8203dc07500f6009233dc6810b1a19ea913c33f06720cac5d6519f893e12ac8cf52258c7618e48de5223820e197c1705221837207040d1521fa43e468421391aaa43f10ac21e919aa43b06ec0e181a2a4370c3c1a7420983e608224a7c2b70582253a90cd2190c7218d48a35219a29218ec8eb5217a42e44a431d9194a42f18e431a9126a42b018403281d2a4270adc160895ca07301241e94ebd808a04ba757c4a1095640e2756ceaf1d5a00a40168f1e9d5b3abc75e80331d593abe0158031006e3aba908c1e90769) (ReplayFast.packedGroup 6 0x4fd62fb87e8a7e70f9c22c535583d24d529f8c10702594a9e04092a6a5434a848a653ef8b16166433e53ed8b7208429f5c0410b6a48da99bd33708954fa61f3845ca7cf0f8c1f953e5900e204a9f1c3b7030e4f863bb87d0a7bf02f407253dd8c464f6e39d864ca7b34e6c1e653d7837649629eac22b05ae0092330c6610d394d7639e935c82cb058c0b280248fdf201c3f753d382ce4baa9e8c163024606829e7c42722a94f363498722a7970ffc9e4c61b08954f1e3308722a78b186c14d53c3809648da9e0c5d9277f1d343c353bd8bea0a429ddc6b70a6a1bc29dcc6590cf94ede1c6872b076d4cde99b80e4a76b02ec15a80e4a767149c394856aa52f205c41a923110224aac15f80bb0c324a5c427824b01cd00a615c8028a7631d0c2ba53af8bda0a2a9d6c72b27570edc9d4c6d1274f209c3e553a58e764a629d1c5370ae94e8604080f6a73f0a941558627051d4e760d79386a7371e3c3ef44f58d620ffc27a53998e7a4d029cbd22f06454e56061844ca7271b0c285539181024e0a9c7c50b0a124e362438550a71711c41609354a6a7185c9a95389856a02ec9c3c3b726c60392429c0c701ed1de63bc8852a70b02040795383819603da1b1c6b106c51dd60c3877501c949f693e8186a7030f942d0537f80ba08ca983d3070ad54df63a19340a6f716d4108537982d214229bbc1c301e14dd60ae851d26e71ab427a537182e61b0c284536f823606129b6c3e308ba4dae38b84d6a6d307742b5536783b64d9639a83b6a6c71d943e853618ac2121c916535f819249329aec543267d4d6e39b83b6a6b30104924535781924cd29aac737076e4a2e945856aa6a702f4225535180b2020a9a7c8350c854cf639b933ca69b45442198f70a69700f49a4c09501694d1e2188f6a90831f4c42053458a1a15ba9a1c1ef0ae94d060f79258a67f07b42ba533d86821f5299dc47509e54ce62b58819107d4cde3f6875ea66b188c92653338c5a4932998c61b05391dd69188774a6371ab427953078da2209c40952eda58a48cc07352e3849641ca96fc1ed24b14b7689d912d087e3d9a966c05900b6074a074c47101d24b12412c1b510494b1e07286410ece210295ec62108b94aee00c8082a5730f8c26b529b817a039a94cc6210c994a4e020820ea51f188c153528d8226199c1715281904e1b4a93ec0a301e500a61d4802888b70eb422d47a383ee1e8a935d2dd04650b6e1d582daa48716c495c42a983fa0aa2915c3ad25c54846016927c975b07f498d4a7783fa2eb242dc3a125192166949928e8ae715742b94857885a4b3242ac02f25bd213e1d392ec909b4c1c53b484b857e4aea424c3a1258d21162f292bc9087155c94d483d877a490a41dc1f32501206e20f9298901f16a493542d183f20b42102c1f304090ee61d083b885370e9c14d427d83ee09f2140c1f7050109fe0fb827e88130efc204480983ca48aa2b5c5550ad50f661de83d887bf0ef41ef430d874a0c32111c1f50445087e0fa821e844307d4110429d874e0a72184c3a506110c1e1d28306841707cc105420783e6081a106c1f304190b560fc82d48fab0e8490843b587420ed21d9c3a107650ec61d083b089030f0424043db877a0f6a1eec3bd07b90f861de83e088fb0f0423e44858782121223fc3c108fd13d62ab84f48897156c225477b8faa1dea3e9c7d50fa51d9e3ea8766836b206c0da477790361dda3fac81b0fe91f1e40d88088ecb206c3b2478f8f8e1e3a3acc7c70eb11ede3e387b6801f203c007480d901e2032401c80f10051d76407875c8fff203c3ff4835907a20ea3f9c83d0fe51e9e41e87a68f7721143dd4827909e2132403c84f100d1fae42787ea9043215c410475190ae1d42402c85710091fb642b87ec8f83215c3e047bd90ae1ef23e2c8350f891eb642187ac9003212c40047ab90961eaa40fc849103d1d1e42487468ff321243fc470390b21c0a412c85b0e05208642a87028b0f20842c3481f903e161a3c1c8270b0d1e064128586836b1e040da477f8efe06d23bdc78303691d463bd81b4801f1d44007474b8e96003a3a3c747001d4cbe02684bf07a50d861d1836086c70e8c1b144f38aae13ca224c55b089111362ad844c89070f042414eaf895e3aba98cc3c326314c2e1d4930a8263157c09845778aba15da97cc1fd25f140e61e19038a5ff0f0c97f4a8183fe2a02979c3a925e54bf61e492fca567173c959522983f648a2962c1e725894a2639b9288a55b0f1c95652af878e4aba95bc667256d4a561e39294a65b16b4934528383da4a0a931c20124c54a8e1e392a2a4ff0ef493f525b875a496a916c53d24590a9e1d682a6855b0eb4156420f83f6083a108c1fb04210a260ff8288851b07fc146428b83fe0a2a995c3c72071140e2af850287a70f0c1e94419878e1062209c3c7082510461e384108d03080434044598ac6116222bc56308ad11762b1845c863f0eac18f432387560c8a192c3ab0649124e1e4849286f30ea41bc437387520dca1b8c3a906e108d60fe8234846307f4118423783fa08da147c1ff051d0b7610082dc85c30804170449b8792126a24ac3c9092908be0fe822e89b3158426c44d78ac2135a26ac56109a90c761d5831c86430eac19042e584020b9216fc20105bd0b8e10082e2852307fc14843ef878a0fba20ac3c70829)) (q (ReplayFast.packedGroup 6 0x7e417880fd00aa023441d8e0b801e1e321f3c3e71c16532c737c715038a12dc25e85069c171c340de84bd0aea382c20e94571ca639d40e5871f0e1a1c6c26b8567096e39bc3268daf099218ec60e545787560eb49d0c5cf00d208da705c3ab1c1604e4a5083f89c17073c0de93a11d3e1c340de857507ce1c6ca6a8c7d04ca1aa470586a128ad535674f81c50e2a142438681bd0aea1c7c3268dbd01c218ec4cb89b128f626baa65c3ab075a10442098593003208da1f3c71f039e0eac1d6845d07ca0f9c11b54a98bd64a52a53c019015d35ee9ec820c9aeb17041ec4d5d89ee4a526aac6370c0535462db84bd207135362f586089a230ea41d694c899a70ea41d693ae992f06541cb49fba952357468889fb189b16e441149fb9a9a27ec6bd8cd31aba3444a53871f039e1c340de8c97299635446aa8267189a03bc6ba864701b618dc4a254d196f60ad459654cb93f6532c6aa8d4d1af61c7c38683ab1aea191c31b8b6506622deaa65cc971a9a35ec6ae8d11294e1c7c0e7870d037a099c62680ef1aea191c06d863712dd35461d483ab05d635426acc447170d27ee1d494cb0732532c6ae8d1129a6325c66983a9037a07146ac819d02f227ec1d483ab29a9532e6698d5d1a220ea41d594cb1ab25344a6ac2ef1aa3528c6a854d19aba3444a698c9719a6532c6ac8179037a07140ce94d113f9532ea6983a9037a071437794caa9a3357468894d3037a07146ac94d1033a2742a69c5b5104553461d494ad86fe2b02a54cd5d1a2235c602582149adb13040cb812a9ac3007c0964d5da94a35446b082f105da334c6ac8d6d1aba0ea4a56812a9abb06640ca8d71192e10f491f8d5c9adb52a46b2c3ab069d3586a5382391aea16a46b08d5d007620ec3c687dd079a127425784a10956334c6b68d710212197497e84f71aca109c64b94cf832e3af2a66c6e90cf535a632e86e90cfd35866ba94a9294e1c7c1d583ad1ac235ec6b48c4d01020d3c6a694970c6e2dec59682b512dd35a66b08d7b1aea16a4a5494a704720eac016883b0f0e1d34a6385dd0c6a35a26b0cd610406529c13685b3296d35866ba85a92952529c11c83ab0986334c01b883b0f0e1d341a7869f0bb217040a68d6107e23132a65c19f072d27ee4fe89fb07022822a64c0930511531e34f834ea98b170402a83dea9871c3438d86a8a983170497254bf8cae52f60808480a97700fca57c4bb2957042409654a9840609aca53d4a7294a3542a53d4ab1a220eaca5483ab295e2d7453283ad294d52aea5783ab075a52ac5ae8a65294f529c59254af87560d2ca5754b98b6e52de02183d2a96b1bac1cc54b38cba4bf2a57d4af1aaa299e19a833114cd52c61d5834aa95f52bca558d10a95f52946a883ab29530ba4a5454ad8ce20e6aa55d4a51aa20eac9938cd305d652a61a58d54a94f0abc6a654a587520eaca51c65f05bd52861d583ad293f017411754278c32509aa4ec38b10911abe1d186af10411a261c0813b0d120b24194830b1092526e3de87c8a70f1cd40f282c1270d52660ff81fd054d525e39f8646a78f19949e354958d5e1b42102c0370409524e05281d9030d52463a19342a91f19b433a92e0a91b1c1c26b548b8e124962a44c1c10a154f2606193c8a7031fa422e840b2701492e0e994632495521e0b986c30a0d521606280c70049520e2a094818e824cfaa3fd363077151f634c8324a8f714441ff845f23e151e6344813b061951de1c38ae4a8eb149c0c354738f1e1e0aa38d1731e3a093c85b425384a641ca782c5af07993bae775825b049a42da775d07504aa45ca765cecb1dd6422c12791389dd7097412b90689d973bac78282511d9551be30984d6a50f024c0ff9286a8db024c05a40f981f22c62a35cadb0d0b0cdc09a8685061951a627084e71809519e0a281d2a60f1ab49835465a5b2215c8ed843f23f5518e088810d03a551863008a5a9473148c29285111471517e24384d0a8bb004400c80b4a8b30784a2c545b83da15042b8545987161cac19c83b4a8af515c4d9845f1331515e236846317fd515639586ad0a324eaaa29c3a902ce074a9f4c0d30c424fa2a27c16706ed510e382864ca7eb0a3431293f4a8774d74a1d9443289e51462308bfea89f11aca21d35d288650fea1f8c2aa89b18b406a845ca8970fc4136541582765052a24c3f104e5511e0499444a877510c9ae943b03d64e42a22c5ed0519510e39d929926ba2c6ca20c45f16014f4e1ca93d2a6b707a49ad543f88be3002a1dd43b136611ac4db543d82ce4bcaa1dc46d08de30aaa1cc4c30cf950de32f867ca5930794964873525561f241dc5233a4660392a1ac48709a9508ea11816d05b950ce187826ca86316c433c542f80a6088aa0bc62d282d50b615281c90649508e0d3942305bd50ae0ee846b276550a635686d0a84f0ae43205425a502204a51ec5230a5e28f2a11c6650a0d50863f98816a83f0b241b0541d820e0b72a0dc14509ad4c1e3949306a8334c54155541781aa0aaaa0ac6890615504e92892e926651dee3bd87f6a8230b8c190540f8e0a1c24a06c5092817070c3f454098ef2061aa03c7790d9d50160ae84f2a807070c28454018e9a161a9ffc2250556072419153fd890e4982999c0d526654fee3a687d8a76307b49d853f980924c62966c03f259a00929fbc1c301ed) (ReplayFast.packedGroup 6 0x1a7c33d867d0dd2165432885990cba08dc40f850700a2006402e83dd082e10046374c67a8ae38bc7238c770dd6385c6978c6718a2369c6fb8daf875e2b0a697c5c10756095c016820b0f0e1d342ec869f16ce0d3c6fb4c779c8e515c71785b11a56319c0168c769a571c341d5871b075a017462882370b2a31f6354867898ef17042d8825704161e1c3a685d70bb218c434f8c5b8c12311e2cc86788f030ea463b87811a4e375417694b51c2d1e063c08c771a3631f468f83a9188e333c1778c5a988f16c4a2b8d2b18a2311c02a802f1a8617040e5871b09ae34bc3748d3f09560f343eb874907be132469c8d7f8cba042425d92f09a5f515c6958c51188e01540178d430b8235fc69787d709761d2469c8d8d89920f7a63ec3a905ce316ea5a8d228f030ea43c082ed05d230f42d88c5b073231f26bfcd2f093a0f32697c3ab075a19fc2ca8237190f004400d812c98fb00ec6f98c5118c64cdc1e6849d094219fc32e8e2098b700ec37586e91be6389425583cd266e318c628c265294130f611c94a104720eac6c6825104ae31523c0cc7728ae30f46f487810472095ca508c5a8f0300ec10485b10f1a1e1c3ee874d079a530424e869f0cfa19ec32e86e91bc212946f24633a7b2082a222c4450f02515c1d583ad187a314463b8d1b1bde00ec319822f0472082411c85c10f0e1d342eb86371b3118ce01d805d18b6095c3194c7787520eac1d682df05ba165400d8236987b0ea41d58c3c98a30ea41d594a31ba930f6a518dd88f030ea41d594a31bd1111622287811c8d20f604982908f033a9c2188e88888b1e0469794d9088a319c72694a104ca08e46d38df70c6e0ba47008206888b515c01d8445190e399ca5082650472384c174883b0f0e1d3435094c0888b00eca6c8425187a532c22285e318a252841328d7f1b0a18dc17482391c020832222c425187a11143288657107930f601d94d918de528411c8dae907b0eac1d6883d047208bc11894a10032164c63b841709ee10ec63e483d80760eac1d6883d18ee08243c687dd079a10ec21f849d18fa536c61e483d807653641d583ad00ba08dc2c982090f0e1d342eb86371b7210ec21f8dbd1aba3272222c42500760eeca6c81f90b0e1e0c3f1878f088a08e41044445a8ae0eac1d6822f0462528402880190b2631ac6378415088a20f2a6cd45707560eb42de85c1046e01746354d2f8f02515c1d583ad1a4e311c6958d49294201742e082391a2e08dc31b85950bae20a4a6c84251a5d53661dd81f9299634542f194e3103d1e060fc945707520eac1d687810472095c11782311a4e34ac6a480510032164c2ca85bd07760a4468a85e3084a34bc20a8445107a1f8ca7185868f03515c3c08e2f1a56399c01d945704121e343c387dd0e9a0f34a6c86371b55536627385dc8f0339bc6938d49084a34bc2e083bd03f2532c68a85e329b21e0432894e38cae34e41d583ad087610fc69f8c930966536e27b80950932105c00d8593046d536601785c100aa1f9c3ee83df09b60f32737c5c100aa00b47375337805a1d5e3ef878f041118ce218843f084a08242e080550f0a1e343c387490eae1d3441e80730bae077c05e86370c664cdaa65c3a9075a52f62fb809f052136be10487871b5e1d34a00c6370bad39be10487850f0e1d243a683df1cb313842ec43e78b6e0f9a703d4010bb138069df85d699e316a412a82f729b1084e130821298871d1c2f2c78504150f9e4fd945707521c341d5871b075a179470083e7045e08c4a588051003616542de86a905ca21346e68dfb18be12dc70394db0cae12741ef87e50e9e053467084b9297a381a1f3c9fb0bca380438d94570396135c24e83a90e1a06f41d58239247e33c41f38c431902170425b84bd1cde31dc2ba84c901fe396434f866b0d520b7c1308c5b188e195c2d484810bb21d343fd4e59988603fc2648c7d0b82529462d865709021fec3f183d9088a532c63784ef183213a460a43e787ce179491f94e30e1a06f425b84bd1cde15d40a6805504721c6ca2b81cb09ae0eac6838cfd0b8213241ef874910523964350834f19c1538e02a849d07520eac33584b705be05346838cfd19ba170426481010cae0f7c24094e18e9e1f92a6fc5a929b34f0441d4cf193f6515c635814d19e139661d685db169e2f6c15b94d89c030f9ca2b870d07561c6ca50826504c608e472c8e891c021aa469985c1244e1a842d494dd8bb220bc3c78206a9b737ec2648e06a9b3307c5ed8c1902a2535e39b851110b526ce27084e9134d26ae4d584df1365535610487870e9a39d6a6385d89ca71aa45b34e0b8ab6030c0da4d8d8696383265ac78d04111796a2b83a90e3e073c1d583ad25fe0f4c0088013002a009c0268043009208bc11b82390b2616542de82910bca117420a45e587520eac1728cb51b1a394c0a683bf07520eac17281cb0e36311c6288c8118b607cc2f285a909ae082497887851c1631da729c3bf07520eac17281cb0e36341c6678cd719ba16a40f985e509ae0824978878519fa382e32b881e87cf515c1d4871f039e0eac1d6845d07ce4bfc1e9801100260054013804d0086012411782370472164c2ca8291082a0b9465a84211b1b33d47298d8d18de34bc6ee83bd03ee021c02a82f101fa382c1024cb5998a323465a8ca1197230f46498c9b077a))) (q (q (ReplayFast.packedGroup 6 0x3292102c2cb02ee16bc01d808d294a0b3c6508c8d01fa0bc4102876904350b3e1658177011a52942a782ce8f17127432ac5af05ab00ec6bd42cf8ca60b3c10ec21d1a160bc46f7421d843a0bc432a42cf8b5e00ec10d878d0ed6087410280fd0caa37ba10ecd010876342a10dc3a90756082c11c83990ce20d32102c49d07520eac10e4177811a127416594a500a20ea41d58dd5195e33ac01b82f101fa05dc1808df7040a086c106878d0ed608760908175073619c41a7421b875216b4a5a8e4c840b37540288ceb02ee0c046fb80fd05e200dc70b821b041a15ec2be85ad1c9a37646c48359040a0b5410c87b3247209f210dce171baa33ac07e82f1006e12743c2878d0f0e1fe43b5874d024205f472094b1047203f424e8051096638f432b848109c2314491a8e4682ef0144963803705e203f4028821d059d02361658177011a086a167c2cf0f0a082c2be857905a61e4c10f42cfa4761ebca73421d9a22386a10dccaf294a375467582f1075a086c5958d111b123784028421b99d612b43298e40811b05dc16594a5011a323425794a51942086c64d80fd05e216bc01d83bb00a20ea41d583ad16be2db459582cf0432082c3c2878f04391e0e2128cc8843703f417884af043509e63a887c8843701441d483ab075a2d7c5b6821b1655023604684ab011a12bc3298d0084ef076c9f1408d9a22023466b8d111b060bc4563421b84ee086a046c279011a194c2118d00811b023402883ad084a1e0c17880fd0f162cac10dc5af00760eec0fa82190436310a3c5c3ab15ad1e0e1d494b51bdd09e613c85af00760eec6ee878319e9153e1d494b484f3153c3c58d0b1bde16bc01d82f1041a0eec13c483d8602384a3c5c6eb1871153e3c58cdd107a1e143fc843b1a02066c376854f09da13dc67e839182020e4241ec5af0076014410482411a0d1e2e2d7803b0776194c32a878385e2083413cc2790f09195621d8de48ca70ea4a7443918cae120a0bbc2cb294a05dc6e88e1719ce00ec2d782f107221e343ee83cd095e339a1cfc6e90b6219fa13cc05103ea0ea41d583ad16be2db459582cf04f10e46028820b047636820bbc2cb294a06f40e28177194206741768390843b01440fa83a9075a087410d87830e8e177c042829087230ea4168cac115860dfc4e84177859652944238ceb294a3754176805107520eb40bb8d8906b2378459341779bb220f4726858b0b3219fc363803705da30d42d6820d0f0a1e2c3c487990f5e1f1441981771b1220f42ef8da70c0618dc723417781fa01441cf83590bc609f414082d507220e4c168860305320a5c04586530caa1cd40bb8303104930e62d88bbf8bd618425adc2b90441211e1d48847177e33741768b6d06b22d6a5dfc5af00762ebe17c8d7a908f211c2578cdc908f211c2578b5a97470e045614b6b8b6235a25adcd1119ad211e17685af007601441d483ad06b2083459387850f161e1c14a87c50e9a33641ac83a907562d6c02883ad164e0c0c1808297052a086c1dd81f501fa1d1c0458d9d07520eac5ad8051075a2c9c10c821d16d60e7c1a7869f03c2046c1c9872b07721f442ec8c3903690b363e988468597529468d8c931a920b2c6678d2305de01441d483ad1a2234541ac94e2859752946938c93192e35246918d1f1a361c5438683ab29da0b34165838506b20b241be8d15174a2ebc6ec84c10de10b2e69382cd05961c340de8ba30976130469c8d3f0aea0404693805107520eac1a5834f04721a7c3388d430b864b9441487f9090614642888bbe97470ea457042cd808a127425084ab1a7234fc0849264859701141d483ab0cae0b2c1668d39097604245d1812f0956065c69f54ed8752352469194a51a36324c6888d1506b201441d694e3a9c62c9a3dbc2d50f6e1e0aa75c38d15d1352669383a907321bb43758d3f0876352264bcc93192e346ca758d2305ce014418083ab16ba0ebc68b54eb875212ac69f94e983360e5aa72c58b0b3219da64bcd1b00a20c0464983ab29ca333c64b8b5f29ca333ca748d32992f0ea41738c971a4553a6260842f1a7d5396a728c92a9cf087c2c082d2a9cb345c69994e508623522a72cd1b05d6014418083ab075a376468a82951649538e14a8d16a9b748ec11054d9802a007c058541d803202c299bc015003e02ba963c23b1b4d3a261d483ab283909e610e8279103d399e1058e2f847608f46ce483d87520eb441e4e258c024b1a710d3d91075386e6c48de1852a369a6ecc3a9075a17b441e4dbd8b8218d42eb4daf8b8234be31d85d69a5717042eb4c818cba4bc263bc4c3025931be32e85a093f7065405a46338b320a421f3c03b27b208221eec03b0c6501461f389fb07ba0142635c69f25c9319e2c9861087bb0f7413194a080a30f9c0288c5198a216a42d38d2698a3391c2d78d4280a30f9c02889fa987b290c15a8a4a967716c433b85990c11299e16082b9167529962f592a2888b16c4374867680a3515c0288c5107ed014602894c308891e065338a64888b0eac5b3834f1a3d0146222878100a201ac1eed45707ed01462d8945707ba01446358c511a5636ac6fd86eb1b5e386a1eec5b1190231446958dc11c1a1bac6d78e2880a3319c028825518790146a6c803b077616c40f98715038a0eac1d6820b0f0a1e343c387490fba1d341e694c1093a) (ReplayFast.packedGroup 6 0x157c25e80c109e137de67b842119f533562b085630b86170466a931719e537b62b085630b8617046b393171cad1dee3bd844a88f711ec1eb87469bb315842b185c30b8237166af93171c61365698b83f69a8f15842b185c30b8234266b993171cc5331e6a3923f198e34242158cc7998e39ca6a3cd05085633da684c4271c89331e21e8e36991b197c642c10705c530de2138e5098170c3c91140bf817e4dda604c26726b1194e2d78652968f16e45154a2d8cbe3232515c041246d084e2af8563255d02fe05f84b71d32130c684814d190a0fc473284c9097a3a8474685671bb210dc66340bf817e392c2db923f07a6012410948fb8ad215742b08c0909be30422b4c55d0ac213a4a344213998e084c7158e1b1d3215742b081bf038e34240ce81790946051a278cd510aba06fc0e3855f247e37da109c2131d4202fc72584f1247e3422278c0bf1c96386c74c855d0ac2129c0a68c8507e239942648e8d0ace3012109c55d0abe03063768546817f386c74c84a1018202fc01c803b296a3422060c55d0ac206fc0e385a30b5616bc7558d4729a6331c2788e2b0182197c1cf8ea1034605fc0a3ca2b09be28b2060ce2b0182534c66381cd037e071c38c8ded028e0c941098d09033a0bbc0bc8a0089e31bac91a867e828f37b406094d3198e1c4c0e881bf038e0dd41a58267190a371407780db12ce25d4164897a8183073438c8e11018237b4190814705d635ec68441479c222d7c1988b72818306fc0e3865f0cfe0e7ca6986eb1d42331c71581a302fe390450040bf879a02fc2ae85611c363a642af8c0d180a13240a384f11d421ba406044f189de4f120a3c55d0ac6158473293171af2157c6068e1b1d321c740e894ed1d4213bc73c94e91b2a0ab49f18b46817f1f5c385855d0ac21c642af84df09d2300c60486a9017e302c28985471d4102fe19384df0ac213a4604855f180623ec2b18be703c61fe470d8e99078230dc2a98b8b2a02120405f86571bda4e746848147023228aca81837b0dda3a845e584f10ad209e41da5503837e071c0d08e4701814e762b09223020e4e72a80ce1b1d32158407d80ff020234246f69223273b04b41878349007e012c6bc8a89273a32129bbce4b26ee39e420d8e8ca9ff13a45f954fd80be4afaa7dc4b71c3553e6326860898cf16246334e478aba157c72354f78dd215742af84c10a8d53d62d9932ea9e712e424a54f1809e48daa77c5610abe158c2098411003e166424d54ed8aba157c2a354e98abe158c04f85f70831152e376854aa9cf197c17140c19d56030472594e31cf210b46a88cc6a9c7157c2b184130822004c2c583d281834ddc2128e78817f02fc0608746a5fb0b0497e54b59ae2351a366d3a70d994f8e14a8dc49bcb15842af8de4a7b30d941cb4c7d8cbe31f2720c2f505ce0bcc6848ded1c82351a9e2d3771cf14eae06193c49bb315842af855d182a158c6ec8beea73b08fc6a353778abe158c9578d69198e10fc755534f8aba15842b1934f134e117c4c8534f88da15742b0856308c62fba97ec7350c2e079423492f78772399e9a787ce9bb34abc1ff8e789b4307a439b86ad0a260e2ca4e8d39a74e1b3a653ccc70b4e36846ec8ddd1a721a846538e67079a1f7c3c78d7b0412325291ac5990c21399e01d802f192a310469fc267264d34e66d08ddd1bb2331c2d383bb0e161c6469f882d0fba0f3442a803b188232546b48de11a72099c66186a90dd2130433d4ddd893a128424a8cc09bb3331c11c93271bb136866488cc7095e368434f80390b4e0f343ec874d1bba34fa6d0cc910072169c25783cd0fb21d343ef876d0796368469f823915a2399c65687a526f6197c64a82f11945368664880390b4e12bc1e687d90e9a1f7c3ac876d0fae48ec1e586a1194e324496a8e67195a1e9432f8ca305e232549bd82391b41399e64892351ccd4b562ae8561258f13a42708b94a46b32442b0855f05f20bbc64a8ca30cbe4b2c37484c50226126a733c5b10cf619f4374865d0cbe330c6608ca302fa03fc17781209c8f1ba42a344958ac2157c24a4e41820e4b5271ec49d0952330470dc65d25ed37de0ce8548892b042424a4de587924ada6f0c5b526b1377611c937b1bb332541288c9e9ba30bfc1694da18b6a08441338261193e310464c85c300a62d6e2eb8b5b00e532de65b9317193135ee2da93c29ad3157c2b18d498bd6104269fc5a70ac2158ca608cb7262e48d464c4d39884610f465d4d278a5e11bc05281d90e4e0e34160939d27c5348e361817306ed346e39586ad275534560fe81fb04d5342e39f86a89a0f4fec2eb4d018b4e33f635082490bb133d612e9400936706dc9bb49ab936626aa675c0570441339e2f6861099bb17b43064cd785f205e492f820c999f17ac20a4cc98bee105a650c5a51b7a325e9df82089927151c0b48550991b0d941714c51a4c20b82621c5e325b530e61878234975f170ca1748478b8217623d9d2410e951e4ea70847e8f170c3c170476987de017c1fd465380760832167c12f043b007c05a421b84760822102c65d09ee4bf20bbc03b1e09023616594a5011a05dc102821b0f160bb41788ce6843716bc01d849d19ba2ebc6e8420582ee023416594a5040a0ea410d82cf0ca652d410e42cf859e16bc01d8e6700a10b3e2d7803b093a4f6210dcc8d029e)) (q (ReplayFast.packedGroup 6 0x386c7108d6f09423762710c49d0b82170c70d8d6f0946127c2788d471aa232da47dc5c10b86397c2788cb7280235bc47d849f0942351c6a88dd891f7170c2e087b71cbe4b6c6fb825508061c6438586a90af238846ec84c311f5388601d8e20a803397c6ac84029cbf170c2e08ded829e1eda6a9cddb262e354a6b7c5610ac635bc98b8e5e9ab715842b18c6d262e313a6abc55f0ac610949578dec93f701142b08563262e4afc6ad801913f51ede2b085631bfa4c5c6ab45e583e61edc40f80050bc932de2b08563196d4f8e13292f8a65f48ec3a952738482095c6274e418b3216343084df78ac2158c7204cfb83ee0a54422440188064b6c278855f08023254a54923f29ee34c469484231a8133de049828c98531c2c38c8cf68803100c05f8401185133de35487a4985348fca7b8e450076356474a85a909420f343ef878f101e36fa200c0bf0b52100c278855f19b633dca548c29080238dc01d84a5079a1f7c3c7855f2952203c6d84c298abe52a42868d59185238fa3b4c107032a3af2200c4f119b633dc20087690805329e26485671cb91da62b0856307e60fec1e2876900be165c6538cfb084638641768dd699f7164c2d8871d0e161baca7c4ca7808a1c4c0e38107191a0094049927306ed100620180bf0802329c34f85a9247e37646d4825129b9329e200869f080613c405f855f194e52a46fb8251048253dc6df855f295235642ae855f19f635bc6b38d6b0ace13bc5cd4cfb8ac6158498b8cfb1b5a36dc2238db09bef00ec2d4820b0f0e1d342ec8ded29ee108c6a34c299d2a108c7384401985202fc2d484031ab216c4278855f15a2336c67b94a91bee0eec01d820b0f0a1e343ee83cd093a53dc33e86510802108c2528e70880316a40f98d471ce6100440f4df78abe52a46ac855d0ac238dc71f94f71c8a13bc5cd84dd1725356625d849499f715742af8563170614445c24cf7994e32ca66dd23f080530a620184f1017e09441208c291a9e157ca5480bf15a2174c2b18561262e1c743858dad1b6e19346ac8db088074b6c27880bf192233446fb84031a1d1d6e18782de880716a42018cef00761d6c3ef878f101e336a3adc55f295233dc1e68423093a391c68244038abe52a46a8875b19f510062af8563080610045c14d2f8b52094469753058abe158c04a84189bef13c4648930519de354468282131bed4c162af856326094b6e25f92db265e534c687532f897e4f8c9978ceea7c74b6c9cec5bb10454cbe25f856325b6157c982d2af084a33da6aac8290ba912fe6aa92db032e15742af85491aaa4b6c0cb8047097e208c05a858900324afa25fc4bf07e54b6e2788d71192148d63a4927e81d3079c074421f8b860a54180821e9aab35c46aa4e4b85c20de26aacd5509e2157c2b18c911a1e34149578df7885233da6aac4f11af6534c6484c29994e48fc65947a38a2230a23adcd05083a33da2c3c1010cae1eda278c4f11ad2161c3ad84f10f4637dc25e8d549c0308e43b14df7a9c6355621f8cee998f12cc70d47a3888234122c3c75b08f613c42c387a3088235023d1cdf7087e34a22c3c0bf0eb6169427894e90abe158c6aa8cc71c96380491a8d8b1bb238fc0fb85e30782161c3d187e30526104c20880190b264afc71884c907be49fc02a8d5f18d2098c1195235887e1d6a700d4e9087e392c38981c71c7e195c6eb854b06ee32326c0d3fb25c9331e6638d558986538a3adc4f11a1e11ec6a5855f0ac610442c593c288f713c405f8d551b0211ec6878df10eb653bc74e4df18ac2158c2e185c11cf11d6e3ad85a903e6157c2b18df10bbe10423adc087006616a42af85630eb61e141048e99047209046458d7d007e4c1406c80a702ea104c00f81269be30f043cc881f25b6195c1ab8c8d1be111ee23d8e0119b5484602992109c0313c423d855f0ac610442c58441087e36fc9978da89bef12fca714d8189e253a423d8d809aab35a42784bdd9c02082223dc4f11ad202fc9e087870e9a09442d484f108f63354a008d0e88f71c743858647017e2f7423d94e3198e3a9421e8e50998f10fc2208e4488f74f043c2803303e615842af856329de104c20880850032164c95f8cc70c6e2c3c58a8aff1172110474a847b1cc5331e752843d098639425eec0bf17ba12fc2af85630826104400c8593257e0fca61bca5509be29425eed3c10f1220cc3c6875d006616a42ae855f0ac6104c2a48547082202140ba86c70bbe029c06f8d551d2113c605f8cc71bee2f742d4803329ee4f8c9e09469246a39fc9ce84f1186d4e762ae855f273948d62169234a8d31e343ee849d097e0f3471b842d1ca14f8e6638df729ee36c42168dcaa78b041c09353c18066203a97fd3c104113a862dd92fe97bb37dc5ee8ea11cfe352c02592370b7630da750ccc71bee53d47508433084e39b2750cd7b1a512f766fb8cc7017e1c7438585fb0c8e13042168e4b014607442b081bf0abe39c46988db10c6e152c9938e1f17ba0ebc6ff826701de31c406d8ea0a73b06642a4537787e234b2937c03f25f604b291ac54b098210fc2788e369d57170c029824b04413a864d089af08ea26a274cc5a924dd3a362d482089cf339a498b8d7c8a9706642ae855f0982152a732c5ed051d392e25a84949c83170c2e08e2b9a264c5c6964e118cbe13041cf40c18aba) (q (ReplayFast.packedGroup 6 0x30a6375839c973710dc7414b8b8f6253ec11482131aa22e2c5cd8e71083a3a0a5cdd4fb1aa248fc5c582130aba15840df81c70abe13245cd8e6d09de305429284290a4628cc7488c1b0dd606825cdc71d0e1615742b085630ace2fbc230864d18392e2e1098e951ce6132438e870b0aba15842b18e87088e2fbc235864d17e12a766c083cc8937197424d49fb857e039a47dc65f0f15207e32f86788f3b00dc92f820a82431e7409047ff8ffe347417c8dd28fff0bc41778d248f6f00041e6476b8ed61ec6114876d87aa0fca3b5c76d1ace03043b58d728edb1db43d884bd29c51ec66b48d7d0426326421f8d5e8edb35cc1098c99086e35aa3b5c41d1ad511ee251847b093a1c8670d84af1c7d11ee060847a892b1f9c3c6447b893a386c25684a31d2908a611485a7092a168c23d94f10e4108a623d87210452177e02787b0845311ec390876d0ac6158498b84950ed608a42ef476ba9a635a465b84271acd08a62b185610eda4c5c24a83bb0ed612741148d5b10aa1f643a6858119ea353a3b6c22907ed1dae23d872104521dac02783fa8ed711ec39085b904520f4c1fd47218ac2158c71545df8ac2158c73c447b8eda177c6b783c10452356c0168721080611ec3b584c3092a21543ef878f1d311db62b085631b5a4c5c6a7476b8e4208a46ad8257080611ec20082030ac2158c3b59317247e0fda3b5c71d0e16191c1368d7d0c6e2a32390c229029a356a2efc2291ab635642c1c14d080512562b085631b8904be083812e88f713c465b84030aba15842af8563093a12546b7847b262e336c71884a51cbe398a23dc403093a12546b784f1196e15742af84791abe129472f8d7288f31274202c5b7207108a62ef8e5d0bbe08a470e8dad0c761c2c38e864d1ac6160c2c985810f6a34b42d4847b04a232dc9828e57080a100c01b82f90ed510161df81f30ac2157c2b18d591ade1c845c38b97173a081c202847928e51c8617682f30ffe302c3db42298bbe36b431d870b0e3a19346b185830b26157c3da8d2d04a21c842788403196e35642a593051ade398c72b84ef153a2e74114826524461edc17487fe8e43177c6b187b51a5a36b402e85830b2a1c840e880370ed60bc417b87ff0f6e0c3c13282df06ca0aa23b5c5810ed111ee2c185950b5211ec3b5803719ae127470d84a31add1dae2b0855f01f603fc24d8d6e8bbf15842b193171ad6177c31d8d4e8bbf158c2b093170ed6344c1f88d5f0bbe100c25785a700720f343ec874d0b0616242c085d704724d623b5c5630ac24c5c1f88d5f0bbe100c25785a700720f343ec874d1ad616046978d4e8bbf158c2b093171ad60fc46af8117080210c46be45838b061ffc3b694fd0ed638c42ef84030e161c642db84c30d5250da3b5d4fd0ed632dc213843f1cae35a4734476ba9fa157c2b192af1cae106c72e45df8b061ffc3b68dec8b0753f46b1805d0e3a07440e68719058e160c3db8321046a08dc1318d2d249a0ba40a794e91cae358c1318d2d0b5208e416381f90b0215742b0855f09e2100c65b8d591ade195c2ef854b1cc613bc5cd8ca71725177e04994e91cae0efc38981c706ea081c3c2881f0bbe0a3a2c1d4fd1ac609949bf85830f6a34b22c1c583006e0bc42c08e5d1b5a1da62d482511a5e4efc10545838e3a07449268e5d080253a4734841f1cad16062de85c30b8216042c18d5b29fa1dac27892db080632dc6fb87690ffe0bb470e81950256130c1f947698b7a170c2e085831ab653f43b592db1bee100c2c0876d0f6e1da417984c30982387432f8dd91a8e30a421d8df08edb53f43b6476b8b8617042c18d5b0b0216f46b1876b0f6a37da3b5c2f105ee1ffc3b587b68f6b098c94945838b8216f42c1823904ae09746fb87b5257e36b23dac011041d160e2c085c10b8616f42c187ff0f6a358c95f801111f60bc410a8df691f716f42e185c10f6a358c2c187ff0b0213c496d8403196e37dc17689fa8f6b170c2e085830ffe1ed43db85810ac2158c98b88fb1bee0bc41768403080238746f8854b1a8e48fc21d8dd891f7158c2b0931700d609843b183f68f6b160417482eb0f69160e0a685c10b8615e427892db080632dc6fb8107008a00b465a8e210b061f7442a8c771bb11ffe2b085631aa51da62c085c10b8613c496d8403196e37dc17482f31bb61da470e47b5a5b637da3b6cd630ed7099402e8c388b03388447d85c10b8615e42c085bd0ac2157c3b58d6f07924adc6ac8e1b096e197466a8dd9093600e407d801b079a4afc3eb814d1ac631b46ed87af1ba11dae71088fb0b82170c2bc85810b7a15742b0876d0b6e313c6fb876b0806130c5c784df17151dae96a8ad108e607342ae81c7022e03fc01b814d1ab60fc46b193e305fe0c3c6ed811505a6355c3da876b0ffe0484240817509be2e3ca00c6710739313e96d804f249209840a68267189d37466e893e29aaf00dc1e1871d03a205346ad83f10086358c70e81fd04ca01749bf8cd7004a32dc049924c8edb38842bc85811bb250046ab84c119aa03fc01c83cd0fae1f7c3fc876d0902048427081750aba157c56886710a99355ea008dd908e617042e184c5022e355aa00cdd91c4217042e194011aaf13c42008cb71aae37c2a00c5790b02157407f8039079a1f5c3fc848109be2e3a72fc1970a9138862e085c3093a) (ReplayFast.packedGroup 6 0x550eaa18aceaa97295c3848af505762514aa6954b163d553638487170d5135661398a571ab237b2aa2d531075e0dec3848af52a8a2c7c27484e716322c1c94186750739552e9a0950caa930d9419254a78022529aaa3c4e5160d551656783272a8719bc3398b21160e516408e87cd0f760bf2aa0cb072a7f139458c553d948a0af4561553b8672292aa9cd4732a220894a9bc32b06722b52588cb1109d213845864b119636137c588484b9096290aa9ac2c915c548f691e82208fcf1e5c3f3927eaa670c5411a4a43924e0ae452155318b725092a97c42d08955096a1286392a5d5096a1290b6aa5f18dc855552daa522bdaa95c4e124fd1a16342949ba9360ed2a94c2b71575549ea868b1eaa4b2b5415e8a46aa47021420a55218c022b4aa8fc199025554762748ab6aa3713a4579551981260a92a8bd517056e0af4521551794960acc558546b842e0894a35551589c22c3aa89c5c30bad544649982c11585543e49e82c115d954362748b18a5df4bbc039550b81be038475d550980820204107550795ee0af452c550595ee540e1608946a9f313a452a54f18676251aa39d47305720adc49c547395620b0449852cf8582252266ac25d259d0ebe1d78cd528e551a61128322a89f0cfc5614cd5a9e22bd42dc90970b6e427c388870918722c843788acf28d2513c1c489e319aa53e2a80c11d13b553c62dc94f0a9f3109485254f789d22782a78c639215553b62338afea8ef51dc49c82bd124d51de15f82c1149551ce1d785b9216d510e06482a498730e2c56745bb902e20d431e43af8b7630e41d74f4794fe0d145534c398c6e162c57a85b70b72510c8409083187209aca348acf289e0a84146809f01263d1a61cc5b915ea510c8408a57048e412c61c9469289e2b3aa21c339159d0ebe38485bb0e2e16e484c908d075e1aa43508af695d30a843174385870a0e2c1be8ae8870b2b7c1c28af8a7672bdc573c33915a116ee57385bb28e53b3e06481eb01ed16ee31b858b0b7651dc2db9443276a19bc9d9826d1d9e52d4a5954dd9e8e426c2168f429e8f10fc2128f46a96b10c421c8f42a967427421f8f48a89f1c44a2789e307122bd2767c7110e3a00f47678093051a02c405a82a301da059ca29834f06220dd2a3bc5b728d2510a2ddc5bb04ce0feaa39cae70e2216e42db90a128e64ecc13690ad0866020403f8f4f1d9e51d604980b0a76716342c585890e224ecc18782e1003605ac11b82a106ed51ce2dc9099284a51a6567946915c9509631d90aca7ab273c15b89d6a123042c1704ecf86ee513c0b780b495cf16e4573863714ae091c12e858b0b1242442db93d50862107c21c904f1d9e426ca128f42a7ab2b3ca348ae527aa414aa34c37d15e942462c58589209a3b349bf862d0b6e423c21f84251e824a8c8485443a11e10c48494ae78b72510c31d8ae6a88716e4856532f805e014c755932f00e550ae01e80b0a84b4dfc31692a295cf426452b824704ba416ca12866f15cd4f562c6858b0e2230e49d98377061e043c17053b5a7aa2c8261cc58b0b124ed2573c58b0b123b5c02e937f18720a849d9907f20ca0d6457285d315cd50962c585891dae01749bf8c3905424ecc83f906527960d6415e8adea84307ac077541b94b626ec1c68a4aa7c70aec57a53d5959e0e2c57a53cb96422b941c08af496b7014c3eb87df0fb248ec3ac874d16b54ede15c85d6a76b0a84119801905194ece388837306ea0a8404d828ca747278ca3b8b2088b74ad422d45878782161a9c5c71128854e2610093d4a6c717bc20b42db8b3a0b6a10fc247043d4d660198ca099eb169467a53078a264c1a9a7c1dd28e94c860f2938899af139c66b4c9983ce32620c3c515030d4b260198208a58b169c9904d018b8634026dec5a51b79382e1d38e0aa56f0b0496444f581864f2a0b0c16109e9497e0f293b4a467079c9c54b6b89662daa390c49d0e413a660168e98975f092c5d7522d83da4e8a875c1db276d21560ee93b28ae71cf42b943bb87762152422c1f710891f5639b87d4897f045c25f4e79897652ca738c0cb257935e62af922c8ed71dac6bc4e57a23a0a5487b4e2f8bae17042e190ed21d60fc421390e09c57118c05e81e510924d8c0714e2191460abc4414e1d840207fc70dc3991bef0e740b383789be301249a44ded9d96093412d8ed49bb3021c2f1827e9ba712bc1e64dd189ee105a6e2c69b283535f629d8d7c9b5b024c047924c9b0315aca10844c9afb121c6b54d6f8e661804a12942a9ad705a42834d6783da15c26b1c1c10372067a6afc5ef0831356e03181d29ab301ac2dc825f9d96094e12c825f04a5355e0f580c703a5354e07e879c9a9f170c1104d479c5e0142689d3c705c5243e2b180cb03a5241648284df121d307e2aa8559183d336e66d811b02322dca66dc9fd023a285a66bc4e509b6307a66ac5f7013e14f420b4cb7a9a6192265ac6250b41329e38887e899330ae405d847124664b1242dc73710b531b605e84690c2e11325cdc093051d1c862518720830f05740ee818697170b044a147b18f6253ec5cd8b8b01823a525c5cb9b04522e2c3d884c9018207440df8e8701ea4d3a5cdc22917161ec42ae8561037e071c2af850d1736132491f819f189e149428d8c14989f15742b0855f1466144451a4b9b97161ec4a7d8b9b1981))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb627284e916111d5657984e915ed1a1e08781d28bfb4a043e543e186720cc455f43af95e60c1e15b8ab6858717141f0427d82e605ac24c4207805a3a6402a875481c704341d783070bfa251410380e304fa0b0a2d1c46d16310b0e55c862d0543118c57f40e38d0e162c2c4862f0586162c2c4862f05262bfc0ef82390b46038c13282a1044a2b6c3818f8510624432381c32b159d038e03585a30c2a206c07192c90f0a1e1c3cc874d1bb238bc2eb85c324ae42e2071c0bd01c63d5c3af85c30fda175c22688292476204a161c2930b4608e47d8920727821e243c387ad0e9a0b0c2eb85dd068a170c8da826521f1081e1d7810d060e17f44a282070d0f18b4184cab904fb0ad457a4207875e043418385fd128a2bfc23185a3075e043418385fd040609cc13682170b1616243178293044a08e44a2832715fe0a8456d827d103a081c7af427d817a0a4c30a883904121e143c487870f321eb43a682c32a1609f406d8f1d0d0e175c043857f04fd09f61d2855b1ec63ee442285d70bba112c2bf85bf0e621fc43f9827d0f7e1c0c1af830890930514191481da592036c3c28ee50f32376240dc5a31f5e4b243c287992476376487b911d1026495c8f791f307e2206a2fec5b728e618b414982390b4617f401982090f0a1e6440e86371bb210b421f91dd24ae445240ec5a3047217f401982090f1a1f74a39862d102e162c230881d079a128494f8859240213dc20845fda8e618b414982390b16168c45c8637110a3e743c287990bfa10944248fa724ae3d8245cd56f1f71221610492c900763e7242ad4db0f0921266ec884504fe548c7d34839805a00cc75d4831a5924b0c6ec481795d60b0449d46879dce0a8477145e58e221c241ca86f0860f04341d78815102e2bd44a282b51062251455c862d15fe02f42ad81e5074222e401e806b014608e42d186150162118c049951901c6085c13282250ec21d7c56d876f0f7e1fb409a8331061a112c3a88153060e46cc88685bf0d0e17841ae82f10bc920c64a282b5157218b457f8945056a2ae401e80b108c654641328225236a0cc456d4817a8e600f405888172a3120768f2863b23d9205e13295392ac120562db83fa840f178c55c862d15fe02f4101826d044a2b6c57a81e5074209cc19382390b4618542318135102a1e643c28831040e0824301802d071638aa40ac55b108a09fc045877a9027171467547d38fea11320eac1b924b106aea7c8a5882c7043caa1410d821a4f8c0d58af514ae0abc55c862d01922bfc07a81d503d607bc4f18b190a4a1cdc22f856b103a1f4c99e838d02c62c8231ec1db071a21220d5c10d27c60ebc30a95170c5a03240d58251057a2bac230858b01ea07540f581ef13ae2bcc29287330ad6139440b8aed106a0f3c31e929f10b21804208853915f106ae9f1810d03562954a8b80c90fd707bc07a41abaa2e032407a8a4b03d2545c3168a4d08c21cd40f589bb0a4a15ac40e87d30355163e40387ca835726ec52581e90e66163c0d583b48b1f292c19c953c8887545c52b43d788ca29520d5c3892a7906a676282f11df5061e8ca82f12085056608c815282af136c587410da7c6522c086815702b22c640b1c6750cde2c1c2718b1e82b30af457986750cde2bb4271950682af0ebc086823b049a4f8c0ab8af516320abc55c862d15fe1cdc0f48b210b1e05644f1838d0a4e0ed43e8881908be15aa0acc2af157218b457f80c90e6e07a4590871d03d602a4055816315b6117c291856b102a20743df87d328f21f5458793cb0c26514a0abc23b04a209342c782bd15e62be40ab89d70c2a545c3168aeb08ca1ccc42a8817106a4e7a0abd5170c5a2bac23287330192185438b81eb015202ac0b195250c02148c31e8839107e1efc40c87f528f215ac57781ab0c2651da086d3e3075e295ca458a55021a19bc2749506821b545c3168a4d14aa119452581e90e6a221405181f30b461c4430a8a5b021a26eca0d852710aa4aa44088813006e1fb43b98209030e4d3c3c28a53035e05540ab81591b02112c3a383fd07ae142c284938d14a10436a8b862d149a119452581e901921cd4051858f0b1a162c38f87110e3a07ac05480ab25461804291856b10261fac22183ff14a605a428581d30a120434259861325e106260c481a9031555c601b8208a91707bca45539f8c0218f20b1c71f0e3a48bca2981d3273e058c1158024a8ef51dc226556f8c763ec2ab6c4e914b151de1ea84d6a553149c42a92a90315212e4258a57128a0ac455c53e3a8ee295c9f18944aad74c5c95a82a4aad330ac611c4df1845559e0b5807a8487096c1219058aacb24bc495956388ca24b2ab0d225236a18dc8d9555f950a117c550555d80ca08d253aca7f066229d2aadc095016155669468324aaaf42847a78427214d555655384e11529554e54684e51541554625984d4aa9f099c949554589160092609d545182613946154bc997be117c5e44ed589d22a9a034c06904653b1e76382471da954ce0329532aa330334a8c46858e620784342554b932e117c4d8554589d2139c607554386ce0b8aa98c4e915a151ae31b91e49ab3356431d86392085356681b863720690ebe1d7837b0b7254c4aa28d592a960204135894528d62bd2a4dc4e9163d51ae0ef82b51572089456d83312a862c7c398949b28d5) (ReplayFast.packedGroup 6 0x121c2e380b70a15522e33585a0a71b112422152e79ade0ebc58383af0e124d04a9f4d6f875e112440948bf83b60e241da489b8dd21842244c44911360ebc58f848926fa4f0a317c5950b3218ba44dc489117e226c6b7853f0e1215ba6b7c0e30c3a55da44dc3af08921c2418493411289217e30f861d0892038c42f889b056a226244dc61f0c3a1124071885f26120ad444d48bf89121124a4584e7116b2bb455982b512791de60c2877925cd12266b783af0892038c38b88b5163e22f445f938d261254e4588952d09124d3e0dc84d4916b0ebc071934f09d22c6445988b5261255fe3369538aafb10ac9e4557b81e655469fc83faaa834ac4924804101e552b6aa094ad13a155061c4837d13a94d3e6b783af0892038c2748b19269e2bcc1a28b1d159a0e2caa88ad9069e1a1410b9540aaa322cc45a955082830c8418f8141046555de3088648aaeb05bc146552daa5a2c42aa8d3092a7237b4588552d8912020426a9505839203daa6dc1c901e94f5622f8ac49adf11246b793c3a9b62bda6b7c4e918792ad60358152910f122426a43af8e12221c9a084490c62110ca96888701c61c5c1d78d6f03d6137c2728ab528e60204aa683490b0e171c1f5823704da208c9e180ef13660724aa8819e8b0f134425b83f683f307e42c34d6f88920ebca9693d52aea19c465a95050a4e0e3c6b7557588920ebc2729472aa5b221c384934108920ebc224952caae70f8c268556f8bce182aa96c4e92a5955060408270aa1f07f4100831e956b2ad415b8aeeaa0b2be415b8abca9370adc4e7547395660adc5764cb595860adc55548af8bce1832443c44928e51f4e1f194f88f5b18a465a444981c6188c4438449116e22ec97087ad0fa619ac311949b254e2c623e9c88708921eb43118b07254e54fa3d6c44901c61eb431188b711764b84aa086230fa62c6445b88bb25c254543848717091254123e9c623116e22ec970866b29351eb63118449128a2c1c224862302ae112431188870f5a2bd438b80e3116e22ec9708acf067204740f2862d15fe02f430a8b8b15b604d4457815301c219a432e8b2109a251641ea87d30fa122be567876f0f9a52743348b208f5b188c22484e7163d16764f1838d1641112644387ad254e1124a87849d0c4e18ac07188af0b3a55baa87c7ad110e4a9c3d6871701c618ac31388af2a1e1c2426d95770cba54160ea84d4928340f42509026902f0e3c4eb44498f5a221c953950501c618ac31388af0c5a205c3d684e709c2543c3848461250602cca82872d0c2a1c5c9929511128224e449f891303c253e4244838907aa13541da81b90fa215d43fa8533089125061608aef13ae37b4052834f1f091126636844907fe25025c5c225069221223d6c8870c4e18ac07187170f5a2bcc85c8b8b01920204aba866b0cba2c1426d9573161955d658887ad16361c5c071862b0c4e221c85c8af31716020406484e72aea2c12abcc225069209c2abbcaef058224faabac4892ae713540dc80f6915f217c16088a5914622942d047ad8f5a189c315862d01c61c5c45784e52ade54f42d0957308ca19ac57d55738cd619a45768ac7223a2c2aab7c6270c56038ca87866b10be4b8416088a294a30f241e284d08f5b2c4444386270c56038c38b956f14a20324a9e80810f5a22bc2d0848909aa09cc0dc9572aadf55bc1a75573904603baab7cb11110e0894313862b01c61c5cab6c145064a498410083c90cce16829b5c1b926d5550e45e88bf0b4142e645988b50b4122ae45488ab0b41221e31193e32916188c9f1953d01c642e444388bb16324b8427495418cd62c7a443d0b90c464f8ca9e80e3110e0af44528af325c213a43358af6910f2954443866b2ad9545e26f8aeea173188caa09517057a42e4579552599ae5492a4dc623293522be1e483c5116a134426f88aeaa7b07fc0fe9442aa73549427384e5163554963d68b04aa47197433e551794aa542e2728a4eaa0f1bb433d550189be2c3a42fc85f10ba1682443c883110e4b82a7cc48909a137b6244926084b337b412c8ecaa69f4d3c52a54db928e0ad455d4c3d987a250aa3cd37d15e520760f4838910392afe26b8abf09a11fbe04b828c82c305843f784f4a8ef142c0e084d8a89f004400c81eb01694f2e22f8d808da714a4369539f8f7e0c2a9c6ca5915ee0abc55d534f956e0abc5794ee184a208ec7705325868a513a945c38d13c143de94590ab047643da954d37f26494a2e128824720a54a0612e8245049e416288ec73703c2148c94594588313046c0c450b989ca2bb27b0c53d26f130f657982b5156d24c649d845f12850ac61588c3d12720abc4984c3d924e0ac661e82bb05622ac27abc1450649038e07185b10c913bee7ab8efb140d3d5e08c811b17213bee08e8a2e9dcf3b9ca8089d09dcf046408d8ac69dcb14545294ee3844a09aa768d4ed12892a5e26f8a969d8b017c22c4ebb836e141a717c1eb121d038e2d880e29c570d3c1354ceb8a7e15ba55fc13f093129462749504907320e412e82511da122e60e08324910b1424281816d25e120e6855824f1e2d2076292881c90631cdc40ed28b0fa9206e136822510350c363df830c90370d3c1394815a8e6204e18489448887110ca8b8af5055e2ae23f9c5b307f504362e094de81c71644071810d010220523f8c5231615)) (q (ReplayFast.packedGroup 6 0x496294fc73f0c9906be0d7844a967f05ec0bf8fe08a430f1494f448985661222287c5210a1e286a52fcb3f14bd374e0158dd295d317c4574558b8b5e567225ac1970969221e0ef958a8e5f1a4c443472d8e5a1cba5c5c691171553e634994f8a72b186c9ca55c98b5a4b22ae3c74126813d8635b8f6090931a6c42440698b9e01a2a1ec3952879492e1e2924a8ef7156c3bd50c7a18e08f483955c5848242f2ae1c439083e3e0a94fc5c70b413ea694f8fa9086210e420f8f96ab835704ae1843108723e02ae1cf85087e4672ae0d1b5234a10cc7c555bb8c5a0f1cadd9544920b241427484e1120156fe217841d22952c0e58284df160556f62d090b909be22b28efc5ef08213ea67d484210866477a7d4cf9f08363ea2addc02125c14ce687b9338ab732a8c2708a92ab6f2f3c50b8515179956d602e92e2ab671c4438b84d92b63070428355af88463e8a766cecd228d56b62da9248ab2b10dc21e914caabf0f5caaf5339a0de459c12090c29d9b41ac12090be96870abc5a14b53819203ba118c5c9046118fe31f9596967f2cfc15782bd16a52f86aca8be08c831ccc99c86409d8f3b1c7664a5f94be29f254bc4e9152d564eac99596ab57137c54a55a989b62a4a2ddc7330b7615aa574c5c915d1569e525834514b15696a388ae39dee095c83a43d787ae2932420cae315e518fe420863eab474d94ac9c8412b254a064ed837f15c13b862d988ae9dbb0a5476e4ec7a5023b8476355a189be2fc2acfc88f09be2242acec5ab0b4e42da997c5a90b5a16bc8f652e38b9208ca851d0ad084a428a86ec5c31e1f0904a6f4edd84964cba25ac045096a4c8a766cedd1dea3b347644edd9dba4b8c8234edd84ae08fc8634ed99dea0954764421d802a0872766c25704823b625efcbdf1e1e3b341208edc97bf2f7c84b824b20992f7e11f825721b92cfe5ef82b3167d297e55082b714bd484e22780b68ccf199c909559b883e10c48a553e183c24f82733c7351cce4d9a8d6cf8b084246b29f0c1e327c1566600b80210169565e39a83b8ab2b13845eb55938e6a1902571cae313c118fe39a863ea00305348004ae386fe2b8aabad30b2aea4bcaac8c6ad02ba1474279557782da55daac7c46b287d17f61c585fd117d51962d8881ea6df109c8d452d98a262d5a42bd2d928ca215c220843d23bd17f629785fc931b26341c789628447015c1114b338a5a4dba4a6cb331299563629b93788ef30e3c3bc418b8232062a5fec273062a09b25e8c46317f92d2629f86f094cf299c5a48bd0ab1707840eb891896930ad45a449539302268415b89529b0340048ba82f121012cce6c082c116654c7e38f871d271a4c7c11b481d8e6e2072a78c2b7122953461f18dc4a763138459e5213822612624c5d21329e20cfc4c5521395a20d144b14d819b022eaa4bbc2b913d90b0e02b82c2929b25cc4a689769b030ae45984b578e5236022a0c54127612496492838b071a245a492c925071225c2599c2b51665253615b894c969f2d3c4a54b55a9a20b0415c8b28969f25bc15b8962969b2d0427489b0967b2cf45ab895493632d344d84b3d967a0ae415a8bd8969b2d3c160958a967b2cf41608b4c93632d544d84b5793060adc4d44b4f97be0ad45a94b41969e2d045f282b516ad2d069098b40969f2d3c4db558b85722cfa5aac959056e261a5a7d21313151f4e38b87d30f592d2e5a58b5509be2d3a5a5c4e909c22d2aac4d28d191a1312ab4c017004202baa3bc7110e2e51daab3c5b10c1130be0b79566985707bc06580f4947b1cd41da47a38f4628f2611c731076928f651e8c2e8f4728f43d14bc9aad213a42708c1c978f2f1c5e48c2318552f265e48bc789d213845e34bc99856137c5e455878b8e0fbaac2d1d10c6e473aac1c427204d4c1e3009306aaef55dc2855581ab0218ec31b8f18ab033c5c31c8f1caaf7197c1704b7b81961162508ca1116f62ef41c18a1e8e5f1cbc3988bde944f118451355778a1212342a8527b805a49ea9c6c065271954fe24584d4852317c4148546f94a251baa82c1b92a094f860eb8a1c97932d3c15b8bda978f54fc5a5418b871222fc9f0818a96df2f242358461178d284e1c4837d14252cbe4f4838d165d27ae1c4837d13d528465088a0706fe2dba508c38906fa28424fcc389071627e29c6c71f0e221c74384938caa8b17bc20a4c2b98562f8415b8b54aa7f307415b8bd6aa5b197c96554db8122023c0e9492b88da117c495542d859250529fbc0c908854ed604d81d2a71b173411b52e7831a02d2705c1b727ed368630e86109adf0f24aa24b3983860de2455c53f292122960dc94da90bf04cc19247798d5a14740ae87788913119459c444983fe07f4100942c875f038c24483af089218746d0864888930ebc22488a501c612241d7885f0c3a35bc32448a5810255ec324485f875e187c30e80e310be2292224c3af0c3e1124455870909124d04324861d01c635bc85c48ab875e187424480e30c9222ac6d0c6710c2122ae1d784890c92187c30e80e309ca22ac6b7c6690c21112622482b0917713d43eac7f50fa10ebe97383af117622dc244844901c61c246b7934116324e34aa6808115ea0c9c1a4866b0ce24ed456d8acf164204d46d08b150f5a1c249a08b1915ea1f543e881e315721c4438b8aff1c16055426f8b0f0b0e) (q (ReplayFast.packedGroup 6 0x15542e9834317ad301e0d881ad0ab215540408bd7071a49f25dac56f176a301c2998ceb0da1301e5da84550ab23094603846f2682266a612c6210ab211545da88fd0aa6309450195fc984b1884665857703764974a5b87e907ca58f25dad259037206ec9b64b338966595a519c4f72cad28662ab8559068a2f5222ac4e708a9280e0de9258935b372475444a582e64e4c24b84a4934b343421c8431191e3544676490782e61296361837488ab11544838c1f0aae15542ac8c15134a28d45ca811d094a30846bc8d7f186226b2252c559120e155422a8b95094a0e2c5eb44a58d8e1564483855508aa307c5ca811d134a28d42ab8c15093a129433f865b0cba280c6b586212ade30743008d0d033238b2252c5590aaa16dc2d8962f183a28647278d0d1c5a35fc0cc8e9b094a3a8a50cc6390c6a370a501c5530cb61974afe8d6b1862066461949a58ab215544d28bd6935b15642aa89011206155c60a85530d6e5844b078723176a1a941958ce2934b046c0ba85590aaa24044818557182a127437e8553036206b437b8b3318421adcb088b9502560ce46188ce30d4a1c8a483c4550aae06b437b855924b215bc96f9341037606f4286890717aa28cc4d28b93014a062e19c818a920f143422a8535120e115437e81b1035a1bdc2ac8b331432574c50149078aa6156448389ad08de309431092bd2bfa1fa41f2963d0c892cce599838f071a2dd231fc38d1665115631f81bb039211549dc92590aae155461392b98d1e4ae29dcc63f0392127434f83e32cbe4ee495c54b787e652dc1fc4ccb8b621912351c4331995115631f845509b2596c27f845709ee1a5c34781cf0aa657f4351565f8b6e0fca351c49d2cba164433e42cd87720b34351565d878e5964a44565b88aa18fc26c8c0309ff1c3c2658c1a89b3073c0e485530e460f8c26c84ff08ad115631f81c90e2e115426b5659ac7a16dc71a56298b22167c33b4e35acb238d2a03c92d08de2a8261ac5532cb230d439184fb1c6b58a47214c35986a10c461d4ca78fd238d4b2886212ade329a599c52d280e2ccab2cc42f086a393ab2ac62907da117231fc63f2ca6595432e965787c6300ab2ac717093a0f8c55f563d878e16c4b1e463f8c7e594e1f1845c94a357f432e865903961352380ce4f094212ac74d84f71d4518fe31f85b72ca2113c1f9463f8e02197438b8a510c4a18a431f85a0aca316c42db8e7d9c6a329e73e841b1c9d1c0638b8c0309aa113c653463f893a005c1e993e686871c040d683430c7d38d620f84311c69593e2999435037215c2af9c7090e0e57cab26c5950b2e0fb4a44560182da009231fc2bd0c7d52263d6845708ba102c0e496090b41329e0e081c9194e142a9d4d48909a930fe0a68c3e9837070c228850a9807134c26881c90e2e1172548cc030da315642ab8c1b0da21d0c60b8bd508de2694a2d81ef2c022a442b8534fab3a1a3c9a75391a7520ed2548c5590aae516c519838d0e86305c2ad8bed0dfa06b42b6846f0c0226949d682bd27222a42368c5590aae2f5437e86f70ade4d0496f850d134a28cc1c6964d0ee61ddc3e5885121d61b4416085fb0c92305ab26c1b1292533ae39e8ceaac97115c22c87172817072426c540388ae116438894028a07140c282871128154e4e0b99392a8ef51dc22b46bb8d761afc2d056498c421fa2b23c0cb08b9591604e8416ac871c5c22784d8ac83005c01181288c971cec3254bf38ab615642aa8bf314ce2fbab1fc5e90bd6140ab1ec5eb0b4158ee308873b2c730ebc32656378ab215545865635a732183ab19c5930c1958c639e856eac5f156c2ac855517de307cb16c621292d372631d8dc89aab1d246aa562b8a6e359a738c3e31ce158a62188ea2ac4f017c1f9562581da243ab11c095004958860498024ac3f023c04a87e89aeb156c2ac8d74ac3b155c2ac80ff08fd586e0848024ac331d0c2b7561780aa0f6ab0ac045032e4d220afc79901160a040af874685a7195c169427b86b20a5413d421b8b5e086ab09c7330ad51ea606187a8906307a441856118cd219bc3d6560f87561a44391560d8c464a7a664c09f1991582e00b80210161485690a8236ac131a5c26b56078792122c98a55ffabfe0a9ab02d3c705bd580e00c80cd046a496ab00c52f0a3228caaffc0cd051d57f632d86590e4557ee2dc867eabf31ae41bc5331a52a1b042fb83769707048c09293149703030c9984b7f8ac2157c2b18b81170611d45bf55f78d1a1a2c2d040e783ca039aafac69b2ab157ce1f192b903921172a3fc1e500e20aec073d47f01cd57c61609596abdf1d0c32655ed87c60fe2af5c6b70d661c3c338866f157e0fa435a55e987c65132af3c6ef033d431e25b83d294ff1a3c26b4a678e8215ba521ca4314c224bc15a8a7e92a7299c4a94ba39746431c12a8249208d57962e5872296ab099c3b14b4f96aa2d3aaf1d499004a4c5402e82aaa1af08ec12690d6abc307f415655df83ca568a24dc49b098957760f283b68f53186c9e487a90539576ea3f80e4aa23544456755d9927a2bb41608b06abaf2bb4563837d15c157162349386974744e4ae2906895832b045d18ad2abab45448b584a91fd9574e1c5872b1a725162ae8c5e90c1555660a28dc524c201a4aac55cfa432450aae6d3ab27921ea63fa87a8ab971ec405f559d8e82) (ReplayFast.packedGroup 6 0x11142d0868f0bce1c8a166c3370b6e0b3425e8d5107a648fc021839b0dd21bfa1cdc3370b6e0b3425e86f7035a06c42ab855b0dfa0d0c35183d3008648fc6a88bc517f60e6cace857716761bfa19bc6a306861bf42ad8557036206b437b855907922fb45e282cd08a62fec1cd959d0aee2fe419b8b3b081639f219bc50d178a516c2599261144a0cdc22a440b8686104495785eb0815114e1a186e91cfa4abc205439b83da28940f789930a1a0e34052839a859b156c1a185570d462f1437e81ad0dee15c46b3856f03de28943a087430e7a264c5fc8bf717f60b041a2838d059a0ee21e4c3c90b62162c1a196512546102a1e4c6a32c560d0c2ad85590792165448181b908a64c045114453a6021a8c50c83430dfa156c0d881ad0dee15645e18bf5071a18fc5f385330ade2fcc3a183450a062fc2166c2cd0d990f26351962b14320d0c37e855b036206b437b85590792196c32e84531786288c477853309fd114e32c86a32c9e114a477cbf50c7e2f9a229c6590cba196c2cc86a314320d0c9a784d5038206e42bb850b25462cec20543c98d4628641a186fd0ab606c40d686f70ab2240c0f68909079223c447c887911c6121c31f88ee8793156437b81ad0362156c37e83430d4624241e48903036e286435d85a1135a14cc2298e3494331cf429a856e935b156437b81ad0362156c37e83430d46242448181bd0aa619dc3a0856f09ee26b473e85e70e461a3c5f38bc30c7e2fd24d6c6a30e8207b40f781bd0686156c2a985591446246c347846f0e4618745144909920607b40db8909121614cc33b934f134b2f9c5e18bf50c7e288a485c5070e0a15ba484c5350261240e92c85712b3a1b8429986768d47156c2aa834315f9102e20586a31c9d05c60b89600920300f4b1147018b3219fa205c43908151bfe4d286ff087230fa37fc14d19111b46984929e89b31bac30844538d7658f4284440b886232c21cdd4090d9d0d0e1a195f30da2156426c85551202240c229839b06861c242058501183a11bc4d380cb2701140639f873b0ced102e2ac855509b21b44480890308a60e6c1a18501281e102c2d08c07183a1cec1a184d90ab2155428086d1073624044818453281e102c2d08c07183a1cfc33c45018da2156426c85551202240c229839b06861c2438284bd0966140420585a107ca0fca368c4d908a615642aa85b70b6238d436884c10a762e544d2811914691b4626c85590aaa0d0c2d885b708a638d43708c212ca230143808601183a1cfc66b4503859a1b3461144d988a60d0c39e87430e0a1364299940f0ae2102c0db95670a0e12dc71a44d986861cf426c4455871a140a229c34308a61154af98a1888a70d0c2ab85590aaa114caf98c1488a711542ac83430e86155c2298c1717aa0b3436885b113591b461a1873d08aa1a7c1cd86d10ced0b3637f81ad0dee18d431c82cc88ab0d0c22985570ab2155460a87411831114eaf98342878f07bc2b84337868a0cdc5d3439b86860f1c39e87410736114c22a45038d9e4e9c61144558ab2155c60c85590aae139c54843c78aaa0e6c2ab83430e0e1c2432e8559078e30521cdc65d06861c1438385590aaa1154a4385071ad606dc0e0839b0a0613546028a350a563a4c25184a11a0648fc721450386861c1432e845509ff141c0db8570873715c433685590aaa1cbc6108a35172a14bc1c7839b1c4d11561a184550a6657ccb1b445586861b84382845309fe115439f867a8a03115c60d87e888ab15642aa8c1d1842301432e858d0b32324c304860108aa142a27fc3430dc213663a0867a88ab1c0474d923f09463432229c3430cba1c2438383c787c6502c22e434386860f1c32e845307c6592a1e3c343078e16dc9f3445389b2114c5198342878f0d0c26c83c7176a11542a9855509fe23fc2439656878f0f241e383c528ed13fe3d6964d29121aec2d0840b0fd2073c27f872289b3114c1a18bb508aa155c2aa8b331819114e1a183e30686114c32e8c0288a7155c5da855508a6242c484834308aa3034b2f87ad08ba072426c8c032c1212dcb1e8e3489b32ed42aa855708a6242448583432ca21364b2584570cba1eb226cc3e30685114e1a1845307c6500a229c343176a11542a985550a02070c0e7845308a257f426c870f0d2e141c24388ff2cb914061a185010e22594a280c3432caa0f1c5da84550aa6155428183e308ba56cc243850111fe596454945038cba141c0e081c52c8657f21a1cbb508aa155c2ac8555182a240c4808c050686140c610866d0d6e19d43d6940d0816168460f83e508b9307e2aa8559176a240c4808455180a140c61086750cda155c60a83430d6e1eb4a0681c308a2141c25b83f28a072ed42ac855525323074363834308aa30142ab8c1508de269c0658c1f0a0612dc6534c1f976a11542aa8559180a0d0c94c8c1f183a180460386c71202240c2ab8c150aa6102c22795671c6a30ec2db95fd0b41307e2aa8559183a11bc4d380cb0c021b1c2ab8c1516f6117420587112ace38d475184b70a5e35ac51a4c078aaa1564314846f134e0f94b234a938d761684205850886874a645da85590aaa11546028557182a14ec51a8539184212f4286890112061bf437b8c1d0c0211bc36589a710a2032c3bb8ca70816301c5498343183e19ac33995f70f5a353461a43438ab2)))) (q (q (ReplayFast.packedGroup 6 0x120c66590f7195e10c466b4ce383fe027c0124cd799ae091c128905a99af42dc11d9102999708e49494c9399260d52658c41f23b9324e1a58a658d220c92241c3f10906299465784a10956324c123823b215e2dac8594c939926094487d8b6b21fd324e82a8b6b20ad299611c8de0890708e46f084828ca355dc2a644fd8982547a145c5ed0515120e1f88caf21ee08e402f83c5086610bc20d8a65194e17ac24185af0076094411d83cd21fe01447ac87d71aba00f404a92950ff243ec27684fd0722434c1008025021658940414483a1ee0fc4657841b194e17ac5328451249e0f942b1842f086608e402f83c519260b2c01e8095252a511c2768cb120b2415c2d38d5d20aa120c0129271040241248228d23209a0d64450448381f6008c6618fbb00720f343eb87f909061944b1e4cc3807a49540768082996343dc1f88caf0836329c2f58c93252a2994228924f288e025401e842f048e418c8598295196132de7e582ef20f932c6559853b016932be657904f048e427a657c2510476439a532d0f70866106c6538a651926094411d8f58994f329c128823b21dd329e852824720a1324e87b84331e76323e1238f4c991336b40584c7f88c62a0a61fc0cb018a1052248c3c507d204fc26a84910b4130ee619904b048e422a61ad63b0c9130ce12890d6986336b405a4c278cba58f2612c2872499308638387170c99307e14a8359155d0a2e732828b012e0aaa206c40d0fd1306e6d695e287bb16bc1ee4c198dd2559a60bd5c7010530563109586981b1d04603c68f0d51301606482aa97f7032cb244b9b8d1e1352358c5ed173513ce35884f297f311bca134bf78d363d5a27bc4f70ccd2fd61f1964697e7170c67e46cd8d9a4c5a5eecbdd087e10e48c347ab89662f12162c79b0f560b1227dc5f309f6105a5f6ccc92666104a5eec43917ba48fc7fb4be7802a265a5f2c5b70cfd2f760a684391df210e42208043134a463a5e2c65d176b13dc24c4475844a0aaa1e4c4750df60f225d3c331056e564a5cad20b0c6a4822279c1dd0a2a584c9f284f28e03162c3804b5d8582259a59fc4bd2a0d2cce261812a95730a546ec4aada47e153a549c5c31c0d2a4627b8e78946b0b248ba4a338ac24f32512c7271c49288e16084692b4526be2d8860c8c83180432049ad828a1a6c9338325044a0d524d2c4bd132f16dc1e944cf899e0fba4c9c1eb0341253601f961a928311ac98342778e56057428e8276921702f4ae246f986aa0c8a1b0c6f906c1242665b80f292070174154423184621932478c5890b2a19fa144c289012e4ed2477c437086a3e7a169c10105a521be4378433087e481a437d1ed0872478a435c5eb082d07ce15781f290ab166c2c886108f671ecc7c08f8508363e0a3d9c7b3233a10848cd47b388664dba3acc4310a051d4e2098fa88e8f13340e946ff86822f9237ec2ab088518262cd85910c111bde0ff95e08d9b498409c4687875604f434386a38d220c8233bc165033908863d982208aa70eac1d68aab05922ab22a7c54f1c9a154c6888caf07524ba42168e328aa7369c2a983ab075a2ab41d48aaf294a37541648aaa8a9f369c1d483ad0a9e334c2a9863f95622abc1be8aaa8af70c045ae456d875206f40e28d7b07320e5ca6995e68a9f153c70b455380a20a546c4450387962164219842f1f6d101e4a084af094647a20f9c32f043242f207ecb3f1e4605f47b4407380e631fc05f8e8703e6350438e81d10e1615742b18dbf0c9a18ec07e826301020aac76889b081fb101c07e8ea51d0e07cc6a092b10b164c1420f8e72880f3a1c05f8dbf0c761c74385864d03e635040398c7f00820744ad682631ae60aac20394471b220a5455c4407837e1c2c0e8871d1d0e02fc6df863b0c9a330c07a80df128903f67528e870872330a039c1f31a824b6c015850300d603f405f85811d0e1c740e8870b037e157c2b18dbf0c9a03dc31d825d01c2265c435886f00e626bc3a987590e8e20bc2038cf50ada39ca1dec32b129907ce05f85a90aa607cc743863b1b7d081e2358afc83e707cc72285810bae20a441787490f1e082474c8001006e31fc68283f129e6398c6c68e9483e707cc2af8563255e3a1c20d8e7283e7154c1038c7f198615ec72283f11cc607cc7398d691d4a57243c3874d017e36f474341f383e616a405f41f3998602241038c7f0af6391401981f304121e341f88e63077a13c407e800f00ae572a2bdccc3084e39cc21f856d9ad23a92103ccc31b7e093c06d856d1cc6081c05f456d849e140c01985610ac64c5c6b9856d1ce653a46c88295088915b62108e868a0715842b1805300aa342207ec0ff01fa140a2a9c0bf04a236fa281cde71bca3a5227fc46b2c2511562d98d4c888b021c222445382da0452222c4450af615e491e827e888b082422287850afe1e6413f444590aa0822205c03717b90f2628b940487371a3c26843438ce6522a19bc3ad0c561c8a166d3090c9906b63518337059a06b450c85b70ae215bc0db8741121606c632e84b70ced06b635182cd2c5628641a186fd0ab606c40d686f70ab214cc4d283370b6e1a8c166853307a6004c1a1839b24b2240c38387050b32197420a93a887370cdc2db86a3059a14cc1e98043002e004c6a8923f07860d0c2a981b7037206f42b693010dfe1aec667850b0cba) (ReplayFast.packedGroup 6 0x85cae581f11a2a553496986490e8e30945da85cf28ae0f14012868728c64e849268bed0bee05b42838bc50aa130963a3826b042e572c0f88d152a9a0f1498b92570b464934012868727411d1e135954d0fd24c5c2d180af1f51168e0f8826b0b461d1a5dac09f2666576427289b08e8f0f1468a826b0b9e2f142a882172b96515c96983e32a9a2ed47d48411013a02643a385068b47085cae581f10c92309435487090e7215442069317176a21bc42c863b0b462512206c0cf081930962e787170d221a3c9d092b51849332e997958b2142169484f4bc58cd219bc2d04bb5a8ae36b4a6d8bab828a4e825b2d25112b52ae65cf846d12dd09fe54b827f0c6e332c90184b523fd09fe9009207240a0424991819704fd2a5e54b863b28d52a5e8f1863923d92a3601f9561029e356253dcaa1151a4d042458a618e0e135252ed3b11681272ea8a883292b726c4461c4df167920ce57b9503163d203ea0b92568ffb0f8c3c4d2571f511d5e4e484e91395140ea318085810a03d2184d2192b09087e54a8a5d056e29ea004ca972b71001e5b283391755000e001800908620c24004863b043e000c2d3848300be0f14281905b0b86175c414882d24761f742198f4f010a419414a8007083610bc1e690a7216a128448080952162166c6e845038612002400185a7090600ec28183cd083610bc24e84a10eae170c64b8d2e8eaf43c48808bc521f9140e3ef878f101d002610f83090006169c2418009215a00ec3ab85a704fe0f3401e849d095e12ac81b9265240900262d3848307e218dc28190530b86175c41487992476002483080852965140e31b85a700760824212843b0f1a1e1c3ee874d079a175c24e84a10b8643cc8768bc521e9087e10f80030862140a2bfc0832b8e554a281c3090afe140c350954f21a9140e2bf8309043e18dc1e2805f03f6010401280030b4e120c2e185d71052140c3cc923b00121a8425787891fb634fc886478987e202143c4457f8612087c31b84830006169c2ee850307e212846268fa9087e21643d58faa8a0720b43ee88292476087c1e2805f03f6010401283090006169c241843f079a109428192911f46001c04f82951ebd140e1e2805f03f601040128901012643b488c8295000d087e18480030b4e120c10f90f90b8615fc3fe85030bb11ff6350954f2ac115fe184821f21f2170c00185a70906175c281c82d0fba313413fc5a71f6200d421383cd23ea140c24e84a1178a480210fc3c500be07ec001821f08663d6c480841b21e1087e184863b078a017c0fd8041004a000c324848307e210cc10f8901012618ec2d385c30bae20b43ee88292476106c217911b23f60a5400383cd094212bc8fb84b52061087e2d385c30bae20b43ee882924763ea4281809f01323d8c152829514c2001c13383cd1f161274250821f1f6613dc7be400386120fc402f83c5000643a48f285c30afe445c0ff80851f3e180c13f90a08c0734bc9df93c08aff0c241f8800321d2170c8f28483052a15fc850932f1a5e20a4417923b0f1e001c104457f87e2000c87482950612479431d864909060f140fd80410afe3e7c06f8cd714c202044ad457f878a017c0fd8041004a0fc4324951914c2099c8d2814f1ae2409a13fc0410f120092042c1ff00be0f1401e96208007000c1f8827f03fe021484e857f0723107c84d427f89060c2431b8003072216942e185d710521e6491d800907e2021482f4009852a178c6a7800904fd15fe1f8909d00be0f1448094b4810b0c2424186370b4a000c1c885c30bae20a43cc83f100be0f140fd8041004a02142bf890101261ff4419841f0c06338a419d1d919f6444a2bfc6370b4a170c2eb88290f3215fc7cc8ab90f12444a2bfc0850afe1e2604f8fa88aff18dc2d285c30bae20a43cc857f08723d74301c29504fd15fe2f184391eb90e461f8805f078a438482781fb083e437c48088c280070c2431b85a509060fc402f83c5176a000c10487850f121e1c3fc88330e9a17742eb869f0afe170c30190e1083e10d436390df21ca240404a87ab0b360804b14841721c6433424e84ed0721000e1e2805f07e2120c1848bb5007a18dc2d2864919fa43842e188b70bae009441480930f32444c14a800299fb0f1402f83f109060c245da86370c9233f445b8901083e437a67ec6370c920fc42e18d2f105248ec003841f052a22dc671c03d00be0f144808025012644425dac5a5176a4f041048f551f32009c2e18d2f105248ec003841f052a3e5c6718f5c976b18dc2d287870e9a175c2e190e1118710e47aa430987e221bc1f88309265e120c02f83c5007a33f40128bb507ce07fc32491e323da230c31c953d266621b467ac46311ed2ed60ff8649176a0a9c152953d0e1206ec92c8cf523c647b431c8d0390da11b44864cf58b3e1644add8cf4976b167c0ff88c319ea2ed42188e5711312ed624e84a1095648345da920e918707fc32491e321ce47b488a8639052a230a67ec09519ea32bc8f14cf599ea32c420d91fc99eb481c21291f2995f32c48f64309878a32bc0fd804119ae0c24a8486491096099cab0814f1ae2356266bd315075e0aaa184d509078a017c0fd8041004a19241f8894510de5464184486f90de3ee4665c86f19963eba658c4311961332e43784311f3932be1f8909f215610c485b448387e2)) (q (ReplayFast.packedGroup 6 0x243c36680e28cab09fc02f83f1168e332c042816d040a0204a128a9701920eb41f3848304a24acc05f8703242e0bb4184865510dd1c0e5a3942507e22a5c66583e704a20814040808509064acc13f9191240e0bb418484fd0876480a32ac195198649da13fc3f1152e2d1ca128205010202144e58d590906094425792b30caa0bc490b9190840b05b40428b4707e2081413f863b14c208e403f8265129a272c001886f003e1c0a4a6c265282e1da6235846f08c2265213fc649040a021413f816d00be00fc0418265282e0a8615089448e0702bc205c1971acd0e464a294ed163109fe13f823914c109fe042864904fe099452b427f840a05b41f88b471996000c00f827f0dfa0e44850841b214d0e46218839084ff007c37e8fa9266e09fc2058431083e10d486f901d23b6170c01b819b0ed20be48df440b8816106c1f384af2061102e874840b204d09fe13f8cae8dfb505caa286fc84ff10c41f384af208508160b68293010a10341f88b471996298411c807f04ca000c13f8205129a29ec8f18703206929ee53d90e1203e102e2e1840a94f700ec1f382090f0e1d342eb84af0b863f524a6cfc720a6427485584af0072170c68383cc840b007c1f8805f078a25346658205213a42b4a599337032e10ec8544205840a20a4417923b0f1e0824000803b21c2353c8f14205840a4384a8991e2840b0f9c25082052a2643ca13fcccb284a2a5c4e583e70076127425584a104124e6c13f4a618c924f8a521c58b188d272e6659425152e3564381c4af07cd123ea0986cc81c705b4206805f0006505c15587172b0e189c071849084172a142338aa082db2d1c105942507e22a5c01d808502da000c00f801509061034665805f078a0f9c104849d094212bc255878d1ab21f744a6827f0c760812105c08502da000c00a84830c92017c10587030106123c55095c706a5123e324808502da120c38195ab010a05b424186490e06082c02f8003027e00544e58aa7091e15fa4e5c69f06a1204e49182b513e91d1e09f856128c6298492c470381021924409420b810a05b40018649067e082c040834914b9082e042816d0006120c324805f04150cfe5fb811324c1082e09e80150416044c9308a952aaa137c60b8aa084170c945fb86912aa905b61328068810b1924042816d0102082c5a08b4f067e5584409420b82da2d1c1358225010a2d9c105816d01020fc4a6c95c0841705b45a3826b044a01fc042840d07e2017c1e28025075e36b45b395c082db05b41f1820b0d9a04e4933811300d2192494693e3081a017c1e2807d004a0a0c1d7935e841705b4042805f0906000c4248015010604fc324884d2ac22a9c27484e714f505b6042840d168e192402f83c502da120c001826b002a007c10593970b960fbca0b84428dfb495c153420b8c922134ab0955482db4c5c105925102da01a2105d317041601a4999809f07e22d1c37e87030e8e423484187538862421a3a3c251234646cc21891bc8e072d1c1f88eeb04b6093484f843121551bf609c805f010a10345a3864907e20f14aaa94252ac22a3454b8025245e02746ac81070642002404187072681082e0428649010205b4112820b2ac2272a105c08516cd05b604080850c922972042c20b07e22d1c042823900fe02040b6954d0c92322440944518e824b7a105c3f10416570210fc68f161d082e042807f07e22d1c11c808102da087c3248007044a204a003c703000d0816906843123fd05b666594252ac22a5c01d809d1ab20f9c24e84ab094205b410581f18f1a1f7413f84310c76106c906920f040a47f20b6c2f305d204ac0968309033204240838b95231d027617b84af07b9021632481f1043e04e403482172b96553402f808301924d7c04e81eb0d0e021204ec21f00d2553402f808326be032410b95cb25a604e4b0787410d22173c20683c502da027401282db245e19cc2478a8108b5087e5a3826b2a9a192437e83f1168e09ac2418003002a017c0418c171996192410f80c90e8d087e0e48003002a2d1c135848300be123c32480830192087a206c1fd0046000a04ed2d32a9a02740b6840d08a2553404e83f1168e332c324805f0906000c15580150e8f297c2bf84e5284a0f9c54b46a3827e2e6a228d54d0c920f140348139249a17dc9f1828f00fa4e2491786a2881b4b4caa6809d02da114420645a38d521ce433f44518c920fa42e784830556087e52f84df043d1036aa68649081a4934221440d80be55343f483ef0d1e1aa438692bf0c920fc4206848300060aac09f8a4309aa140c0768fa8881b017c1f783c502721b349338113004a07c603e93e282db0f14009801f0042000c10b85cf00d204e4ae58bad249a0a0cb07809f01360a1ca09873908b64e3c1a186cd0cba126204ed54d25a62d1c1e280811a2a09ac0f8821728ae173cae5816d0686114420693170b461d1c92685f927420274a334747a8ae026c1438bab03a5168e04b80990bf111465a3826b0b9e34541e2816d0686020403f83f100be009433882172b96515c0f8954d25a6114492a868728c64e84262924d0bee1942228c1c908a24c5c247c68f2a7d1146324845082db2d1c1358d15010201fc1f8864900be0f140b681c90b460094057848f08a30f8c2288b64891f4c5c34784d5091e1d4a2d1c26b0b46033c98b416d84d6) (q (ReplayFast.packedGroup 6 0x23d4432890d0c2e156c10081fd03fe54f4a4c82a510d2219c38b87110172070c224837911aa237c4748305874a08040fe81ff05821cd40f291252212430c1ae830386be0c0c182882490cb07f40ff928e81a322640fe81ff251e0342431c37d11392186afc8396857f1a0c19240d191320354a9e8cd701a2219c436846711ed0346100889929321c440ff81fd054a070c1bc8717089254f411c81fb002e034495288cb057e21944318861059229c483d48cb840221b447088d7195e232a66bc8992a7a08e42a181fb03fa07fc00b890d10d20afc43380d12549330e05e80e6995f0b240388ef890cf150c44c80d5195e219c4344caf8a86226406a847108d223d264cd07b210e0bac7e3486788ca219a1c0c3811141324e438837f11411bde10081ff06e20dcc0e187110ded323e43380a510f13226a4183549397167c2c889ca944707945114c6f88c211bc4334a25868251fa06ac0d50c5a1bda2a1c1ff03fa22641529499037602e43848615251e505ca9e859f0b2256ec2a1857518de14fc45b887110ba0ebc46080a503b211bc5124c6f802e16441e988992a7a07f4a0b81ff251e52642cf95bb0a8655a47d486098b22166c30645438e12164400b928307a64cfc388958d0a861824b0588a711620ebc1ff8b9486c3077c038815286170d841854ba382e62e8a623c1ef0ae5203e407944298770f0c4d980ab02c930ce1ba83710bea33da613c3c30e7e4c4a612c4bd2631305e2e185a9048217625fdc5af0b4e41ca5dac72b1a720eca5d6cbad2b7e457420d9150975b456c8b28423229903f607e914497573e3c8e6817b20292e8e10081ff0d860de2285c50b0a0a1adc2a84b959eda452c21f916096cb1cd497b4b418d220c8a572d21f1f112aa61a28aa783c257c2551d247108d2a8619e834715a12a560648474835f1fd43e3846107fe06bc9b947c3a73e1f0a546ceaf2046128c8f34a87857a216a511c61714452a1624f90208c871cd415b8642830702940c14a7b814a3262538c24f04763b6a531c1db02ba0612367c6ad0e561b3a530c6910afd29360e3872293f71304096431f8d220c7a329c2f30ca512162ac85570909272e33c94830cfd00a60148471252d11160198444932b16bc10445c5a4da0f32111c5c504450f161218ba287870f0c1e283f2929b077c03889fa912748148f08891884a47c2445c62108ad2226a73928d021e04c23fec5890b2a4c4a249c6630925190623586408e0704e4a0b46e5a9ba555a15dc9d70576244a366c6b70ce2126232ac6e50db61c8a30dcea7087e3312305c3812929179e21f84271cf515fe3a086a8848730cc1218c3a89f313e436245038a0608ec64745039eb2094479d445b8a46147c54742db911a147c44840859126222415b888a8007116c001873f2c71000e221800308b6017c042941727c6032416d82aa89e70ce41958a7085b7179caa695870b620b6c1a54491878a0fa46378b9a8907179c2f4872288b7021422d840d881a110a22dc00308b618143038c3488b7116c9be808509062954274845b26fa0214988848307aa2a8c5548a6303c61ca42918491150e0f8c00444918186186c9e5445b810a120c9f183af0c9a1d0c0d54453a6fa06aa1f3c5af07cd10369f18363875e301216dc3e905ab1a6cab64085810a01a416a93dd27c50b5602f80030b9e4afc16a82db00d2188c326873f00d2173c0fe820d24a2116c36684cd0e5e50c216dc06905aa188c326873f0e8654e216ac60f000509fe97085a10bda4932106c5eb0b6258f4336861081c705940f581d301ea02a49174085810a000c0408069027201f402f85cf257e515c0fe80e302da0f141d786df0daa1c8c34a85b10b41081639c86a881c701a40b680c90272173c0fe83c50b62168430586950cba4cd416d86cd013e2fea042c003010201a4064805f0b9e4afca2b81fd256654cc042801f075e4d7c732816b03a607ac071845b040a309c08a420580d20d54b06812b03e319c430740e3810201a4042800301c605b62f385ed26bd038e09c831703fa16c42484085810201a403e805f0b9e4afc0fe83c5004a0ebc9af809f08b6020409c926100d20f1402f807d03fa009418b85cf2a66032495f945726be09d4141850303de07ac930847307c60c9c07180852c1a0d52071c0e3057a29545268a4913761394232837f149e20c4a1a8ee481c7275c5798aeb15be1394232815b15da50d42798af0810b295c57289e315ea2c641bf815b09ca4cf458387c9286a1f041b18b1480070fc402f83c5081a05b4102807d010a000c01285cf257e0ebc9af8dad013e07c2042c01f041a0814040816d010a09fc2e792b32a66038c22986cd17da4942071c27f0b9e017c95f80e302da081406483ad0c92518c0f78b1909be1394587848b160d09fe071816d040a0324040807d010a192402f8483282e0aac38b9587027e0cfc26a8351091615fa106c16d040a0204042840d041a04240838103020a324c04083ad078a173c36692512666243c2fb81eb06aa0d0c095420d82da0814064808100fa0eb4042840d00be0f1400181270b9e54cc0b281eb257e074a0f8c7fd08b5038e102807d07e22d1c6659425152e00ec13f80e305aa083424e84ab094207c2071c27f02da0814064808100fa0eb4206805f078a195424e812b025a05940f581090206) (ReplayFast.packedGroup 6 0x50d2320c5230c81088e3f382228bbb53143a4882909ce53022edc5dd0af2176a368c5c72bc90f0e1e186d084ff0f0c13f40e38786038a475c3c317891ff61e187fc91d30f0ca0c434387860d0a470c3c312011aee1e186ba91bf0f0c9894171878605c233bc3c30ced0b361e182cc91bb0f0caf148db87862e0a0b2c3c302c923661e195ea91af0f0cafb48d587864e5a469c3c32c2123461e18c2e8fa70f0c3e947ad87861eb2467c3c3291d23361e1948491970f0c94348c987864b82462c3c3271122f61e192cc91730f0c98448ad878648aa428c3c325811f061e192428d6b0f0c35a46cb878648ba309c3c30c2501ee1e1807a804b0f0c01245a1878616820d7c5190c2e180439386ad035e2144365430b8f9a1f243df87c106150c769638ad083f70f0c03e8c1b01e900760fd81fd078a07ec0fe8ec701aa0c7437182390402007400b8083115a0d445fb9341120922b611c8017003a07ec0fe8ec70106035418e86ed0172080401186712b8e04b445e8219115a22e483884ad11a623fc5fb84df11f922e61008241224e22e48b748bd840207ec0fe90bb208e43147e788b985e212b4464431d8b3e164418e8678915b3ef41208fee863b08e40fd81fd1d8e005c00e80832b8e0c141a5414181720a4c10081fd0b2e07fc18e814103821c3c1bc48ab80a2350c1248d1e91531a3c685489f838a293244ec20103fa2992159c1e50565182e395860a8c8718643214279807e27ea042c279010909de1c6827691331584528421b8076086a12fc06b04bd220670e80d490ef00ec4ca44cf8b96133a43ac62308e921b671080b8835b06b467c4867835a36d2432c1ad1c71218e0d68c7290bf06b47454825835a3a12410c1ad1bbd1cc60d68e028d0b06b469a45fd835a32f21d9c1ad1d1d0e060d68e6a86e306b4740435f835a396a197c3c3052602e498a430d8e5617f20c5c1e103150afe2e4931e852f0cc434241e9a66655aa0b4c30d0f9903560b4832f274a0cbc06a859b004210547b08297017207f40ff88a711620ffc88790db052a45020b4c2bf01aa22dc398829711460dc4459935b0fa220640f4832f09fe147c28888a911624d8406a832f0b3e008c6bc853d02d24bc425d8992857f0a5c1c083b301720e9c10081fd03fe217445b88a30176186415c81e50e6a4d9488290bf1b461f241ae835f0ea20c0c4108133057e227a398c0b9056e228a37bd18b17ba3de21d8c0cb0fd10dc6197935d01a90ace15a83b8852f08040ff832f2616228443188a281ab0354438427981720abc15988ea81ab09e442e80d5065e1644010859b002e566461588a7082a0a5c455949107a61ba47d44297840207fc197930b114202e42c8859b0c1a22dc14c84611162146c0b0427986e20ecc13c8135113d09e6451815b06e202e415a829703b202ec06c83a7040200840fe8017015a227c0528f771ea632ac180827886e3228c14b81d9040207f45fb83b10dee0dc42ac88ac8def04dc45643b3865e08040ff930b11410ec6197820103fe4c2c0ad88a086e302e415a80bb074e08040fe87510f9257741d88731064e0c7c45e42998e7a4eea14bc29706fe228a14bc20103fe0cbc9858c9311b503561d9820103fe0cbc98580b903fa1bdc45088711166056c0ee80d5070242fc1af8299052e209444f837111452096164889c81ab08040ff832f261603521b8c55501720e9c10081fd0e6e4d6c3e887c9036a0dc441046f7817222cc1d788a3056e22dc2cf85910b36165c274929f2a851abe15a88a2876708040ff832f261607ec4518c93221641740118017113a0bc409383b28a8710bc8e2427984f20ec2224c37d065228d2197c32f114623043578449064e07ec0fe8349113e227409a838b28b207841c085430f9a0bc43b78ab504d91abe68a832e8a8702e40fd81fd03fe41ac82e829520990ece05c81fd03fe3f847ec82951fa10e0605c820103fa07fc8859121052a432a197c8a30172220c157832f03f607f446088a107021cac85f8da320d608f41d987d10f9207842a1468383c2078c47443818702228a2a1c0b9074e08040fe81ff217e4414890821905320a5c1ae889f0d5e06d41b8c68310bd0cbe19788970a86236410081ff06e2059c44080b9043223b415781fd217e0e24466432f840207fc1b88167065e1bdc43b838b10e91bde197838d11450cbe1978543113d0cbe10081ff06e2059c1b986ab174602e471088a3110622c4438832f0a3a2ed22a1c20103fa07fc1b983710e1e22e2224c5910b3e19e2182c3c30b3e08042c8859b03fa165c5fb95bc81ab2274450838310e103467e682eb20fd02e644c8543017254f443388cb08ce219443640b9913202e4a9e885c8173226405c94990e2e1124467889901a2150c05c820129321c440ff81fd054a070c1bc81fb11b6231416490d120f613a48c885a90b8617649228c968173150c0f38555113203540fe81ff0dee235416088d726b62094a4c82a50e2e185405c8449060a234246bc8990dee2354160820103fe44941ac910891ab219445b46f79132150c37b820103fa07fca4c928f054a1c4459c88e0919703540fe81ff251e23da37bc1e701aa080416086f726aa4d6c41288dd174623cc28a851310f250f447c48258fa21fd43b282c1253631b403583d507f11bde1bd86f71141150e2a1889901aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba420c8c74801f003c0e684bf037e071c180819d017e4b6c2c0954f0b72572c10882390112327c6208cc1005631cc65985a709522d6c1dd408983a207340df954f060203bc11c94e9011231c42008073084e03046344089ab9602fc2c092db29d229c40fa80891b6107d696d817901b6244a044c089077e00c40fa865f1b7603fc3a59241285e0bfc53d400f897e388c67483c101fe2ce41808cad29d2387c04481cd097e33a4aa78c6500561abc617820305f61ee43de865f0e3a07443858561037e02fcae5858114e2092c0fa8221001e0a4c3cb942f05fe5054170801f288a191c6d280ef16792ce62dc865f039a1004039871d0e260744385855d0ac2071c1bb94e70eb60b7c00a82ad24920d246d292cb0dd210663238bc68603011c0e6871d03a248dc914858b04c20aac67b41cd985e1abc6e7840100e6073438c855f0ac6197cae582170646488c170801f16720c043768c6f0b1616dc2d884191bf238542128dfe98df1c2c38c8c7c967330bc3578dcf0cbe1c640e695cb042e0c8c53dc2e1002a0852357c6af05de0bb43ffc40100e615742af92db080613c42608e5f19291abe1638c2f18de1abc6fa87ff2a9e2ce2357cc6f0d5e02fc617840100e6331c70482f11a421ec453d8dfd09462f1253dc5b9080201cc376870b0e321aa433c859529fa29ea357cc6f05e2100403980bf0d5e331cae58d3d09462f146498cab829a312a649cd2d080201cc6638d3d09461bb42c0937729fa34a42c485950072169c1e686790fb21a7c3a685d90472000c68c46afaa9e16e41088c6f022e10040398cc7017e160411c8c73183605346348c7b0e42169c32b83cd0fae1f643fc874d1cb21aba647c58116b6374a63ac14d18b131ce20080c100e50b1614a86370589153620080730dda15742af819b0a9931be6278c61880610042a58072989f33a42008073098215742af84f11cbe32b2617d5cb064e1c640e6821706461c2c3549226985700fc9e247998f32310a60dcc1b007200bc6224c1b99de00ac63443018602306c67282f319d1306e17b82f91be90c066908cd105ea3492169c30105a52f162648acb29c252fa5d4c32b17512ed601f8126974733cc1788dda961b2c342ec4b839ca218dc6d44acb899249fa289cacb159a144c5694b39829a3192586c24704823462581c2470496316253dc14d14a3053c63049eb842e49cc1258c4a939700dc7874845856e568a3cac5990b1a18323c9c2b713d510064e58a7b083a108c71d89cb14f610ac20e80bf080208a465f8e5d00920fc405f8c7503a206fc6db80f728ea363c14a8eab0f2a48e4422440194a2272c53d842b083a32fc9fc849d2b961004a7d8e8309de03fc264879324fd294652889cb8abe158c6b489cb082129ee53d8e37085e39b253dca7b14a239b421b8cbb27f215742b0860f0ce22c4255ac5b30c1929ee38e870b0c9929c6029805504512996008941c94a3294421a84291cd9294673f841d1d21272e2c9855f0ac653bc957841313960064a7192bf139614340df81c70986067c5288d0f1d3a333473484c902f6313a528c435088232fa4e5c9cb1ca2110465949cb887610f466648f58a46216a455cd471155238e00992ba918f1594ac748c1a552513c119430d8676180418648b78e5614bc451c0a5031521e6291883090d301a46e2485d89be53fa3b3c829108d1abe07f84a909011a4e349813f09a51a0e22091548c171c9c3008bf88a833a643c2878724761d345d782ff1ce902b605c86af015a182c3108541015a188494f460b8ece21744e580d506f6167c2c8859b0b2e1a0c1cc83570c16230485c8941116d21763b3839d01a91d9e3b388692ad221c4528885c90d3035437186ed0ece4cfc45b885d11661ccc05c861901aa0dec45193552bbe1104990485583ce0392408c4bd07f51fde30095928f4b147447c47678b3e16443b387a50cfa33ac33c47a581aa1d042b784510dda0e723b3c0ad0ece340c237846b10d11d9e310929f0a8303542cf85910f4a192c33c40ad815a21742a0846311c5150642e8767015a33d43fb885d015a1644010859b002e1054b05887926ba150442a83d31f511fde42e80b9056a20443fb80ad0046005cab48463191e049c08c8f229023217440880ac90f3118c23688f48fef21743fb80ac9023118c43c47f788c6231a3b3cc6f015915ae0f380bb05721ccc3fb87ed0ece204441b80e50ad61104a134a4d8a4a29ea450c0a5270d182e4508ba3116102b652680ad10ba228c45988a7017203541bd873726424d6c3e887f52afa4d52056c60b0042005c056887110ba2934528c0a51edd293605c86af8d5e2172305c85d114e228c305935d1181182e05c82b501aa0dec39593212bba1f443e587f5104e13d49e488b1085a10ac5d1860b114128d658184e509b62c324fdc0671ab526563999368921b148c27f490582ca067a480c09f0bee0a3247fd4a9082e17cc37848fd81a6009213ec6ed0cba09f4979480b82ba0e3498d88f91016053c98648f982ba4c6c2c7863c905b11c40f392ec900711a4ab1469389a2371434982e08a7717042ea8829105a1d2440183d908be13aa25cd2a30b164cac95786bf012a01246f880b1255a14ec4c984b91ad523de2d985eb0c224e9430642c5858a3762479c09125cd23b6393860128511f9e29985750372) (ReplayFast.packedGroup 6 0x922c1c5710ade06e4a464581a33a053c80f4301860251722b4cf6b229a10848a54563a542566c8b0841b22a915866fb83728abf07ac169427f8b6609fa2aec32f05590196032806102e515362db90c6840f1184103454b8982533a2a3c4d5027e04b2109c03f0425141e04d817282b3076c19c815889e3105420985f30a0d12fe34d81452ab20cfc01288cd02de05ca007c00f13f5125600786d08907003cb02447b801e120a20cc00f0ca9038e00780e28513003c1444337801e0cda201c00f0d0d10060078d1287bb003ca6d43d7801e57f21e0c00f24290efe007960e8603003c6ab42fb801e4f1a169c00f28a509e600788ca84c3003ca314259801e22f2129c00f0b9908a600788508443003c9424213801e193a0e9c00f24a90736007872282e7003c0e94121864e094c12c8ed8817f025447b8cce80e701cc54584df151101ce27295a88057003c97489010bee027c0ff8049252a37c4a3a9257187e521c0b981eb24965132007c00f09e2003c01580bf00e637746484073893a003c20080730aba157c72f8402817f02fc090802b04f208841144121801e1ffa060c1211e09003e01580bf0b4e16040078239007207342188433083611ec1e687d90e9a084c73f8cbb265203046978db0842700ac0e68433086235a41098ccc801f00ac01c81cd080201cc2ae855f001e10c405f85a708660f3420d8e3d093a151c10986e91cfd03060e6802b083610c42af85631a963524698400f85f61f643a687d70f5e09840e6802b017e16042d385d70c7634640e680bf0c6a18ec34f80c1001e1004039830104ce098c6e58d9f0ed61ba4663952d1b760b4c6cd43018ac615741eb81cc85f71f643a6802b017e1604972426180560734218843304c2333420d82131cfd09862008073001e00ac1ee849d1c8d07361308e5d017e08a406081cd04f234dc96d8db7029e000c1338e0484f300ac007824107b90986015822187961db2108c38d10610736015840100e612840e641f5918e51420e8c471150500ae2b0855d18e603040e8954f1a521004039802b196635b4677800f017e572c2c0821083a3003c385871925aa1aa4568402b880201cc63981f5098233bc0e8802a84234b1c4e541f589e215742b0952503a331cc05f85812b960304007870b0e321a7c35489cb2a9e34a20e6ccc71d05071e3c381bf8e9a34aa060c1bf00560304625800f0d3e02fcae581c70b02305ca6f89cb105e00ec622878f18d20304625800f080201cc6a894f518824cb464541c7818202fc4f595ca837f00ac34f80c1001e02fc2c087b113d6071c01694de8183030496d84bf0b062942060c00f0aba15840608239017e4b6c2c081bf0072169c0e6849d258e2a720e6c40100e6331c060823925b609843b581bf18ea02fc0e8871d0556003c2af81cd18f612a45bf8b8d16560a5462994e907fe31c20e6c5a70072323a0dfc5df018236a40e8871d04c20aac3b580bf001e1c2c0df94d30c8e2e0c59682951b1633dc2c58822837f36a463481d1001e06fc2af856301de32cc0e680db1a9225ac4b283ff1c6d07366348cb3017e003c38e81d10e1606fc0778da90c8e2e0c06d896e818302fc96d84bf0ec608442d38c1b0e420f349fd87630ac2158c0608d950ed5030600792d5017e160458192e48057003c2ae85610639003e007840100e6331c376802b018231cc0fa80bf2b9616040e68d3d1a5212a401c85a7079a1f5c3ec87490e9a2b2c6968cab29fa162411041cd839a003c20080730dda07d405f85812b96197c639802b0a96553ca9695fb18361a7c24e814d18d231642d38247153907d635780c10056073468e954f029a3172060c1f50182003c20080730dda152c35784bd0b6e19fc32f858318b907d6060802b03ea08460a68c688183572c05f8241018210040398cc703ea08446598e3f04f216242d894fd1ca238c4ae48495159509e60fa86af0422375c0608cb3001e100403980bf2b9609042d485810dda207c34f85d9105e1e3c9e08da88423003c2008073017e572c12085a90b021bb42a58cc70d5e2cfc25e85b707e21a7c33f85d90cbe20a46f18ba30e922b2a0fac3cb2b9602fc120802b0e420f9a060c54d001d00ae630800f8d5e100403980c1001e00ac17c840309e2130413c81070256065c651402bab9602fc00782410056388c62784a318e60f9c70c400f818202fc2c095cb001e00ac357840100e6347469e87ff094607d425e8d290072169c1e687d70fb21d243a68acb1a5a53f42c482111a961ba4110c81f0d3e2c32108c00f080201cc0fa84bd1a5210c469b41f5801e03043578d1d0cbe1ffc01595cb017e1004039839f18e6352c2d28d3d0946160469481f500720f34a7e87d90b121d34a1b8d370d3e18d42ea41f59a7a34b46a58d29159616ac01c85c48183003c357840100e603046328c4b18ba0be462284c1020e533c2788c40818303040e3c7ff022e160a060c0c1017e572c12585810b5215a42ec882f0f1e3a62060c40100e613042c1408989420f9a015c401198e01ca007c40100e6331c0e686af080201cc0078de32a9e317405f95cb005603046eb402b8496160425f86af19be00ac2d384a907762d6c6cd400f839a553c38981c7001e0ddc96d81cd080201cc38e81d10e1615742b0865f0b72539c3ad82df002a0ab492483492596)) (q (ReplayFast.packedGroup 6 0x1a3c1024301a64a4eca058c30101621e8c32447f1868a2b9a3d1c081113609ca229ce41059902c63d180b108a51e8e180874a87d709ac9f58270860b28cc0e6430187d64df40fe8305102e099432483012a0a322c3f8872f2a710c161f58327102e0994079950518420c041a7830527c21e8a182c0a901560c12180c3eb27160994a828e0b01e6085c028873f2c1a0d24180481787d60d5439f960d0c9a187cada88c101e51b4e5698cd715850e161c28ac087d70fac36988170162220c3248c8b0cd20d52369c3eb102e0fac46295050c92308419294650da623161f588c5102f2424136480b9602205c57c47a38fe254e4a1a84d508e61e8c2748af3163a2784589852f1015231632480f30162220c1a8873f0c9a187c625955087d70fac462808106a923e61d580f501c6313a462c64901620d2444186d310db19a464546d381621cfc32683af148a292c32485fb14b602c4a2c87cb104e1cac1c581e128aa1b4c5298a4f26fa4ff461b43eb81020d4405888830e7e571c3268a550c3e312ca8542af91ae1b540e6421986d20b7a0f9cad715da07cc55940b1847202c411c82190c460aba10cd3db04310abeada82ae860b0c143f895391b8a0fac6b792608f7302a405580248b1b147c582455fa7aa2b3210cc239043202c632480f3265202c476342318a462be2058c3f907f602c403442198c92319c2af938b0c92086411c807d055e4dfc9ab816d191e21b446286b104724dfc9ab864904324e2c03e816d191e231411887b90b1a229461086491cca007c1aa941090db01f403b83ab26fe0324071839c8abf08e4436801c855f08c411c835519c909fe1ce855f07310866118821915ee13a4a3c42318e7e1924326861d0c3e0ebc2d8801d11d6184210cc21904722e8c1a9873b04724f741188ce484334df410c8ba3068208e458895391ce209fc47c82af05a713a455d427fa62204e4a7c80c92a7a19241f98c6704fd08665d1821916462c6a10cd37d04722e8c169931104720d4c1a08b111ce208641578ce3aa3a2aea10cd31119c642f456c8219156d339611c8649078a16d4aa042d383d6214c117864918ce07ac9ab80c92622580caae82d31cc92c6e58d8ad9052e085c10c9311156d338e89984e928812e8e11c873f174619321c3c38715bd337e1bf94ea99af0e344e84add8e221bc247cd2890f924aac2748abb15ba086447c4b23a5162c72580c38b0712279a25fc3ab097d2186430839c91f32aec5c08b008f472bdc59189e5162e1e8c47c4a4794960cc4523425380a2094a434c86917ed1fc69be8b108a3f147c3f84cd1a3c24b5c7cd48c586ea0a0c4624c3b896e2e6a0b8c1710a09143e28795b68343035461d81a0999b02a40558ccc9967148c65945e186ee05ac2f08372999b0eac365802502e6043c1924cc782e25912660c4212395223600e888c997f39041e14cbd9532137c5524cbb886e10742178f96878716c41e14cb58a4a147c4e1412182423b2a659c52f139131be01c8f1e827f04fc63745d18d2e1742657d12d2262108c89b4cad8dde2eb211ed06f229a3fa4899809d20de430c11e913299570ea40b94ca3883a44c264fc67107a5325620f8fa69927066c9a44c91ab8646b2647c09b051e0a340b5862311b90c06180872299171cec30382cc98fb15a4219841b1ed931ee39d88de80f703b403d4c75829e054475f4c73850a0d94638c695064931be24584d290a701dc4294c69832a087203dc0eb03a601ea632c365034e13c42fc4c6188f6183262dc70f18b5317620d8fa498b717e434a4c598a7204c2629c5b118b5313e1ee80b4989718741a14929865624a23bcc1190ef131160de81cf01dd310616b88cc985f13c442b46dd8c0a1cec30386dd18371a540e64bcf87320b642b04061875a0a9c926806116fd2ea609c83f890a3006442846f983921be25d1c34b2a992a768468a9d201d2e3e39c83be843b087493b4a6994d6137c5344b8380060fca5bfc25304692dd618b81cc8d27069c3494b6197522de235ec5b10bd21af42d0485180222142519ca330d2e16825add18b05e2409a4b0c9630662258259fc599051d2ce659c8b3e8ba30fa42e84b3f9796137c5e74b3989ca136c5eb4b2dab0640c2595cf2b1e72109479746958d321a542d0462b852602e4315862706852c3639c829301721a9419b88ea960717cc0e64a9d85e245e2544cad109d22e3a541c6a50d4e073253dc28b054d29c62f685a094a311ac4b646e78dba1b9c0e649fb9b0e3b7471448d181aa23441bb49eb8c221acc2d048f7aa9a525a465cf8f01be036c78548c7a0023bf2285c50b0a9122f62ef83fa9137534c07948518036237239bc737031520be0e181bb034102c602486231b5a02c476780b48fff0d0c1e947bd8f5e05b455a47b98c1a4f7430847b18b62226a3d7c04901611e5e1eb85a08edb0c3c9d0476ba7160dda3a5c73f2a9a1932391c253046d1c861ee80b08e3b342c2d888d68e3316c43084713820e0092385c0591d891b46368811b023a245a368c96702322472364c6c91e9e16947a646c98b5216b47dc46af996a2b3a343c2f720dd19560de81cf01e9193e5ba833116c1178617d82e08baf46c48cc86c9236907e62f081f88bab175417b82e91fed175680482f122ed17362e6912b05f23f7a2e6c2f305d244822d5c16f02d6) (q (ReplayFast.packedGroup 6 0xfc4021808300ba0f1402c805b041a2a8453a954d16821174539878108d224a21cfd5c715410a865c182a100fa010410688c516021afc6f085eb10de30fc12a87eb118a2a84aaf8b012a9a591c5c38464854308341508bc5015a01f4020820d118a2c0435f8de10bd621bc12a88511542299c3e08b8f0b2a0e7a437cf3d086641b22f7c65f0cfd157e2f785f715cd113e8348fdf05e2447a209c46d181d0a86020820d11c6333c580886f0c760a8203ec355008208341a5844f114a01dc03e889d148e0fc44b78413019611745bd89968827571c2af820d06963714452889d0756104c0628a3501c619c41ce880b243229da209c04106960eac2094a4786960d541068b831769113e1aa834b0d220eac02088e316fe1d042b78a4709f60efc22783f317ff010c67c4b7f86960d54106839116fe2f14a5c8bb4978b000ca26884a976b2c0434883ab19f92dfe0568041176a0fc40218b7b16fd2ed6020820d171e4f8c5804b8f8bd62e1e3389566960717bc5814b7fa6a211725bdc5ef164718a41a14af7875e2b9e9af84429317010c4d2496f8b6e327c22a49659f3210ac8ec492f925e11bc2308964925f25bc2318b8690a3501c236846b125d093612d824d21551a1e60b85a9192d140e5cf845f170d082e3438fe881eb1c04ab34041808203d43f580c904160834221420b97a2083407a9635008103d64c580410416195428180f48ad32e3c1a545038e72083404283af088621449af8c050ed24b4c2fa834b045a23aa07ac56913160104452820b0a060fc453f8b7b0ec6083422180c901ea09fc0f58afb186e202c1848b2314ef2ffc58c498b8ad22f423b4c3bf16fd15a6281820b041a16cc0218c9f0c1d140e5c18568897f19bc114420b8ed212fc1058763035643dc65384210a051da61058041114a000c5888dc514ed1c2e57b9086897f2e0c105d293097e01042b483f116f608341058dc506a2213457344bf8ad201041068bd102db16cc0b6860c868f12fc1008bf680831c2c0208347008608342e788e311b91c2e0208b83068d0106020876319c90d1e106856900861c2c5da8cf906aa2b9c4c5834708de053c7f4470b97a208342b483f10086020c02e870b00b602b42d98d0d0d3e2f143b483d322ce3dbc8ab906f22b6430c2158c1722ca20a425887491596458a686c5b304160f4c25b84d286c31dbc1b04d098bea17c45414bb58b9e49bca2d8bb49a0b1ba46294d0387561a4423d4cfd98c2183a67dc60f040a0d2c1d58c6099f31d044d2856e97a333e467d8bd11ee933ee21c841f1ed933e67b7915b085a45a25e8c42122c11da63b4954b17fe2f4267bc9ab08de2f220b6c59302da4dfa5ffc45f2b410e463b48390841700245e4820b2671174e7b7915b08564592105ccf7041611842e98bfe99ef3dcc210915e99eb487c7c04cd78076335a679c6fb2759306e1d58c1a968747347d6817920651afe8a98f730866459a319c633279e3dd2319c4250c65104eaa2841508261afc54147038e065132244ca5f2abe2dbc244845f1685291eaa284fb039918ce2168f6a85cb0dac31982e4866b0cd45234a7580b601745a083c514e933469fb87ea8dff44ec899913919a244aa1a3cf47068e1bfa677d13b1ece44cc89c912f26b241a246ec3af11ba212a674cb6f0682557a19ac341066a2b52672d627010531be01a8c6e99af00cc01b8f2a99a318d49d14cbf961e136c5834cbba2e63fc483a89cb21912f163478a7f28de22944714a79806e3282539ca73066229e242ed12d1fbe12a489a408597c60212157c739055d200e8619157224a2f148b1446587c601ca105c46510b90746ab2820b2aca200c0e84c8f8f5a117263ec8c9055531862d886df18c131762c496328553528402e949f01920aa22e7c01525f507a603485cf03d1312e62582f905da3ff2625d18305e2406257dcacd09be2b22233cb05127a119c57d46cda26e3d9c21e912c8057532c01546b38d661b320fbc1e103ed19de06a867691db187c625427d896609f2474c51911d915ae238856a915b5264474466597c622b210cc6650431133e234935280cf019c2674be3aa7a02b25d3c07f00f20204056802484a7085c1294491892229fa0fbc619174d057e0fb815e89130af4244486d8582577a3d9c49d1df5083605888e3285602c410680ad0c9221b4058820d015a32fc324420d86aa308432480b111c60834021874b0106016c02c93e900ba0c8c667925b109a0ac4573420d8162238c10686210c4655141588568841b192405888e3015a57bc326873b0e7e0fcc3d98c67199e08341f195248f672a843d949cb8b86272a573cae7226515a663e856922b6109c7b74ba381ae05ca5d0c03d283a020a550caa12b4d2d8e7e982f121992b067f1906d05e2448a3bcc1d70ef128fe51f928b15812d8621d91649647450c8498251239d2c6e40b91f11f5a109c8f048179976205a580cb011eea4d1c7b74b019602453421f9168960310e4219915495ef09448d94ae7a26210847b34ac196f20e3c50e4a3f947e2f8c1c48ba091ab543c46a4abb96c20cc419c8b6294a7043c0b94a33831629aa4decdc7087e3272484c9bd067226fa0b7c01f02de392a301c5c10c05231689684331ecd230639593909137184c26a47fd8e761ff4323861d11d5220e12790b2902f334496b8c5c8f47) (ReplayFast.packedGroup 6 0xc66437833d2a750b6e17081a70d450b562378a5085531eb422b427985e245ea130ceaf151a12b454241398d4e0f5c09c423d887e3cd2109d19105e242aa105cf3705e23dea0fdd17d05e240520fcc8590eb223bc8f584391f3501de40b8b1b00ee25920e9c46117d105b62358461170905ae6608f92827b3ca4210901282731b1454141119896425a071cfc1095e423a060c6df0daa306a03bc43d2b5d01069289316805703540ca9640801329d40158009003b02c41b184428013002453a95c700ee0104058802b0d3e00741f880c12a9a530cb238763078a557c8b390c3226604448378fe90416272a060c04114ea01dc060834b07560442060c01d001229d402080eb01da01dc015803d2b8e0d2c09c88ab06960eac09c876301c616dc1e994010ce2119200eca7500ee00ac02080a3003a030408894a51b32367494983ab078a0b2c1748780822303ac07681d281830304015801d008248a41e2800914ea571c058803d2a9a08f405a961f2abd0306015801d0082002453a80eb01da01dc01e9229078a571c05883f3047a557c1f1807325a602a491483c501460234058869f018219c4440860f0b9e0094279810b089d00760208a7501d603b403b802b00120d2c1d58691003a084c666819501a900760048a752b8e010407580ed00ee00ac01e811106961a44058801d06961a4405a8cfb012a158a09ccbf7068e0cfc10095190049007666685970b361644011859f01aa223416a92f10336575400e82da822348a41a595c714da19c41a380c1073a1192060ca6d068e1a444558ccc810718d47f8405d8326063c0b9402ba942010401e805d010603b407580b10056110c1d781fb04c236b400180092b8e0fcc35187bd0182100c19a9561010b2c3c26f8b1880570024020803d00ba020cae380eb01da528404283f3018255346a88111293e0aa40fd802b04c21a8c3b1813922ce44cc83784f304aa29a209cc0b10f82328c89b411180120174060954d29424b4c3b48739008200f404180eb010a571c07680b103fa37140718403156a00940fd809107ba0e7418c8c3309121bfa060c041007a017404180eb01da29dc1a5408581d603b402e94a1007a04e40348085062a04f4aa681fa810b01a40fe83dd02e600940b58111091d002653a80b100121034a508009008229d407580ed00ee02c4060803d08860ebc5508dad03f61ef40429561163e54342708747161d02160588085112a0d4a004c04114ea03ac03b80c107e200f41aa816d01621d8c1e28009109a44e4899912f217a09e40fc913a84f318d46de95551052131c91a41f9a7f202fc307845919d6557a004cdc50ec60f1431980b103f209e404880930152002405893410e0a1cf41ce837715421bfa13cc88f016907e69fc860f19d600220b6c1fd06aa18cc0208a7501d603b403b80b1018200f43b1816d109a527c15492f9227241a438182790126164c2de85a9004a1ef414792a304c2042c89d8357226244d488f844f03f105b606083f11b8a2c440608a7502da01040fe8077007a03ac1aa863301c602d404980ed11f20c640e080b126821cf43828379073a0e7c37f416d816205b20a0c71718b503065c18aa1008229d40a08351226603ac0768077007a48a483488a515ca0354896803b1b3a05d40b287b902e603ec081826102163f7c42e85cd01812296020803d15ce0e7405a8095114a158a573c041154205041a89133225a066c217913688030b8c317840082832e0c1aa8a7500ee01040759229075600f457381fd01aa05041e2888f072d2b9e0208aa1226603ac1d5803d01c62b96572934922612b9620d912c914b010401e93491959074e0e98213032a03543dc427981d603b41d682791149294e22f8afe8217042c5294ab58162183a53bc1fd112b0c5447c488f9092038c44a84e1111d29d65d0804094e7074c0964a6d8c56301252fc4e5159924a637282f71251291e68483429433487c5728cf508463e0a4b7d531159913ce19e84f292532cac596842d087e4072481cb9f09be2e5a471c5a925fd237612883e6918b2c0c20848ab803a567a452c2a9288521be561834114891faea5888aa8d0755ec32f8655821e042c65582de8c672a846ce45cf99765484536441585f210522afc55f1ed61a0c8a8455f8abe10ec21e8f748abf45c421f8f7089132bec19e8c3688cb0d2c57d8c3710163b347f0906b061e10561789120854314dca4042438c662e52106c6e90c1d027e25584af1fd901f625784a11fd50106106804100fa0a84121809f15ed090e1068041048601f4150855f07e210541d796468543090c106807d0b9e238c02188dc80fb0a8403e916904863dbc0218441134a4592150c2430082083435f4243970601f47b78041041a2c04aca85eb1832459203ec20d00820a8402184650fd63344106804100fa0a843b183f1008611943f58489289a591c52f87170e1256d423586a904863b52244c20d008201f4150876307e2010c23287eb0caa495caaf8b6f0912090c15e80c926be240c38b87091b8a1aa45e447eb91c6020c02e86fd10951196150807d041a11943f5839f0f830fc43e08ce88fd7010c7b38437087244dc612913a88cb0a8402183f10ec601f4020820d11c6020c02e83c510a211946778455143221aa3e0d6472a9a2a8235fc5eb15691196150876300fa)))) (q (q (ReplayFast.packedGroup 6 0xe7c2338b2b0b6250dca66867d1582197475744678d3208e41fd826504ce140443785cf015a0fcc1f184910c62119c538439f8b6202b41cf8b2b8e7e0b343348e40892316c4b0c85772bde53340dc861d092121be2e7869907f609940568b870b620d3c0a28ded165621ba59dc01f0916226a538d1672186453483785c317f6341c0bb4501875e193439d8501075e193439d85cf253e0d3c6f694308d27371434945cf8b9e29c459d8a35041a299a59dc69914e20fec03c8b7f07e529c62e78a71172e2cec2b7c73d0dd215ba5cbc5cf2a4929c61fd83f30b9e1a6403c8a708a0316c472085008b9f173c33885cf19d62c422e7c69907f601e42e783f30c1e2dfe39f8b7e8b9f1a641fd807916220fcc2e7860e972b2fdc1a74b91816601da5c7c2ed1fb911d61d7847510292e361d78815075a073258ed4d916b910567f0841520d5147e28f852916390cb60598045065917ce23d85f2970f23b494f4b83abae2f7a33cc5b11c8219e25bfcc150c991a6600483fa866f1a6419b4b7d9d66092c7a84b7ba29a12bc7f4470b8aaa15642ad8bee849b2dec126870a96f7459c83782552265220e4418f1a96bf23ac46b833696bb01140964b4b83824bca5a1c27304d601e411bc253046d2d06837914305f23fa212dc25504b641aa59eccb3139a14945524a71982a57bca92479d8cc652ac44d40998132323a253c0ff094e1e7219dca71067605ec1788f7694e342541789180874716a41d142e581360b9243ec0b10c191a5e5f18c7c81a7034c9f943618d2e0d8227cc5e909f10a1e0668286854717c4151471384021c4a399c1ff14e1150605680b110f90d9e1b38c648747092c2a0430387460c0a014c73300511dd60ec8774834307ac0d043c387861922596c1ff18e523fe04a88fe9657322c3244b1b95f24b3c5904613838207243094afb855629ec0e192f294930e0c52441a382ca068a569cad313a2149c5664123824a048c012433d85c20cf416f4af7939e0ae44f1492b92562d0a33bc1ed0ced2b9e28d89e0927b029449e4ae5875e29ec40a4ab98bda55d49d74a8d875e2a261538814950b250c58c82c115e529de4a182c116311fbe0a781511d85043e17082df021e4baa151c2a30fdd29d60048355040929b6536846b08da2512536c94308de2c62424c22510910e7e1cf8a88865f0cbc534c8c92499296e15c89788d8b1c1c36249b787e60fec02f930286c30fa426841b38e6a0ee451287cd03660d824d4c2df13330eac189847a92ef0b044bb489fa4a201a444f47e9819e1eb43f447a588e61e922c1c58309c226464c8846f08c630024c8c9b708c226622c1c58308de118c5f84583935211844c841d583aa12c42c141d589a2134c38381d494a30e446d94a2f945e00c401b8f48945f3f1c0198f30925724ac5d549b980a236ac5658db886d30c4c1b481cc8f031e04235846d13711986067845c8b97172c33049ab969626ac15c8bc8944740941789188936b2cf426d8952931b033c470845892cb0204004492d84ca002206fc73d2685037606f80dc925705f40bf8f30924b153c1f382ca83f707ec17c82ed1fed23f60bd817f203123e612e82511da50fd69b59258808301041fa48efa4a20e4246dc26d06924e82465cb9116ba2dca455c2ef082a419a452cb7317720e0c50b489f88b2115c06992e2912b019418a8ba2911f0894136488d911a4d348b2488dab2a3dac2178f6e910308dc1a4823290df51945218c71069d0f061368349078121ae24f914e90bb09b41aa4839907241bc8b382571de12166838916f04ae3bca40bc099199d1b2e331812d0d96041c192436f86220c4c1b7889f02e51f061ea8c6c8f7b0bbc7e344c5a446069c26243ed87da37123c0c9b508de30b2067c0cf11f91b6e22e80cf10d50dde5fb837724c1198e0098d6089f31b6c33184f88c270284309436f82e60dbc19a4759945e285c48e8a2314411d1e36583248e07280428d8b8c89271adc249452b8a5614a44e646ffa4c635aa182c707060918be9309524860b1c3c38b830486ef199c691928c855b0ab416f862f09050ab61bb85e1038618bc15646c58e1e1c5c38d83048cab195417045f3892a168219dd0951f8205ec7a042d585aa2ae2199c5f325450cb60c8872086530cb4199833b06522eca137c26f04090cb61998ba5065a2f4a319c943014a2782199cad116e60ccc5af457b9e12036c7c640df9196037c0708eb681bb3da48a180dd1dd9141e173857a812f025c28345cf982a57ba06bc01b01ae042a2e6c33113a516f68e091c9084a47422cfc925131a24622cbc6212c3d067e0dd88db033d12262448597087a10fc8dd45979f1610ec7c4458793ae029449c44f384e20812247c66d0cea1682244d1a5234211047c04465925631fc496439f89ce2b42102c3fb040a1224247839f27c61192247d5ef2c320ebca7a83d6891308141fd848901e635441e344898c924f8c1fd8465a47e0f5a227d46114ad103621691a888073c0c0a6900887af31d45be43c58e8649e21cfc0b12c690ab608582e0850f0a1c156437987ae50e21b1c06907f10d1e0f09596840b08141a381aa840b0d1c5228347040a296c52a8c3709ca22a43478a4f0b0e292c1f1955f22390d463d683b0868f4fb40904205840a19c43478072867f03243f7433d821e0dda19ac10b05c5) (ReplayFast.packedGroup 6 0x12fa040c2c9158d01c61ff875f0fda133a036c08100da27840a989e300e2244c23881af09be13944ee89db13ae4ff416086d314724d52040c06d13c2054c4f18071122611c415d89d680e3057c03881b513c901c615989d70102054c03885d12af20aee2e689d7035e279c03689e10da621e2038c2b313ae02040a989e3035e279c03689e103c6190447a861900e255e44e742b382a6278c03689e1035e279c39481e31376275c03787d1103224320efc69127fd054e0da89e5016206bc0a994970166390463381b513ca077c4ee868f016201b44f0887109ca342c4ed80f50b621ccc1e88c3b2c7a184a0efc06d09be27820dac06d29ed06be0d7806d13c213a433889e4835f01b44f084e513b5057e0368b7480df0af41a083b880db275c5ca806d13ba13844f295c71226078403789cf09b6276c33889d113ce1b4ca4e87cb0f9e209c41a860b13c6586428685330d9e277a038c5cd13ad01be03689dd09c201b44ee806f09b633ac4ed406f80da27744f2806f02be2744038834913a6583439289d713c60d1c3e687bf285a2754a0a82c70f96209c4f386d3073a241c47489de82bf27943a0806d13ba15fc53092d30d161a344e989d703c20eb443889d1089a50041a1867113ce057c344828513a9057e4e889d302a60cf42f0844913a901c64eb8327068a173453089e480df01bc48989bb00e2275c15d81e100da277426d89db02be278cb0c83c519d614cc2fd89e713be1b4ca2a415f8576244c23780091de101be03689dd2b8e13844f2406d89f2278c43881af13ca054c3a0868f00da0eb40e688d913ce1c9cae3891308ba276423480bd03be275c3928a2513762e2c2e687e680db13e44f181af13ca571c489815308ba27642348617017a156c0ef868f10e6273c57b83a713ae1cd451289bb0afe0c9c1a482b3256e330c97e959313a61f44036806f0b4a178c09a87f5036a31b40af876689f306bc4f2815310e21a3c3a08d0b0aee5864322934f037206f454184f926021af20d7c9d7035e278c0a995ee835f054c22e89d90ec206ba22ec3e32be64f5c22e41af868a078430b87e7035e279c9cc89128fcf185c23087f68ec3054caf7872593c6275c2e882c1057a244c95389ba835f02f40ef84610e49054e0d789e302a62e5c5d089d9075e1c2430a93411226118c0ef80bd13ae1c961a28aa9098f564c3e887650fea54bc07241af82a62e5c5d089d90162188c48989cf035e276c675961913ce14cc4eb84630e4a277c1a288bb056506be2738153972e2e844ec887113ca054cae3861d0c3e23b448988eb1dce04ac369839d08c640520a9c9e313ca054c4ee81af089b136c4ed41af972e571c4898ba113b211a40ef87170afe0c9c1d786150ce2279c300959313ad054e5cb8ba113b227944f187090e2e054c33887e713ce06bc4ef4153898e27945cb95c712262e844ec80bd13c611a40ef87170afe0c9c1d786151746054c4eb8735154e564c07387d10b4a1fd42268aa32989054e05e846903be0c9c30a8071129a1d843af876f0fda11341ea8a7f02663b9c0a94ba3972e2e844ec87170afe0c9cae3891313c64bf44eb4ba187ea2e825cbc9e129ee2e8c4f189e509ca276c0f18b9697472784a7b89e509ca276c43888ec9743189431489dd10e213844f284db0686276a1fac3e307e92e5e1d786150c8219c44f34b95867227421fac70907e92dd65ba89e0970f00241024b7588d611b44f180b1122526be2f589ae969f01d40044b3fa70a00240794b2b8e460732589d3411621008e00b8023025921361d5884c8503178c140478399ae31ba2f3c5e70f0632e2448c43b11212bce8cf91a1094246da56ec70915b92b9e4b29382877b0ef45a74ae58a66121c3f385750e1e3aea241c1cd0626120a08ac1c302290aee15d89ba830707640c14adfa82e18b45ba4ac1809230c23ceccd50f391c8e2fa828c862f073418b8722860f2bcc1838b189513024c9fa49038162240a2e3d3710b8e484a538c30f0ca9026e188809b02e5226655e8af9056e2c822cec59d15e9140629285008ba322644eb42d1a95a17441684a538162294a1c3c38715f1294e1d78aed160e301415b8ab294a30ebc1214a49a5de1762513cbeb08be303a184c3092b9d07ce0f98a4e8f2f16dc3538d090f2d261e5fb947d07dd23e6851909c83eb07d4a1f4899a936278a441d473160d21be5228a491375150e21a85428a3f147c2c6480b8d6e221204dc09b06d62cfc19a47bd944e28ea3ced1731e3a091488146d390161b4a13cc279211d02d602380b48bab175464c4111989632dc08846319586291415e8ace8ba32b7c1c189d68b9f07140e1810b2af5140e47c888282db05b4281450195ce2c4a103c20714a62c62172c17302160b920fdc1fb20f61ef4849449183c2077c4c34115839204540674467885e45521f4cfb1206e05e48e8439fa08610fc79b41f19fae10fc79040f5815a1a641fd82650b9e0e7c23385b103e20fa434786a707e60f8c07a86690dd223645338a510be50fa62d89437172907c61cf81f108ce0e7c2e780ad1a0a314c33683f307d258f45d64467873e173c34c83fb04ca02b41d785d108ce1a3c3538ae50d7a2e32233c5b10d320fec13285cf075e17441cf8c530dbe22643998a88873f173c34c83fb04ce01fc0568c210a0221bc3ce85b10922)) (q (ReplayFast.packedGroup 6 0x72c38d83ad010e09b4a25896509ae26d2043c7290076000c1d6884b0012101462240578006072c1d68c3b1185014e2ef8002807700ec6ce80532a9e315400180570986053466c405780a63a84001405380ae1a7c029405780ae336468b94a51b320bc401b805121ba370202bcd170d1608ec02b8c9d0066370474687850e9200ec6ce800300a2085c1d585b7112a0d34a2589b880af01446e0823b193a1a7c2bb4053807635946ce403b864e1a1a001c0030076015c64e403b80a635c4001803b1b3a053c66c40538a9e00d41458051000600ec6ce82491a2e3a343c3874d1a0100ee00180510516170c2a785a70756014caa78d1700760904a6a40538006014414585c318aa014c04383a31a2d021e001854f037a07146268c9d137a02946bd856d033a01b2029c00318aa021c14580510496153c10b83ab00a61a7c1a6826d189a03d44de408785160144125854f07560364a6380528007000c0518057847631340464003875a0ea400194bd0a9e334c2f34003810e153c00182cb086634ca001c00307560d3c028828b0b86153c10d87870e9a091c6354003814e021c1458051048e085c13582671b0a329468f8003052a015a053c087064e029a02bc44500ae37ea053c051042e0dbc13340878aa602c40e7828b00a20eac04380070c6e5294053856d02f20a5415b8d870a0e360a0bcc3ab075a05e45948331164905e61d583ad06720cac59840a780a20eac1d68d97107a0a5459883391649021e2a980b101b2073c1458051048e153c6c28ca5006a021c2b682c51c25021e652808700a20a541d483ad1be605e47448dcd04f60d643d08b35164e1d741c480a682f337cc65283a9037a07141d68ce1033a05e450889ed0f2627a22a9c7290ddd099e028821709e5073e2a7954f188a073c64d843f01ea365a0e7c051052a154c2a78051042e0eb40e7801d1952099c63180db10f1154e1d483ad0c7d0a2e2a98e2907521c7c02882170c360a2c1d687148c3701441d483ad0c36532438ad4a51b82364c60f8de88c37186c2a746ef8e2a1c3438d8b8c8aa7154c051854f075210f430d8e9f0dde0e620e7c71507521c7c0e7870d0e36553c2b683972842191c5c645539b8201441d483ad294a33146f48d111b260a542a98aae80a7014c01785a70b8629220bfc17f00d920f6028883d1bdd17a632f85e8912b12dca91417f912a406c79c817f208122ae107801529cd226e023946c912b22540be81791f6d22567ca817b23a922460a68eec90f327ec02848739e6e40fc47e806c827b04f480a48719aa20fea435c52514610a7630c829c8fe704641c482fc8f0717ac3d847618d8210e491f90350882480c4d28043029a3c5a360d23f1e6e3ebc21a8fb5134a010c0a68eb88a2f081c058846c850f0a1c16ec517084a0b7420f91e285bb354428b8429083e480a085c1c103720724085831125d60b722e7c6a318a1145e8f98cb1050e10d46a891f8850f0a1c21c8c94850f1d847d7407b847601ea010c021050d0a460268c7683ff07fc148406f83c201ba0d7c517035d12462188890865b08ec19643c1869200221b3c3cb0f050d760db85ce83c7078c248423581621fca117c3cb0ac507f611a859503fa1624534822e86071b041b342bd878209ca0f3c35d060500a60f3802883670af40d9486187562252365c03d1319008e01186ca9087236c13943798b6e0de2197cbe3065d068e06a81a28df716644d4444b86f622aa060c5b10181060e05e815d07fe060c3b887ed100a112c37d8842851b025c14647bd816202b439d866d11bd104603680a5124d026620b80990821074e513846b03a5117e3de846b08be28a23f5c0b10f2a183c9fc87eb188e081a42ac34f111e0d523f9c9650fe63372426c0c90d2d1fde39c8b5e8fd716cc35f83508fcf16cc5df47c584ae39ba3cfc5eb18691e4611c80088ecf00f4aad4761885a47ca394c70d0e51161e2c380a506fe24da394c71f0c9903f60d280fc859b02c405686070e7619b41664727925601b2280c50100d91c967c2817b20111c3e59d870f0e2e17e436246db895621aa35eca1f12ee2462345c2390fd508ee6b8823a8d0f1c341d5871b1ca508ee34586bd0d0e52c47068d1f00a2317c6ce823b15591af634394b129862132345c68700111a269fc80f48d0f0eac911868901aa08e438681bd0e3601140518d6d0d0e15d433194ab113628d2344cd11038a06544304687893a130c4924531895a14c232ac24b0f222eba322c4ed0ccd125e34984968c830bc47b246138092556a2f4c4bd17c911b6498846308da2bf22f0c99f26aa2602288c5110a322a9217dc96507f50b1e17d82c68b9b0e941d08ad48aef00cc27cc2410d0d103664891b5081a3e12143c5a111920a1a25fc6db1a910c1618284d0891317a44f54283803e004c141855c849f093c93d425584aa0272238c5b12ba255bc5418c528477170c10d87870e9a1e1491d85af04763aac9db9210838f16a40e39570803b007415843938f3e1f141c9429191920a4222ec62f069d1136072885509211126842842521190fd605680150036536448243c59fea10947f943b9860212221b7c26b00110cf638b871f18c22b7207ec0fd00d90b1e1b78654857709cc10242b3834e521ca1141b587ea11720d7c15d2675057e1d794971029054e10b805103fa) (q (ReplayFast.packedGroup 6 0x553c0a78e0e847f002c257856102ee1f5c0a787491c1e0b0c4968d768017002c43241cf92ca1d9a016c02d047e0822005c035009200142a68370800b00141c0849d093e128c00583b3090a073a1c0c3810ff61f8c6ba885e87671fec3f18005247e35d47244381800a155c2ac961d08fe03ec1c081ad098621921c0c03516ba002e01a840519d900162ad85570ab212841c0847f08fa001400543818ab615643fd874f0fc61f6c1ec83db0af21eda0e7c0351042073c412400b801615f42e283da82032b943838654806b17f42c683b3006a06b421384c1299a15641c083710aae10f401a81ad084e3844410810108fe1fec40085550d3e13aa21ec4a10b19109e2c683cb087900d62fe858d006a0ece21f83b2806b00d41b883818b1a0f2c21e858d0bfa12a42138380895317ac6e8801f0f5500d62fe858d006a12a4b0e874f0fb617cc42f46558e0a0d622c6c61b0b1a219231fc14d10c516362fe863f10c6217c2c685df0d09163632a87850b1919563a48d7507e20d7a31fc14d0359186e91f88648a1735d42858c82890b195c08084848be7169c1e645618ac24b122f3c4b51cc116f62ad85550e16121c5f442c38ab61564161458da782219a21ec5fd104a10f44324561a4da35d2285c55b0ab2585a283d521159d11ce7838f0308723ad21ebd083087e4232194c1e52bb504e63808138854b12bc250903a852f11ccac8422d87f201a402342118c0e181415740f1a0720fda040c3fd26e101be4b28df107f50106576804101722acc0588b070e6a293c03787d1103207840648081161603c44868b0481e325940f780f110e215c2040ca4f12ca0204334866f11924fb410286a508020d2c11486d90d7208b45c14081a73254e2020caed01722acc0408a53075e089c9af8211052e25949538b0509d22c240a988eb0d1e17dc0204297875e4d7c4b292a7160a13a458485071d4209ca108c08116160ebc9af823514a6089427f80b1160e03244b292a7160a13a45848297069a4894a10821100d90a5e5858401158e1aac2c695d2810325941fd83d7054a08941138217254e259406480b10b6e020414588c90b42141c142903928424a0414b40818b6e0f5c1528225044e02049af8507069d020632f865b0b320f5c152822501621c243168ae9069e2d7c1948e1b0ac24484570808115ad0a964b2826d01920a9411a9417254e16e434b8c4d246e177c32e94211366004c407850b185d0f5e4b282731ae20f5a27fc33115ad0ca6585838b158d0a5e19493e1182628f43e8881909fe2ec414b8c1089ff13a443584fe81df154c01f804501dd15de1d7924d10290b1611382c48857402c793842b200d15b618782188217046409e40038006042a2a9c00314e5025e0018096860b000c18244838006120a04dc00301350b1e00182c68a9f000c56f431780060c5a283c0030f2d135e0018a4686d3000c1b444c7800617ca172c00305c912e600186dc855b000c15642bd80060af21bcc00306f10cd60018334892b000c684405d80060172248c003160511ee00188c488e3000c3b44445800633f2219c0030dcd0abe00182ae8833000c627440180062a0a032c00300c9003e001800e87bb000c24a43ad800611ea144c00305110eae00183dc8753000c4874259800609621c3c00324d508a60018228839b000c0e64173800605ca1acd435090e56c21a6cc4d04e50bd617482f71fe5035e0018401003e035a01dcfbd1fca3fbc75f803b0f890b9e1c1813c8597043c98542c5abfe1a5a15bc00318c104be01f812e854701a49719646852b07941608617017a131c553428d99be0e1a145c8c926bd01ee03d800884f71cec16692788423149c10842678d1e50d2125c25304e109260018470848f2cbc59442458c920e42107c0030e41011e11c80091d8e011c107824104724dec21f879c8483011c763823904820974122876321cd09060238ec70472090412387631dbd090676382390ec63c52107c20f008e3b1c11c8241048e48a47584241841e3b1c11c92291d71083e0238ec7047248a496840479d8e08e4107804724523dca023c20f008e08e4763876321824dec21f9172841f011c11c8ec70496083c9148f50841f011c11c8ec70ec64304125843f26f64322023c2391d8e3bd43b18eef041e011c5be8241087e3bda120cec704724dea107c239041e3b1a11dd3a124c24c5a10dc2ed24d1072e2de88f91f520be40e591e523b2407c21481cf23c1072e0e581cf205a109481b41cf820e152a0e5c49123ea108c9024139800604e433d413d827a406c80a81cb08723ca20e5d015039e404c0e59011038a184a0e7c13d083e406a0e5c13d203610c480a41c592ca000c09e901b202a03cca828e0b083e10c480990111be238bc25c413d827a3f841d780d5202a0714809841b20224fe43f580b30f5e516cb0f8516838b04f42f580bf202210bc3d89016827b000c7f083af1e52405409e8433086e404480b86bf0fce308420c41bd92ca0fc407a4179809a4f12053c0030519023617982e705ea3efa043c93d00d9015e4d186011341014e2e1865480a3459c2e09156807716b42d49172803b000c1518b2a8007000c029803b00a2085c38f870d075a021c00e864d04da25944d880571699007601d8051042e0eb400e40878e1a280a001c72900a600ec0018051042e) (ReplayFast.packedGroup 6 0x28d20e8c0ad0ffa07441fc88d9262e011a15fc095001208141aa80cf006a02b49ae88d304890ade04a8035001208141aa80ad0cd219bc33886a506964d741ca81cb119257d451a40cf812a002410280950b621b7c1a583551a06002c30640c1a7da025604a86e90dd603046b880ce8183025401a80c1057e0b1415b923f032201142a980f5067d0ade16282c301820afc04a86eb006a4d7419082b7060254e4166857712de3f7c89582f920d10ade36a86df00162d0c34882b686430b1406082bf27a6025401a935d064216c4191800b059a19f2191c5b10dd61b7c2bb86890ce225bc0d086fb0c190b1606080950dd61ba401a82c48587030404a86eb0dd200d416182c583920cb441742c381820afc04a86eb0dd200d40569335249a0b0c4678191008a154a060c0950dd61ba490e80c1058a1c5c9268035012a1ba437581a5243a0b1406086590e2e16c436a86df06460cfc33e8c8704d60efc11b433f8dd20b3433884c30aee0c044d78cae86471c5c36f86a506f203d2162d35d058a0c86334957e858b025436a86df039a0eb437586e9034a03049e98c8d244216c401a80ad26ba16842e4826b04da51f41a794bb0ce22e6c51a40c1812a1bac3749221034a16c401a80ad0bda0b1432f9223020e1ccc06086950522172407a8322858b02542f686eb0daa1b7c01a80ad287a2ae414782c5039a233c33142c58bda16c438b8659058a1cca161c5b1105e22bc92642bf812a16c436a86df006a02b4a2386b10bda2d7ca1e865f0e66089c19b8e2a855f2f8426f84e917b5079e894907505e23fc2002c00503cd09be002877c847f00143bf41ed800a1d420e5c6e30db2073204ac1cb0ce24d743aa935d012a072c3389527060207b401a823f128609bc1c8829515f909be9ae896f16220c041f194d10d260d3c56c943d2a6a447a11fc1cb0ce24d7418081ed16224d84274943b29ae2c5a0f6c095039619c401a935d106607b42748a7683db072c3388095006a20cc9ae951a812b025432541cb8396025401a935d2a7202b420088d91469072e9ae953901d71ce46038a34815f0ebc2af4095815e0252063c36f04dd02be01a80ad0c52189424788d326ba54e204ac0af189a02549ae82730396025413980af007a00d41d780ea815f02541d7935d015e09cc063855f03971c2438b85b70d520fc444a81ad89a22c42063c98b035902be04a80af018e3a840d640c78b7235c41d787110e121c5c01a80ad0bca358c5a382150bbe092c1388011002a539c19083870c4e1fdc06340af8b7235c438887090e2e00d40568545119e17946b18a2b246e092c1388011002a539c1c34095839600d40f686750f7a02541d780ae83db072c04a83af0abe4d7401a8245039602541d78997002655142e941cb812a1c2438b853d08f6035a0d6c53d0e2e1c2423d8a5081af0ebc5e84095875e1c2438b80950a7a354423d8562812b1c4438b8035015a4d742f28c4d012a189c4678b0d069e206c112803d2a321d1c946862e812b2b740c9818f189a00d404a826d035a0afa04ac6490bca2b740c98709006a035c9ae8265007a02541a78671006a0ebc01e8767132e158a04ac3af0e2e02b43a38095072245a48ad842922c906b61368bfd075621820d0c41508962e3c7de4143828645a423391708287050c8a6843522a1050e2188b6082134fbc94a40fb9fc63f9c2128ff081d7158caad8b00819f16d441181a4818f2d9c96e40afa6ba02ae1c8916922ca11047b740a999ba16cc07a409180ca09b2031c2a7282e1e2201acb3f019e00d405780eb018e070c05580630122233405489a5247e16dc4cb84b7034219c427886eb0dc61c3c58940cf815e03ac1fd4035815e03240e180ab016200d40318091119a08d419f94c924ae162ca1e8395020e264c91b85452072158c0e586ae815f07ac4b280f681234d742cd80d52546066c7b088b1116651ec453406383d62b9a01ac1eb15ce4d7428b402b81620ebc3188a950d5d00962728a54801b3ebc31b8fb080171d2c005873f0d4a0eb42d880b1015a19a445c82ae80171cfc35283ad0e3100160058005006a31346a240058056003400284af029a009462488dd18ad00ae006800b0d0a553c0a787308017003400284af0016217a012cc4d00690016002835f10ca00341f8863e801b06b430d8035001a06b402284bb00c602440578035008a12ec32e92f5005602b40848c87004902be01a84bb0cba4bd400280950756133425a8e6108463952048c1ed2645018e01a84bb0212018c04881911d79018e01a84bb0cba4bd401580ad021239e40228005011e033c01285bd00c612ac2f34091806a12ec32e92f50056011407d8091031a02ba07dc0350976197497a80050aaa05cc26684b51cc212ac582402b82120114991802b031a06443dc88cd028605ca006c1ad058608fc01a80450ab6155c2ac8e97094235b40bb88f30fae1f843fc847f08fa121400680fb0b0a37ac93a92770812323437f93311ced0b0e11f8d711a8908fe11f8d710d0908fe1b884a10017237443340058ab20014005823f0a161d243eb838118f23a5c16183bb0bba33fc11c8257264e34ea1c0c23f0a161d243eb800b006a217c43182c3077606b425581090a962092161c23f001612bc0a68561190508fe11f800506e252ec0d6423f801612bc2b0823f1a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x70c0cf41a384e605fa070c36d051d02fe8048fdf017e0384218900e81c3106c21790070f06402a05fd003201202fc76080e1201e10d44c5900a81c302fc760896507e2010c804900d0c7616cc1e983af01c21afc16687e681c34014804900708ae111c23695ef15fd02fe05f900f201210d421c900b1aa23c9a05fd00d0b664024070806b0c7602fc79380f3084225143cf9006817f402405f9007083a3544805417f82fe0024079817f001202c422183af1d9e2b0434c417fa7c60ebc94f8a7482f308443fe416f8d4a072c334866f1191058e11c80091752011a0a0c743016202b42298648827f0c0405880ad027e05042cc83270e39050605880ad078504fe19388f6826307ac9e880d50f72069409281a2825f16242c58342821f08d49af40f183fa011a077c12b03d603ba02dc52315350166a53805b00b103b61cd865d157d035e1fb85b701e1031e04f84ad1fc5031605880ad11da191a05bc1ed0f91029e1e28ffe81371124841405d834a05fa02cc05900b9025e333827c803b25dca784003800619bc2dc8965012d000e010809b0cbe1ae43ad884d05c6007c9de82df000607bc00e8131012e03b459f401d8136197c35c82df251a007400181ef0042009405888ab0692029a04dc09b181202be62680f2814f49845e482af063a0c2450984e91081026e4b2809b0e72025a04dc01d00421bc44b2887101e5025e90d885c803b000c010865f04021b7c36a8235021e0c4c2638b3f01da0fe2001c0210162197c04b80030dbe1b5411a80c7055a266443e40038cbe00840018683066a0c4435c817306d603dc46880088007070c00180250042197c00e810f25d60c3c646809b014e19c41a48ee7008e21bc09e40a7a51a032c06281c3015e30ba04dc65f0386008400e92eb05c6005401281c90831007606580c50392000c32f80970042009448080a705121c8c24a834f0cfa0c4c05b801d0dc24dc428b85011125000e32f8003012f21340648a708007197c001809b21220d3c17280970e721a9400e409b8006035c024831104020a24620809a81af000c1888097062600940bc80b10136007439c80d6800700840018025025e012420c41318ce20ddc51a412f804a008432f810f061e05e405880d70ce20f041a48ee7008e26cc0e28a4b25d652b206bc0210cbe19f444a84bd01fa49842b98bc6818f08043d680cb058d02de39e8b48815f197c33e86e1096604c2010c0610ce219d432f86ed0dc61bac36c8201015e528c17084c506ca006c010828b046e0d3c06340af81ae02bc10280610ce20d52057c02501ae018433886750cbe1bb437186d904024f640578c4d03a204bc058828b03961eb41d79433049602dc5d684b70263498458940af81ae1bac05780f3004102be012839700c219c437686e30dd60ee40578368825f0c4c18d826881af018433886750dda1bac1008965004a074401084c52b120d9416b812f02621a54189869b028204fc5d38c2b01ad04fe1588aa125b904c6375896503a21bb401080af039504be37680610dd62594010958906ca131433a865f006a199418d81ca81af103c24d40b9a046409c2208f2a80c31bb4375822900c20ebc05c896503a2157a05cc22907f5018632f80610cfa16e40e580b905760c4c1a740b98012072c32f80610cfa16e406b83130171035e4b281d1004a04bc32f80610dda4fbc17082b3003e0c04773834f027d018611486ed0dc61bac36c865f040219bc09883bf0396100491194a305c2069c15988d706ca005400f801b0bf208540308bed168501861df806108e2035a098c22907f6197c0b186ed0dd61b8c33782010db208a446f88c903fe04c4aa681f312ca0f040e894a302de4d8c42b42298cbe1bb437186eb0db20f2c2db802104522f9c170422992ca4d0c058865f0cfa08041df88c903fe49841108205061e090403942218cfa1a441a485a283ff044c94684970b8e12620f9c65f06ca28b400f81fe827f105c21540d784c207ca010c65f00420b7c06b81cb0dc61b64241831b018f177c06340d78dda07442db865f00420b8c10087ad1112007c6af80d681432b2c79940218042197c2db820118f5008601080150142265a055c7252361028605081cb0cbe058c3768021022604c416b801f0b6e074401282010ce233ac055813f0d8a0f8c18140ab8b961a742c9841708ae0e44280920523e210b47d640a18cbe008400f85b703a208041d780aa8043197c17085b70dc6197c10088df004a07441b285b70142197c332802102c61bb437186d90402205405583bf18364fbc44a813119d629b411440ab8f5a55145e840a183a21b8c36c865f0402094c18d85a10396124406b402186ca16dc0e8865f02c61bb437186d904020084129831b0b42072c1108491075e1eb405081bb0aea02aa010c65f0db21b8c2db80210026058c37680250402237c40a899719d612dc5368131045314048b24021866e00820e8c02501650306129823281730c6c1354095816202b445c4035852602e44644025812a002410283550e72033c15b929d0cd219c41a5935d004a50f416b86670f1649840238072804b0adc04a8035001208141aa80cf015a1ff49f1867101824d740e8914322ce3bc483795d704ae00920e8c095001208141aa8739019e00d4056866f0ce21a941a5935d057e073411481d107da) (ReplayFast.packedGroup 6 0x114079803f009605fc139801710aa009e9e18815075e13a4af78c3c802f00fc0bf804b04e6068c092849d075e01340228027002e1a7c1a4814902f220546758062829305fc136821704e60c9c03686d3073a05240bf8273211e3d0421f80f5213105260bf823907ce15ec78491c3127224d44a4814911c618f42df816883a3018c40a41a3834607440bf804b007e075440d93c283ab139c0d181d102fe012c01f881b1169068e0d1812b03a20754b06845100c507561d7929f102907460bf804b007e01144d98041025607ac01288f1057a19ea0d1c03f0096068a08ac0250e0100ce3128b22806316242ca868d0b4500061b381c51d5a000434f8233022a0fc4517803103aa00cc7998f371e5a3ce436484c903a1075600081e303fe08c40ea84c90b4a074631a85c11aaa0f7a018c2331d5a0d9c0e283f1145e045434f80370062078c0ff823103aa1b2426484a30c6a14ea08ac367038a3ab451781d10d7e16cc013896507e205040568115072108ce1b381c5004e15320e8c367038a4a7c30e81d1016202b401385b70ffd08c67a780311f9907fe7e480311e95078e7e580311e9907567a280311f89074630f929e838b335c7a180311f8506b62f584d882a712744cb40a9823201b2031c04114da0104a888a85035a054c0e28041015220cc0f18a8515ea018c58d84e52bb2137c577868f03a2517c4a08af083a30f541f18aeb017a185c1188b5682a7071402080a91066078c542815315ea018c58d84e52bb2545c0bf83af03a229fc95c826707aa2bac57880bd0c2e4b620e8cbe303920aac926822709ad054e02095110716054a0e2c0411272544454281ad80c6447458d40a9808202a40a9c063163502a634f86c70e8a010407080a881df57a41c840e1808205fc1d7834f08ea08944d6869b019a0a9c0e685f501c102a634f8a85055e137449f82c1161d018e020806327ba57642728a8480c709ec1d780ef054e0c9c02080a903a201045429417072254441d782ab039200945f1817f00c6177ca2583d102a6581c269415380da2074a8b40ef82fe0ebc1128227069e1a940a9404182fe0ebc54a80ef008205fc1d78c05044e4d7c5f18965035a22f413941ad892a23aa020c04102fe0ebc54a80ef869e25940798ecf075e05fc9af889b04e50106020817f075e3014113935f17c6135c4b2817f01de0d345a940ef92ca07ac0dc817f019209cc13f86d31ae207fc0e24041819203bc149804102fe0ebc08789651d9e4a9c28f806d023602c42a8904109ca03e20b8c15b283d03fe0a68ff0810b52e425e84c3010a069407f8b55035a095c11c806d00ba0b1c1f8843503a902164b28613297212f425b8085035a010c06a8a6501661924184817128b62bfc58c947b162903fea5c808501fe12f40d68a670466259447b8390846752e42618233027903fea5c84c301fd07568ea91d3212a47348e393591f2103fe1f88085035a52e44b282e501fe192412281d50b050b9609e8965010a06b432489910467053c8cc40858bbe010c06a94b907e208cc17281ad2c5a0f3c175830901090b965ff823385ca04f406a804329720fc41e782eb289a25940d682ff046629740048051228e4524835913f047229e217fc1ad0c92035402194b907e20f3c175944d12ca26ac67b805085d7300c3e9848b0cc10b9626194b885c305fc02841ad85c2002c0d642e3834a1c9a0d6d4b9096e0fc41708141184206b216ec62105b90b864b2814107e2092c1c881fd016601b4163c98b058d0b769f4888b0cc21f9c2f584bf198e123462c41158552116432e865f02290936012867a844704f46c082f705d641e207fd1990d42473a028c22f1fd2088c0049167049a08bc7f4823900a2430c16e906f04da00dc1f8915701fe4494178883b13960b7e3c287492a5503fe07f824d0b6e014416e822f1fd241bc01b90c322ce50dc030869f1682437216ec0ff1d420932028c24d0bbe08bc7f4906f044608bc7f480370472459c12683f104ca014489986a105ee537a030c65f00c219fa07fc0ff045e3fa4111c14d1de103fe1178fe9049a08e44b283f1015a03fc132814f226503fe12684b722c6455c264822f1fd203fc25e9165093a459c2db90c310062b2c111865f0fca1d2417f874f1052120423f857d09da13bc423915b0d3e332404c835d1486528c01092ea849b0fec1178fe9229a00e45bd91670b4e09342dc8c0922660b143da90c2849b08bc126906f229a2dec1fd892d008e0f9a117cd71247e0b5c117906f07ce453216bc239001220e2117c2d7229a12ac250916522c608bc16b914d0942458c2558b6b22c90b5e24e804d132d08be548822e849b09347f4913320de02748a6429b847e1e9c14d42cd8fde100a163d23f12550b165f993fb0be50b0e55a923f01e90afe3f4832f04750ade052806c850732141418712856704ac66d80be85633b9c09580be855b11b42cb8a6c851f1b4466d82c11df50a2e01a924c85130b74821416782ce0e12080c533020109a677d812b0279095e0bf80fc84a710e4360424b8d7e3b8422b405b8a22016c54f40578f02015c30084128483116c5528529151508ce3a1925c84530094095421586022862108c6df062d08062b4835483ff053c46341fd804a183a0a0c5b10ade05042b7860e83e74c5c265823a838711bc230891a833f)) (q (ReplayFast.packedGroup 6 0x1d603a90ea8033004400c822b11a9035e2c585990bd60aa200ec6bd003a204a06ac94f166e0ad44be40c9802e4fc205bc00301e9019e31b80b480070bec05880030c1248fc4b280f30fd60b32001c96507f6177c05886bf07f202dc37480df0dd60cf41d886eb0162111403386e9067a043c0f986d5080208d40018373004a48fc13f834f05a249844c3813d28ba0c740fd823308bd02de0588248812718644224091933e247428a899c80f7024403d815681232c1c0498ceb00f62c3c06a8b21159e571c0488945116e2bd2048c09100f632fa048c06d01222c7ca41809381262c62048d51500f701ec05a809100a101ee03d945b15ea01ec9ae8b21160e30e403d935d16421cac0f080b5076e1f2c41380b709ce2c7c3a0922d0d9e2c5205bc07b26ba14a4590407b816a01b40eb80b716422bd42ce90eb0fa21ddc0648adb066201ec58c80d7160e139c58f874126822514296806d056e062206bc07b1632036c06b407b8a4e01ea06dc0b521d61f443e382770a3a346c2169374819302dc590806d016a2bd487587d10f8e051406d8b1f01c2099c06440e1816e16741ce826881b702dc590806d15ea13a41a284e716322c1c08092610f4a2c5206bc101162903269308297162902de56780b71632551c05b86712a4d02de675812b0e7a01b408c9341016a251405982b71e4502d61d78093163202dc0648acf016a2bd406b8b0f0d36036c14a80ef0e7a073407086b9102a0e5c623826881df2b3c05b8af501b60a5403680d7161e032458f8b21073a1de413493fd1629036e06b8b0f016e2bd456780c9163e0094590945907161f2c41384e7160e4ff458a85190d9d035e06480d589c22c7a05ac0931632035405a881481ab032458f80b702fe2124a8a40c981262c640bf80b7017b0d2453040b781262c6405e935d01922bd405b8acf052a19c413440b7869e02da064caf506f6024c58c80bd26ba01b439e80b7064e0ebc0ed8acf072e1ae40e680c90a1a14fc29a8b07162a047c53187710ee620143e583b518461bcc58f81af043d03260498b19016e299c1a740bd959e2bd405e8b21016e024c58c834f01922514a4088b700d902f657a8b2101262c6405e8537162a1ab428695d3159d02f605e8945019302dc0498b192b8e0d3a05ec06d15b602dc09a850d16420c9c57a872b0c7a1f343b78acf0316036c0ac40b795b604d40498b1915ea0cc4064806d074a03544a280d7016e2c3c2708b1f0ce2500415b80b30b3a3dfa05bc1db19d604040da8b21162a2bfc31e815d017a02da06bcaf515b60cc4064806d160e046c05f8017264604a40818b0709ce32fc5cd8b1e81ab024c58c80b5819205fc0f7896501e603dc04780b504e503260498b1901aa2c7ca4180c881ab024c58c84e728b62c1a064cc0d197d024e5678af5067201ec049852500d9024e0128523164101eea80807b0aca216c048ca6d12ca0fe41f1851680f72b3c2728b070aca549c1d7807b0ce22fd45908517223901ee2b2881501de20c414a838b004a2c8202dc07b004a01ec048824100b6024c44b8aa509d232f452c84871afa0d8409786ba812702442918a54812314346b3807b8192024c59e850d00f6273428c8091138d01ee06480930a5e146c03d8a9e8193024c29589c30a5e2a3a03dc093167a143403d809194ce024203dc093167a143429784ed00f613845338a588127024c52a873d268903161a28182812313b404884e114b1024e2b28525196a19c43ab4091938a04044e3407b953e040454c40758b1e4dd2011c23901e1003e571825d04a23b5a005c07505c235c4011819501aa06340c8800f00f6003c0058d7103222ff41d5400f801e01d40ca8191032e008c9e880d5031a24b412c822f004a546416186491029002e0078075032a06440cb802327a203540c6834f0122002c12c409180460d3c00780750122002e005808f01260baa048c0231ae2065406a818d032201ee0488122801f06540c88197004606340988b4f001d01d601180c9004601d40c88195032e4f4414889b680eb06540c8819700464f4420580d5031a01d403d82ad04b101ee0c88197032a008c9e8807a80171cfc00580c480eb04c403a800f801e0fe2064c195032e0644429813080f70a441fd4023832201ec00482e5008a009447886a52956154c643834b0a8e008c440829f03d2035a03dc2e5058e102c0cb8191008a52ac2a98663025a35c4351802511e201ec344923f07e64ad44ad814280f7065406a818d032201ec06482bc85cb0114a5582e485d715dc02842e588161172163c0b116390b162e183a2855f04ac368813d127224cc14ac38900d906ce1a081b282e30e0c0b8412f8b2204ba04bc4b3012d060e2308294803f118c0c140138026007a0e2c367038901665a78058854f008440f427f8b6e225213dc1750b0d08ce08b833a836707840d941838a36060a118c2b7128d0816300852919e6568a0ffc3f10409078e44f8046803f007c049855c83ab0e640128396834705cc1f3417992ca02ca0b9c4af017d05a62d382c4824f1b6c8b584a122a104163078017004a049c012817f102a05a411280b30f2a1a0400f810525e639942bb9333102e04ac0bf8169044a48fc3748671069e08520b4c3af002e22b40838afa82930aac18a817280c72f5c1608c1c809b0b045e54017807e) (q (ReplayFast.packedGroup 6 0xe5c1ce86b90e7251740eb854f0546011a09ac14f12ca04d41fd40e38056259407141d7829e145c01541bd829e00ac058852508bd016e02d802b0162295c23580b1029e2cfc52b80a314fa272439a8a32829f4e640a783c6835f18d4129414fab8e2594408867a824712441a840e3aa0a382c1d4851681c325945c3804104e5034654e80e101a10356b1f85b100be183200ec01d12a6035408f82e681b703bc0918085027a06f40a7908101c6423c35085a700720f343ec874d20d6096c06d9092829f04f40de8085035e053c8cb41af827a03bc12a84af035d06f60778085004e471484c84af11ba45220d7c8dd2255048e09183fa82d7045c52b41239e16048c0018f1082530bc409e41239e1610d421c8f0d1aa23ada001c003035d01d60ed827700ea0e342168d1a81b325941fc40c7a34a031c89640afa44a02d202ac4ff174a0cac5b9402b8056048c013816b025201064b280ae805706f42d68b3f0406048c013816b12ca02c406c81d703c60144020958100ce093c02a91ef0eda4e840b3802a83c7080c4b2805104da05fa0decb3f0246009c0de903703af0bec2618123001604aa0dec123004e25940a68f18824706f40a88122837b05ac02880032ac1048e4b28003024605ae058807a81df473c0b58117037a475c07791c3085e106c8e991cb0bd630620dec5fb022e06b20d7c05f01dd05ae8e781af02d6012400191d7086a26948e9416b835e473c0588f9304a605ac21b91d708aa1ba48e941af8006470c8e7843123ad06b6184807a83230f040d340778b6e0a9a006c117021e0f2c006860f135e1ba403b400d801a01ea0c6cb4707f5045e02f8648821f3e642ef8f491f5e3e640c68f31022e041408780271f0a1a8417b810d1f425124170410f9f62043c7d7418da47e3e620c5c05f0c1d045e08b85df145d042e052810a82e3076c1bf83b681e70e9c14d405f80be03cc0b8405f80be1884445864d0e761f9c1f94171804e1d2c2d886790c0a30d4028405f82e2009c0c58c67031a4c5c02f83ee831b05c40c593e916fe19e20c5d3db02e2009c3108c15262e017e02f84f282e305041f181710c0e181461a81898a2e01420b8c027115219e2077c60f028205c4077867119ed05c60a085b3004e0e441e98ea10496010c13981fe811b088c04680bf05f20bbc83b4167842640d20acc9f9048d055e3168a948297002c10e414582ce1b4a09fc33915f104de448813c826b12f42a8400f801e51c2098c0ff1ded043e0878050801b0034028412f8f0e1d3442383f1234d04b691f80d2825350940284123ab020142082c0d31c020b5a069c05102fe04a4082826302464794013919d1af6034a082c10500a205fc09191e5004e09cc8ce91e3025225943508b67044a4f0a082c12f00a205fc09191e5004e09cc09683af253e25946148104825f048c8f280270b0104b609191e5004e467409f80250246183c8f240f581ea5442094c05102fe048c8f2802707d5048e2fd805123c6043e32480668217118c9ef4103820610e421b91ba82073e2c21a8f8881ef02ec15c882c81ab035459a8a5b01aa2ef207ac0b100821aba068c0d12119038617b82e91ffd037e1eb8f3e81bb046c08e8a0481af00942a440d39e26052c80f40c78c7202d205bc15b0672076c1c4813505920c2c1da86f30dea1f0c0b84027816e16cc06380251c82034c05880ad012a57bc94f861101ba009c028851701ae0f8c58840dd816e03742d980d30c46031c01280df01620d3c43a8225037607240668a7b251e0b0c3d78b2d26390376b0680d2818f02dc07a85df01a616cc06f80c704da01e403f8ce7073a01b405880ad010a0a342d5876a818f03d416180d3016202cc05680df04ca03dc07080c70da60374036893301162522070c0d301be03dcaf78265016e03d4161938b0fce02c405985b3015a339c72081030216043c1fc80e12741043e1ce82e282170f4432884b1057e0fe2081c0f5016e16cc30880d301ee4a7ca7240f7816e03d406985b31b4103d6069873b253219341d7805101e7050428b40d38282000c06981d100a103c69b89379072d034e05b80030bbe1afc2d980ad0282037c1c8860f18ba3b84244824b01a649440de821104d903be1c883e30495037e0a080df05c1039e281885881bf037c07780e7016e000c23286211842009494f87e72c92227c37c835281bf037c004822c81df07f4073c0b70b66000c07381ad01de0e440f1885081df039c0778c2108660e72073c003016e16cc0568a6d01de039c0de8043296e0b7428b40ef8c42145a073c003016629b4073817f0c9a011c39d841128363da2073c36301bf037c05b93dd0fce0386928851681bf000c05b86bf11dd022e1c7810a80a704ac36880be800b1cd416080050662014c3e795dd026e07941d080bb047e0d6c045405381761cd4160846f24621e9c41a8809053a2fe432185ff00a5022e00280df0eca20fc04540df88de0544404408b8742079405d8137000a0ce406f81ed01160b04955829d08de1cd45128bf90c8617fc14085c310561e6a06fc735058211bc3af87c9106e497caee8bf90c1602941c98c42800b11bc05d8735144a18640f282c1154e564c95b832901ce2d943e687c90bfe1efc955829d0b86014c2ec9415105200143cc40c789720e7204fc09f018e454206dc63b0bb5) (ReplayFast.packedGroup 6 0x4aac3e887650f9a1eec73380bb270e2024427817b058a0bf2038c6710cd219bc04a807b160a00a428680351566091c01281d70a1e2f042b584cf18da0ff41ea8059101500a633886690cde00d404a888300f62acc123802900e202040e98b05149a0b5a040c071005219c4334866f006a0254441807b1566091c0a181d71782076405d8469029203943ba875f02b605743f68bb9179a133c29a8080829319c40a181d7014a01c20a1c071005219c4334866f006a0254441807b1566091c01281db26ce1f443e487772556050c0f593ab04ea04ac13b813d030a4c3c01081552bf206f20a1c0710cd219bc04a807b0e6a228c0874071805219c4334866f006a0254441807b048e00940f48a1714420ae40f28735076e242c3e887f5085a133a014c6710cd219bc04a807b048e043c012802903d2285c5108339030500a61bd86710cd219bc01a8095110601ec55982470106043c012838911ca229447381d7178211a40388029160901c60eb8299179a01c40854029805226520a0c6690cde00aa087c671158d010633880250d721adc0208a01047e2db45b9938b00f60aa439a810f0fa21ddc381837f02b6524a020c0250ce21ae436c804102821b5438893db03590106095804082830df41c48a0e821f28040b88b6c80bf0d240ef402b80be00aa03ac51b00e9042e0ec810a81db16dc0d840cf819e4a72071c1a510e5018e03181ec81ab0b0c0bf408f95664e545e040838282062c012808300be083402f89af05f5020e06a818b004a020c047805f004e17ec1e58003016651240878051041a092c11882b7016a07cc111806d0c2e077429285bb0d4246c206ac5df0316020c02f80270dd2534c4d782148107020c338818a811f062c041817f004e009437586e9016603f418c84bb226e0354280408380be020c127808300be1394177408380a2000c02f860f004a02cc106888c80cb0a3419c832b01c501266ac80491fdd01663478a7f04aa070428480ec80af13f40fc404981060142020ccdb114a04f200ec01d0d5d008e1768ff2801f045c007817f001e097402080b300461c24383800f031e064c1a78149044a07540e4954905c90106011800f0e820742011c00f0166066c99f81d0801f003c059819b004e050a007d39d001e045c0598193033615c4028800b07e2016410382d50569003e202800f0166064c024820f17fa008ca41834e8047003c05981930092083c5fe826904da009c1fc93a100a24ccc122400f822e003c0208023052e0142011c0b3031e064c0238065008e01241488269041e023c18a802280833224059400f8166066c6b38117016601240a98025004e014414b8057001d00ae0208c26803b00ac00e42ff805650aa0e8c02b03a1014e0158052855f00ac15740918056024217dc02b17210bbe0158a8482bf00ac0af4231805608c2019c04100650bae0158b1a85cf00ac30941c38056070a147c02b051d015e0158056833f01040cf42e580562a320b7c04102dd0b8e0158cf685c300ac2bb424580560912043c02b010d0b7601588868133010404c42d78056178213dc02b04f50b5601583f4859b00ac22642c980820c12163c02b07790b0e0158474857f00ac5c642bd805629b215cc02b0eb10ad602086ca855b00ac16a42a98056232a151c02b0c650a7e020848e841f00ac107429d8056167a14dc02b125d0a5e0158850852300ac3d7428d80562582140c02b2ab509de01586d084d300aca3a425d8056205212dc04111c10596020816484b300aca6c425580822362128c04111ad093e01595d884930104290424780821eb2120c0410d6902ce01580b2847f00ac4b3423b805625c211ac02b12c508ce0158968845f00ac4b6422d80562442115c02b1265088e0158942843f00ac49c421d805625e2109c02b12ad08460158914840300ac4a541ff8056257a0fec02b12a107d6015895883e700ac49d41ef805625fa0f6c02b134d07ae015898e83d300ac48e41e3805625d20ebc02b130106f6015897a82af00ac4cd414f8056262209bc02b123d04d60158954824700ac4ae40f98056245a071c02b12e50386015891881b300ac49140cb80562482058c02b130502b6015891a80df00ac4b5405b80562612020c0ad0057053c01581eb01c500ae07081d7037a053c013802b0162010403786750b6e28fc09a839d01f2150c8ea40418082016c06c815701962cfc544813701c231340de814f004e02c432d866d0cbe2f3c51f813501f204f484c918523aa0bc4569406f83ae010459f959900de0d4206cc0d9069e038206cc04112ca2cfc1fc83e52b32048a020c0b1029e00ac5b780e112ca016c06c845f064e01041a481f502da1cb445f87cd0f761fcc17d8203096e223c11d826c80832594a828b3f01b2010498b93a107f601242db872f006a30c2020c96500b601041364123824603820dec1bd12ca2cfc051802b09d2137c1fc83e503c607a40f685670e6e11ac0a7890283db00ac058846b17b107a60de81d701c200ac058846b0a822904091c3430d4a1a9c339866b0245078e4b295ec837b053c058802b08be2cfc0518b6f02da06f439b41d7967e101417d413796660bea02dc0e106aa016c4b2950501c20d2c44e817f167e08740eb81e30da604da0f1c0e10e72234c10083b12c3e1adc27d88fe80b703841a58b3f00b6)))) (q (q (ReplayFast.packedGroup 6 0x455401a90750b5e00b47f88dd30fbe1e3c83a85af005e01acad28208805b00b42b18045050100b68aa803520ea16bc7ba82430abe00c40bb87df0f1e13f48a4821b005a194c89490c9181644ea01acd7101fd00c62508a9122d900ae0b9801e80530044369401f803e020c08b80c701a5007e2ef8003003e00a401882e7005500c6041840d086a107c6a891aa8057020c4c58102805300a48d4842d001a354421491b0805346cc2d29087020a010c04185b7134a46c491f80bf005600d4018869f00521b1c2eb80ed054e46bc2ea84a6806b5724173800c806304bc8d94029817e16dc843869f0052175417c803080531a7c25680370b6e46cc41d8d530f1a45dc0148031854e0212015c1751be202aa014c80d095a05f417c84a71aa613a48d791770a6212dc322401f810646d489d8117015d000e781801f1dfe000c783841f08e60b9c780401f803e020c783401f88623c0a00ec0b9095608f48204015822e01ea008c055002200a400f86d9002a05fc12b8479013d0056337801f04821ae436c802b00aa00540a08011005219c4012826d044e0074029903901f9007e00f802b002a19c4018803504e609b4421834908024e3453f8a34806b00c4008802b01061ce43788021003e015400a80290ce205fc01a8083069621a403980e7008e01a4256803a806b00ac00a86710f4604840394031802200ac04187390de200540b782ba803f0044b1840158cde48dc00880290ce20054027804b00621a3c00f40318062012c02780110052072c1d7809e8063012c0278015002200a439c808300821bc2015c011005619a43378095006a00a43388025025600c4029c25d013d00c633894b8805719c4a5c802b08020094338812b00610106359826080630044014867104aa124c130402b802200a433486710f4600ac0bf94b9024e4bd404f402b804a02cc0a086690cde19c42d186910062020c0088029004a1ce403f812b005615d40dd8997013e215c1478a81017e0a2c163402b8ce203aa00fcc8104c10046334866f0056004437486ed005219c4012812b027a0c243d940118cd219bc0208095048e00a433880250022007c0b684e5045e03745cf8b8500a629ac0d98b7880a708bc1108b791576060a00fc0110cd219bc0208095048e1c5c0128053003e03e450389ff011e060a00fc02909b619a43378041012a004401a86af0a6a1c5c3768671004a046c02c801f055d01663378669048e2b1200fc10b003e1d7c5c98b9d0fda1f0455f40538a6a004433786690082091c338802519b62ddc5b889fd003e08d2008c6690cde010404a8035048e185438b8029004a0b7402c83890706004429a84db00a607f402d81ef016208741d3815d07fe030c04b84d50266053c230877a80a700a408f83890cde19a402082470e2e1bb40298081012e01c45e140818052047c1c4866f0cd2010412387170dda007c0298bd5012e01c626a85cf16950046338805907122ce4012812b0cd219bc0208095006a1b5c37680290e7213944208307002229f411082cb05b617c413e8249059101660128671025619a43378041012a00d412386d70dda00a439c85d100220164040809109ca287442080cb13e60ce41108071256d02462728a3a81030094014866f0cd2010412380950e7219c437686e90dae04ac01a85d10022016434f853523be02045088a37145227d406c887f1df621ec04b83ff08c640bc81895cd0f5211dc14385a50bc62a4a040c0250a6a19a43378041006a02542e882dd048e1c5c0e1808f0102084409b80ad01c213d43ea9596810319bc3348041048e00940e18035012a1744338812b0dda00a40408a1513de04741be92b7017e283413a83490595023e193857e8103009429a86ed0a1a19a433881830566286c4f6834907fe0584ae68a0b00e309d4165405994ae26fc48489c1030608b2008c03504721c5c2d1804706960c3c06081a10022494a020c6710dae1ce40e6868f077e01042008029004a0ac426d864e80ab19c41144041804a0a54020405387062eec00f8bb6808319bc36b8739039a094434783bf0dd21bb401486690ce2009416882cb04ea17dc14284a502be01b455885cd043e0b7456a8aef15e202ec09d815d04de03cc40383c88053010439c80290ce20efc02a8671008200a439c802500a607343478401021e04ac0a38119017d014eb1880590ce20104014873908020efc08780250dda0a5427f805327b64664237807a80b3010439c802908020efc338802500aa0aca014c6710cd219bc04a807b00e2075c1238bc1006a220c0128a170052143423480810ebe1fb426783fd011e0f540208059110a146c5e640818216075a038c671004a00a4286807105ba19bc33482470106010439c86f100420dec01a8095110601ec5598717021e1cd41db87c9255602040f481eb17024eac10b82750aea06dc0dc95f9064a06f405b81e2810319c4014850d0cde19a404180410e721bc41bd809500f600d455980bb010211bc45040818cde19a4123808300821ce4014850d0de20dec338809500f6009451082b90882242a038c66f0cd2091c04180410e7200a428686f106f619c401a8095110601ec55986150e2e043c01293e103a601c4040809303d202ec220938681030dec28693670fa21fd42d18081012207ac9e483fd01e1020619393670f92) (ReplayFast.packedGroup 6 0x80c00182f7004219ec34f817f00f2007403685db054a0a24089825a80db1e44041808e803b1274494801d073e13dc2ed8637080d019603480810106019202dc3c10d4e1a9410c805a80d31e4402c803f27e212741f38107010600b46468a2d06ae441c03492751ed501a62d6879125924b0c621405980b2003c0208059810600b4002879100d6000c02c82f707ce10fc04f8f23007a03ea02fc00500d60bd400f4059800a01ac00f82f71fc5008e101802280ab02248bf4053800a01ac00f82f305d245ea014c2f3005100e61d780388027004c17f402380460be413c4023804604f2023c047008b020c0bf8045002200bc0d5404f829a000a026c08b00d900ee5588055009a0b4c01d802f00a6001400a952928b213843e588270582013c27388e900b22aca02ac04d002a015402f8069042227dc27089f1036a03144f7406980d2017c017804d03c20054037812316b211bc102807080df01bc02f4071a8b62aca037d45b09ce2aca034c05f005e01343f88005002a05641c5804f03062d14a2d81b51566136c5a8405f809a338a02ac04d0fe200541a387d10eca1ddc16981e1000a0e2408c805503ea11bc0528181059901560268015005e015402f812280ab00bc02687f1002a138403481ff16a206d402a4069800a0c3400a405f9a4e2d6202cc1350202084a02ac1831689013602c80550099016602c84e515650166338804d957a00540418601009901560178ab6809f07fc1c581fc809b012c016404580d200b2014c2f7027900661939507009900160418005005e0154038400784d62d1c13840059586297c563896f000a001c3388ad2800f0014286896f14be2b1c56684df00222b242898d7d000e1b0c1cc4005802a08ac160800512de013c52f8ac7159a48cc42d804500520c9c01283e115560e143488019044a0c7c16c8059024a55341414059959a005411582c1000a25bc02780451556216c1f08691064e51a40dc9233005200940a2837b033a028c0a880e8809f2b3400a8005063229145438a5f158e25bc5c384df0ce20d2c56493fd0a2501165668015000a2b0c149804510b608ac0a880f6809b02cc0188086800f1a3ca1a848706b2001c91095730665000e0158002800f121c13381c10a090016237805915a2024411f804f005e299c228823b1586143429980f905ba0a74037804d0c0200143568075118208040bf80070c5a017a048c04f009a06d426d823280b311bc02c84e104650166048804e800b0a4c022802f010600142378059047500160178093000a114414e400585260114041805901762b0c39a802f0d3e289453780bd16d20cc40fb92b7030600140da8b8881272b0c0178619012602ec43693870c0202942288a08812708ec0f08601012500163008005173101c6038802c80e7409c044903c80730aac025402f807200bc675935d025601cc0418d59010102460da804c80730fec9ae80b32c62262cb18808300723ea2047c09d009100ae047802b00d6007c3c881a2811f01ac00f8083168e1d4c846402b801201ac00f802b04720f9c035801f011e2d1c04183cb01be026c21d96152111023e015806b003e2d1c041908d001208e41f3402b80d600ac00f84a1093a0f2c04194bb23722bcca5d806b003e04ac0cb843f1f0d01960698a9722a600d631d8034800f001c2378064807b00f46494087805e157c01386cc80b3180401640398dc21bb404780cf007235449a583fa8073023c29c80110dc21bb4067803900b20034043823109c60a8a047c011011e4fbc2a284bd098200e437686e9016601b402c800d01a610fc1f4408f8072023c33a80d6811f00e436b86e101ae19b414f83dd013100e629a853f0022042429a86e10dda1ba401c4067822e019a040c117016901ee08b82ea80e7045c1474071822e141a034c117089d018e08b80d480b7045c15f4059822e0af202ac11701e9014e08b8898809f045c156404d822e0a6a003c117000d012e08b825c808b045c357403b822e0c1a01cccc926ba49640db81bb25d6045c66482e1022e01b403d802d00a20c2431a827b1ee5005e0a5800b801604ac01384c3098207e2005c0270016005c01d8031007100ee00b84c10986520c1a78117001600ec06a819f04b9005e00b800b0089005e012867b0d4a005ca57854700960664a40804d022e139426d8062809b045c03d8b0509be01340ab404b8096009433d83af00620a8409c404b822e005ca5780250cf61a942a38c8702ca03241ba80f50d5600c4175824f29021434ae984db15dd011691f8041804e2c0201dc0270abd00e626184c10abd00be01781170072354403d81af00a100e601c8051086a107c173915c807300e47b8843500a100e621c8050806b18d40164031822e0742017c083005b00b40189154805b00d483a802d1dee00bc00494bb047202248b640359ae200ba018d23f005d00b6017923f005900be0988ff122e600bc1f891590b8200d489d80310bbe41d201ac035005e0fc47f88009047245cc8ac954f0d2641d401b85c100a200e434f88e28073045c2db9437103e33ac17140359fe2553c83a8037125a43240049173005e0fc48ac823903ce20ec16f810c805f3fc48aa84af005d00c601b86a119e100be7f88039001208e4017913b013a41d413190c902d245ca017c0090472553c1f39074805b)) (q (ReplayFast.packedGroup 5 0x100400d862b046d00be31b816a805350dc00885ee8047058c022401f861e011a00ec00107f5002e00580010406003609080448017080c139800180d60014000800b001a005c00e8053003e0bcc042401d801a52ec00b800b000200143c8806b00060bcc1748054801b00340058001000a080c0468027003a02146a882f905da07ec7ff84351ff500760008203001600140468c4b004e06840068791004600741f38089027a127425582ed01663fec0538ff9022a3572006c00b000200143c8806b001a005ca5d800305e60ba4042917f011245ea006c00b00020014101808d0342009c625806700ba262c006400b800200143c8806b001600fc9f8801701061274261800307ce0bcc89e91c500ce03ba005c001000a002c041808505f20062012c0fd00ba019c071400b800a0004006800b01de0be401281cf050d002e0058083000a0004014806b000600740338025801a0014000802900d6000c0418791204e01cc1f381a7093a0f0412680b2803b080c6658001000a1e44035803705f255c43c687870fba1d3406d863702d6544c13290d9095e17ca005c00d000a0004014806b00061e4400583e702f21274012867b032201f2006c005000200a40358003008205fc018807f00f200bc33b804d00f5002e00080051fc60be489e4001800a01ac00583cb01060004006812d002e007c17492170029003602184c327e1000600e800f0406002c00e8033010600143c883f1007a015c024816b04ca0004821825302cd000604180490f2216a402c8001278210e43c381bf205100062d4808300921e44101800d1e423cb4a898ca1105200043a4827f0141016679c90370c0640aa02bc03d0106001417880571ef62f748ca4057800a0bc401b87910b523a343c3874d00ae18dc0b581c72a2609948674057a32636bc8c6403d8106001401680510872190479140338b6e01dc010806107821a9c35285e9043207340198a670062062200ec00b000a01ac1e5801f05ee020c00cc0490029002e00c8017003200fc3c8800b07ce127400e8195059d0076041805680170064634800b000a01ac00182e901061bda00cc01d001e01640bf87910106002c00e80590406071466582090f0e1d3401e83e7093a099402d869f0cf600bc012801880b71e441f38203038a020c257839f09f207c201ec203199600143c88b5b144618dc0b5951304ca2d8a00ec00b0106001403582030006034402f82e905ee10fc1e2843b1e4a00f47fd400b803a041c93a800b003a01a4101922302fe3b8c025401d80d21e4403283e7093a0074010805b0cf500763c8806510ee1e1c3a683e7093a01a4041800500d6) (q (ReplayFast.packedGroup 4 0x53400d4001801602040418007001600cc0018005069e018c011800d075e020c014818d0001001600580030106020400280078bbe0092002c00504ca0fea002c031007206ecace400184da004c0004003801600cc0028007001a54dc04180028017002c2ef818c801700540058027004200d4028400b81060044001c0031ae2002a008c005010600b400a83010022180409f4003800600ac007801d003e097c139802e8027004c01d40338526012a000c0010dc900a637e803a804b0004a124023819a00ea010c00120e5007e000908a803b0004846401b80023ef200cc0011d91003e0009068801b089401d400b809e02fa000c00b000a0004007800d0406005c088400f802e007400780050002009c0068a23003610fc00c401d802e003c002802700021d8400dc00d030d0066006820a800300140008027002e003410181a10036019c00c401b85da04a200cc00d230a0be47ff4001802e003c002800105e2009c00c4001802a009c0068001003a006c31b8ee8803b009c0a6800d1ffe2f74792401b801a00040d4400d80360004101800d0036007c011401b84060004139826d0036096447d401b800a006c00e8203000209cc01385b7247e00a425e8025034a02a200dc01d04060004139826d0ada0c3c32f85b7004201dc47d867f0d4e) (ReplayFast.packedGroup 0 0x93ed000205fc18c800f002e00040bf80090032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33688 : (runProg 6 (evenMask 217) (s33688,get4 s33688 0) p33688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h96 h100 h102 h104 h108 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,Z7107,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5108 u90 90),(R Z7821 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),Z5835,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2767 38),(R Z6466 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 Z186 100),Z4186,Z7227,(R u100 Z186 100)⟩,⟨(R Z1048 u22 22),(R Z5266 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R Z6018 u116 116),Z2107,Z2107⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6631 u104 104),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4678,Z7393,(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5395 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2339,Z6154,Z2339,Z2339⟩,⟨(R u63 Z3244 63),Z6821,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,(R Z4852 u96 96),Z7584,Z692⟩,⟨Z1504,(R Z5560 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6296 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z6972,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,Z7131,(R u65 Z29 65)⟩,⟨Z940,Z5165,Z940,Z940⟩,⟨(R u38 Z1928 38),Z5859,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2840 127),Z6510,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,(R (R Z4266 u22 22) u86 86),Z7255,Z244⟩,⟨Z1168,Z5307,Z1168,Z1168⟩,⟨(R u44 Z2138 44),Z6050,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3091 44),(R Z6692 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z484,Z4764,(R Z7490 u88 88),Z484⟩,⟨Z1390,(R (R Z5416 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2361,Z6188,Z2361,Z2361⟩,⟨(R u127 Z3262 127),Z6885,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z720,Z4886,Z7648,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5583 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6358 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7002 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,Z7168,(R u65 Z64 65)⟩,⟨Z974,Z5190,Z974,Z974⟩,⟨(R u38 Z1944 38),Z5956,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2883,Z6554,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4310 u22 22) u86 86),(R Z7310 u88 88),(R u15 Z318 15)⟩,⟨Z1202,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1202,Z1202⟩,⟨(R u122 Z2181 122),Z6080,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4794 u22 22) u86 86),(R Z7514 u88 88),(R u79 Z555 79)⟩,⟨(R u12 Z1411 12),(R Z5462 u96 96),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2387,Z6220,Z2387,Z2387⟩,⟨(R u127 Z3296 127),Z6906,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5065,(R Z7690 u104 104),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5725 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7042,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u90 90),(R Z7195 u104 104),(R u65 Z126 65)⟩,⟨Z998,Z5219,Z998,Z998⟩,⟨(R u38 Z2033 38),Z5984,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2953 113),Z6587,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,Z4502,(R Z7355 u104 104),Z372⟩,⟨(R Z1285 u90 90),(R (R Z5356 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6122,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u122 Z3215 122),(R Z6776 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4813 u90 90),(R Z7544 u88 88),(R u15 Z634 15)⟩,⟨Z1470,(R Z5515 u90 90),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3394,(R Z6943 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5084 u22 22) u86 86),(R Z7750 u104 104),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1791,(R Z5748 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6426,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z7084 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7111 u104 104),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R Z5114 u90 90),(R Z7837 u116 116),(R Z887 u22 22)⟩,⟨Z1897,Z5841,Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z6472,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4194,Z7234,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z5292,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2112,Z6023,Z2112,Z2112⟩,⟨(R u63 Z3037 63),(R (R Z6642 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4694,(R (R Z7404 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5401 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2345,(R Z6160 u116 116),Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z6829,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,(R Z4856 u96 96),(R Z7594 u116 116),Z696⟩,⟨Z1512,(R Z5565 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R Z7138 u104 104),(R u1 Z36 1)⟩,⟨Z952,Z5169,Z952,Z952⟩,⟨(R u38 Z1932 38),Z5868,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2849 127),(R Z6522 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,(R (R Z4286 u22 22) u86 86),(R Z7274 u104 104),Z275⟩,⟨(R Z1179 u88 88),Z5312,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6703 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z507 u76 76),Z4771,(R Z7499 u88 88),(R Z507 u76 76)⟩,⟨Z1395,(R (R Z5420 u90 90) u96 96),Z1395,Z1395⟩,⟨(R u38 Z2365 38),Z6196,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),Z6890,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4891,(R Z7660 u104 104),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5604 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6364 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,Z7014,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7175,(R u65 Z68 65)⟩,⟨Z979,(R (R Z5196 u22 22) u86 86),Z979,Z979⟩,⟨Z1998,Z5963,Z1998,Z1998⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6559 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4394 u90 90),(R Z7318 u88 88),(R u79 Z334 79)⟩,⟨Z1236,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z6094,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3197,(R Z6750 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z4798 u22 22) u86 86),(R Z7520 u88 88),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1429,Z5491,Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6226,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,(R Z6910 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z5069,(R Z7705 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5729 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6395 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R Z7203 u88 88),(R u65 Z130 65)⟩,⟨(R Z1017 u88 88),(R Z5229 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2040,Z5992,Z2040,Z2040⟩,⟨(R u122 Z2992 122),Z6596,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z379,(R Z4538 u96 96),Z7360,Z379⟩,⟨Z1290,(R (R Z5362 u22 22) u86 86),Z1290,Z1290⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6128,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u122 Z3220 122),(R Z6793 u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4820 u90 90),(R (R Z7550 u88 88) u104 104),(R u79 Z648 79)⟩,⟨Z1480,(R Z5520 u90 90),Z1480,Z1480⟩,⟨(R u44 Z2466 44),(R Z6266 u104 104),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3417,(R Z6948 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R Z5088 u90 90),Z7757,(R u15 Z768 15)⟩,⟨(R u100 Z1799 100),Z5819,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),(R Z6438 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,(R (R Z7088 u88 88) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7118,(R u65 Z19 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z5135,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1918 u102 102),Z5848,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6484 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z4238,Z7240,(R u65 Z225 65)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨Z2125,Z6032,Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R Z6648 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4751,Z7445,(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5406 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u38 Z2350 38),Z6170,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3254 127),Z6837,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4877,(R (R Z7615 u104 104) u116 116),Z708⟩,⟨(R Z1522 u22 22),(R Z5569 u90 90),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2529 113),Z6336,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7150,(R u1 Z40 1)⟩,⟨Z965,Z5176,Z965,Z965⟩,⟨(R u38 Z1936 38),Z5883,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2859,Z6536,Z2859,Z2859⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4294 u22 22) u86 86),Z7281,(R (R Z296 u86 86) u102 102)⟩,⟨Z1188,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1188,Z1188⟩,⟨Z2167,Z6063,Z2167,Z2167⟩,⟨(R u63 Z3140 63),Z6715,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4784 u22 22) u86 86),(R Z7504 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u12 Z1400 12),(R Z5432 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2371,Z6204,Z2371,Z2371⟩,⟨(R u63 Z3271 63),(R Z6894 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4898,(R Z7669 u104 104),(R u15 Z734 15)⟩,⟨Z1627,Z5634,Z1627,Z1627⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6372 u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3555,(R Z7020 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7180,Z88⟩,⟨Z983,(R (R Z5202 u22 22) u86 86),Z983,Z983⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨Z2912,Z6564,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4438,(R Z7325 u104 104),(R u79 Z343 79)⟩,⟨Z1256,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1256,Z1256⟩,⟨(R Z2236 u108 108),Z6104,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,(R Z6757 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4802 u96 96),(R Z7527 u88 88),(R u44 (R u12 Z585 12) 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5498,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),Z6242,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,(R Z6918 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z7716 u104 104),(R u79 Z755 79)⟩,⟨(R u100 Z1753 100),(R Z5735 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2645 u116 116),Z6406,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3618,Z7057,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4126 u22 22) u86 86),(R Z7211 u88 88),(R u12 Z158 12)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5236 u96 96),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨(R u122 Z3003 122),Z6608,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z401 u104 104),Z4626,Z7375,(R Z401 u104 104)⟩,⟨Z1296,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1296,Z1296⟩,⟨Z2302,Z6134,Z2302,Z2302⟩,⟨Z3227,(R (R Z6799 u88 88) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4825 u90 90),(R Z7562 u88 88),(R u79 Z659 79)⟩,⟨Z1494,(R (R Z5534 u90 90) u96 96),Z1494,Z1494⟩,⟨(R (R Z2502 u104 104) u108 108),Z6278,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3451,(R Z6955 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5096,(R Z7799 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1848 100),Z5825,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),Z6444,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3683,(R Z7093 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7125 u116 116),(R u65 Z24 65)⟩,⟨Z922,(R Z5142 u96 96),Z922,Z922⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6496,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4254 u22 22) u86 86),Z7246,(R u65 Z233 65)⟩,⟨Z1142,Z5302,Z1142,Z1142⟩,⟨Z2134,Z6040,Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z6664 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4757 u96 96),(R Z7461 u104 104),(R u12 Z471 12)⟩,⟨Z1381,(R (R Z5412 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u38 Z2356 38),(R Z6180 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3258 127),(R Z6867 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z716,Z4881,(R Z7636 u104 104),Z716⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5576 u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6350 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z6994 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7159,(R u1 Z44 1)⟩,⟨Z970,Z5186,Z970,Z970⟩,⟨(R u38 Z1940 38),(R Z5943 u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2875,(R Z6543 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z300,(R (R Z4303 u22 22) u86 86),(R Z7300 u104 104),Z300⟩,⟨Z1192,(R (R Z5324 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2171,Z6070,Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R Z6728 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R Z7509 u88 88) u116 116),(R u15 Z524 15)⟩,⟨(R u12 Z1406 12),(R Z5456 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2380,Z6210,Z2380,Z2380⟩,⟨(R u127 Z3291 127),Z6899,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4902,Z7676,(R u79 Z743 79)⟩,⟨Z1631,(R Z5656 u96 96),Z1631,Z1631⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6378 u88 88),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3563,(R Z7034 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7185 u116 116),(R u65 Z115 65)⟩,⟨Z987,(R (R Z5206 u22 22) u86 86),Z987,Z987⟩,⟨(R Z2025 u104 104),(R Z5976 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6574 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z353,Z4466,Z7343,Z353⟩,⟨Z1274,(R (R Z5348 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2241,(R Z6114 u88 88),Z2241,Z2241⟩,⟨(R u122 Z3210 122),(R Z6765 u88 88),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z620 15),Z4809,(R Z7537 u88 88),(R u15 Z620 15)⟩,⟨Z1452,Z5508,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6250,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z6929 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5080 u22 22) u86 86),(R Z7741 u104 104),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R Z5740 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),Z6414,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3633,Z7071,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4158,Z7216,(R u100 Z177 100)⟩,⟨Z1038,(R Z5260 u96 96),Z1038,Z1038⟩,⟨Z2095,Z6007,Z2095,Z2095⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6620 u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4646,(R Z7381 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1305,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1305,Z1305⟩,⟨Z2327,(R Z6143 u104 104),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6811 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R Z4838 u96 96),Z7576,Z688⟩,⟨Z1499,(R (R Z5538 u90 90) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z6284 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z6961,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5101,(R Z7812 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5830,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2750,Z6456,Z2750,Z2750⟩,⟨Z3697,Z7101,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,Z7108,(R u1 Z4 1)⟩,⟨Z864,(R Z5109 u90 90),(R (R Z7827 u104 104) u116 116),Z864⟩,⟨(R u38 Z1879 38),Z5838,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2775 u22 22),(R Z6467 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4190 u22 22) u86 86),Z7228,(R Z188 u76 76)⟩,⟨Z1063,Z5288,Z1063,Z1063⟩,⟨Z2108,(R Z6019 u116 116),Z2108,Z2108⟩,⟨Z3018,(R Z6632 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R Z7395 u116 116),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5397 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2342,Z6155,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6822 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,(R Z4853 u96 96),(R Z7585 u116 116),Z693⟩,⟨Z1506,(R Z5561 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2516 49),Z6298,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3467,Z6974,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,Z7133,(R u65 Z31 65)⟩,⟨Z941,Z5166,Z941,Z941⟩,⟨(R u38 Z1929 38),Z5860,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2841 127),Z6512,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7265 u104 104),Z247⟩,⟨Z1171,Z5308,Z1171,Z1171⟩,⟨(R u44 Z2140 44),Z6052,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3093 u58 58),Z6695,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z492,Z4765,(R Z7491 u88 88),Z492⟩,⟨Z1392,(R (R Z5417 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u38 Z2362 38),Z6190,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),(R Z6887 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,Z4888,(R Z7649 u116 116),Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5591,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6359 u88 88),Z2541,Z2541⟩,⟨Z3525,(R Z7009 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7170 u116 116),(R u65 Z65 65)⟩,⟨Z975,(R (R Z5193 u22 22) u86 86),Z975,Z975⟩,⟨(R u38 Z1948 38),Z5958,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2884,Z6555,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z4358,(R (R Z7313 u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R Z1204 u22 22),(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u122 Z2182 122),Z6088,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3166 127),(R Z6741 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4795 u22 22) u86 86),(R (R Z7515 u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1412,Z5485,Z1412,Z1412⟩,⟨Z2390,(R Z6222 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3298 127),Z6907,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5066,(R Z7694 u116 116),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,Z7043,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R Z7199 u116 116),(R u65 Z127 65)⟩,⟨Z999,Z5220,Z999,Z999⟩,⟨(R u38 Z2034 38),Z5986,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2955 113),Z6588,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,(R Z4522 u96 96),Z7356,Z375⟩,⟨(R Z1286 u90 90),(R (R Z5359 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2254 44),Z6123,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u122 Z3216 122),Z6777,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4815 u90 90) u96 96),(R (R Z7546 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1471,(R Z5517 u90 90),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,Z6944,Z3395,Z3395⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5085 u22 22) u86 86),(R (R Z7751 u104 104) u116 116),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u100 Z1796 100),(R Z5749 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z6428,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7085 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,Z7114,(R u1 Z9 1)⟩,⟨Z888,(R Z5127 u96 96),Z7838,Z888⟩,⟨Z1911,Z5842,Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6478,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4210 u96 96),(R Z7235 u116 116),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),Z5294,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2113,Z6024,Z2113,Z2113⟩,⟨(R u127 Z3045 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4696,Z7412,(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5402 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z6832 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,(R Z4857 u96 96),Z7595,Z697⟩,⟨Z1513,(R Z5566 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z6980,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z7143,(R u1 Z37 1)⟩,⟨Z960,Z5172,Z960,Z960⟩,⟨(R u38 Z1933 38),Z5869,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),(R Z6524 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,(R (R Z4288 u22 22) u86 86),(R (R Z7275 u104 104) u116 116),Z284⟩,⟨(R Z1180 u88 88),(R (R (R Z5313 u22 22) u86 86) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),Z6059,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3124,(R Z6704 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4776,(R Z7501 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R u12 Z1397 12),(R Z5424 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u38 Z2366 38),Z6198,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3268 63),Z6891,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4892,Z7663,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5605 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6366 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R Z7016 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7176,(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z5197 u22 22) u86 86) u96 96),Z980,Z980⟩,⟨Z2001,Z5964,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6560 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4410 u90 90),Z7321,(R u79 Z335 79)⟩,⟨Z1239,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1239,Z1239⟩,⟨Z2229,Z6095,Z2229,Z2229⟩,⟨(R Z3198 u58 58),Z6752,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4799 u90 90),(R Z7523 u88 88),(R u12 Z579 12)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5495,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,Z6228,Z2397,Z2397⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z5071,(R Z7709 u116 116),(R u79 Z752 79)⟩,⟨Z1712,(R Z5732 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6396 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R Z7050 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z4037,(R Z7204 u88 88),Z141⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5231 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2044 38),Z5994,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 Z2994 122),(R Z6603 u104 104),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z380,(R Z4542 u96 96),(R Z7363 u104 104),Z380⟩,⟨Z1291,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1291,Z1291⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6130,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u122 Z3221 122),(R Z6794 u88 88),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4821 u90 90),(R Z7553 u88 88),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5521 u90 90) u96 96),Z1490,Z1490⟩,⟨Z2478,(R Z6268 u104 104),Z2478,Z2478⟩,⟨Z3418,(R Z6949 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),Z5090,Z7764,(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),Z5820,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),(R Z6439 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3672,(R Z7089 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7120,(R u65 Z20 65)⟩,⟨(R Z914 u90 90),Z5136,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1919 u102 102),Z5850,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6486,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4242,(R Z7241 u104 104),(R u65 Z226 65)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨Z2130,Z6034,Z2130,Z2130⟩,⟨(R u127 Z3056 127),Z6659,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4752 u22 22) u86 86),(R Z7446 u104 104),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5408 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2351,Z6172,Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z6841 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,Z4878,(R Z7616 u104 104),Z711⟩,⟨(R Z1525 u22 22),(R Z5572 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2530 113),(R Z6338 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z6989 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7154 u104 104),(R u1 Z41 1)⟩,⟨Z966,Z5178,Z966,Z966⟩,⟨(R u38 Z1937 38),Z5911,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2860,Z6538,Z2860,Z2860⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4298 u22 22) u86 86),(R Z7287 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,(R (R Z5320 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u122 Z2168 122),Z6064,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3151 127),(R Z6717 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R Z7505 u88 88) u104 104),Z512⟩,⟨Z1401,Z5440,Z1401,Z1401⟩,⟨Z2375,(R Z6206 u104 104),Z2375,Z2375⟩,⟨(R u63 Z3272 63),Z6895,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4899,(R (R Z7670 u104 104) u116 116),(R u15 Z735 15)⟩,⟨Z1628,Z5636,Z1628,Z1628⟩,⟨(R u113 Z2573 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3557,Z7025,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R Z7181 u104 104),(R u1 Z91 1)⟩,⟨Z984,(R (R Z5203 u22 22) u86 86),Z984,Z984⟩,⟨Z2019,Z5972,Z2019,Z2019⟩,⟨(R u49 Z2927 49),Z6570,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4442,(R Z7329 u116 116),(R u79 Z344 79)⟩,⟨Z1259,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z6106,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u58 58),Z6760,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u12 Z586 12),Z4806,(R (R Z7528 u88 88) u116 116),(R u12 Z586 12)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5503,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3351,Z6921,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5075 u22 22) u86 86),(R Z7727 u116 116),(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),(R Z5736 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,Z6408,Z2665,Z2665⟩,⟨Z3619,Z7058,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4127 u22 22) u86 86),(R (R Z7212 u88 88) u116 116),(R Z164 u36 36)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5239,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2083,(R Z6003 u104 104),Z2083,Z2083⟩,⟨(R u122 Z3005 122),Z6616,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4630,(R Z7377 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1299,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1299,Z1299⟩,⟨Z2318,Z6136,Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z6802 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4827 u96 96),(R (R Z7564 u88 88) u116 116),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z5535 u90 90) u96 96),Z1495,Z1495⟩,⟨(R Z2503 u108 108),Z6280,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,(R (R Z6956 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5098,(R (R Z7800 u104 104) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5826,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2743 113),Z6450,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,Z7097,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7126,(R u65 Z25 65)⟩,⟨Z934,(R Z5143 u96 96),Z934,Z934⟩,⟨(R u38 Z1925 38),Z5856,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2826 63),Z6498,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4256 u22 22) u86 86),Z7249,(R u65 Z237 65)⟩,⟨Z1153,Z5303,Z1153,Z1153⟩,⟨Z2135,Z6042,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z472 12),Z4760,Z7466,(R u12 Z472 12)⟩,⟨Z1382,(R (R Z5413 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u38 Z2357 38),Z6182,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),(R Z6878 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,Z4883,Z7644,Z717⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5577 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6352 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3519,Z6997,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7160 u116 116),(R u1 Z45 1)⟩,⟨Z971,Z5187,Z971,Z971⟩,⟨(R u38 Z1941 38),Z5947,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2878,(R Z6544 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4304 u22 22) u86 86),(R Z7307 u88 88),(R u15 Z308 15)⟩,⟨Z1199,(R (R Z5325 u22 22) u86 86),Z1199,Z1199⟩,⟨(R u122 Z2172 122),Z6072,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3162 127),Z6729,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4791 u22 22) u86 86),(R Z7510 u88 88),(R u15 Z531 15)⟩,⟨Z1407,(R Z5457 u96 96),Z1407,Z1407⟩,⟨Z2381,Z6211,Z2381,Z2381⟩,⟨(R u127 Z3292 127),Z6901,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5057 u22 22) u86 86),Z7683,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5658 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6380 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3566,Z7037,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7186,(R u65 Z116 65)⟩,⟨Z988,(R (R Z5207 u22 22) u86 86),Z988,Z988⟩,⟨(R Z2027 u104 104),Z5978,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6575 u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z365,(R Z4470 u96 96),Z7345,Z365⟩,⟨Z1277,(R (R Z5349 u22 22) u86 86),Z1277,Z1277⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6116 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3211,Z6766,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4810,(R (R Z7539 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1455,(R Z5509 u90 90),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6252,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z6930,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5081 u22 22) u86 86),Z7744,(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R Z5741 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2672 u36 36),Z6416,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3637,(R Z7075 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z179,Z4177,(R Z7220 u104 104),Z179⟩,⟨(R Z1044 u22 22),(R Z5262 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6622,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨Z406,Z4649,(R Z7385 u116 116),Z406⟩,⟨(R Z1310 u58 58),(R (R Z5390 u22 22) u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2329,(R Z6144 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z6816,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4842,Z7578,Z689⟩,⟨Z1500,(R (R Z5539 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6286,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z6968 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5103 u90 90),Z7813,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5831,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2753,Z6458,Z2753,Z2753⟩,⟨Z3699,Z7103,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7109,(R u1 Z5 1)⟩,⟨(R Z885 u22 22),(R Z5111 u90 90),(R Z7828 u104 104),(R Z885 u22 22)⟩,⟨Z1885,Z5839,Z1885,Z1885⟩,⟨Z2781,(R Z6468 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z194,(R (R Z4191 u22 22) u86 86),Z7230,Z194⟩,⟨Z1064,Z5289,Z1064,Z1064⟩,⟨Z2109,(R Z6020 u116 116),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6639 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4686,(R Z7400 u88 88),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5399 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z6826 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R Z4854 u96 96),Z7586,Z694⟩,⟨Z1507,(R Z5562 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6302,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z6975 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R Z7134 u116 116),(R u65 Z34 65)⟩,⟨Z948,Z5167,Z948,Z948⟩,⟨(R u38 Z1930 38),Z5861,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z6518,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7269 u116 116),(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),Z5309,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z6054,Z2141,Z2141⟩,⟨(R u122 Z3101 122),Z6696,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z503,Z4767,(R (R Z7494 u88 88) u104 104),Z503⟩,⟨Z1393,(R Z5418 u90 90),Z1393,Z1393⟩,⟨(R u38 Z2363 38),Z6192,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z722,Z4889,Z7650,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5601 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6360 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,Z7012,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7173,(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z5194 u22 22) u86 86) u90 90),Z976,Z976⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),Z6556,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4378 u90 90) u96 96),(R Z7316 u88 88),(R u79 Z328 79)⟩,⟨(R Z1205 u22 22),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2184 u108 108),(R Z6090 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3175,Z6746,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4796 u22 22) u86 86),(R Z7518 u88 88),(R u79 Z557 79)⟩,⟨(R u12 Z1413 12),Z5487,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2393,(R Z6223 u116 116),Z2393,Z2393⟩,⟨(R Z3316 u96 96),Z6908,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z749 79),Z5067,Z7695,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5727 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6392 u88 88) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,Z7044,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,Z7200,(R u65 Z128 65)⟩,⟨Z1004,(R Z5222 u90 90),Z1004,Z1004⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R Z6592 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R Z4525 u96 96),Z7358,Z377⟩,⟨Z1287,(R (R Z5360 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6124,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3217,(R Z6786 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R Z4818 u90 90),(R (R Z7548 u88 88) u104 104),(R u79 Z646 79)⟩,⟨Z1478,(R Z5518 u90 90),Z1478,Z1478⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨Z3397,(R Z6946 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5086 u22 22) u86 86),(R Z7752 u104 104),(R u15 Z766 15)⟩,⟨(R u100 Z1797 100),(R Z5750 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z6434,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R Z7086 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R Z7115 u116 116),(R u1 Z12 1)⟩,⟨(R Z889 u22 22),Z5130,(R Z7840 u116 116),(R Z889 u22 22)⟩,⟨Z1913,Z5843,Z1913,Z1913⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6482 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z4226,Z7236,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5295,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2116,Z6030,Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4710,(R Z7427 u104 104),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5404 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2348,Z6163,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z6835,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R Z4858 u96 96),Z7603,Z702⟩,⟨Z1516,(R Z5567 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6318,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z6982,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7145 u104 104),(R u1 Z38 1)⟩,⟨Z961,Z5174,Z961,Z961⟩,⟨(R u38 Z1934 38),Z5870,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z6527,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4290 u22 22) u86 86),(R Z7276 u104 104),(R Z294 u86 86)⟩,⟨Z1181,(R (R Z5314 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u44 Z2149 44),Z6060,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3127 63),Z6713,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4780,(R Z7502 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1398,(R Z5428 u90 90),Z1398,Z1398⟩,⟨Z2367,Z6200,Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z6892,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4893,Z7665,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6368 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R Z7018 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7177,(R u65 Z70 65)⟩,⟨Z981,(R (R Z5200 u22 22) u86 86),Z981,Z981⟩,⟨Z2002,Z5966,Z2002,Z2002⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6562,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u90 90),Z7322,(R u79 Z340 79)⟩,⟨Z1242,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1242,Z1242⟩,⟨Z2230,Z6096,Z2230,Z2230⟩,⟨(R Z3199 u58 58),Z6753,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4800,(R (R Z7524 u88 88) u104 104),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5496,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R Z6238 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z6914 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z5072,(R Z7714 u104 104),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R Z5733 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z6402,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7051,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4038,(R Z7205 u88 88),(R u12 Z146 12)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5232 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z2045 38),Z5996,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u122 Z2997 122),(R Z6604 u104 104),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z390,(R Z4550 u96 96),(R Z7370 u104 104),Z390⟩,⟨Z1293,(R (R (R Z5366 u22 22) u86 86) u96 96),Z1293,Z1293⟩,⟨Z2295,Z6131,Z2295,Z2295⟩,⟨(R u122 Z3222 122),(R Z6795 u88 88),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4822 u90 90),(R Z7555 u88 88),(R u79 Z657 79)⟩,⟨Z1491,(R Z5525 u90 90),Z1491,Z1491⟩,⟨Z2496,Z6270,Z2496,Z2496⟩,⟨Z3420,(R Z6951 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z788 79),(R Z5091 u96 96),(R Z7766 u116 116),(R u79 Z788 79)⟩,⟨Z1808,Z5823,Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R Z6440 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,(R Z7091 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7121 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5140 u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1920 u102 102),Z5853,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6488,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z4246,Z7244,(R u65 Z227 65)⟩,⟨Z1130,Z5300,Z1130,Z1130⟩,⟨Z2131,Z6036,Z2131,Z2131⟩,⟨(R u127 Z3057 127),Z6660,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4753,(R Z7450 u116 116),Z455⟩,⟨Z1375,(R (R Z5409 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2352,Z6174,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z6845 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4879,(R Z7630 u116 116),Z714⟩,⟨Z1536,(R Z5573 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6340 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,Z6990,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R Z7155 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z967,Z5179,Z967,Z967⟩,⟨(R u38 Z1938 38),Z5915,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2871,Z6539,Z2871,Z2871⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4300 u22 22) u86 86),Z7288,(R (R Z298 u86 86) u102 102)⟩,⟨Z1190,(R (R Z5321 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2169,Z6066,Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z6719,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4786 u22 22) u86 86),(R Z7506 u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1402 12),(R Z5443 u96 96),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2377,(R Z6207 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3273 63),Z6897,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4900,(R Z7671 u104 104),(R u15 Z741 15)⟩,⟨Z1629,Z5639,Z1629,Z1629⟩,⟨(R u113 Z2574 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3560,(R Z7031 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7182,(R u1 Z92 1)⟩,⟨Z985,(R (R Z5204 u22 22) u86 86),Z985,Z985⟩,⟨Z2022,(R Z5974 u88 88),Z2022,Z2022⟩,⟨(R u49 Z2930 49),Z6571,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4454,(R Z7336 u104 104),(R u79 Z346 79)⟩,⟨Z1260,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z6108,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3208 122),(R Z6761 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z618,Z4807,(R Z7529 u88 88),Z618⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5504,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6246,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z5076 u22 22) u86 86),Z7728,Z758⟩,⟨Z1765,(R Z5738 u96 96),Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6410,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3620,(R Z7061 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,(R Z4134 u90 90),(R Z7213 u88 88),Z173⟩,⟨Z1023,Z5244,Z1023,Z1023⟩,⟨Z2084,(R Z6004 u104 104),Z2084,Z2084⟩,⟨(R u122 Z3008 122),(R Z6618 u116 116),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4634,(R Z7379 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1300,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1300,Z1300⟩,⟨Z2319,Z6138,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4831,Z7567,Z671⟩,⟨Z1496,(R (R Z5536 u90 90) u96 96),Z1496,Z1496⟩,⟨(R Z2504 u104 104),(R Z6282 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R Z6957 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5099,(R Z7801 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5827,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z6452,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,Z7099,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,Z7129,(R u65 Z26 65)⟩,⟨Z935,(R Z5144 u96 96),Z935,Z935⟩,⟨(R u38 Z1926 38),Z5857,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2834 127),Z6500,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7250 u104 104),(R u65 Z238 65)⟩,⟨Z1154,Z5304,Z1154,Z1154⟩,⟨Z2136,(R Z6046 u88 88),Z2136,Z2136⟩,⟨Z3068,Z6668,Z3068,Z3068⟩⟩,⟨⟨(R u12 Z475 12),Z4761,(R (R Z7471 u104 104) u116 116),(R u12 Z475 12)⟩,⟨Z1388,(R (R Z5414 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2358,Z6184,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6881 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,Z4884,(R Z7645 u104 104),Z718⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5578 u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6354 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,(R Z6998 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7161,(R u65 Z62 65)⟩,⟨Z972,Z5188,Z972,Z972⟩,⟨(R u38 Z1942 38),Z5954,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2880,Z6546,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4306 u22 22) u86 86),(R Z7308 u88 88),(R u15 Z309 15)⟩,⟨Z1200,(R (R Z5326 u22 22) u86 86),Z1200,Z1200⟩,⟨(R u122 Z2179 122),(R Z6075 u104 104),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3163 127),Z6731,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u22 22) u86 86),(R Z7512 u88 88),(R u79 Z550 79)⟩,⟨(R u12 Z1408 12),(R Z5458 u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2384,Z6212,Z2384,Z2384⟩,⟨(R u127 Z3293 127),(R Z6903 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5059 u90 90),(R Z7685 u116 116),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6386 u88 88),Z2594,Z2594⟩,⟨Z3572,(R Z7039 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u22 22) u86 86),Z7191,(R u65 Z117 65)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨(R Z2028 u104 104),Z5980,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6576 u104 104),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z366,Z4482,(R Z7350 u116 116),Z366⟩,⟨(R Z1282 u90 90),(R (R Z5350 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2248 44),Z6118,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3212,Z6768,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),Z4811,(R Z7542 u88 88),(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5510 u90 90) u96 96),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6254,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5082 u22 22) u86 86),(R Z7745 u116 116),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R Z5744 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),Z6418,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3639,(R Z7082 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4178,(R Z7224 u116 116),(R u100 Z180 100)⟩,⟨(R Z1045 u22 22),(R Z5264 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2104,Z6014,Z2104,Z2104⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6623,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4650,Z7386,(R u1 Z414 1)⟩,⟨(R Z1314 u58 58),(R (R Z5393 u22 22) u86 86),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨(R u63 Z3239 63),Z6818,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,Z4846,(R Z7581 u104 104),Z690⟩,⟨Z1501,(R (R Z5540 u90 90) u96 96),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6288,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z6969,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5104 u90 90) u96 96),(R Z7815 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R u38 Z2756 38),Z6460,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3703,(R Z7104 u116 116),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7110,(R u1 Z6 1)⟩,⟨(R Z886 u22 22),(R Z5112 u90 90),(R (R Z7830 u104 104) u116 116),(R Z886 u22 22)⟩,⟨Z1886,Z5840,Z1886,Z1886⟩,⟨Z2790,Z6470,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4192 u22 22) u86 86),(R Z7231 u104 104),(R u1 Z200 1)⟩,⟨Z1065,Z5290,Z1065,Z1065⟩,⟨Z2110,Z6022,Z2110,Z2110⟩,⟨(R u63 Z3031 63),(R Z6640 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4690,(R Z7401 u88 88),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5400 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2344,(R Z6158 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3249 127),Z6827,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R Z4855 u96 96),(R Z7590 u104 104),Z695⟩,⟨Z1510,(R Z5563 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z7135,Z35⟩,⟨Z950,Z5168,Z950,Z950⟩,⟨(R u38 Z1931 38),Z5864,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6519,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4282 u22 22) u86 86),Z7270,(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),Z5310,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z6056,Z2143,Z2143⟩,⟨(R u122 Z3110 122),(R Z6702 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4768 u22 22) u86 86),(R (R Z7498 u88 88) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z5419 u90 90),Z1394,Z1394⟩,⟨Z2364,Z6194,Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6889,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z723,Z4890,(R Z7653 u104 104),Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6362 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,(R Z7013 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7174 u88 88),(R u65 Z67 65)⟩,⟨Z977,(R (R Z5195 u22 22) u86 86),Z977,Z977⟩,⟨Z1978,Z5962,Z1978,Z1978⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6558 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4390 u90 90),(R (R Z7317 u88 88) u116 116),(R u79 Z331 79)⟩,⟨Z1235,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1235,Z1235⟩,⟨Z2189,(R Z6092 u116 116),Z2189,Z2189⟩,⟨Z3177,Z6748,Z3177,Z3177⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4797 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1414 12),Z5490,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2395 u102 102),(R Z6224 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z5068,Z7701,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6394 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7046 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R Z7202 u88 88),(R u65 Z129 65)⟩,⟨Z1010,(R (R Z5224 u90 90) u96 96),Z1010,Z1010⟩,⟨Z2039,Z5990,Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z6594,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R Z4527 u96 96),(R Z7359 u116 116),Z378⟩,⟨Z1289,(R (R Z5361 u22 22) u86 86),Z1289,Z1289⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6126,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3218,Z6791,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R Z4819 u90 90),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u79 Z647 79)⟩,⟨Z1479,(R Z5519 u90 90),Z1479,Z1479⟩,⟨(R u44 Z2465 44),Z6264,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3399,(R Z6947 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5087 u22 22) u86 86),Z7755,(R u15 Z767 15)⟩,⟨(R u100 Z1798 100),Z5817,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6436,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R Z7087 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7116,(R u1 Z18 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5131,(R Z7849 u116 116),(R (R Z911 u86 86) u90 90)⟩,⟨Z1917,Z5847,Z1917,Z1917⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6483 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4230,Z7238,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5297,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z6031,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R Z6647 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4714,Z7436,(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5405 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2349,Z6164,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6836 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4876,(R Z7614 u104 104),Z705⟩,⟨Z1519,(R Z5568 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R Z6324 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z6985 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7146,(R u1 Z39 1)⟩,⟨Z964,Z5175,Z964,Z964⟩,⟨(R u38 Z1935 38),Z5871,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4292 u22 22) u86 86),(R Z7280 u116 116),(R Z295 u102 102)⟩,⟨Z1187,(R (R Z5315 u22 22) u86 86),Z1187,Z1187⟩,⟨(R u44 Z2151 44),Z6062,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3128 63),Z6714,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4781,(R Z7503 u88 88),(R Z510 u90 90)⟩,⟨Z1399,(R Z5430 u90 90),Z1399,Z1399⟩,⟨(R u38 Z2368 38),Z6202,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3270 63),Z6893,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4895,(R Z7667 u104 104),(R u15 Z732 15)⟩,⟨Z1617,(R Z5607 u96 96),Z1617,Z1617⟩,⟨(R u49 Z2551 49),(R Z6370 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,(R (R Z7019 u104 104) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7178,(R u65 Z71 65)⟩,⟨Z982,(R (R Z5201 u22 22) u86 86),Z982,Z982⟩,⟨Z2015,Z5968,Z2015,Z2015⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6563,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4426 u96 96),Z7323,(R u79 Z341 79)⟩,⟨Z1248,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1248,Z1248⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R Z3200 u58 58),Z6754,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4801,(R Z7525 u88 88),(R u44 (R u12 Z581 12) 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5497,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R Z6240 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,Z6915,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5073 u22 22) u86 86),(R (R Z7715 u104 104) u116 116),(R u79 Z754 79)⟩,⟨(R u100 Z1752 100),(R Z5734 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2636 113),Z6404,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7054 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4039,(R (R Z7208 u88 88) u104 104),(R u12 Z152 12)⟩,⟨(R Z1020 u116 116),(R Z5234 u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u38 Z2046 38),Z5998,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u122 Z3002 122),Z6606,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4622,(R Z7374 u116 116),(R Z400 u88 88)⟩,⟨Z1294,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1294,Z1294⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨Z3223,(R Z6796 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z658 79),(R Z4823 u90 90),(R (R Z7561 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1492,(R Z5529 u90 90),Z1492,Z1492⟩,⟨(R (R Z2501 u104 104) u108 108),Z6272,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3434,(R (R Z6952 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z793 79),Z5094,(R (R Z7779 u104 104) u116 116),(R u79 Z793 79)⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,(R (R Z7092 u88 88) u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7124,(R u65 Z22 65)⟩,⟨Z917,(R Z5141 u96 96),Z917,Z917⟩,⟨(R Z1922 u102 102),Z5854,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6494,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4250,(R Z7245 u116 116),(R u65 Z232 65)⟩,⟨Z1141,Z5301,Z1141,Z1141⟩,⟨Z2133,Z6038,Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6663 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4754 u90 90),Z7451,Z459⟩,⟨Z1376,(R (R Z5410 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2355,(R Z6178 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4880,Z7633,Z715⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5574 u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6342,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z6993,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R Z7156 u104 104),(R u1 Z43 1)⟩,⟨Z969,Z5184,Z969,Z969⟩,⟨(R u38 Z1939 38),(R Z5942 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2872,Z6540,Z2872,Z2872⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4302 u22 22) u86 86),(R Z7290 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1191,(R (R Z5323 u22 22) u86 86),Z1191,Z1191⟩,⟨(R u122 Z2170 122),Z6068,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3153 127),Z6720,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4787 u22 22) u86 86),(R Z7508 u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1404 12),Z5451,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2378,(R Z6208 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3274 63),(R Z6898 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4901,Z7674,(R u79 Z742 79)⟩,⟨Z1630,(R Z5655 u96 96),Z1630,Z1630⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6376 u88 88) u104 104),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3561,Z7032,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7184,(R u1 Z104 1)⟩,⟨Z986,(R (R Z5205 u22 22) u86 86),Z986,Z986⟩,⟨(R Z2024 u104 104),(R Z5975 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6572,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z4458,(R Z7340 u116 116),Z349⟩,⟨Z1273,(R (R Z5345 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6110,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3209 122),Z6762,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z619 15),Z4808,(R (R Z7532 u88 88) u104 104),(R u15 Z619 15)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6248,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z6925 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z7730 u116 116),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1783,(R Z5739 u96 96),Z1783,Z1783⟩,⟨(R Z2670 u36 36),Z6412,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,Z7066,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4146 u96 96),Z7215,(R u100 Z174 100)⟩,⟨Z1037,Z5245,Z1037,Z1037⟩,⟨Z2089,Z6006,Z2089,Z2089⟩,⟨(R u122 Z3012 122),(R Z6619 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4638,(R (R Z7380 u104 104) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨Z1302,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1302,Z1302⟩,⟨Z2326,Z6140,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6804 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z683,Z4835,(R Z7571 u104 104),Z683⟩,⟨Z1497,(R (R Z5537 u90 90) u96 96),Z1497,Z1497⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6283 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5100,Z7806,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5829,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),Z6454,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7100 u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7130 u104 104),(R u65 Z28 65)⟩,⟨Z939,(R Z5145 u96 96),Z939,Z939⟩,⟨(R u38 Z1927 38),Z5858,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2837 127),Z6504,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4262 u22 22) u86 86),(R Z7254 u116 116),(R u65 Z239 65)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u44 Z2137 44),(R Z6048 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3071,(R Z6690 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z478,Z4763,(R Z7489 u88 88),Z478⟩,⟨Z1389,(R (R Z5415 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u38 Z2359 38),Z6186,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),Z6884,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,Z4885,Z7646,Z719⟩,⟨Z1553,(R Z5581 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6356 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3522,Z6999,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z7167 u116 116),(R u65 Z63 65)⟩,⟨Z973,Z5189,Z973,Z973⟩,⟨(R u38 Z1943 38),Z5955,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2881,Z6548,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4308 u22 22) u86 86),(R Z7309 u88 88),(R u15 Z315 15)⟩,⟨Z1201,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1201,Z1201⟩,⟨Z2180,(R Z6076 u104 104),Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z6734 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4793 u22 22) u86 86),(R Z7513 u88 88),(R u79 Z551 79)⟩,⟨(R u12 Z1410 12),(R Z5460 u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2386,Z6218,Z2386,Z2386⟩,⟨(R u127 Z3295 127),Z6905,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5062 u96 96),Z7689,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6388 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,Z7040,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3988 u22 22) u86 86),Z7192,(R u65 Z118 65)⟩,⟨Z990,Z5218,Z990,Z990⟩,⟨(R u38 Z2032 38),Z5982,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6580,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z369,Z4498,Z7354,Z369⟩,⟨(R Z1283 u90 90),(R (R (R Z5352 u22 22) u86 86) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6120,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u122 Z3214 122),Z6769,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4812,(R (R Z7543 u88 88) u116 116),(R u15 Z630 15)⟩,⟨Z1465,(R Z5514 u90 90),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z6939 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5083 u22 22) u86 86),Z7746,(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1789 u36 36),(R Z5747 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z6423 u104 104),Z2700,Z2700⟩,⟨Z3641,(R Z7083 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4179,Z7225,(R u100 Z183 100)⟩,⟨(R Z1046 u22 22),(R Z5265 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,Z6016,Z2105,Z2105⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6624,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4658,(R Z7392 u116 116),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z5394 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2338,Z6147,Z2338,Z2338⟩,⟨(R u63 Z3242 63),Z6819,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,(R Z4851 u96 96),Z7582,Z691⟩,⟨Z1503,(R Z5559 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z6294 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,Z6971,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5107 u90 90),(R (R Z7820 u104 104) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),Z5833,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2765 38),Z6464,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3704,Z7105,Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33688 ok33688)
