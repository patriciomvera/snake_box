import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 972888576092618788) (lf 57349)) (node (lf 56628003266567) (lf 98965710602256) (lf 56628003266567) (lf 56628003266567)) (node (lf 5302214727) (lf 14362001492) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389300) (lf 122608834625596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1138699) (lf 107212048072720) (lf 828755793951522858) (lf 1138699)) (node (lf 63225878454323) (lf 13691486236) (lf 63225878454323) (lf 63225878454323)) (node (lf 1777753) (lf 1080983764853276756) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 1004421478253002834) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 981891933230809140) (lf 9003002001051137835064) (lf 12013723795)) (node (lf 66524816023607) (lf 16912449576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 801717705861644300) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 6789167505832317108232) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361549) (lf 13691543636) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119008) (lf 105565330604086) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044900) (lf 105014501015590) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 7453313345080875483148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3457393) (lf 6789167522324991524902) (lf 1204359)) (node (lf 57727112241161) (lf 1080976070419546128) (lf 57727112241161) (lf 57727112241161)) (node (lf 184725470445646) (lf 136354475212896) (lf 184725470445646) (lf 184725470445646)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 927848736091652124) (lf 990889780730888242) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 1008892084881096732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 118754504335448) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237127) (lf 1116992774085738550) (lf 115455700910140) (lf 1237127)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 105012756545548) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 828737105206640648) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 117660831105108) (lf 1319063) (lf 1319063)) (node (lf 125907840311429) (lf 8265006138411358617658) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250155) (lf 105014501408806) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 1098955282677825548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 3219847) (lf 9002812839971183280166) (lf 1122437)) (node (lf 12550758539) (lf 864776894657396764) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 981902380201885782) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 1098986074036666436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 1335336) (lf 945857082320977976) (lf 1171471)) (node (lf 12416622771) (lf 963869282075574312) (lf 12416622771) (lf 12416622771)) (node (lf 68725718605909) (lf 1004403881100640264) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 134155384815724) (lf 974943) (lf 974943))) (node (node (lf 1777825) (lf 1135009371618508858) (lf 8117477227315245695044) (lf 1777825)) (node (lf 9224227823600260169882) (lf 918834391621746740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 107758515421220) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 882780301003620360) (lf 3490079) (lf 3490079))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 12885590080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 97860561813540) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 13691543619) (lf 91266713354278) (lf 13355835527)) (node (lf 16040452263) (lf 918834390011133980) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230532) (lf 1080977167783460942) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153058410315284696) (lf 1099000917913403462) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1140957193) (lf 107214061338670) (lf 891813888537444408) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 1135009369000722472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218701) (lf 1004421473286946824) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445859000902036996286) (lf 972852292208590856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1671331) (lf 9002956972751445442630) (lf 12550627475)) (node (lf 516155) (lf 131953475846196) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 122610311200804) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 747674506507878412) (lf 3522863) (lf 3522863))) (node (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 9298276011418640646208) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 1004413779926663224) (lf 7718199347) (lf 7718199347)) (node (lf 3539291) (lf 108856349261860) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548869) (lf 3211625) (lf 990907372917112868) (lf 548869)) (node (lf 127005338427527) (lf 8265006115321614434320) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 16643981396) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320629) (lf 118760074313788) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5033517067) (lf 1116982327450206224) (lf 990885382684377130) (lf 5033517067)) (node (lf 63225878437907) (lf 119857237147676) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769429) (lf 1117015860944044116) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 122609640210514) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1135014320561684532) (lf 945863679390810172) (lf 14161436819)) (node (lf 66524279119913) (lf 131948912214056) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537184) (lf 882782499154460684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 6789203534629336137736) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832345229) (lf 119860459233370) (lf 14832345229) (lf 14832345229)) (node (lf 614467) (lf 113261912113206) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 1004410480183771174) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408193) (lf 9002839847275296391180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7748398214159633039398) (lf 1335435)) (node (lf 57728185999369) (lf 1008885487811330064) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 138555109113976) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896951) (lf 945863680263340100) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094371930116) (lf 981874339434151964) (lf 882803390479368242) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 9150566931048665137180) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 107764958093380) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946164) (lf 120953259155548) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429642899) (lf 13087752250) (lf 118754504278076) (lf 14429642899)) (node (lf 32439015923739) (lf 837765193840148526) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 122604942622732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 891787497708158984) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 123158389325908) (lf 1269911) (lf 1269911)) (node (lf 1026932878448541828) (lf 113262180548666) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314408036) (lf 882810541734133802) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 91263491948580) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 3441021) (lf 7453313359374526644262) (lf 1613957)) (node (lf 1400973) (lf 1008892084880736284) (lf 1400973) (lf 1400973)) (node (lf 51133264076883) (lf 1008926176989413466) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 1004413780866187334) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 10939433000) (lf 101162318004280) (lf 9731956875)) (node (lf 134152768102578) (lf 837769590141796392) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555767837) (lf 1004410478170505224) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 630578718649188360) (lf 2105583) (lf 2105583))) (node (node (lf 12416458889) (lf 13087801408) (lf 8117513256112264724548) (lf 12416458889)) (node (lf 33539064504349) (lf 102266661453876) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 122608834625572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 909801898499457032) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 1080987066810892384) (lf 1319069) (lf 1319069)) (node (lf 58829979639883) (lf 131954281152576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 972882534818578482) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 97863514603556) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7305658333200028598407) (lf 89619861667856) (lf 882796793678037030) (lf 7305658333200028598407)) (node (lf 1581231) (lf 102265050841116) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 8855401038958056620110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 972888576562495562) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731940489) (lf 878301994975412276) (lf 909828286778523704) (lf 9731940489)) (node (lf 135802102669479) (lf 1008911876090232872) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520908) (lf 122604674154504) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067553) (lf 1098953083654012936) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1597524) (lf 972888577166475338) (lf 14698373275)) (node (lf 1564859) (lf 1135019268364009524) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 12818677796) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 882782497342259212) (lf 3309875) (lf 3309875))) (node (node (lf 29139809902597) (lf 8855139796094808195088) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478159274122) (lf 14631403610) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 1004421476508172344) (lf 16443662515) (lf 16443662515)) (node (lf 3293533) (lf 120952453562404) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 118754504278052) (lf 155659)) (node (lf 1035923583015338118) (lf 117657408552976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 131955757547606) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205941) (lf 6980100156) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 9003001993354556440618) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 138548935098396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272279) (lf 8265123247394833252438) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366109) (lf 1098993770618060882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1482909) (lf 112162401181750) (lf 107759387836476) (lf 1482909)) (node (lf 12416639157) (lf 1008923970718318632) (lf 12416639157) (lf 12416639157)) (node (lf 1013431976714764448) (lf 909804096918732812) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195139) (lf 801715507442368520) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 138552156643452) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 945860936248999974) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 76973062193164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 9002776811174164250662) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 9150548910053085855760) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 1117005970976735310) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 990899676537126980) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 1080953531236483100) (lf 972875383026942002) (lf 9731940485)) (node (lf 64325524299827) (lf 9298275991627431346204) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 105012487553032) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468896988) (lf 1098999263142862940) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1237129) (lf 927848738104918074) (lf 7248609340) (lf 1237129)) (node (lf 94905178124558541550600218) (lf 13691633710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 105014769303588) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 74773770502152) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 138551552344148) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 138550948364346) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868452) (lf 105014769811498) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178833) (lf 990883183660941348) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 828753598149492774) (lf 2617319431)) (node (lf 61026049810471) (lf 6715425576528734748700) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 1117015866581385312) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950812216) (lf 1004423676470984774) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 131952334995496) (lf 8117450199120411656248) (lf 11745222795)) (node (lf 31339772698647) (lf 1008906378532012072) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839366271999406669852) (lf 909832137216704520) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056431) (lf 630578721870413832) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 105564055699520) (lf 972885278900027460) (lf 1269787)) (node (lf 68723839311925) (lf 918839889179967540) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 115461539381284) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 8117513223126915891208) (lf 3424553) (lf 3424553))) (node (node (lf 1581217) (lf 1135030262339436640) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 1135019269169315904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 97863783407666) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 891813885987192868) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740061023700435124228) (lf 878304191582781456) (lf 972868785957175334) (lf 9740061023700435124228)) (node (lf 1581201) (lf 9150422815860589019164) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 8855419053356566134862) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 111063493050442) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422740499) (lf 13087703092) (lf 8117513249515194957880) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 1671208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232406172) (lf 1098983321566609416) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658034753) (lf 747672308961034248) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537319477261) (lf 15033983072) (lf 9002984000946279481426) (lf 33537319477261)) (node (lf 70922862567481) (lf 9298140896832749518900) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911015) (lf 134148203995172) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1098955282677268492) (lf 3359031) (lf 3359031))) (node (node (lf 10773348921001831055364) (lf 9664004112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793800333) (lf 16913105020) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 122607895380024) (lf 16309182643) (lf 16309182643)) (node (lf 3408225) (lf 945863679390810148) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 7248609316) (lf 1204357)) (node (lf 22542605918217) (lf 136349106503696) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096335) (lf 131956025983066) (lf 7584096335) (lf 7584096335)) (node (lf 1135043461982863540) (lf 134155384815676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13624369291) (lf 13087506460) (lf 828760194950823986) (lf 13624369291)) (node (lf 133603213615283) (lf 1008918477186793500) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 118760074444888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 972888576092618812) (lf 3691175955)) (node (lf 12953526453) (lf 1080987063388209192) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 972854491702034444) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7453313342881852227592) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 981897981551394894) (lf 778267) (lf 778267)) (node (lf 1459212463387459588) (lf 8043744286519220420662) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7181262891) (lf 1004423674323501094) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 9002920912068589207564) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 7969795171841569341478) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 9298167898639304491024) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 123158993305684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 122608700686404) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 1135014318951071772) (lf 1098976173398786098) (lf 10537246853)) (node (lf 64325255864357) (lf 837768490630152232) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 134153237332072) (lf 1056863) (lf 1056863))) (node (node (lf 14563860617) (lf 1008908582051905594) (lf 8117459212916736180292) (lf 14563860617)) (node (lf 855786745484361882) (lf 136351119769646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 122607894986788) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 7748515291257270468616) (lf 3473693) (lf 3473693))) (node (node (lf 1826959) (lf 1080981571400237142) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 9298167921729048674362) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727)) (node (lf 3293521) (lf 93462515236900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 945847186716327974) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 918833290499489820) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 1135043459230433400) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554777) (lf 108864469827654) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892968591) (lf 11678277678) (lf 7453376419664914595896) (lf 13892968591)) (node (lf 65424633258007) (lf 12482723880) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 945830694914506760) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 828737101985251336) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 1080969474624847936) (lf 1098986069003403332) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 12080283700) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315693605) (lf 118753631862820) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 990866691792273416) (lf 3359023) (lf 3359023))) (node (node (lf 1335331) (lf 1135039058432458864) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 1116998268757901376) (lf 129206509478091) (lf 129206509478091)) (node (lf 17181843694) (lf 122607895019576) (lf 17181843694) (lf 17181843694)) (node (lf 3359067) (lf 101162049536036) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188972292932182020) (lf 13087408144) (lf 9003001991155533185062) (lf 1188972292932182020)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 981902372551442516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 122609103372362) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 107214463991860) (lf 972878681830260792) (lf 1237139)) (node (lf 35737953558581) (lf 14630469672) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 76972189581324) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 8117315064743311228936) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020239958042) (lf 16912769148) (lf 118754504409176) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 837769591886659638) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1108016365720617126) (lf 801731999512805414) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277113) (lf 6789203536828359393292) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 1080943082922639376) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027404) (lf 123159127523406) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867061) (lf 1099000916973879352) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539297) (lf 107759387836452) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 111057654333476) (lf 90117)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 14630469716) (lf 7449731147) (lf 7449731147)) (node (lf 112434528969722038816768052) (lf 122609103093820) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1812045835) (lf 963877532305375248) (lf 7453313361573549899818) (lf 1812045835)) (node (lf 32439284424723) (lf 113260167282716) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348821) (lf 1117012562409111636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 990907373118521426) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 101162318364728) (lf 14161207443)) (node (lf 66524279136297) (lf 1008919572671741992) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 1004403881369075724) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 765686707470549000) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 13691805780) (lf 14832345243) (lf 14832345243)) (node (lf 1597507) (lf 918839889314185270) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 122606687060006) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277117) (lf 7969822179145682452492) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335431) (lf 3482023) (lf 765703200144965670) (lf 1335431)) (node (lf 31338833158153) (lf 1117004867438575632) (lf 31338833158153) (lf 31338833158153)) (node (lf 184724396556304) (lf 138553498501216) (lf 184724396556304) (lf 184724396556304)) (node (lf 8121147495) (lf 909834883244310596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206973497100812292) (lf 89620667334684) (lf 97863514685490) (lf 1206973497100812292)) (node (lf 8929061900174174208146) (lf 1134992876326518812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 9298276025712291807322) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 122610042896472) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1499287) (lf 1135007172595253302) (lf 1098993765584617532) (lf 1499287)) (node (lf 33539064487979) (lf 9297969756748374245422) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 76972794044428) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 828737105475076104) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 119857706909780) (lf 1319055) (lf 1319055)) (node (lf 125358017388738) (lf 9150449853951027707962) (lf 125358017388738) (lf 125358017388738)) (node (lf 15772246187) (lf 91266713640998) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 765703198936973348) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 828753594928267302) (lf 13221568645)) (node (lf 15772115115) (lf 10469310492) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 1080981572004216918) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 1098986069003329604) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 548904) (lf 972878680487854136) (lf 3154255887)) (node (lf 134702591025331) (lf 981883680853491752) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398294557) (lf 122604673794056) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 630578717038575624) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1515657) (lf 1135009369000796218) (lf 909834883848290372) (lf 1515657)) (node (lf 35738222026805) (lf 819754093865517108) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002893888271801679880) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 117660629778496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 891817741525762098) (lf 16175194287) (lf 16175194287)) (node (lf 3391829) (lf 882803388063301668) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 123156241842243) (lf 1098969576328626214) (lf 11208417415)) (node (lf 96218744414351) (lf 819740899725983772) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1117005965339295822) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 945866978798223434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035172900632860393480) (lf 981891932828155950) (lf 9002902921859335503928) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 12885426216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890863261) (lf 1004423672310235144) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105473) (lf 990866690986508296) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1671363) (lf 9003002008747719229510) (lf 14698111123)) (node (lf 516151) (lf 136351522422836) (lf 516151) (lf 516151)) (node (lf 16376438980) (lf 12818645028) (lf 16376438980) (lf 16376438980)) (node (lf 3162419) (lf 801717702841630732) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 85771570872336) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 13826097230) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 945860937456959544) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 111055640952868) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 90119) (lf 3228009) (lf 1098993765584617508) (lf 90119)) (node (lf 127005875298439) (lf 13691387920) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532717199) (lf 16912449620) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 122610042732604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 1134996725959720976) (lf 93465468174378) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 123155772080156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12691900407449987498068) (lf 1135030259721961556) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9298289549712696230074) (lf 115455969452114) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286291) (lf 837769597188259894) (lf 972885277557686332) (lf 1286291)) (node (lf 66524816023593) (lf 136347495596072) (lf 66524816023593) (lf 66524816023593)) (node (lf 141302345474265) (lf 1004410478438940684) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248821441) (lf 801715504489578504) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 123158993854560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1004411579695415334) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 891789696731414540) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3309941) (lf 8117333095634495160358) (lf 1597579)) (node (lf 10920940896786378440712) (lf 1080943082922999824) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63227757764691) (lf 113263388557390) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986798647) (lf 1004418178778546244) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940491) (lf 981891931620196380) (lf 9002893911361545863218) (lf 9731940491)) (node (lf 31339638579237) (lf 9298140883638609985564) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139035) (lf 12818677855) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 122610311299164) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159239) (lf 112162669617210) (lf 1098997064119550012) (lf 12282159239)) (node (lf 67623924949035) (lf 9297996778346138517550) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1099000914021089292) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 909801896486076424) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 131948912214051) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 119859250413626) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 882798991828877354) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 882796790993436708) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7969822193439333613606) (lf 1105927)) (node (lf 1392780) (lf 1116978477548240924) (lf 1392780) (lf 1392780)) (node (lf 48933972369477) (lf 1080983771027472474) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 1004418178912763974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956871) (lf 117658683621416) (lf 1098979471933276216) (lf 9731956871)) (node (lf 1499191) (lf 864791188308672552) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 7231754255613330292744) (lf 2105567) (lf 2105567))) (node (node (lf 14563942537) (lf 112163072270400) (lf 9002956971651933814852) (lf 14563942537)) (node (lf 68723570860085) (lf 918836590645035060) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 111063492804644) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 909801898767892488) (lf 3309861) (lf 3309861))) (node (node (lf 12953329821) (lf 1080987068958376032) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 136352327729216) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 1004421476105519154) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 1098976173398310948) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 9002893904764476096550) (lf 1122313)) (node (lf 1433745) (lf 837755298235498524) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 9150548944137946316878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410180837560) (lf 1004421477716131914) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10805715085) (lf 837768497676632116) (lf 909828287046959160) (lf 10805715085)) (node (lf 135801968418983) (lf 1080969471201902632) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008927827197264028) (lf 105012488142856) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658067521) (lf 6272640657369000624136) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 14362894422) (lf 9002983996548232970314) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1135006070466052148) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 7248535588) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 972854491231846412) (lf 3326259) (lf 3326259))) (node (node (lf 55528894308389) (lf 9297861653864642740240) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849541) (lf 15034056800) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 1004423675531460664) (lf 16577880243) (lf 16577880243)) (node (lf 3342685) (lf 6979813412) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 1098997064119549988) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 119856431841296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 136353804124246) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664461493) (lf 14966128700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 828760191998033970) (lf 11476787339)) (node (lf 102816619602099) (lf 112160655704092) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711885015) (lf 8855419057754612645974) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 1099000918718709842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1482885) (lf 112163273752630) (lf 1098986069003108412) (lf 1482885)) (node (lf 136901614297269) (lf 1117010363385823272) (lf 136901614297269) (lf 136901614297269)) (node (lf 9445746397716005191840) (lf 945832893937762316) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 9002812823478508863496) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 138552156905596) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1004418176765280294) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 1098955282677465100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3408249) (lf 801731997163995174) (lf 872488965)) (node (lf 10994520702000933650442) (lf 8265123208911926280208) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222141603906) (lf 1135020369486250062) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 1004423676336767044) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 1080971123422527516) (lf 9002983983354093436978) (lf 10537279629)) (node (lf 64324987412517) (lf 864786790262095912) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 122604673597448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 12818677864) (lf 1056891) (lf 1056891))) (node (node (lf 1515671) (lf 102265520816186) (lf 134148204068924) (lf 1515671)) (node (lf 102816351084699) (lf 11677630510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 74774038937608) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 1135019268766662714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 93465468461098) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 91266444738596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 9002839861568947552294) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 6862999529118679597084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158341) (lf 1135030265090900064) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643491687329514818043960) (lf 108864469794886) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892706443) (lf 136350381572136) (lf 882806689014251576) (lf 13892706443)) (node (lf 65424767508519) (lf 1116992771199516712) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492374438441861148) (lf 909801897895477256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056415) (lf 747672307484622856) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 963875884313002048) (lf 9002983993249698086980) (lf 3959660571)) (node (lf 68723839311901) (lf 9298023803242437673012) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 115455096930340) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 9002956938666584981512) (lf 3162411) (lf 3162411))) (node (node (lf 1843361) (lf 1135030264486920288) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 9150512907644345892928) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 1098983324385181746) (lf 7584194665) (lf 7584194665)) (node (lf 3211609) (lf 909828284765110308) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1188959098322862084) (lf 864780748316999696) (lf 9002983976757023670310) (lf 1188959098322862084)) (node (lf 1974465) (lf 9297996768450533867548) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 8855446074954330406990) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 111057654505546) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422773267) (lf 112162266964020) (lf 9002956965054864048184) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 13825065000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1098953083654496264) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 7231871349203642138632) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 16107462768) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 9298167918430513791028) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 134155384815652) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 6789149493632830849036) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 112159850037264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120960038027460) (lf 13825114190) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 101162318291000) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 972885277557686308) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 134148204068900) (lf 1335429)) (node (lf 57727112241189) (lf 138548129792016) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510206993) (lf 136354072559706) (lf 6510206993) (lf 6510206993)) (node (lf 1117027414004498612) (lf 891820491177246788) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13624500363) (lf 112161126055964) (lf 9002839868166017318962) (lf 13624500363)) (node (lf 133603213631667) (lf 1135019266753396764) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 9150593984532266614870) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 118754235899992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175943) (lf 1008906383028650038) (lf 990902974870536252) (lf 3691175943)) (node (lf 16711622837) (lf 1117015860944044072) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 1004421473555382284) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 7748461248061741924360) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 105565599039546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 105014501376038) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 972854492306014220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 8117369124431514189862) (lf 4630618117)) (node (lf 12550791339) (lf 810733698323644444) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 131955086458964) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 107764958199876) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758472325) (lf 98966985670696) (lf 882806686598266936) (lf 13758472325)) (node (lf 64325524299813) (lf 864790088797028392) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555817045) (lf 860285394489851912) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 134148204068959) (lf 1007735) (lf 1007735))) (node (node (lf 14564139159) (lf 1008913531397734458) (lf 9002902928456405270596) (lf 14564139159)) (node (lf 1126004372998078634) (lf 138550143057966) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 12818284580) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 7969876220142187741192) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 1135024764781297750) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 9298276008120105762874) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 122607492366386) (lf 7449731119) (lf 7449731119)) (node (lf 3342673) (lf 972870983906312228) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 89620667195420) (lf 972868784883204134) (lf 11208302727)) (node (lf 11745452199) (lf 9297969746852769595420) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 963883575726997582) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 108858899685446) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7600842263877932630150) (lf 13087653934) (lf 7969885253729721565240) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 102260219002920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766861) (lf 1004418174752014344) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023615) (lf 74770817515528) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 1080971125838446656) (lf 1098986069003436100) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 117659824472116) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852564549) (lf 122610042732580) (lf 7852564549) (lf 7852564549)) (node (lf 3440943) (lf 9003001974662858768392) (lf 3440943) (lf 3440943))) (node (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 113813212455051) (lf 1135012667535818816) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990771) (lf 882810542673657912) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 101162317971492) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731907719) (lf 112161125957648) (lf 91266713714726) (lf 9731907719)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1008923970718318676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 1098989367538212938) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269907) (lf 963877534721294388) (lf 9002983986652628320312) (lf 1269907)) (node (lf 31339772813353) (lf 15033172008) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 122604942032908) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 747672311913824264) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280076) (lf 16913031292) (lf 1098997064119681112) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 8855274924974350483510) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 9002812825677532119052) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 1116971880478474256) (lf 56628003282983) (lf 56628003282983)) (node (lf 990904631520952460) (lf 131955220676686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305913909) (lf 107764957872188) (lf 66528305913909) (lf 66528305913909)) (node (lf 3162467) (lf 1098986069003108388) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 1098989367538040868) (lf 155653)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 15033172052) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676543674628493180980) (lf 115455096930364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 7969822195638356869162) (lf 2885787659)) (node (lf 63225878470707) (lf 10469670940) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 1135026961187029076) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1080962877555081268) (lf 1098979471933636664) (lf 12013756563)) (node (lf 35737953542185) (lf 1080977167783411752) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 122604942229516) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 765686710423339016) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813389) (lf 117661435977814) (lf 10805813389) (lf 10805813389)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 882810541465698342) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 8117396131735627300876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3178869) (lf 7231889380094826070054) (lf 1597575)) (node (lf 57728185999397) (lf 963849490866536464) (lf 57728185999397) (lf 57728185999397)) (node (lf 184725470298128) (lf 136355548954736) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094371930122) (lf 107212853379100) (lf 97863783120946) (lf 1206980094371930122)) (node (lf 8929061901273685835922) (lf 8043744272225569259548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 9298276029010826690656) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 1098997069152944216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1761431) (lf 864793393975787578) (lf 990910671452045372) (lf 1761431)) (node (lf 33539064422427) (lf 6863008546213539004462) (lf 33539064422427) (lf 33539064422427)) (node (lf 942147) (lf 122604942589964) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 9002839845076273135624) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 119859854393428) (lf 1564833) (lf 1564833)) (node (lf 112163408068740) (lf 9298023806540972556346) (lf 112163408068740) (lf 112163408068740)) (node (lf 1126030764498567338) (lf 122606687453222) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293511) (lf 801731996492808228) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155205) (lf 3391869) (lf 7231952430489609371686) (lf 1155205)) (node (lf 15771984011) (lf 85767544438812) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970752647314) (lf 1117010369023246422) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 1099000917779185732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239495) (lf 1597480) (lf 990893079265771576) (lf 3154239495)) (node (lf 16443154611) (lf 1008905279020367912) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605853) (lf 882810539452432392) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 6124949611188743929864) (lf 2105595) (lf 2105595))) (node (node (lf 1777801) (lf 1135014320964337722) (lf 9002920942854914785348) (lf 1777801)) (node (lf 35738222026781) (lf 9297978767246163886132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 108864469516324) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7969885227341442498568) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 1135026963804553306) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 119859653066816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 972875381952888868) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 734172510832263184) (lf 7969876236634862157862) (lf 13355901063)) (node (lf 131403384938639) (lf 9150404801462079504412) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 8043744299713359953998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812229816) (lf 1004418179181199434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731956877) (lf 1008913530592428078) (lf 7969903268128231079992) (lf 9731956877)) (node (lf 135802102669491) (lf 927847081589604392) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 105012488110088) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 74773770305544) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 13825761358) (lf 8117513259410799607882) (lf 12550627467)) (node (lf 516143) (lf 138550545711156) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 6980100132) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 828739301008506892) (lf 3227955) (lf 3227955))) (node (node (lf 1400995) (lf 8043483056850111528976) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1671252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 1004418177973239864) (lf 16846332147) (lf 16846332147)) (node (lf 3244381) (lf 115454224334884) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155655) (lf 3260777) (lf 990910671452045348) (lf 155655)) (node (lf 819750800901554310) (lf 113259361976336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 119861129461846) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028069) (lf 122610311200828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 89620666974236) (lf 882798992432857130) (lf 10403029131)) (node (lf 92487031319406406334308386) (lf 131951865233436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1549304248956297302) (lf 1117024657037197396) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2072701) (lf 122609640243282) (lf 2072701) (lf 2072701))) (node (node (lf 1482899) (lf 864791194952532022) (lf 990899676335603772) (lf 1482899)) (node (lf 11511308765289750364200) (lf 138546787287080) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 123709890961569) (lf 891789698409218060) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 7231925392399170682888) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 123158994116704) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 909832139229970470) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 990868890009960460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3342709) (lf 765703203097755686) (lf 1335443)) (node (lf 1400875) (lf 1116971880478834704) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1008919579919646798) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 972885278027612228) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 7969885250431186681906) (lf 10537246859)) (node (lf 64325255864371) (lf 9150593952646429409308) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 630578720997998600) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946140) (lf 120953527591004) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429642887) (lf 112163273785402) (lf 120953259130940) (lf 14429642887)) (node (lf 67623924883483) (lf 105564793733166) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925349) (lf 105014500835364) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 972852292208787464) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 131954482479188) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 123157785346106) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 891817740988891178) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 909818389160312868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 8117396146029278461990) (lf 1006706695)) (node (lf 1433647) (lf 1134992876326158364) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 1135026966556016730) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 1004421477447696454) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11745239183) (lf 119857706909736) (lf 7748515317645549535288) (lf 11745239183)) (node (lf 31339772796967) (lf 12214255656) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 891787499385962504) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 7453115184498247565320) (lf 2105535) (lf 2105535))) (node (node (lf 14564139169) (lf 927847087293972544) (lf 8117540277710028996676) (lf 14564139169)) (node (lf 68723570860061) (lf 9297996781644673400884) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 111057050353700) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 9002920909869565952008) (lf 3326245) (lf 3326245))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 138551351017536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 105015306682418) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 101159096746020) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541129293831) (lf 819744752043212816) (lf 7748542329347709157414) (lf 22541129293831)) (node (lf 1974447) (lf 8264979100320919928860) (lf 1974447) (lf 1974447)) (node (lf 119311441748167) (lf 9298122896727891165262) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 990902975072010314) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 864790095440904244) (lf 9002920936257845018680) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 1116998268757737512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 74774039224328) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 6567788562548890320904) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 14631329882) (lf 9003002010946742485066) (lf 1286173)) (node (lf 1564847) (lf 8043744285419708792884) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118569510) (lf 14966161444) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375413) (lf 76972793561100) (lf 3375413) (lf 3375413))) (node (node (lf 10773132748219717271556) (lf 819734300642836496) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 112713566560397) (lf 16107798640) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 105015709335608) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 7248248868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 120953259130916) (lf 1106053)) (node (lf 8486322024707295297670) (lf 123154966773776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 138552827412566) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 14966161468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 864780749122306076) (lf 7231952437086679138354) (lf 13624270987)) (node (lf 133602945179827) (lf 963882480913006620) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950553) (lf 9150566962934502342742) (lf 16711950553) (lf 16711950553)) (node (lf 68727329235005) (lf 990910678095855704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98966516678788) (lf 927848737836482614) (lf 972886377069330492) (lf 98966516678788)) (node (lf 12953526455) (lf 1008926169741606952) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564941984) (lf 1004418175020449804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 828737102253850632) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 113262784577614) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 963882482657837110) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1004421475300212774) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 7969876222341210996748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 7231925408891845099558) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 9298140877041540218896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 117661435084884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 107764958167108) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 1116982328255512604) (lf 9003001997752602951730) (lf 112710479126669)) (node (lf 33538930286629) (lf 11677319208) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 860278797419986952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 7248609375) (lf 1056887) (lf 1056887))) (node (node (lf 1777815) (lf 981886984287633466) (lf 134148204101692) (lf 1777815)) (node (lf 138001260109979) (lf 123156980039726) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1098953083654209544) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 1008923975214694486) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 1135009369000935482) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 122606955855914) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 91266713174052) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 882796790993616934) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 7084360458003596869660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076869) (lf 1117024662674407536) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 108858631249990) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 138549404860456) (lf 882806689282687032) (lf 11745222791)) (node (lf 30239992635415) (lf 1135007169977434152) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977997) (lf 1004413776705437704) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 765686706262540296) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 9003002007648207601732) (lf 6107144219)) (node (lf 68723570810909) (lf 13691682868) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 122609640030244) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 972852293282758664) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 1117024659922944112) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 1008911876090396736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969261) (lf 1099000916571226162) (lf 8657969261) (lf 8657969261)) (node (lf 3277145) (lf 972878680487821348) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 878307490117713936) (lf 990883184466690086) (lf 9740061023700435124228)) (node (lf 1974417) (lf 105563585773596) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 9298167932724164952142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 122609103339594) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570256915) (lf 112163273736244) (lf 8117540271112959230008) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 688168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 7453232278088559411208) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962124) (lf 16107724912) (lf 1098993765584797778) (lf 10478020867438799962124)) (node (lf 11806492703664705601592) (lf 7084387493895012302902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 860280998456541222) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 747674507984289804) (lf 3473719) (lf 3473719))) (node (node (lf 10773348927598900822020) (lf 927820693310341136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 990904631520952460) (lf 117661569302606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306159669) (lf 122607895412792) (lf 66528306159669) (lf 66528306159669)) (node (lf 3490145) (lf 990899676335603748) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 134148204101668) (lf 1597573)) (node (lf 31338833174537) (lf 927853683088670736) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583948817) (lf 138553095848026) (lf 7583948817) (lf 7583948817)) (node (lf 1135041812513980596) (lf 891820484734795844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1155085) (lf 112163273539612) (lf 882803388063383602) (lf 1155085)) (node (lf 6863008549520194945170) (lf 9150512887853136592924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104575551798932480008470554) (lf 8855446081551400173658) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 122610042863704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 111057654333500) (lf 5838921751)) (node (lf 16711688377) (lf 1135030259721961512) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 990868890211549196) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 7969822176946659196936) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 918839889582620730) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 91266445205542) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 9002983962463372509196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 801732000116785190) (lf 4630814725)) (node (lf 11745452171) (lf 819740897712603164) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 136353133035604) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 107759388057668) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758603405) (lf 102265520603176) (lf 891813885987225656) (lf 13758603405)) (node (lf 11363716799950966136882) (lf 12080021544) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057755) (lf 1004400582565707784) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 134155384815720) (lf 1007711) (lf 1007711))) (node (node (lf 1319049) (lf 1080966176089964602) (lf 7748542345840383574084) (lf 1319049)) (node (lf 1126004372998078618) (lf 6863008549512073887796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 14965768228) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8117450172732132589576) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 13691781184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 93465468026916) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 10939293736) (lf 990883183661121574) (lf 13355786375)) (node (lf 11745452175) (lf 6863008536317934354460) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262711230546) (lf 981897974504915022) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303956283609) (lf 122608834936902) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 112163273687086) (lf 8117459206319666413624) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1008908577555300392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733389981) (lf 972882532000006152) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 882780298319003656) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 1116998271643877440) (lf 9002920943954426413126) (lf 12550643867)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 120959097602084) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 74774039298056) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 129207314784459) (lf 8043744292016778559552) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 1004410481391730744) (lf 7852679251) (lf 7852679251)) (node (lf 3440987) (lf 1098979471933243428) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9731907717) (lf 112163273441296) (lf 1098969576328986662) (lf 9731907717)) (node (lf 32439284441139) (lf 9150449837458353291292) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 1080981565829988436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 1099000918181838922) (lf 16980599003) (lf 16980599003))) (node (node (lf 1466515) (lf 981883680853491747) (lf 990893080071340088) (lf 1466515)) (node (lf 66524279136309) (lf 16107044904) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 860278797688422412) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 747672312182259720) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164998020038606860) (lf 113263389466702) (lf 1098997064119713880) (lf 10478164998020038606860)) (node (lf 12953526433) (lf 9150422830154240180278) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243881) (lf 860288695038050342) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 828739301277106188) (lf 3391803) (lf 3391803))) (node (node (lf 30239724199943) (lf 1134986279256391696) (lf 30239724199943) (lf 30239724199943)) (node (lf 120960037978252) (lf 136353267253326) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727329169461) (lf 107758515421244) (lf 68727329169461) (lf 68727329169461)) (node (lf 3195235) (lf 972886377069330468) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 972892974139195428) (lf 286725)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 16107044948) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 122609640030268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 1008895936393117712) (lf 828755796904312874) (lf 5033271307)) (node (lf 63225610002451) (lf 117658213859356) (lf 63225610002451) (lf 63225610002451)) (node (lf 66526963769431) (lf 1080987063388209236) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 115455701016658) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1135006070465912884) (lf 1098979471933669432) (lf 14161240211)) (node (lf 66524816023605) (lf 123151745450024) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321753) (lf 882810539720867852) (lf 6510321753) (lf 6510321753)) (node (lf 17248952545) (lf 765686710691774472) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832378013) (lf 119860458971226) (lf 14832378013) (lf 14832378013)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 882796792805621798) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 828739304229896204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3228021) (lf 7453250308979743342630) (lf 1204363)) (node (lf 57727112224777) (lf 981863889644453904) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 138554572243056) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 945863686705791044) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094170578948) (lf 963859940924637212) (lf 1098976173398392882) (lf 1206980094170578948)) (node (lf 1482805) (lf 8265123215508996046876) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 12818571300) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 1099000919121363032) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159251) (lf 12483584058) (lf 118754235842620) (lf 12282159251)) (node (lf 67624059232299) (lf 100067235512366) (lf 67624059232299) (lf 67624059232299)) (node (lf 942115) (lf 76973062479884) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 882780298319200264) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 123156241842260) (lf 1826977) (lf 1826977)) (node (lf 125357547602052) (lf 13691732026) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 828753594659684388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 981870486713860124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1135024767532761174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 909835982755938374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 13691543592) (lf 101162049568824) (lf 5301985295)) (node (lf 16443187381) (lf 1135006070465789992) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057749) (lf 882780300131205128) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591))) (node (node (lf 1777849) (lf 12886237248) (lf 7969939303522319876164) (lf 1777849)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 108858027065380) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 7969903241739952013320) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 1135026965952036954) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791)) (node (lf 3490133) (lf 990889780730806308) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 882796793409601574) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 8265105228598277226574) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1121531563521802424) (lf 972888583004946506) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731956873) (lf 819754099167117364) (lf 8117477220718175928376) (lf 9731956873)) (node (lf 101717107859607) (lf 105558753935400) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053652125) (lf 74773770788872) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067569) (lf 74774038741000) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 13826023502) (lf 9002956974950468698186) (lf 14698111115)) (node (lf 1581247) (lf 112162266316852) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 14966128676) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 76969840771084) (lf 3277107) (lf 3277107))) (node (node (lf 1466531) (lf 8264843985735028801552) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 14362968150) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 972882535221231672) (lf 16443662547) (lf 16443662547)) (node (lf 3277149) (lf 118753161871396) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286727) (lf 3309929) (lf 118754235842596) (lf 286727)) (node (lf 1035927981531652258) (lf 9664364560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 123159664394326) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028021) (lf 12818645052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476770955) (lf 810737553593761820) (lf 909820590197129258) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 136349911810076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136904298930391) (lf 1135043453861691476) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926889558077) (lf 1098993765584617535) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1286277) (lf 13087719478) (lf 107759119401020) (lf 1286277)) (node (lf 106115288719541) (lf 981902372551442472) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942040) (lf 1004411577950584844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 7969795155348894924808) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 131955087138928) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1004413778718703654) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 76972793757708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3252619) (lf 765703203366191142) (lf 1597587)) (node (lf 32438747488267) (lf 8265105194513416765456) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 1080977173957705806) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 1004421477313478724) (lf 16712130803) (lf 16712130803))) (node (node (lf 13758472331) (lf 1008913529384468508) (lf 9002902918560800620594) (lf 13758472331)) (node (lf 33538661834789) (lf 9298167905236374257692) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 1004379691844468744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105000128732) (lf 122610311331932) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429905047) (lf 927843788759089210) (lf 1098999263142838332) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 864786791604420654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 122606686879780) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 990866690986704904) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 131953878499386) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441399517284) (lf 972882534281707562) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 972868784883023908) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 828753597881057318) (lf 1543577607)) (node (lf 25841409253391) (lf 95667980976156) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 1080987069562355808) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 990900776048754758) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 123156241842216) (lf 7969876246530466807864) (lf 13892722831)) (node (lf 31339772796951) (lf 100061195714600) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 1004411577682149384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 630578721601978376) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320429704) (lf 927848738507571264) (lf 972885278631592004) (lf 972878685320429704)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 122609103093796) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7969939270536971042824) (lf 3162407) (lf 3162407))) (node (node (lf 1319057) (lf 1117015865977405536) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 963882483328925760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 97863514972210) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490135) (lf 882806686598234148) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293829) (lf 837759150552727568) (lf 909818391442309158) (lf 22541129293829)) (node (lf 16174669969) (lf 8855274910680699322396) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415303) (lf 8265123242996786741326) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 1004423676739420234) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 12080930868) (lf 7969939296925250109496) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1135012667535654952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 122604674187272) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034785) (lf 6789149491433807593480) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025421) (lf 15033720928) (lf 8117540285406610391122) (lf 33537051025421)) (node (lf 1581121) (lf 9298122882434240004148) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 134153237332004) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 76973061996556) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927599102173218) (lf 864770297587630096) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121509793849485) (lf 16644669560) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315699) (lf 101162049855544) (lf 16846315699) (lf 16846315699)) (node (lf 3375457) (lf 134148203708452) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1098999263142838308) (lf 1138821)) (node (lf 31338833174565) (lf 131951059927056) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 123159932829786) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 134148203995196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476885643) (lf 10940022812) (lf 7969822200036403380274) (lf 11476885643)) (node (lf 102816485367955) (lf 981896879422521372) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354476007638) (lf 9298140915524447191126) (lf 136354476007638) (lf 136354476007638)) (node (lf 68726792364093) (lf 1004423677678944344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 107214598209590) (lf 108858631045180) (lf 1237015)) (node (lf 16711622839) (lf 1080983764853276712) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564909216) (lf 972882532268441612) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3252619) (lf 7231952413996934955016) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 1116992771199762486) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255266859) (lf 990896932522786854) (lf 8255266859) (lf 8255266859)) (node (lf 3227973) (lf 882782499758440460) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7453286337776762372134) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 9150593946049359642640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 119860458373204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 107759119622212) (lf 16577880279) (lf 16577880279))) (node (node (lf 13758505101) (lf 1134996726765027356) (lf 1098976173398753330) (lf 13758505101)) (node (lf 64325524332597) (lf 819754091852234792) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 1004393985495842824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 14966161512) (lf 1056879) (lf 1056879))) (node (node (lf 12416376969) (lf 981891933633462330) (lf 7969885260326791331908) (lf 12416376969)) (node (lf 138001260044443) (lf 131953073193006) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 105015708942372) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 7453367386077380771848) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 860288695843356722) (lf 7584210991) (lf 7584210991)) (node (lf 3260753) (lf 1098969576328445988) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 909818389160493094) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 98966515908636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 1135039061183922288) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955257345633878072) (lf 122608834904134) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706439) (lf 878300895061114926) (lf 9002893914660080746552) (lf 13892706439)) (node (lf 65424633258023) (lf 864793387331960872) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 945860934235734024) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 801715503818375176) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 107759388131396) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 113261777895476) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7315693637) (lf 118760074313764) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 9002983960264349253640) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 120410416455883) (lf 1080969471202066496) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 105015708975160) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342681) (lf 990893079265738788) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188972292462395396) (lf 10939924496) (lf 990883184735125542) (lf 1188972292462395396)) (node (lf 16174817425) (lf 918839887569354780) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571270) (lf 9298276019115222040654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 111057922941002) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 927848737702264884) (lf 972878681561825336) (lf 5570453523)) (node (lf 1515577) (lf 14362001448) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 105012755988492) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 7969741112153366380552) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875817996) (lf 16644595832) (lf 9003002018643323879512) (lf 10478164982626875817996)) (node (lf 96718788228421268288241696) (lf 918836590779252790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 860285396503117862) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 747674510937079820) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 1008885487810969616) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 119860592590926) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867093) (lf 1098983324787834936) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 107759119400996) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6567806593440074252326) (lf 1138823)) (node (lf 57728185999399) (lf 1008918476381487120) (lf 57728185999399) (lf 57728185999399)) (node (lf 7584096273) (lf 131956428636256) (lf 7584096273) (lf 7584096273)) (node (lf 1135043461982748852) (lf 1004411581708681284) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15944059559941) (lf 927831143905607708) (lf 972875381952970802) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 981870486714220572) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 118760074477656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237139) (lf 1080963977066709046) (lf 972892974139195452) (lf 1237139)) (node (lf 1116998273120780468) (lf 1135043453861691432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 1004423672578670604) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 8117396129536604045320) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 117653516222499) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 864793388674187322) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 122606687420454) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 76973062553612) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 801732000385220646) (lf 9463472261)) (node (lf 15772016811) (lf 837755296490520604) (lf 15772016811) (lf 15772016811)) (node (lf 1089990970954113218) (lf 138552156323924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 122608700719172) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 105564055535656) (lf 909828284765143096) (lf 7526974222789667537028)) (node (lf 11363716799950966136868) (lf 98961684070440) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 53332555816989) (lf 860288693024784392) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 134148204101727) (lf 974959) (lf 974959))) (node (node (lf 1515681) (lf 1080971125435793466) (lf 7969903274725300846660) (lf 1515681)) (node (lf 1126004372998013082) (lf 7084369478396991160372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 882780300735184904) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 113262583201856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 828760191729549348) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 1597475) (lf 91266444918822) (lf 11208351879)) (node (lf 11745419407) (lf 100066027552796) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879364) (lf 1008919572671791182) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283577) (lf 1098987168514957382) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973581) (lf 927848737299611694) (lf 891813888269008952) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1116994970222805032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 972852292678778888) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 909801896485879816) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1135012670153392192) (lf 8117513257211776352326) (lf 14698127515)) (node (lf 532543) (lf 123157382692916) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 120952655151140) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 1098953083654569992) (lf 3506479) (lf 3506479))) (node (node (lf 352291) (lf 702640709391581200) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 9298167925027583557696) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 1004411580903374904) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 107756703416356) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79174032212100) (lf 927848735286345744) (lf 9002812842170206535722) (lf 79174032212100)) (node (lf 63225610018867) (lf 9298023790048298139676) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 1008926169741606996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 972892981051457618) (lf 16980598971) (lf 16980598971))) (node (node (lf 1728659) (lf 981883685752750132) (lf 990893080339775544) (lf 1728659)) (node (lf 35737953558569) (lf 16643981352) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004393985764278284) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 9002758780282980319240) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164998020239958028) (lf 13690896419) (lf 134148204101736) (lf 10478164998020239958028)) (node (lf 17248559289) (lf 9297996782744185028662) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 1004403883113906214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 7231952416195958210572) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 95667175669776) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 138552290541646) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 122608700391484) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3260771) (lf 1098987168514752548) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p30794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c3ca51fb86be47ea919c037073548c617191a6a45f02441f14a1d883e106450e522d8f0e1d664288758a45706940db80ec8e6b211c39a522983a2489e092814ea3ef189c8fb52258cf619e42a4421183c60842911c09107c9469e0f191a6a44319f426f86aca43f0554250521d8b6e07e412c44138a060364209521b81220f9a90cc78d0feb1fdc3fa521786c60bfc8fdc1c706f547de1b181f90b6e09640cd82e0a3eb048c0e88315029d471633b8157065d205e2de86e0901317c408482a08ea714a48fd85ae8e9f154c0f9472184321c760f880750e331d1438bc8410e41081610290f68e1f3f548fa90fa8cd7014c03b4205840a3c7438b870e8ccf19ac36386668e2f00d47ea47138df61a9a387c2051e3a152c7ea90f9044e07c42e9854b0e8a1d1c38987171012205c2c285278a3e16aa292d2030e8d148633e86a688eb089c0f843a5806603840514205a38a43ec29985310a5e14ac6f38719003e009c04083a50a42148c29385dd0bbe43bc84b8fd521f21494872809b012242147c1803923ee1d0c387874f0ea608e438e832120960a9410d82cb040a015486d83c308ea11cc17945258e3243e48e290fb074a177487785250a460204013854b0a6214bc22284990ba60f4c8db85aaa41b1e5c2e98717102e16aa8f5c79f0f250e9687c8fd50e3247ac1d251ff8a5247ee409883f0ff547ae2c991ea874b471438c90fb21ca02447c18039074a412c38e87530e1e1d0c8fb471d8e32439404d90850b2a076c040801f0a6614ac11b824d04210e9638c80911f0600e404d90850b2a47142b181db003e005c2a585310a5615a410d81f10e861c3c3fd8529070e436c1e083db07491c668ff85330a62471487d8fd5241a1c748678043006203bc0ed854b0a5a03f484b85df23f607bc3a1870f0ec60a441909217210a091c38c825b20951c668e290fb23fe3f5490685330a621c748678043006203f484b81db0bbe152c87c91fb03de1d0c38780ff21de1c6422890f50ff60e2c2b485290b2643941f583a4a42f3f540ed91c521f647fc2998531241a1c748678043006203f484b85df01de152c87c91fb03de1d0c3878763051e0b2c07f90ef0ff60e2c29585950a5215a4109904a83df076c0f751fb9faa47fc299852b1bce37a410d91fb209507d60ed803903e91c663a487191052480486152158ba6484e2c985aaa41b14cc29882b3212e010407e80308e3b01049098fd5007a47fc299853100621d2c38e879b070a471487d854b2419484e7ea803d03b6152c0fa521183b6483e15d81f4a41b0e7c22980ff21dd482e2ca85aaa4131a4c2d651ffa186016c82581dd238a43ec2a58fd504360aec87c91ff03dd481e1cd85af240b1e5c901c82f102d47fe02d904b0436152c8ff520185761a4c30251ff8e8a1c4c404805d21b647f62b391f98ba616128e2d1f9238a3f542b090cf007a152c299852b1bce37a40f8821b044e412c78e805b23f7084412f91faa3db47b43a951fb8a6614c40208031027a03e28e2cfd50ac2433c01e83850a960e6c7ea90f90102007c2b090cf007a076c2a585330a561e4c3cd870f0e3a1d4c3a581f10436412c108825b049a471484251f98e961c743cd8fd50ac2433c01e83850a960e6a8fbc1db0a9607d48fac2bb218547ce31f812f05e147c601e8fd4a3df076c0fa51ed907e1e4a8f5d0f921ee152c29580810712174c8f585ab236e0f428f5c02b003e0ffc20083c121b547a600f801700fd479e09e8131037547961f883a8a3c717bc34482a2a3c318fc097847a8f531ea441f8726a3b713f428b45b18722476a2d6c5b10a3616b28efc13f026606ea8eec5930b5d476e2d1809b07c94766343833aa3af147c2c24007800e00148eb40f981f603e40dd44138b9a104a8c3c38d07491ac60c08185015a06ec07c91868d5f1abc36286b0a30f078c05f8031030206148c3519f83ce0b148cf51bd8012000c8de51d78bbe0a3a8eac50308251e963f687a4a3a720fc3d451d1871a0ea23cfc70f0f3d46d61c691b4a39f20fc3a951cd854e04528e5c027022947263d087aaa38f001c00191c58b2a08da8e1c12503751f0638c87c08003002400091c18ace0eca8dfc71310111d9e38c87668f431c4c3d051bd8b260f428ddc38d074d1ebe1e887578f5e1d5a8dcc5af236f1ea441f8812a36b15841d451b381fa04523d7c71d0f5d46c641f874e8eab1d944178754a35f03fc08a472f90461cba8d6c129025a00c2093c12b024e00c28d5c121023e00c28d4c67d02be12ca8d3c0670425469627f83d70825468e3bd885110850de61af837895db024c12e82468c3f0b0407e82a08c33187c297861895a72bb418382f9060a2b4a576d1a3170e0bec57651a385fa0c245654a25945a28a42438a24a3434684224845521994686867844f21dd467e07e85e9054146760d081a90315466e0e48123029d46660d181ab0315464622d844f21e507c60ed81f0a31f078c29b829b04293efe7df918f23223fbc15590a6a32f1b343628241067d3efe7df82b705520ad47e55195931210a44c251938d9a1b140ae833ca3230ab415c8fc0a31f463c7dfd19105620aec7df51919fba0abc84d518f9f9a424c15990caa31b431c2e990c8a3172fac20f8a0aa313017c8c3c0630375460e0239182a30b011408a518387da0ea28c0c1c706ed) (ReplayFast.packedGroup 6 0x77c11c423783be08da1eac38907a90ebe1c383ae876b0e1c1da42e186c60b82101c1dd040509661b2825884a70d9412943d187120f4216ec36305b90b6e1b182da84ab0d9412a41f383b607ca119c1df04650a460f08290851b0784146479186be46021bbc35f06ed0dd61af837486e70d7c1b9439b870a0e6a1cbc385072d10d61c5843487630e1c1d843b3870e0eca219c38b086510e61c58438893b13dc24e44a189ee12823c7c7910f1d1dde3c887768ec31e443b0419d8fee06723e3c7f70f8d1cee3fb873a8f0b1fdc3ef47318fee1cc23a6c7850e991cb63c2872c8e4b1e14392476b8f0a1daa009c7ed00251fa63f687e88f731fb43dc472b8fda1caa410c82310411d76411875c8f8b20dc3e2476f906e1dba3e6c8370f9920a642388448fb7211c3ed47c3908e1f0a3bec8470ef91ffe42887fe8e37214438d47d990a21f623e4c8510f911dee428877a8ee321443b8481f903e20a23f3c81f0fcd1f5640f87d48f07207c3c14779903e1de23f2c82f0fc91ed641787b48f5b20bc3d64729905e1ca23e9c8410fa51ece42087b28ff720fc3fd470d907e1c323dec83f0f791b0e42a86c2900b2164361480390a61b0a400c8570d851ffe42786c28adb20142b645298ffe14a23fec7fd0a511fee3fd85288e83200c294473f900214a20cec74103391c6e39f819c80271c6c00947158e2a004a388c71100251c363868012a59b0ff41f3520f83b61554907432f86c20cba198c3610661127e27b849e88cb13e4232446989f211a2233c4f908cd11ae27c846a879f0e241e743d387120f4a1e6c389079910de1c584368a1313d428452bb838e4aea955c36925550e9e1c683a68a2f13f428b528586ce4a12948c1e3252147961c691e4a4c31404930529b83ca4a6a943c369250d4a561c99294a4bb0c6493c52318aee48c28fdc6f723f5496e2cc925c81ab035492d522f872248ba223c5f1088d486e1c8921aa59715640fa51e383ce478a8e2c3612389488e1c89222a3b30da48ec51a989be46a2133c36d04cd105e2818416a3070e448c144af89fe12ba1d1c38d07450fa61c883e887c70e441f143e187220f8230fc1e70c3d10462818410881f140c20744158a061052177c36b05dd0bce1b582f285eb0dac17a443f872610fa1a0c36906810cee1b4833a86730da419c421383c6084a107c1e3041d08560f1821495db0794576429d83ce0a72150c1e7054111061c98440841b078c10643c3871e0f0a23fc50108fd11f6280847c88f7140423d42ed86d60bb2178c36b05e10a960f382a4853f079c14f42a383ce0a8a123c1e5048d0f161c783c487830e3c1e043bd871e0ef21dfc38f077d0f961c883e487cf0e441f344458726111223bc50108ed11e6280847887030d9c1c0451389fa144a95fc5c1234912de27f84b6896713fc25944b189fe12c225ac4ff0969144627e85108a1f13f4287451589fa145295ec38f257d4a6618b92bca51f0e4c94745478a8e4a628f0c50123c120260f38808a3e70dac8f951b5809246d2964c5370c2d1d4641b87508f9f1fdc3e74773906e1dca963c23b06714b161ce882b8f3620aa961c05f01a20842960c5750cc50996370826503754afe03385770789034606a80d100610e761c2839c8a7314e40128210a57b0dac31a812305e14aee27a86f70a11465e0b29196a5730d1495b44438726110a95bc4c925394ad60df834502a605e2959c167019206ea958c6ef09f24ab421487d90fb6214442387ef0f9649640c78468a55f1bbc24484c9254207043fc81790e7b1e4439e529d838e4a72956c1570cee10a424f52ab8cfe0cea588c489090a2c421d3c043074d4aa628084fd092d4a9e2df85bd0a914a961b5812305d94a8e3f98835906e20d2950c4f50382132428444438be2110a94fc6fb0d51110e0848442a53b13d437b850924320de294dc3910b46152294cc539004a084a94bc24b04b6083c1068535003e091a8f2c04723c90cf61b4833c87530fac1d4529581fe1112949d293089e11247f95293a00e11547f8529180b6084a947c4ff0a0210fa946c5750ae21b82945c23b06750a3e0f0828ea5130e4c07f8442a50f19fc19e48178df6205a942c6ff07014a0e1c98442a503159c029858700ee49fe40787238fda1c8a93ec1cf029d49ee09182f2a27744ec2009144a4f30d9c0e88380a4ef030c12c433f86d20cfa93ac3690cfe0cfa939c15d031549c637285f90d3549be2a88586a4db172c2e3854887330e141cc526b83be021411c45178e0e145a934c5510739499e8e78726a4cb1b3c3628668a4c71b9c34d5261824a11ea3d7c3890b321ebc92e525f80760e7a92ec1df011208e21cfc557073d1e6e3f6879a9eb7067c0d4814e9ea33d447ad84531e791a2e29a85370d15469e2bb91a6a4b71b54368820904cd49662448508a4af0d9c38581d7070149563858514a4a71bfc35652518b6e0d940618256a49f1bac1bb46b1817a02cc05686b100be00c2926c3850aae0e6a925c555006a4842924c0850749491e2aa86930b5d49162ac859503be02140fa8237239e1d0a921d2250df21b82920c38f0a0614041e2523d8e1648f291fc089046d1d8e41f8762a47b13f40eb8516a477073c91cc0cf01d9456e91c855d0ab2456a91ccff90aaa3fea223c109088d0b7e1b182dea46f00dc1cd8073246b)) (q (ReplayFast.packedGroup 6 0x34b452882a7282e503c6c25417a82e50660249186a82f34b452882a7282636141f583f11b42363467e85591aea00e49658087282b1d0c3a5874723a61cac90183d1014610742d554139a5a2944a08c2a7281f157ca06c03d23de502e3a594098f360e6aa03d34902f1501639580a6a807159c1d7521b8946486aa00c46d27ff01741e153fd811216641e953fb810e029a9fcc34506a62ed29fbc5d30b554fd62b091e4a7e7179c30a53f186d20dac944c1090be20a926bac595251235d29f4d2030b511ca60f6872901451d56001800504721d5414853e58ec220129edc34516994f6699c80a6a5130da41b6858d0b26091c04d8d8ca4d70c8c2ca926a8e531ca43a34a5583124612529ca5514a60d1c52d4d7d8ace49ba6bbc46d25112d062f080f7086929461b4836b27b234b49f2836b06ce29441558d7d063e050c3218cb51b3600d49ed81f106da0d9c9f44a519aee36041b58367167e0da459e86d50d9a0d1c1a28b4514a21ab42738b40a7c34f8418f53e59a5a15646d04d77a7ca050c6bb53ef8ac20e9a6bbccb51aee366a9f6c82d27d71d348f753e3809246ea6bbcd2d006a0d9c9f186431aee0db42a982270e9e4fa63a587450e4646fc03c858b268b03749a253e59afa35dc1b393e505fe2d3a9f3c5e725294f966bb8abca7c735dc1b5836716c60c7c6be830106062aea9f0c6cd0db64f7e9ef86629aef4f746bb8d2d055e36029efc1470cc14f761b4836b27054f6e1138d9aa7b34e0c6bb53d786d60db49eac05b04194f4e1a8883ea7a30d8433887fea79f4f3c5a7834716914f3e1a5835117354f2e9e593cda79a2fe420e8a14a79b107c20c8a0ca797285c5fd841b183d4f2601e8397278f4c2c0f853318bde4cc29e2c70725a54f0e0e981250a261b1c23e53c1835212da9dfc09501160fda9dec0350446157415c93bb80ee4ee638c81f28733014401b8077246a0e629dbc1690d1212ca94bc6e9252d4ed606480cb00614ece03e807b00614d4e37e9352a763054c338832e9083075c42053af839a144a9d6c1d523b50b86316811d05c14eae265817aa753132c58653a78abe0e725fecc2508322ff29d2c41915194e8e9d191030c9245fa9d1c6450c96441a9d0c12f08fd4e7e31286508207041c08181baa73b0da40ae81baa737057419f53999432309420e8bfca72f318c20d8a2ca72b17349c9c0d908294dee08e937aa723107c610538f854e4e0c7df538d86621df63be8788a5af071c96b4c519842286420d8bfc944731445114c5582ba4a1a628cc51083e31529c5c155098605e29c4c66f0d391e063c08178a3c71b3c8f182f0a70f02f4939538584fa47129c1c0fd05394e06097847ca6ff049423e52978a124a5c34d537d87260e44258537b8c5a0b7a9bcc3d726e54dde08e862d24a94dd60b181baa6e71b143649371896a4dbe0d591d4a6db4bf40bd47818e761e029b5c3610ef61c6c197811704f60bc29b4c155093d4d9e0d584b4a6cb46fc3fe53638e5a1e729b0d1bf0f294d7e0e6931c8d0f1a1c121833ea6bb010402c8030a6b7010c8c352e98cfa4ba29acc70725c14d5e83082191fd94d56296853d0c354d4e2708514a6a30734271931ca69f0c5492b534d86f24d2e0bd93498e761e32973c6fd25cd4d1e11d824aa68b174413c5343a6160e72968c6fd25a14d06092847ea63f054c98f415982b2056c018531f869a4c7a99fc5e725114cf60ae9274a6771b1c36786aca6731cb440e5337817a49cc0c586ad02b64cd633d824704954cce31b86e0a66317ac37042578b76095a997c1cb24e54cb62c3932ba37e1d12994c03b014d4c9e2d08246a64b19f426b86aca647054c1a2817aa5eb0d4c97a5321845a494298fc67106614c763838514a63715848dd51c38a02470a98cc6eb06f21a7498bc8290f114bee08792faa62b1244913531382be4ba2988d1bf10294c3e0239186a61b1bf427092d2a6171d343ce5309847e1692983c12705e54c1634484b6a60702c40558030a603048c17852ff808a02fa97ec73d10994bee0858030a5f3016c10852f78b86176297ac6eb06f14bce2bb83c2a5e306ac07652ef83a61442976c155098a4bae33784a0a5d30f5c25a52e789c24b82972d2cb25c714942d752e183a6145296fc1cd09c6145296ec3d702d21a2425a52db837e4b6637a8378a5a3139496852d78dee0de296ac0b707f94b4e0ea8514a5a3073428a52cf80b201fa963c1550cde4b0e214849ea56716ec12c47c18f821e62958c66f093d4ab60d8814ea52f20a43f8528b83a6476a93dc1cd23b549de1fe83f707ae13b2934c7ff0fdd016602b805903754966009873ea4ab0674400524f8b82105291fc5c10bb1208e3378822a46f1ba42658508a46704242f882a2a43f005401081148d630114358426586da099290bc1e3252d481e1c29206a4231894958520186d649ea8fbc385246d470618191f68e4300d4390518183c64b0a42cc6ef24b1215e2ae920090ab0da4963485389fe4aca428c4f72559213e01b9268902f19ec40b47af81121eba1d4c3910751211e1b29276908b0db4945484189fa495241fc35f249d0e7e1c2839e906f0e14919482f8b3248fa411c4f7243d1fde1c391c08fdb1574908474f83b61d3a3efc6f7242d0a2e0f0828a83db076c0f6437b86be0dea12bc36504ad08d60ef82348473) (ReplayFast.packedGroup 6 0x12d4a098d310d5a0da41b58d3b0d2e0c8c5bf4a618bce03fc2228d6906d21b7c366836b031234ec53084db0c2a14b40478d630bb234c42e9832316f529861b4836b06ce29845c1834516ed298e6998a6316870aa469d4a6384fe0b341b4836b06ce2d0c5c28b79022234ec1a28a6285030a049ee8cd7058a35ba678c34d173d335e1408cd719ee4f7469f87a51ad214f40478d310b2a4fc46a884530bba0a9c69d88278d2618144139203248d335e1408d3f0aae35a2140c2810abe32fe2ac8e3a90af006401380be8e9f014410c93ba8e431f0421a460380a21c82140c2811c6a0dac1b49383054e00f49f6836b06d24e0c16087a5233e4fc43a78cbf0c063ae442b8dd70c92051470448578bb6215c759408f86d20db40474603a7e20dac8cf8cbf007a0da49c182a704fe180c10b9342997f32fc748844b028a3a9265fc45908a6051473f474f86d60da49c182c1054e467c9f8827f0e9e335c028803d197e4eea3a7c03d197e4d0a301c36b06d24e0c16082a70f4a176c13d8d210e9e180a65fc27f042e086465f4cd799ae114c678474f86d60da49c182c127e209ec69084531bc50a069f8827f06d20dac10d93d7007a467c3d293830bb60a9c160874f0e961d243a28723103e46fc9f0828100a201da9f0c27f0ad249bc0a28c568503335c678828108a6180a9ebc36906d64f5c1539382a7af0da41b5938304fe086c0f78d0706da0d9c3a291bf27c233149eb85d101d209e29ebc27f0ad2086c2c193d7058a39029f0c27f0436014401a9416a7af191c1608dda997307bc292c5250b5529460298cb884ff09fc52886df0d9a17641b683671ce14d1605384c523b9472603a927f0b0939c605b82789cb31cac1d24e5386461d52000c401237a47240004e1b8ace16126e6c54d0ace174c2c293110b55370e8e483d094a329449eb86df0d9a0db41b3922b0bb209e26d6c20f0a5608346a5c015237535162f392829a5b1a5ca104d2186d637dc8cf8db699fb0c8c6d44ceb8a7a091a668c085010e36a4a098e2099970ae40f94cbb845200dc3ce872500ed09fe696827f1976154c2a88d3e997738d42af8d6284ff34b413f8a50997310041d94b978e9a07ba3d2c36906d61cfe07e82a4850f0bfc5cb428199e2191c65f427f84fe0a041538e71050e1cfc6b182b31b991cfe1538e710be60dac1b3873f1a660ab49f08d368e7f0a9c7388cfd06d60db41598cbb1b850a1e69f82b31b790a0667e836d06ce0a0470d8e351a7e159c9eb8cc500a6089c01a81f30e961d1439191bf00ea4d142c2428184fe33f4a1385df1a420a1c6a28e590502089ca14428199fa3964a06828119a21654a098dac850f34841438d6919d600f4113942507350a1e69085670bbe07841c2836906d60db465c93d71962014c01b820d041e007c29a82471a621654143873f1a961e9466583e49973177c1b4836b06da0a24113820d041e4f5c140801f0a6a16541238cb89a43358c75993d719ca394c69092cb261620daa13d42728163732a13d40b284d4d0e9a181f2a8170da41b5836d285a0832144c03d281607ca13fc36906d60db413f8289284e50aca16c021054a14dc107542b86d60db4106542799fa0dac1b68dbd1b8634cc65dc20d007a016c65d82272447507c0f84e7186d20dac1b68db1853e0a7429b802104290a261b4836b1d7237342f482c5053d09fe1b4836b06da07841448e351ac63acc1c293d719ca394c69088370f261e743a692cb04fe0834107801f0a6a159412387fb0b2a36c2729ccfd1ca6014c01e836b06da488c738820f06d20db429a8565050e36c4047c08f048d488e67e86df036e0dac1b6820f0a6a10549114ccb87fe0eca144c289284e332c9eb8cc49997332c675d3d719d5332ea068cca99a34f5c6684ccb807a332c3cf87fd8f260e6a140d40d070a0a040f087fd0f42332e67e836b06da083410793d70096007c29a8ccb19a20f941ff87f6a81b00f41c2828103c2164ca06827f2813502439f428199fa0dac1b685650ace085402d8cca84ff0da41b5828104fe2ddaa13c28927ae32c2144ccfd06d20dac1b69427044e08341078d3f1a8a35a4025801f0a6a159401b82471a620a1c6a583e507fe1fdc3cf8793106d0a1e2ca838503c20da41b5808907361e4c3fd870d05120a1c5bb542799fa509c70d8d45285239629e3d3c7073550a601e81f10e961e6c92654278dbe1b34a118d690bb2174c5f6541f806e507aa12c035278d508e01a81f1283f014ca0bc74b0e4601daa09c36906da36862d1809b048d34b6528836b06da34b4295820e9b3700d4159874e9b2f4cac2c24d91802a47426c6c59907a136163a181f29a5b34b45284d818aa64cb43a74d758e3207c2696c36b06da474400a820c99fb0dac1b68cb58aee019c10a4c5798ae32d475286471d3132d632586491d71315e6f38ded0c8a37da528d4131b0a29448da94170daa1b7c3668d9b0bb2368435385d31b02315a528cd2d1b4215646ba8d812372504c6c28d2d14a200e467e8da11aea06b4a0b86d507da12d46c68035196a000c6cb83d30936364494a852f074d29466d094131b0a34b452882a7283e33f41f68d8d1b0250862ac91ef0a4a47726c0d4171b02365aa0fcd751a5a1564a0b8d9714a20a9c9658747240616bc6c0c6971b01507600f80bea8370e749f5879ca82f))) (q (q (ReplayFast.packedGroup 6 0x13f428081a71cca39ac73784490a0e31ec2318e491b6a03b45148cd49b3f154c0fa4c8580760e743c9879d0f2e474c39692031909359e2b292411ca133a62f480fd058a0a8a642c0870b260f4c04393449903380c1578d8f1bc2371c171919e94530384514456b87de48ba1d9c0550ad60eca515c05d24811d966428c811ace1d948dc8e888ecb3adc5158e390aae4d0c218842f1be233a43b28793072d1d9675b8a2b1c72155c3b28e750b260e24280850323a60f442008e57257a01746cf924103ba15943fd4df19d6e28ac71c85570eca39d42c983890a02140c01b88370f26474c1e884011cae4af46cf81dd00a21c326b3cc850eca39d428183cb17e5321675b8a2b1c72155c3b28e750b264d0c9a68df123723a24214844b1d3a05146748037106e359c3c9879d23a61c941e9800b00ed28ae7098c8514563aae36986cb09fa13fc1f886a909d128ae36e86cb0bb246e474493431d5610a43b28e75037213f40d385031456317c6438401083a395c9478a2894571b7436585d923723a249a18eab08521d9473a81b9034e3af420084190836395c515928f9b6a03b275ec50317e53aae8dc8e891c263af436586d9190211346928e9c9903140c27f8c5d09fa31fc36e86cb0bb23202642d1b91d12384c75e8eb70eca39d436986cb09fe3aac353845109361a446424d678446359a709c56127c536d62808503231d320620c8c809a4b051c33192a88ecb140427f87651d12140c69283e9004e1102692c7651d1214f49474765a686140c27f93dd1a4a48bc1f6809107d214d49d283ef1d5638e42278eb70aae4eec6da8595028a33a401b924d0f2e480c3b28e12a74b14042818e9d077a4e92709ceb7017a4f8434b8e12a7c313f427f8aa3190a12fc64553dda7764f5e04e824aa77713fc28185a38136168c1f443e387d60f8a8e8c68d09d92ff65fe8c2087c713fc28183e307c2005c29691d08bff207c2ff44478a0213fc22353af803e0fa29d3c21907314e962318e5684af031c12b53a18da61b2c8da86a8a69b051c8dc934d1d391f4e3e98794a6874d0c27e85030a022844607841b17e94d0e13a9342a69b112c7445343a68614046085343a69a14042819342a69b13f42808c0ea68710645fa532b89fa140427f85031922324c20c8c64a5e71bd41ba52f1a62e1a6a8dcc50109fe46e290dc5e7251d46e607f8440888f0e4c2234d0f9a1e4af467f518f80ba0efa272c6fd09ca4eba54fc4bd153d3ae63448169067d3ace03392f29d2313d426385f710b24a8c3284e35a74a2a0a6f1c7010cd1375e9b085849adf067c9784d6985c6463c1504d5d810e164ca0a44358e02198436b85d8801b10d400683b49aa347fc9fb4d31884e12e46984d338cfa12ba698c4af093630da690c537042533de2d183e699cb15348fe932b03e10536396881d242903d607080a88147021c0514083871603d4041870c8277053409d81ba99af057c25b4cb180160e92653c0870b260f425dac56700a60eca528c56714a12e7e1718212970f19fc3544b8385c60a825bfc12508f12df636786c716f7184c3544b798c7e4e825a1c0870b2646e41e84a65807200d476547678482059419c475581ee0abc1488a6523dd14763aa851d03de1d0c8e7876316851d5614687550ece1d240f64b7784fe086c10c814319c92dd62f384a325292d0e146828b0a46004411c4b3d807a157ca0d4b29807a4e9a592c55f007a47ba590c6f115bf0ddc0fd865094cb1d8c3a14a63837e4d32530c1bf0dea4d323a0c27f03ba0da41b681ff03fa1d04386858d0102091a41ec0110521209e2ca85ae8ecb1a342d741fb8f1e20f2079cb2101e62cf2047c2811a7e33dc0fd808f1a7634dc699836b06ce1d940a38d57104e298413e83431709298669f81471aae209c69d86d506d21b341b38b9f069e0d445358bb503121ab2413c045089611546a88d5d01fe062408a476586d234ec1408d331a7e33dc0fd808f049234c4191836b167a09fc1b68b2101e707e455c408f9a7634dc69982a7058e35bc2ad85df14c603cc698808f1ad2163441340f39a6e0b1c6b78a630bbe156c1538d3b0daa0da4366832314c203cc5328605104a1d8c146876503121aac5da47659a760c8c69b8ca704fe0da41b6836716522e7c535824f037e0c6c3b24a6586d20d9c34a8d5d031229ac1a98b9e94c30c8c2ef82910ec620945304a6388b2051c6ab4a618c0a1a4c6b44a5d87de486a3b5c2910ed61d023b4c6f10ca220f43c7837a8ecb09fc1ae82d503f206743c6836906ce2b5c56f828f8de20dea0fdccf714c607ec699827f059a0da41b58d3b049234c41918b7f040206246ae86971ad107ee0fd8d3304fe0b3417b836906d60d9c69d876505920a3c3078d5116fa2e1c22783451aba06245324765855209fc166836906d62cf419182491a610a3e69982c90c1e29820fdcd331686190c0228d3304fe0b3417b81fb1ade114c22d8d511aba03fc0c482c9022907ee6b48a611aa2178407b844b089e0a3c6ab8d5d0ed21d943b381890e46480c0fd8d3b04020c8c698808f0a5314b429e861484030da41b5836716ea2dfc1a98a5c83f7155c1c2827f03ba0da41b5836d0d1a34ec5bb8d310b2a0c8c2948b250eaa08040fd814500ee32c25bbc557011e16342d74a619ad21b5436681ad01fe179c2228a611aba) (ReplayFast.packedGroup 6 0x69c954814e973f0b8c1508021173d4aa62b38569255230ec8cf82e31b1615946ef52a9952e15a42b3830d1b070aec6c1520d8ace15a469881472419371628085031b8948362b38569061a06d428086d90a0636149068c3b152e0aac70092bd05e64a3e8cf8d7a9c030c342b38a97056a3802906c30d05722a5a186c5670ad20c3490681471a6149be11381f2a483089c54b520d8ace15a49068c3b0c8a120436c86cb0cc20f241868a9702862c2c1138ccea45f362c02d8b9ea42f1b7436585d8a41b0f2418682c716b10f262b38569241a30ec90d83c90ef2112c6f8520d8ace15a42268e4ba3721de21e4c5670ad2486c3bc8449029a0f249fa8d0e861b159c2b4830d1a62053468791b90ef2392c224844b089a0f246f893f51875392e2b485671b0a2a5c112830d1a62192c36c86cb0cd22c2a6e2cdc5257a35ea3bcc5010a06364c95e8e4a861b312c2b485671b0a05146678229241a146436986cb029a343c54b80fd233e0b140228035059604540f981890e921de418686430d5a1862906c1b50db20bc42b485671b0a14642b28a97044a0514667803503e61d2c3918ddf1b1601dc02582129bbf140428183bc999f14042818ccf257a32da6c1ce010a02140c95e8d829b0b14042818ddf257a35fa3b5c1db0ed61fec0028d849b37089c6cd51d1a372364a687c5010a06343a75ec03500a235d66ba80768e3f46c438f4eb78436089c65b4a978a02140c54b4ea7843607c274ed1b9028e379415a8e069ceb06d436c919f02860bca72bce5705560ad46dd4e579bb20abc6dc4e0389fe140c04883e89bc3011c8dd4d9789fe140c1f6922e9aa308a441b936123f1352673c849b1d1931fe26284cb18fd34969b0926e990f4d841cd4c8385c60832640d20d073505369ee814c8afb365c0f843ad88020eca1d2c763051905360a683ad1cea32042c98087071234943b2854d2372176c1d281f1044a086c2be8c871a92320c0a18de49a93153461d921519eb100440991d3194d320e0ed85dd1905321e2b38db50286377a641c54d1aa115f623a8cf5241e330a1d2cc811a4a39d48dc87650a9a1b7436585d9242a0e94643881323a6329c2008726829b0eb473a8c810b26021c69287650a9a46e436e86cb0bb615f40a6868d168616bc40d872b014617640708401190e1c9e6da8d48829b0eb473a87650a9a3494640808709fa13fc276816d029a029a2edc4fd09fe1d2c3a3872b1d3915f63b28e751902164c2ed809d0afa0fda2edc54d09fa13fc27584e902da1a34641881d0b5d15f673a92cb054e1d942a68d2503e2086c112847503b632042c98087071246e404e86dd0d9601248da85610bb2321c6f0816d09ce029c641861d0e4e20742ed85ab0afa1fea6f0c6d3036a06bc36c8115028603f46bf833d05e2485a640cd250eca39d42a68d4f1bc2380c0f88c812595380e3b2874b0f36380c66a8e5727de389272bc54d0735380e3a291bf1cae153411391f89bc31d9473e8e03237239942ee854d0d26483c15d8749103e1814300844d0c8e378274ed203014e16bc0b691d0840715a4028822104050e96043854d242a4ce41d24c878a9a13f42808cd519b6021c2c985d3242a204c40d91d30e56329c1e980a30836321c2148c989a4b00e46a78039006639d43b28d25196539d673a80391ad911d62a984749ceb39d467787651ada089c2a981f10e961c8c73080769d13154c0f84e758eca050c6fa86cb0db205143348ea30c961b7436584fd0a0617645fe4e618a02140c02980511cba4af46d24d259b6a00046a44c838072154c396874d014e07c46cf80871903089410d8c80952f15a42b38a299a5e4af46a44a27838e1bdc1bd9219257510be9b1839a875b0eb42178a29144e2a5c625c6cb0db2349254bd1b90d961b6427f8661152e312c24d84491905312e27e8e9308ae141c6444a9789fe3a9c7408451152d289e21783ad145246e473084fd0a0213fc5138ea71d2611246254a27813a1d943228e8108a2289a730c643255128a63b28e7d1cc228a432386451bc337840a38e6a9cc31b2c36c93de945339f48dc8e6508a202740dc84fd034e140c5148e6b191205140769396945346e42408a289caf140428185690ace363c95e8e489c9b051466d400d8a46147c0064e39828e34e26f8c5010a0615a42b38dc79b124af470f4d67a37238aa698c5010a06365495e8e4c98bb089c3354c4b893631fc2438c78987714042818da7257a398254bc49b190525fe07e82a2885f10bc8dc8e850eca1b74365850109fe3abc2ec85d31896310c2148c3a885f02741fc43c98a02140c2b485671b324af472843ad813a1d947098c5d152e38cc1fa803b0eca154490d8e85010e0e2428084ff0a0634c461a8c37185625fc1ce842f08620f243c9870d0ff6012c1d68d669a6300ec3b2921b1d0a021c36e86cb0a023abc69884290ba617646214d318b2615441e98c85a3a61ff254bcc5d010e1b4c6e38a970aa200ec6988c8507361e7439680a709fa13fc26184c91891321690d8c851d1934c62278d30952f486c04e86d309fa069c0d784ff1c56126c6988c490992062c54b4dc7813a0fd262ed21b1cca39bc712844f013a1b4c36584fd09fe0fec61b8c39097a1ab461f4a27893606e427e81a709fe140c62e8c7f0a0e100420d8e4d251e289a514c09d0372)) (q (ReplayFast.packedGroup 6 0x3ae266dc4d926bd335660b8a1308362fda65bc15f096532be0e68510993701941df4c7d8b360fa2639c56f078131c603081ba98d30dcc916884698bb09fc10d82171bd92db6946918904252d0699882a2962f140c06781ba8fcb12fc28447bf8fca1efa589c4f509f2326a584cee11e1e0abc796485384fa0af2427c5c50a911f2626a83d726f21e9e28a819f034612d436891d48e43075c38585128b1b026425483e6885b073c42993b309fe4dd21dac1cb07010e1e0aa81e1838205ea007c1bf26450036007800d03c2053468d41e1801a486c21683e308c64d0a006c00d243607841f193f51b2e1b7436585010a0617641c38e851cde3abc2e9840108c631a21c3c6dd0d96176427e8503070e35241da8c731cc90ed62808463089231f21c3c3870dba1b2c2ec84fd09fe3a342e9850719390e1e28084ff08c6112463c41e1801a4fd46cb921b001e0f8c27f85031cd63a5c740849b242e3a8c2e9840118e1003600783e3070e0c340f08551029a46e400683b51a36356c7518e811b96076c01e85e1281216342c98e031cd50ed600691b9001e07841f18387076a050c3d38d351aaa1f2423185e101ee112c39047a78aa200f41cd87930f3a1e543de8725237e1e9c4278c5d19b632f447ec4631681213e24293428f9332cc6aa844b109d1e9e2a8830d1afa16042e988fc801b0f8c00781e1001a467c17191b9076b1b6436586690aa21e9c6ad8ea31bd200f411283b524991e9e36e86cb09fa140c2ec87a70c962ff23d3c6dd0d9617642808de51bea118c2e98c1083c3003c71783e31a8646e471584630aa638bc1f184fd0a0207846648227006a303c60084892501078671786cb0a021b640a186691bba192c1128b12801f003c3d38e3f001e1e9c6a181e107c605346858ce500023894701858d1b991e9e1f187c900a615840f0921b09fa13fc281814d242e2c246b68d29006a47946cb8eaf1cf235242008bb518de31c43d3841f0e4a01d2584c14d0f9207842a683e323fa201c408879f0e9a2ed42008b17161233ea58bc54d1b2e353c584c03503e11f262b093ef24360f8c27f850319b6053465791e51b2e485c6778ce319aa174c200849b18e1078600787c903c123f66b6822719dd07860a381e08f9308941148d4327de32ca007c00f0f9223f40a287fc91fb0f8c2a88037029a488c67d47fd829a32ba3e4c7fd044a1f223fec00f028e053468147c9801e1de60a68cfa885b053468a442b8f9220c2007c3e3001e15448dc81471aaa379401e8e9d044a07cca0f8e4c801f0f8c00781471ada37d4112842b056a3852215c5511ada00f40f9874b0e4605143358cee801f051c006800f03c208941148dc51965078669c8227028a3302007c3e3001e07842a8839d076b1e548df91fc801f0f8c22781e1001e0ed42158deb056a3832215c2a7008a06248d98e56876b0a9c0228d391ac2062469e8115055203f469a41e1806e00f40a28cb2801f15441c3830d09fe1de43fe879f08561fec00781db03c20ed469a8429058a23f2215c30d0a0213fc215842d0bc20ed45b68053058a051465e47798aa216342c98e031a9e07cca0f814519a900361f18387061a06d436c800d1b2a053467f8d2f2372076c2a98d93196e2c246a581471afe0bcc112919f1af6178458b8d891a6207cc6d287430ef21fea58bcd2f001a36540a68cff2372364c5848d4b028e35fc11286dd0d9613fc6cb93f51b1e17646cc8da50936174c58b4d4b9b4e114c2288d891d563662584cd2f001a36540a38d7f044a1b7436585d91b4a174c5844cb7996e369c15c81471afd32de0da86d9028e35fc17982ab251d00361f1800d1b121404281814d19fe46e46cb8d931b1e118c2008bf4801b0f8c18685511a6234bc0ed91d1070e118c225839d0f261e7c3de800d076a1fec02985dd0bc232dc6d38e751af534c601e8d2e9a434fd47554c738a0e174c2008c7298fb174c63e4ccf847649d254bc0211a410f8e1f18a298a02140c51443e39c9605346878d8b199e00d42a981db061a0e2c1f18c3b0bba34c454b87fb0e86360c9374a978b1a380c54b8e489a63140428192bd07c630ec2ee838b029a343c2a981db061a36943bc87fb100e34c23bcc58d0b26380c6c743e387160534687804507c64c6c3bc43e387c6362c66782270aa60c342808503109e1e548df8d31257a47e472e4d319b16333c1138553061a47e46d247798a02140c6e343e38aa6362c667830d0a02140c8dc87791aa24af41f18e1f089634c46a58e5c87c7053468791b90ef2140c28085531aa24af46c2838b1b16333c01a822703b60c341ca8d9707c6397472492170936164c99591f908564d926c2cc3b08a2114c7288eab1c3d35468dc87791aa230ec2268c4b1a6135468dc8779029a343c0228d8b199e0c3498d8d89089634c46d28d4b828e35446c245db9a960efa1f1ce1f1ca24fd41f18d0f1c9239740f880870b26176a23ac03508e937c6171831e9b17362c0a68d0e9b1736d46c58dc580b60f2254bc5931cb928ae171861e879300fc074807e861b15a42b3830d199e0f246e29345028636121e4c5650ad2159c1868ccf14560f247008d84879328ac917430da48215a42b392a91b8a48341e4830d0a322a5c159814d1876343c9a693c91be14d36022931aa68b0c341558a96a5534834240806b036a) (ReplayFast.packedGroup 6 0x3b1277ecf551dee086c7704b1ba492499c6984ae995d241ec80c82191eb92ba65748ee704363bf2574c22722fd2b465748ad106022c6aa47c1c703822902a28d45117d936360448d8c9ea7116c2278f529df33be4771821b1eb152367b682191eed291e25d8a46a9073b1410d8ece9ec33db41108f60a8cf40541108fb08e331c640f654638896402a8bfcfb5044240627d9d46728c615747d3c55322fd3b4e7d38efb1dca3b4c10f8ed89df73ecc11282171df53ecea418f209f4f3e9c114821d04463eca7d3d48b1f4e08847ec548b844e086482754898aae154480c54878aa615642af9156a90b15c4108548384363bbaa40c4db02d551fe02991f6a8cf0864a33547da3a60f4a782cff71f56088476e4eeb9e0a086c775547b8bba1812a3cd4791e623b6c10d8ef0a8f351e47f582211f5151e610c822720bd518e10c9462a8ef301c5f98419180951d62bf8c20a8e715fca1b5471890a303aa37d341092d515e1a29456a8db2bfc588cb1115e951ae82590f704423c72a34cafd15e6106457d502d95fe2bd42448afa9f7b3ef411082271f453ef67de82192059519e0288070a8cb15342ab914ea8c701442ac8071806a01c2a30d1ab029d01e641b803700f1517e2c992e4a86317c4a18545d880e0fda394c0850e514c2e2ab915aa2233ccc8988fed222200dc6a4930b1bc9516e1a2893aa8b3114c59e545782a6298a5d5c15502a62eaaa1bc6f1286e0deaa27cbc7289e2f22a2ac40112cd514e37a837aa3f3157c8fc545188322f8aa27c419177d51363078662a89706840d880ec94db512c1a3835314d9512e5dc8345155d512605b83f6a88f08ec9cd54458cde0554262849ea887510c1a3835314e1510e5588345177551060e986c9287f12448ed541b8dbe1b742ce82472836024c0dd42df85be0654197543d8bee12242639296973b0d2c5ce543b89c20ff2a1cc41b177d50de0fd8652a86b48cc5bc4a7f86920d2c53f47758eba1dd297ec35525f94f4e2fc86e503860c1c9e9943383f64e7a9efc15d06792dee36893df16f64a9aa18c109088950be26b86a6a85b1b4436b93a185264e8419e542b877201a2a14c01b005202faa0ec0152839509e2ca8e148f0309f43c0542586922e6aa0fc2930ecd506e04b93f68b9f14ec2a085ce97bf1bc41bb4ba194f62e841a68bdea82f0d1c53454158bd20a82a06c0cf08213a463788e908e3b00d438e540996ca2d7c25e8b5ca7ef167412353ed897e132460153e98ade0ef29e1c52b27854f7e305929e94e70d0c1a7835114e54f765e18bcb090a2f029e1c52d0b9d39962ab8e649cbb0d4472e534b837e0d3c9a5935ea7571b7c36886dd0d924eaa9ddc94911320d3c47853b9811a022c0dd53b180c20f029bdc27d26f54eae9468214a74b043401853a183520bc2054c4f501521f9297ec66f098a055497e538b87264edc4e3538183420bc29bac1c51d194d961a7938aa6c707e4170536181fa29529afc1bf069e0dda35ac3110d6948461839210907f06fc1a9883f03f64c529a9c5370a7a173a97ec17925fa49c29a2c2f105de04ac1085269899a49a2940c6e503824a029a1c153069205e2995c1e303ce0bba951d2a30ca54a061aa84cb0bf24a04284532389f2366433788038fb6200a3c0cd8f069a054c3c0484f8b92213a98ac6e50bee1942989c393071e11da97ac29505e149f6091831724f91ad614a93008caf19dc0ab849e8ca7195c35a8652a5d3057c22252c7868e19c495ec5f70d354aa606d81ba93c307044f0528f8bf617e458652818fe61fc441a88290ca21aec938527f9852302c2fd8b6498b331642fd8b68a4df19bc0aa92698d364bf40bc525f8bfa2d8a92ec5f90bee2afa920c29323e504be09782f4a46b075c9a9522f823a11a290ec05d08211e4626583530f21486614992868e2f06a417a47118e2e1c4290bd29524c101c69dc807080eb014c03a8e1aa42b1a5c3499100a4230d3c3c8520d82d205842225207825e0bca8fec03d03e547e601e93c6a3a34fa43a3418d837e0d4c41f417f8fb61e220bec17d031a05fa5bdc6d10d922dea4fcc4b907f927d64fc89f5235310644fb4eab80c6084a74ec3f1230d3a5e033821080f348d403c4e8580c63a12748c37703f61952746c62719fd2d0e2fc8b429d0b0b9c1094e8189224dfa73cc0fd054120be8e7882e8f234aec90c879080eb49fc03a4e758c8e45f2054c67724d1029605480030149399601b8075246a20da72ec5f9060e432a726c05d0781375e6eb839a8d63078c3584cb98ab232e23aac5e10ea938562ab920698d3070c6344e0d80723392701c54d23f1380601d839a99ff1b9467f40f5806603d26fac1c1275537b624392109a5f116469747e583821f921c3c4bf070d37962a9926e9b9b00e40f84dc789ce4e826d3c55723b936962a692149b33130c963485989ea21626cac3652439352e2af8d4a94cb00f45324d9389224f0a6c7c34d2761362e0df92f49b13136c9744d8583a64c526c1c4dd262535fe1c2925e905f077c41747918dee1e426bec0cf249d35ee37f925c9aa313fc8d44d4b807a0e6a4a0cd4b1aa225041a288b69aa30d1c1a988929a9724944af834d112935262a888369a6302142ca82369a5f156c1ce4d2981f2045268ac3db01a61042681c63f270133fe2448e9085bf189c16f4cef8476)))) (q (q (q (ReplayFast.packedGroup 6 0x3d675a816d07421d2c39580f507634d6c67343a18072483c70840a59aca348c01c8eb50a9613ec27b84f909ea0e846d9816d1bde3aa434884d30fc61fac3cf872d014e03d4052800b19ce03741d894c71ca937be27b84f509ba138c60b4db39a4600e475a84fb1b660fac7398d5d0f524b2c07082b919ce050c6f74db39a4613ec27b8ea907f236cc54183d7151136ce0b98e108103158c75a854b18ca02041f883ed1d5239cc3488eb123a6367640991dc81033ad42a58c65010205b46d98d9d1d5136ce27b84f52a2e38443498c4d09b2314a6cec4f709ea1a4426987e7103209242d785951b6502062b180471aca3ad42958c6509f613dc6ce8081012239cc2c983d523a6204c9238e109b3b3ad427d84f9017e037413580e91c22339c15d924b1f661d0c6ce879f04223a5c0259510aa4f331c9258dfc9997089466555258122548e0c492feaa432fac5f694a10a16176221fc7930f2a1e7c3d98e7b2a3a3ab47458e5b08b63a84236843f2a3f13ec27c87d307e60f5c62d551d89f613d42e98420aa37352c1cb845b1abd1f4e27c8c34879f1e8c3cf87ad0f260f3c001839a891713e427a84590c8a0e5c3e9848aaa3317ec2c5551789ee13d426f92d11891390e27d84f71c8554566898d0d1aee3462a89c131027a0104299853109ee13cc8f380f9006202649dc816707ee2fa275fc4f709ea3afaa88c3b11ca95436229950caa1f35dc6ac550d873a1f042194a5d9d5a349c73b8a5d1d1510ce27b84f90bba10ca3dfc03d1ad5133e27b84f90bba114426787bf0865133e27b84f50d2211442675403812200c275fc691099d3aee045809123a93ac627d84f70b260f3273dc4fb09f2500a721c087079d319675d8c651cf613ec27b8ebf0b260f34679d1d310263692632ccf31c86319470bc3eb283131966798e4318ca5062637c0ff0061319627d84f518ca0f5c6378bf8993b13d427d8bf898df13ec27c92ef09222fd2632cc6f25de31bc27d84f709f232742488c64993b3afc75d85d318de13dc27c84911ae2324a637cebf1d6213ec27b84f518de3aec2e98c9d0b82176437d8ca10d2e385aa85c7070a1d397e5f68be317d635c6383923e99e735c472f8cf31a961e743a684751d75397e0208d7109f613d46a587930f2a1e7c3d9842301ba01fc27d84f9009601741d88e5ea63f13ec27a931e9d7b086475e550989ce1abaa83c4a7088a110431b937eaa0b04f49ae55038b260f4aa80c74d08e932ee0288cbaa9df124ca7754ff8d2615542d443a5842e0b340f6851d0e86148c1d2527f94162fac20d8be2a313135c4204cf786d618d4370409b813633da4d8c067136127768c48214936315dc1e049af8c7611f2484d27f24be2d642fc8c0891f323e44d889dd0bf6242247cd25f135e17e447c525f8bee497a804c4511fe130f6229900896cf30fc5b385f918794c7e6a594ff0841468e3728671263e468c34d54ff8f6a1e5a2f2c5e50bc61b82a19c1c30de250cc1bd52b38cde130434c4de9818e4aca6f3cde91bce06eaa7ec7350f120dcaa7dc6310c5e1522a7cd0ef21f6114c86754f7862e48023d4c0a30f52329aa7ac6f90d4d53ce01483e6a9e309fc6ab821b1d3153be319847ca9db0d4c53154eb8bf617dc5b254e9877a4fa4a6ec5730dc14a3e94794dca9ab4f3ca6a54e78e06125428954e5821e042c1b680d10376056c97d54dd96c62c2c2fe8b1ea9af535c13594dca9c7078c13354dd89c62104a6e54e18036008c03f54dda9ae5374240849509224b440888147028a53849ca8eb31da6532aa70d4dd039a4d4427180bd092a4b440a3810f0216044430c938729c2538c8dd852f05463efaa71c4e307f953865b08a0129bf10745ab54cba9962c02a6ec4e3195d535e0e684e329ae1442a6dc061077d535e05e84e3039a535c0a28d6f031553660e18378a9af4d44a698278a9ab2f341a18bb0a9a7051c92b54d1898210a48b953e589f60d942dd93e504b15326a64840ea99f2fcc507841d180d532ea658abca99b01fc02b805d0829532e57b8aff13e24f4c57154c9878601848ea54c780ba01faa39c30b28e50f862cf83e0876b0c641da54c58da21b142ec54c383a24a12a60c12305e900360068764a97f074c24a94bd8e06476aa5dc347147d52e656c8a43068a2b8a5d0ca4115de0d3456b4a6d94da2e8258acb15163a13145244a478992291aa5bcc23178e0d4c54554b5a92a51c487b90f9289e174c5138c1ea967155c7004ded897637b2a4ec241293952262af9488a5eb18e497a4d2f806e34ba6f2c0351bc952962ac8dcc8d6b18e435a52078c7e481a74bc5771d2d4cde2739336a8e35294a388c210906304aa57d201292b52545c0d4af06060c2c5c054b1a1ee3f5410d904aa95f2e4417f8bcaa95b52b4112821f1f5d52b6807821720e152ae9028396a953087c1128fb0a94f413487e821b1fad51c6a52848928e152966028c09090e30024e1c1e504951d463a8878a937326e44e184291359528e04b8333020a05aaa50c56f080e3932a4fc05b29090a262af8288a93b059419f5467a266418c10d8fee959f0c045674ef99df2519c113821920e9526e2b8820ea933410c78a82191f99525e1808ac9068a28f2a4acae315fe0c045665493948a0d1456d54918b2616548415267a53a2bea8bfc55300a601c2762cecf043e) (ReplayFast.packedGroup 6 0x1edc3f383d708661fa463584f518ce31942908c6d0bee316a3f4c4f909ea13eca5f8c668f6f1f9c1eb843300f20204632849109f613d43db8c5e8a431bf429047e78a4e1ec23f1c4f7182d1eee06784148f6f3aa422d93e31c6d10ce63284f709f213d421987b70f7632442708c79192e17dca5f8c948f7713ec27c84f509aa0f5c63347b7886613dc27c87b718191ee627c84f5181d1ede21984a301020e8c03c8c6509f23a1c71b845318011ec627b84f918191e5627b84f5182d10ce219852789ee13d42488c1688e3300c60e85f7183510e62388409037510ce2488c65086610e4245c4f517d510e625184fb09ea135426d83d718be31d42298e8b0d263812219cc6509f613d421983eb09aa136c1eb8e3d18ea1a4c6fe443380f202041d18e36879f13d460240a5986617dc6184079814a1edc245838f0f2a319403c83cf09ee13e42938d09091a388c1f780912a3a1ec43dd87bd0e9a10cc52e8e290bba10e407780f71b7e079c9d995271a8110ce23684328a4f0294245879518ca01e41e785d30a9e13ec27a84210f761ecc3dc872d102a203c0a28cc7249236ac2938e030442361c3e9c25b1d2d02963db807918ca02041d391e507460fac3e985d30a9e1f8c0528d4c8fa7153c65687e719f11ede3e98c6500f20f3c7188c650f6e01e2245c0790ba61fa463284fb09ea10843d887b30f3e205473d848b1c9d1fa66328079079e174c04087e30fd238743f58e468fd301e42e984fb09ea39ec3f487a294bb388ca928d088fd70fac1d147e98f6a10823cacc6500f2174c2a784fb09ea1e5432284210f661ee440a880f0a4e16023cacc6500f20f3c7168081153a319403c854f0fce3562245c6910b590f3e2e9854f2a3a4c7c3f1848b0f621ecc3cf87951cf60e5c926883708a600ec3f587e91ab20e5c229845b106e13d41e78a5d1d0633641f7952094bb11b4a8d843389ee13e41f784a318810f3e0a28ccc80f331942a780790fa638f42458ea10866116c2298ead1d162c4c2368e5b1cf61e7c1e787931cee0e6c01d8a5c962703fc27c84f50882135460744338a9e38f42458ea109f213d41cb87930f3e1ef473d84331cb63a2c2368b132a3e135463d4b1389ee13e463c43cf89f613dc1e74a9d874e337a3e9c08127c51efe3da87a280f301e421fc081074501e6632854f09ee13e471e80790076122c406950d07363a8473b8e8b0f2610fc3cf8ead1cf6128c72d846d188101e671e8c650a9e01e43df950c80f3349c655854f09e63a2c2458ea1087e3ab40228189028e05140a081351be633b49dc8229017e037403c443f8a9e122c27b84b908b60e5c3e9843f087630da52ec3c71d163ab452e84a30a7a4a52406c03b190a390a3f5cd132a2a34346568537280234623f4ccd3028a39a2269c0390fd90f5627d84f7011216641ea44cf8dfa4eb2246ccf31d610e861f6930e8103158c6328081099e152c1d0848d09a64c3c1d047e7844e174c27d84f508421eec3d987b90e9a20544078de50b1616142fc851f0b4d1f8e27d84f51d6210843e8c7b30f551ede2e984fb09ea1a4421087b3102a16b2269c5d309f613d41f883ed08421ec43dd87b70f72474c3a687e7101e3ac46a68e6d044e3794a8c8ebe899f158c6328081099e134c32284810742123404e84fb03321ae43e88707247a1764287927b0dae1b442e084b90cc21aa463b8a9d17a61a4c53147d198ca158c04084cf09a6191424084f50fc61f4461047e389f613e427a8c6716261f5e2e087d58e0217623e8c7010c661982269c08118ca12042b1848d0ba60e8498784fb09ee13d41f883ed17f6307c60c93730a1d133e1d0848d0ba6133c1d884fb09ea0fb42108e690f62474c75844cf891a174c1d0852b09f613d498783f107da10843d8879f23a639ec7588cd31c8e39b49ff84cf08da398a268c5c1299912366b583a10a5e152c24684d11d4112360238645091a1f443eb87d50f3e1d344068e7b1cb6134c01a82271b36332c2c38dd11be615a430f82e31b45134e67680e9298d13466b5854b09ee4c3c1f68e77028a33b401a8227028e37cc32382b919964ef46c087430016147ca3e448d8c8a13e427a848c874314bc2a583a109a6174c6b584f709ea13446f78beb09b22fa2268cd2702da3ab43f184f709ea1d0c3a5879f0fd239ec2688e5b08ae11447508d771d151f8e01c8ccb03ea37cc15382b31ba203f415082e31d4e368a269d419074205b42a584fb09ee13d42108def0f761edc3a687e70fd61f8c6938ead09a613442fe81f48fc713dc27a80a50fc634723f5c4f709ea35ac6af87e38d22134a1d0c52f09f613d41d08d6b19f2174c21087b10f6e1e7c8e987e71cf6390c6a38d4d07620fac6af84cf1d7e354c22b950e876313ec27a8e5e874314ac1d080491a4e174c27d84f709ea0ec48c384210f621eec3cf91d30e9a39ec7588de51a1a34446568e4d29420f5c60b8c1908471c1c2ec43b1854e0acc08a80fd1a010e862a580a509f613d41d087430e961e7c3dc8e7b0846396c06e80e119da010ca6343a18a9602942a581f5054e0acc1d88dd081eb10249d840a589f613d42e984210f761ecc3dc874d102a203c96585ab0b5a147c2fc85808103158c63280811a4602946b280f51d6a0e8496582a70566373c1d8c04923650e8627d84f50e961ee421180e10761)) (q (ReplayFast.packedGroup 6 0x18740d58705180a308c27a816301022a2c36280790be61af40cc81930d720b14934833d14d9058e052840b09221f240b1440b814a1f2427c8be7014a1f24040870317de102c03c80810dfa02943e4870b0be61af40c986b925de12e426c8a81177a2fc41a987b0881701e404086fd0e060294363847326261b3427982f703a64bbc6c29261087a129ca8280d32385029604087950e160294245843909ee13e434085e2814b13dc27a8c17091613e4040870709ee0294649870b17ba102c75a857f161d0296040870709ee306424880810e16122c21c807909ee2f143dc856108160294601440b80f217cc36081930d72174c20547b981021bf424586430872185403c46818d8e124490b448b89ee1e54a5f8c1a8873020403c85f30bd210e424587030dfa1c2c340848109221b1c36084f703261ae427c8c9717ba32543dc8adf09f213dc3f18bdc8d030204245870b0dfa1c0c21c80790bd21b1c2f986bd09ee064c35c84f90d02325c5ee8c9525de12e43dc87b10fc70bdc180930117311ee627b84f906a60d1c5529193176d1ec634d931717bd1a0604080790bce1b1c930448b89ea1f8c21cc43901021b1436480790bce1a141eb848a8873020436286c900f2179c34283d7087232dc259819f0e061bf438585110c32120424886c109f230d46238c45152a2f3c29386b5172910e627c84f508721a046074685881e2f4c8ea46818872020403c86a5097213e4383870b0f9213646238c4300f217cc35e81930d7213e454a8bcf06a60de498b92628873020403c85e70d921b1436384f30d022f4c8ea84a907ae498435286cd0a1610e427846818d02105221cc1c908710f3e1248eb881031a1404083ce8d0b020427b8c030f922f922f1cbdd06162c3a293c301107d058e27c8be68103058c04084f90a4e1f245f3452781021ec2258c1690d120cf2238c31d24f110ee42684338f1e0de20b1c7b90103058c27b84f5182e02040d1943e82c702040d1943f02c5102e1bd81fb0c9d058e2458081036e13cc03c81630bca06c40d583d70f923624207838f076e102c24986330dc211ec34284a508760fca205c0790c32185415385d900f2158427a8c21183e0f5471e8eb51ad615fc14443d580f215842e984331c6d058e04081b10dae103423e84930dae02040d8840d08fe10f403c85e70726102c06b80d30356058c6c484730c2a00c42b080bb07ed058e36b80810362103423e84910915020623883d509ea020424691d4810302041ea84710a4e0ee4236807909ea178c5f586d1080e12dc0b1816709620e3c26d861908e6044c01845e389260202293c4f5082212361eb8bea88e714cc2a2861488e31244040443b8ac246ec00d854887ab149c04043a38b920edc20a4081810213dc27a928b182d029671e8ea108964a547454081814a47541eb83a3082a0edc8ea83df07ae0e4403c84f309ea0f544b085490102178c0d9847a87ab0e442f384a30a92143c4c543a380f213d42b085d907460f5471b85d32516307a1eac0790ac20e8c27a83b117d6174c2878e9b0946112c74343a39c7a3a8422584551d16128c75640a589ea1b7c1d1843d014a0f541eb84a30a1e2faa1eac41107720f52052c0790746179c36b93130b8a1724052854887ab01e42b083d50866388c2468e36886710cc7588e731a9a174c98f4433a3a61e4c3d587b32a3a352c6b243d580f215842a58e771c7a3a8475a8d6b08aa352c4068ead0f261e746938a5523a61d34a8982a704920f546f28f0687471b5c6188b12814b13d44b087c912dd020621f86e123aa18dc1ef854880f310ec219928b087610cc9778471087601e427d84d5185611c421d84d500f21bf43818c6509f6029203cc081087611c43e48c6500f210cc5f283a308e52fe618e82788a431b2420744b582c600c2239c5211d3510ee27d84f517f211c4219808118ca13cc35c84f517f60e4c3dc843b12de30144278c3308e60edc21f854907be104c8ea8b35035606dc06784b50dc228546208c1f17d637bc6c48c230bee30843828bc7296e53643c385a50eb24c82620c4f309ea205c3808c230bee3082619c84f081e10541ef81b1135e15225fdc4f909ea303c238843316262fec36b8c318da2101c9e0847a97f704942198b13076e0e3c238808109ea11ec367863717a647541ef896f0a912f4e0d58409096d2c4e23c847703621b5c20a4a9d83a6145a1bbd34906ed2976a7985488f6f1bf4945447189ee3194219879525161c0c37e84708a43116471b44338a4213dc27a8433182d1e9e20784110dae1a060d8847e88671edc21985210f4e29741c9808109ea1ee44b7868094bb13e427a840f08da303a3d3c7b7086614843d384b109ea308c26d8bea8f4f148427c84f5181e31943d385f70a4213d42498c20901f103c20886d126cd12c625784b10da24dba3f5cd5d25951f9e0b493048f6f148464e47a78a420f3a340c43b109d1486a5f849109f214843d884d718021e9c63285f70d011e9e27c8c128d0313e460a4521892213dc27c8c0d086614849b987a68a4312443db443f8d021a142a444338fce1244290843300f2319427a8ea9087e38dc22d8c38887f148421f47e98aba114434a82bb28f51f9e3dc84f9180210cc63284f90fce13e4a5f8c128fcf17dc0e985150dfa30523dbc4fb09f22fd2290c4fb09f2) (ReplayFast.packedGroup 6 0xda4100836b2706372415786d50d9a06940d684b90a260e141ad86971d3d0e1636a86cd0d590d6e25c861d16d62dcc2f384bb09662dc2146c36904020dac9c18dc9055e077400880490daa1b340d281ad1d4a0a3473f80ff022a0d6c74a86ab03161a5405e8b6886b70a3473f80ff1d4a15741b4820106d64e0c6e485df055e1b54366836d14aa3a7c3548d170d262d3401c87ed070a241c5a28b2305061d0c3a687411b5d0a36752836904020dac9c18dc9055e09fc0d986d50d9a1b6c1b68367084e11ec1468e951d3e1aa43498b4d16a62dac5b7834508520d6c52d8b711b42335a146c55d09721a543f486ab168a2c8c41681f9172d080613f81b3036e06940d682a7040237249f88e7f051a3a5470482c1058a355c6f38ea5042e1fa42ae8b9710590a3670482011b920774008828d0f4a14bc8f2428d9a2e3a7c1468ea50402372415381dd00221a4c2aa80490f4a355c29783a928be399a146c2011b920a9c0ee801106d20dac9fa85610bd2345c1528d5700320ea474f80f31ccd08066ab82a7051a08041adce091b5e0c8c0ee801104fe1b541b486cd1d3e092c2ac859527ea1aa47528e9929e2177c349856912861daa100c35b040200e468b42019c120a346d7832303ba004413f81b30daa06dc36681a5035a0e9416391b50d5a379c05e8200874b0d6c01a8cdd04f6050c164435b9d2a069436685131c120a346d78323054e09fc0d986d506d206dc0d683a51bce0b1c75286ab0bbe1fb42ae86950e922ee440f87830c0a13241ad428d851a00e41248d16851b0db41b48da11cce3a7c2c98e09054e156469691ef1d2a1d1c901828d248e3a92146c55903ba00449fa80a71a2d077674f836903ba3a941468ce91b910a366ab828d239e1d0c2ab803d07a647ba146cd57051a36bc2ab803d07a647bc3a3920303ba3a944138e0906461a5c3aa925b1d2a39fc5ba8e6687a70abc7044385a4d60abc8e7874325950a36146803d1aad0a36704836d06d2368473381dd1d4a155c1248d171aae029e0438593055e4b2c97287430e96474c39583d3014e12641a693e70eaa39fa0eece091aae00f428d84531cfe4fc46e4851d0bbe17cc2ab838504fe077436a83690d9a0db4349920f0d521d0c3a387632406369c73394131b5e1654191828d0ff607fc5954201859a080228ec2b31aad146e6ab836906d62cf415382b327063722279c27d212512d6280933288e74cc4152438b84be08421b8c04118dd0d763758155098a298a1acc34525b6054c9c642d38b6e07e4169825486af14ac29b861c85bf0d2c16f42d38eea0b72146c5df06460a32168c6350cd103ce2ac80f2852314d429e82a326890a2e92e8ac685032d9c92f8c58846750c45bc41fd88e60b220f6c5f7220105c6a1893e7059103ce01c87ea81df0794a7140a19a063a5c9034083860e0d442fc82bc802718d417840119bf603cc1538d3f04fe0da41b680111b5236841248e211c76341c2c985592596334401c92e50e961a34349872b1c82029c0b6834d058e0b1410084b51bb500461168011064636f49eb8280802303cc0088dbd05820dac1b480111b7a4a24713838b1a7e0a0401c8cd101e60a9c13f81dd19520d746ed821703da1d0c3a58749239e1cac3c18233047209441278597051607f416982d10026020c07782a50bd239040508171033a20041b8868f06b102861ad80a106ae1a3c0e19254851734fc13f8ddb042e0da41b58ac8802303cc1538d3f04fe0a2c0088ddb042e0b340f7851b0a39004614580f31a7e0db41b3801110260a4401c80351a0e331407482c71c7609e472085950ba253fa148c0f3054e34fc65f91ee802303cc1538d3f0ec6004428d852323de0014148428b81e60a9c69f827f0e861d8c14584f31bb50a2e16683a5000a0a2a279c7430022146c2f140118ec6473c07982a70472004416384f30521178e2f181431989178e69f8ebd04fd03ce69f827f06d20dac1b686810bc637ec15780f28bc71a0469f85e31a0e00e434c82af1bf5178e12485e28d331a0469f836906da37ec1918da91b4209247108e3b1a0e164c2ac92cb19a24b943a5834d28091a061b4836b270636f22f1ccfd1bf513ee2ac8525294913ce2ef8e40896b0b346de443d808234a40c191e688172a4c61f84cb187100066b08765096a38cc0008e511b6a338c23a8747240610f46cb8e6f1b4a3aba000c40b0eca10f425a8e331b2e39bc757800119c912d62af803d08164f1a246c7972406482a245c41f160510f60a68d1e88730fe48da440b8eca08941138deb0286338a17ec3ed008e02fa16fc2fd04fa19c42fc82df0eda214a16fc7710ef60b7a1eac4cb03824a5a1d8c4c110a10666261936883271f6c3e5408186da172c37040798102064c24884f909f601e45fa419380f213ec27b8bf70102074c040807909f6144426a8be282cf059c25a4163807e500a052d36d0d35020664e807980f2066435c84f501021b140528163081615840c986fb0e122f1c1d8937309722fac6c183f7151652dc04e8a628763064c2e880a507ae0ec20c9c163014a13d4246840b02c6020427a8c1f00f2158405286c50be61af40cc81930d724dcc25c86a517d60f546118d8307ee1a64545809d10961cec0bb440b82c613d45f5808102c6029421c86c90d8a01e427a937907ae360c35291d50c2a))) (q (q (ReplayFast.packedGroup 6 0x35ec47b40b592ea31d405a89c1083226645cb841f110902d605a89708b6b10a491740b592ee2c6420f887f172e02d42da85b7132a237c6f684bb10ea2454450c301144d02d64e7841f10fe106405a48818c4a189c48b40b5972e0d844bb8b19132a37b448a8627015202d4450487f92ee0e3c1c88393110237b444184190f4e21fa63acc75131a263c20f887c98ef4ae44a44c75972e25f44c68419131d31be1c68391289126ce43c841b083e259c5a689748fcb1bbc3f248e9871e0e4c312862711d124761c783930c4a189c48e499789f213dc4d94915871e0e4c48a8b79132d31b6138894898cb1f9c4a24c5f85f64d8a62cc38f07221064a0689669857516c457476d8eda116422590f296333164615897091cb16d42db899b16322392615cc2b090625a262ccc2b12d21214a5f897698571204615896a988f448c2259112988b22bc273898c98870c6492b4c41862a187a4d6c9ad083e220261ad40729b130ce0df815502f130c633786eb0d3530ae1c7839316fd1df63be8d8e97f706bc37048e991d22de447d4bf78abe47f25fac63505dd2f7e20e921297bb057419c4bcf970e2dcc2709194953301fc02a4a7384e625222a3ca9914e510c62a38431071a2f3c8858d4b0f3a1e5c3a6920317ba0e348858b2500aa44ac15c814321852f762a185310c3a0e4488c838d22161a346d39128979f2f3c218802f003a04525e7c54700aa0e341c88bdd179e44fc6a5879d0e9a2c9415a814321c92f7602a838d0726451c6a5879d0e9a2c9415a814321dd2f3e2a38431179e23c415a82bb12c601542a1853109ce18740a190fa979f0e341c88b0f179e2f4e24d83f513112f3e02a838d229a352c3ce874d164a0ad40a190f4886310c4153940f0a8d2ee63cd8d4a8a8f0e3c1c890011ffa10044b3940d169a103c208887912ea1b240d1841f23b625c2218c38d1fe601544628143219e08948a7439d806a156429281f080ab01542a3839d08622314584d0710432403a218c8c50797089c1108fae873b3bf44624055918a0e7402a8f55044a3b8202ac05506223c721cec05506220e74462838f0722439486d946b0a722c64a2a439d918a088c114900e80ab0e3402a8f3b1fe623141c68227229d01564788543005e0f2c02a890f05423f1413e89291fce3f14158839d202501561e5805511e210c4584830511892c268fa894888630e4c8038391200223c47f388c516120d0c218849b12d92c2643a85391f5e0884807443191e20dbc1a88a27277625ec2728970879701545dc88f1079610c415788c5044e449a1e5cbb900aa0f2c46282270446086487b82e320e1217e1368539096510c62188227216110c61c7885f21590f2e2a1802f071e0a841e590ad0862217e33587250f3a352a218c2190a8e40e21e5c8f1055e0acc895890f11e209f44948543005e0a841cec543005e14c400e861d18aa045202ac8f10a8600bc02a82a1161101567708bcf1e3a157c5dc88f116120e3c1c98b7912d60e447a38f4f1e8a217c2a1802f07060b8c1518ef7064201544b6843108520e743c9879f0e1a0f2c1d94bcf87263d3c4788543005e0e3c1558f0f05420a8c5bc832112d625b42148968977300dc01e8ee091bb16dc2da88dd163225f25dbc5570b56481441b4ba58d9e1aa205ac38d09ce02d41fe4b9989b62d9a5cbc38f072250325cac4e307eb02f41fa4b73824a2dca5a6c38f07222c0a43ac26b10e9274e5a689d311712e1e26b8b6696eb0ba41094b73871e0e4c248847892db0e441c989290fce25b25b8cf61044e523248ec91d16f226da5b7cb791225275e0cf8380939f2dbc4e786f313ad2dbe37686ef13952dae0e5928490eb09a443a49d393a612fc4e34b6787220e4c6994b4d969a131426589c0969b22bc25e88aa968b2d1426684cb13512d1645284c7115d2cfe14982c890eb09b443a4b2b8bfa49a2591c4d9161d256e0e994e6929f18cc247931290eb2c644a7895b083a21d258cc5cd071e0e4406c8416962b0e341c98b13a2de45342299176961f057c9be4adf914a2b7c1c6839107f6260a581c5c1081d245e48b8b7913412b7e05e898295930aec7e24aa583924e7254cc35303b929ce0ee8a7327b52a562668a9895270d1ca1e4a47948e2c52533c489183d296e30886668f231e445214a538ae618fc9ff49ed862a4a924efcad905be2c024a1c41915e5241e248923c90a7136c1f4484d81320fa20eac1d5297920fe3c889de907b4ee4954480d8abe4f223f6c2b9056a44aa3f5c6f90cd11f8e25184ec8fb72c1420d8b188f971b5c36486688f73521ca448ff90a9a3fda3d8c6070c1a15223d2ce7522f11e561aa8ba48f071bfc5c3476da19a113486b476ba58a18123a0c03b0e5715442b48dd68d833f643228fdc8d7b27bc18089ec8d730c8c41e82388d570494319849308f51a661818b3e8d1f3acc9ca468182463aaa097c63f025d178e6928d488b2f12a40c184ea8a47158430e451d854e4a3a28dd1f32532125a259c63529ed11c6242865487a70d1496d43a582a60d340bd43858b820ee420a435b8e0a11c2146d43523e50806296853d0c3900460088e0883bb294c5398a7f14cd00460088d56814f02f40c5401186d208041b593831b9207740088049051a15841ad8e9527ea0ea474f8d171cce156401c80a686b70774008828d0ac2) (ReplayFast.packedGroup 6 0x16cc99140f792ee0e341c880f70bee0fcc4c940f7839a150c298861508660e0c1c980f722e50e0e00783910726274c5a28c6481ef03dc04285430a6218541c1840108662c642278b15071e0e441c98539092d10ce2a185310c2a003c1c98b73076225ec4b694d112d50ec61d8897687070e3c1c9838308b6114c8af4383871e0e4c32841cd81ee02142a185310c2a0e3c1c8839309c610cc1c181cd0a2a1b24207853f080219468b0844f22c514fe007897d270e24c21c1c4e3071a0e441c183f3131914e63d389668707138c1c18433161e02142a185310c2a003c1c783910726131c8b191730802259c5a6940d08221e9c4dc81a3083e21f49c3887087070e341c88382886710cc271c963071a0e440c483f681ef003c1c8839301ee194429f80f70a72194407b85430a6218541c6838f07220e4c89d914b0e5210a4271897d0f4e2612271c5430a6218541c68393229603dc3288391071e44ec394842909c61c445a689668e23259c1c7839107262e5c3d388830e2226da394c38f07220e4c4c4899909c62e5c5a687a713822214388c41f1371194607b80850a8614c430a838d07220e4c587843322aa2f4c8a5443392ee0e341c885f7070503de04285430a6218544bb838d071e0e441c980f70ca21c4439485f711724e2c2619149227210a4200843313791ca61c6839322aa452c24d88ab099a4e2a388c5430a6218540078977071a251449b85f709824552328c5430a6218540078977071a0e3c1c883930fce203c4a289310bee44ea07bc5430a6218544bb838d072603dc1d8914a81ef150c2988615001e0e341c78391072603dc89d840509da1f9c498893b172e2d34235c871083e24fa202c00f08d503de007897707220e4c2fb89450fce271c276842901ed02162a185310c2a003c4bb838d07220e4c202913d228a17dc22888f9128a02143f389c7085226f40888b7309d914fe26e87e7125910162a185310c2a0e4429f84050726459c227808503123e641c7915d163245ac0a28f4d01c2014c8fb855f200914fe2028539822223e2202c977076210142a185310c2a003c1c8839322ce113c04284ed08d72dcc4b5842912d9101600783f5893225b21d8c5f712f502161c68391072645048b2845322d900be33f929e8057189c1808650801f25dc1fa86e50ce2150c298800f0c2a0d8458c838f072600ac0178b23010a260c4c485f709ee10145bc89850c4a534421483b122e21e1428587e51002263c2d985d8880b02144c183f5005600bc4bb8b1916462624489862703262282042c02b0a7200be0428898805700ac042897707ea22bc452846b129209cc13888b3083e219a015c9710e22021456f8b0f12ee0fd42a18531001e1854190802f005614fc2fb84c708d6101443a82a5048e42d48488323225d1c461c88393001e1c442748cd70d8a25dc1fa8983131a11ac4a4802f0e52048c1da831523c51ca61c88393001e1c442748cd70d8a25dc1fa8983131a11ac4a4891305be0ed447a4711871a0e4405e83f688d719c40e38a92832716d40c983b0880b25dc1fa86e50ce20d8458c838f07262de44cb840510fe26a44d289a102ae1c444ca846b100216ec4708875068e4a72235c7f50f9e1e1428492eb031e10042354711972e2d344d64405871e0e4c5bc899712ee0fd437286710a8614c4007861506c20e442fb8711136e24744e083b108521e148b3916110021014472899b169a272a388c38f07262de438883f50ce225dc394943d038a071c63688828e530d2c08888fa8e23265c1fa89771bda1c441a5811112011c466f686250bee1b94338943d0d3607140e38843110a21d49e88b9711c616ec4cc4539871a0e445ca43f5801e25ea1c1c3f5132503de5b989bc810b003c4bd816d07220e4c04284b9168a131426689a526fa12bc0cf86c50a2902164b485430a62003c30a81530ce225dc372834d0bee468c34d88430ef6363c425873b10921f1458c816d005e007408a926908c211740be92b5054e06f407b887512920c6458c8085028a10c2042c03b010a077c1c1838f0a721ca47748fff00a61c4403945398a723b4a219c7a7133906662bf8e90801f003c1c98d51173222740078b9916ce12e45c38977163206644c686ef03824a843f88735268623d46bd8c768333003c5cc8982816b18944018850801f003c37e92e1001e4b4405480b512ee12e40cc8881131e227453981bf068a10cc450cb73130910ce378885108661f82440c00f0152260a0ccc00f015206644c1487f92ee0e3c1c988808333003c05492d1113a003c05a8977015219dc27b836103321f96376838f0726237440086250c4e2dbc4c241998f0a2f3c0cc40a9871a0e4405440b5801e0e341c88989015313841f9400f816a003c13a89c1110a2d3420d8998801f02a405a800f14e61f944bb8b19071e0e4c4c18ded130a2de445089128fcb12ec4c140a9931a003e05a8977001e055c190838d07220fcc1fb84b9188a139c04e8a730de230ac531400f92ee2c641c68391015221fc45287e5097e1fc439a83f7013a003c539487f871a0e4443f40a9871a0e44054887f89ce0fca054c899163202a495c8874815312ec0e08b1912ee1f943f88735268637b45a68c77015235ec46b40a992ee1bbc1b08b1910fe24542dd80a91af623a243fcb190dde0d8431380a90b76)) (q (ReplayFast.packedGroup 6 0xb446a8717124607e40fe895f03ce079419c815d116e0d044e2819f06761b14190853303c60f1c125873d069e145447185e11f6223948e788131b4e47947d545e191c607941a083210a8a14cc0f185e120561d548f29295204a5164814417782ee496a28ac4b9097e14544e8473d83c607948118fa920c2178692d855902ef473c6ce402d83ce079419c815d033e054419d86c50e2e07f407788ab11b223840fc8177112a0bfc4e1802d03ce079419d86d1067205740fe88950dd60f1c1a8888f068206ac46b85e101de1cf41bd87870eb237a48ea889e8e7b070c46288648bc3078c82688e30d260b1c83c402d86a203bc1a088a903f200b439e88e8805b0d04190854503ce00b40f181e520de3eb481390370ab216542f0844520d923a628a88ad097a1f7c0bf92ea91af235c45448e583c607947d1925b1f5905de07781fd03ce079419c815d1156236438b88e103f20d041a9835512aa13140bb824b11c70d04190853303c607947da902f20ee1cf4837925b239e1d0c8f28b2520d105de1a081fd06a62554262835503ca1a4c125875502ee09dc05b894a8eab0d04190854503ce00b40f181e51f46407c81590310ab24fd4812803d0eaa1114814417783fa079412583410642078c0bb8fb11f6e4fd47d585570e7a3eb492d894b0f5e473ca24881317be21ca39ec00f0a8a14cc2a0853b0e7905de007859503ca092c04e8341064215140f385330a82078c29d855902ee40ec82093f5206a2c943a191cf24b640dc39ec3ef14b905de1a081fd12aa079c0f2833902a20cec33683210bc2127c3f0873d02ed17862f08e530ea9238648683531121236645f8353111922ae0fe80ef11b222ac0fc88e091b3079c0f2833902ba1c5c1a0890d1232236444848ab83fa22ac470c1e703ca0ce40ae8341117e233444688d9a7ae0d72455c1fd06420d040f381e5067205740f1902302a203bc455889511521bac17f83750f1a1e1c3c287591bd2235c3d792ea91af130445148ab868222ac26684c5134522ae0fe834103ce079419c824b013a054445589550dd653b2455c1e320ba07f41a081e703ca0ce40ae824b115602740a8817b04ee231605b84ee915702741ae81e503ce0ce40d5833b0da203bc39987590fb237a4411894d078e47520fec27103f9222e13e90328e2f079c0f181e506760ce4367871685df0bbc17686c70e4306841c041fd8e42231413981fd1116107c4ec41fd91c207f413988d703ce079445588d9120a0d2c1aa893d17ba22c246bc8e103fa1c84462841f1156236446b48e184e61c84462861790d2107c46841fd84e61c84462835b03fa14cc2a2861703ce238446fc8df10d523860a18fbe91bf107c48248dd83ce078c4f648c183c6079481182191f711c864bc88c10e42538445548db89aa2102390c35b03fa23bc1aa9257028e1c8444b81e50312092a46bc1e703ca21ac1a5835510de2f7443248c593a2231446b890311b30d6c0fe48d783ce07941a5835512722f7445648c5919e078c13989c911760d6c4e6857f20bd22ee46780ef03ce078c0fc89ed123522e617f92a5123522cea5694b0915f08747d748ab83c651e20fec1e7063235ec0fe48a5862222860f381e32549227645d82ff11cd226609294ee85af0c6c4ae42d586560b5416b9254910b1bec2ec4883915a0d1449c488190e621bc1a2886490ff4144881821b1fb521f6825821b21ed21e643e89bf10f222b243ec87d115212ec451487d897e13244d148798986269a077c8d904d603ba43bc1c328a503be46c80ef04da259443b841d12e518b65b894831d8503be06c85cd01dd064e316819290eb086c7c7487189aa4b82433d2e72851217e0f38803a25e3fa415990a09003131461847e5828651e23e7d0631fde086479a434182d20d02394c1e703ca4aaa388c3d726e11a862e382668d3f0c7418c86188ca31a84359869e8c631b3c36389d7067916d632c865d0dc1150e6118a8b098a305a29fca53240114e636b86c90cc114c631885788a13010c03f44e38dd64bc41ba446b817a270a224c351153510ce22c844d229110c622b84550892452a202c4c3099a132465043f5869a2d4a1c9c1c1037e06f4504434183ce07943448340871f0c6c08a4277837e06f4439426f8786103a02ad4291385009600781b101a6035c1b8814e803b3f442008fd2801f2c64218800f092a25c400e8c59136500764ba801d118a0fd40128393001e0e3c48788791afa09bc4b388db018e16ec0fc82590eb61d643b9878705c21f7c4b5894f12e100964a4827710f1007658c801d004a037403f8055001e12544d9897087eb25d442f800e876318b42da4393801e52fc00788c512e20e4c1ad89488727003c58c8969060a0bfc478890f25320a4c0888929257222621c8c6f928990e36070817687071ba428441cd8bf60c1ca1940f783a20c54942400f92c631bc0078b19004a007407b8497153103de07b800f12e221e420f897481ef0e3c1c9812508fe02a636b86c70bb1003e00780a912c502162148469032a4ac2007c969010a101407b81cd001e0fd42764085876203dc0e680850a8614c430a800f071e0e441c9916108020e0c27687e7127624c45a6940d08d50e0e4bb897b0dca0e3c1d885430a6218541c99161010a100474781cd001e0e445b9896d12ce22644b5840f0c4a) (q (ReplayFast.packedGroup 6 0x93e0f381e303c240cc142801b06560ca40778231018a13d41b286f725ae1e343c3873b0ffe18ac83081e31f5215640628191005a1a340ec87530e2a216a0ffd2d7245a09620f0c01b01de08c4062819109ea00b4346836503ce076412881ff03c23f0412782e10dee4b5c3c3828302a60cb442d87ff214a18a42ac875285074b5c3c3877b01de07fc0fc832f0ce6079c7e0802d0d1a0764852855910ba1d4a127c0ef03f209c4139861683c303bc0fc824f04a213d41b2832905aa1bdc0bd8273117d06460e381c503822254138886482f71bdc37786f312b20d6c4ea40c58046246c00d80ef03ce079401692ab127208bc28b817b0462218c34681d903c6233c0fc90331f524184142828304fa156448180c51de203a44438d7b12ae1d4c17f85b918d103162ac80ef03f20764113803523de1d0c3a3870d0ff6480c06280530b7218ac2d48d950ec215b20bdc0ef03c63dd40fc88ce804723740118957115a262c0f381e3025e26d427c81bf03ca00b4955893902a603bc125809d016e221c061817b0f1a53641b986f105ee2fd44e6417b805a03bc1b281e703c61cec0ce817b022e1782011c1e703ca00b4955802302a2064412580b703c2224c4328157083622a46c4889e83c305440f381e5005a4aac0a9815510de24d420d8d89125d06460f381e5005a4aac49581531135008e46e80ef03c2030c011887304ea0d02011c0ef03c2030c46e819110ca09d4011419183c24b5c3c6873b03221c560f2824b013a05d2247d2030e29078646e81e703ca00b495581e11126249437b892b0496027428a8a630df6208a0f0c4f511ba079c0f1812f005a03bc1b2824d03ca1d5424782790df6092c04e94291046078439981c102f61c6c39a81170f120bd496b933b0c6a254c26d895d12aa37b44a8473383ce078c0978895114e4a7424384b311690786399878703c21e02411c02d09721ab433e8878891f078c0f2848e8f034b5c44a4755917e1bdca47888d09ea00b4077836503ce078c0f292d70f1a092c0ce809d022e515c2f0c2f509724cea00dc01b04e6006c2f088cf11a209c420f88688bc3006c0f381e5005a4aac2f08939115a1d543abc3491af6240a3aac1e303ca22ec81145e18036079c0f2802d255609c42f0872f927a107c43745e1805a03bc0f381e303ca0d6c6bd88dd11be17840fc827d203d17860f2892109e6247c2bf908a89e722441a488e68037006c4a343418a2a252a00dc35d00360d1444b40238a2a226a00dc35d03c607948118fb9004622b446781bf042e0dcc3c6873b003614544c5402383ca3ee40f19023038e4b5c3c6873b00361454463821b2115006e0f282750496027400d83411119006e0f280230036230403f8f0286bb079c0f2802d2556249a170c0ef03f222fa0fec34303f909de96b94d9110d07f617c84f280ab1eb46c6402d92c200b40fe82750a2900b64b0846b112e25e40fe894703fa09dc01680ef049a09e44b0846b05c20794125809d128201546c5835d0f1a1cc42f0886f0186038c460859901124ff43ab82388bc3362c3c6873b03fa09dc1a0c15302e90b860fe8941117e235445e888d05c20d0426588ce874b21d47b34055805a07f402a85e1074a1a7444a43a5874a1cbc0f2873d112d1cbe0fe80ef049a09e444b800f29c21514299854103c614ec2358cdb14ba415c7f18f2b0432231a2f0c02d0bc21cbc1d2c1fd12820794235824b13220d1c1d2473d8166092a397c1fd128d178602a81fd0bc222540fe869d83ca092c05e894a8bc301542f088b7138602f44c845e180aa1bac34e8789105217844e1872f017a262c26389808e73078c9ab472f915a131c4514717860a044444e46e988d6231a34ec1e703c60dd496b82f71172233a2f0c6eb00aa00b40fe85e10d3a1a6c4b781e50496071c96b878d0e621ba43978717016e226a38bc88d013a03bc0f188652852030c071871707de415c10c8fe28e5f079412585f301de093405982790ba206247f4908910be1c5c1188cb88e2f008c0f1801b20ba3fa410c807f1e5d1ba61d288928bc30794338889304960e9605e892a80ab00b40fe816d128225e402a83a502a6249449c8d8b09961e3439d81e5049602740be43a583fa00b40b6894112f201540f181e5074a1e344258d8b117e24944ab86710dd20704265869b0496178447687810bf22434259895c8bc303bc0f188a5121a07e482b905d07de252a1d2c73b03fa00b40b6894112f201540f283a50bc2255a1d2c73b03ca0e9449c85e1a7ae37d21d2c2e1099613344d3405592f207f4016816d12820e9402a8515118d015602a851581de09340f28e71049501560f181e500aa123e12580e928f10e960fe816d12820e9449288bd1b161e343c28515091e208c49a84d504ea015228ac4cd12650e960fe83410a2a145c1d284cd12a10e9645f83a5091d145e0f293d68a2b07f413a8276891f078c82e8fe9278a0864a708f2e874b054c1d287330fb24bac4aa87390e5e05b407781e309aa09d443994290186038c7ba82191ecd0d0638382e109724b82170c6eb02a607949eb8a62805b07f407781e703ca0d0419d83390e2e19b43628151033e0574016895f11aa248c4e288b705fe06fc0fc85e105c2145425042e18fba1f843b9878f05c247ec1bd94531376274437889d90a2e123c4ed45e181de) (ReplayFast.packedGroup 6 0x2d62032c06518e111ae86290c1089e42ea21fc0d7006110ce0e2943c885b090c5be81d887a7179c9069286831b0554958817f03190ed674b841313610e1e20e91a8870b11dc681863705410dc61368da086bb19f435443418dae1b2433143318b1614642c4432f8ade5372196c65308ba1f0c419400f801e1ec2195c00f06e1058e00781628653003c21f4167801e059a0acc00f02b10c9e00794fa864b003ca7242fd801e4c1a170c00f28c10b760078b7a85b7003c9d242d9801e213a16bc00f08590b5600793b285a7003c9da42cf801e4bea142c00f24d90a0e007935c84fb003c9814277801e4602128c00f254d093e00786b08463003c921422f801e4892093c00f024d07fe00791aa83c3003c8d64031801e00c20ecc00f0a91072e7de8eeb1da9008e01183f6835b09fc6b1821f1a6d065e7b9821b1f0d06460d68bfa831f0d4c400415788ae10ca08dc36f0a8d01be0378efa8233035c1c240f181220bf2068c00f049a03bc06840e3898a49ba062c6eb258d01be111948a80db089c8bf402d868629fa014c1bf26c9008e1fe84dd07d1006e0c7811b06ba008c0c7802d00521bec00d922104ea09cc0f2824b013a261c33b815709ea174434680ef06ca076443d894b10c2231c06181c525ae1e343c38731033a1dec07191c5066201bc036873901e208bc24785ac8053031408c802d003600a45b5835d004603bc0f381e311a20c6448281970322247a0cbc8dd0051046601488dd031e244400d802d00521bfc0c7819703960ed4016801b16d623cc17b835d0046006c01680ef03ce078c13e938520661dfc0fc877326f6107c4658119119d072e00d802d00521bfc9108b6b06ba008c07781e703c6233418c81f9111623fa0cbc35d003600b40148b6b004603bc0f381e310d20c6446e886b10da06460fc888a8047031401140cf819e4752062c1e50e7a006a011c01b0dd2031400d80230d39046624884e48047079c0f1802305ee4a9438b801a80470d7408c80ef004647ec3c587870ee61d640c8835d0686063c48888a511e5064606181f904a6211c19186bf05b9008e011896e831f11ac00d411b8046262a08cc01b08d621ea062c2730052031407781e703ca00b4955801b03961bfc126933712550316016801b00521bfc1da802d003600a45b58191018a234408c88dd123d046607781e703c609f40fc8fa5207a089c0a18eec818b00a40c880ef03ce078c08c886911ba21b413e81f9018a40f208cc0ef00360934016802903961bfc9108191266e046446e89108233003c07780c30a8a14ec299854114ba00b400d8b6b05ee09f40cb818f118e09f4077836503ce07640f181e503f236546bc901f1f4a40dc3ad875f046208bc19281eb03d20e243b9819d05ba046c08c862b0c5249620c7c0ef018600b400d8b6b05ee063c0f081f91b2a1dd416d41e186b6234a0cbc62703c201e40cb41e181de19dc19382d31199065e31386ed01de16dc1b288050eee1d848e088c6832303bc016801b0052072c37f824d266e23ca011c01b25a200b200dc8970046064413a82710036079c0f2802d255622f445f88d107a61e343c286fd25a64eb425c84d71192233442884911195064600d802d0dfa078c4e180e9275a051c769417b8dfa4c92014c0ef049a09e2011c01b005a0794433824a8037079c0f2802d2556008c014801b12721d5c456401b805209c401181e703ca00b4955801b083e21bc43283491af621aa00dc0290036008c0f381e5005a4aac49e88b10692093a062c57f06b62222014c01b0682079412581e703ca00b495580231106006c0148345127a031420f8880818b079c0f2802d255602dc495402983ce079401692ab0046220c00d817b1161006e06280230036079c0f2802d255603bc1398275110200a444181911126223419181f905fe1f7c3c587870ee61d6416e86bf108d06461a28926805309d40f2802d049650a413985d1018a008c00d81e725561a34077802903c6255c44a8925117e0c8c1a481f9207e3e942d68813103a474c3a68b25206a0bf41f89037207612fc9fe40c58046079c0f2802d255603140c88273121a2254492834911da0c44450890c832303141a0802303ce079401692ab11ba242c6bd84f282f7107c44d80b7110103160f2802d0046079c95580c5112622441a188a5111d03160f2802d0046079c9558345069e242c45288ea8047079c0f2802d2556008c062817b121622440c8890d0dee065c37d824b013a515c25c84bf0d5a19f448c41978a2a24420c8c27104e621b420f891e82f703140c881e703ca00b4955817b112607840cb892504e209cc397419783ce079401692ab01de065c0fc88bc832f03bc96b81ff0f1a065c39d871483c3079c0f2802d2556224c062801b01de078c35b85b70b76094449e892f04e609d4492824b04ee0274a14878d0e761ebc1c3905707ae24d20bdc01b005a1a3407781e703b2078c11881e120663ea4142827d02f616e483085590b5e1d4c40e800927d5093e6bd890482f7079c0f181e1206609f400d832b065203bc11880c5032213d41b2824f050609643af82d5033a1bbc0bd82cf04e6410c16b88ec85ab1d7c3ae819d05b21b0a141c1e301de006c0638fa9005a1a3401481e5049641842ac85af102620748e9874d1b1a2c948f7905720aa00d417e80e91de1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111e1b6836b088e09fa300c633092619922f3c09703710f56338834d07a901965698ab716c60c0455d400180020192197c001065d16d600085b48bcb000441e45e380022a9209dc001027511ce000847281030004040443d800210f22edc00116810c9600083248b5f00049dc45a9800217922c4c00129d115ae00089dc8a0300049674463800233da1f1c0011a510e6600091e6872f00045b6438580024cc2081c00102050a0e000828280b3000402c4265800209921bbc001102d0c36000928c849f00041274231800208c20f9c00123bd03e600080f88377000437041b9800206ea0dac6e5257906be0a986710149069e0df834506ee4ad20a6c1bf069e53f4014407186161224513400d800201941e04001829a07cc8dc80010eca0e540388399037206d40d381af02860514186828904360894006876d1bcd0c3600086f30896356a0f9c50103e60004390856b000201c43b2830d2372353c1cb87930f3e0e141f18401075e118c0a28d5a870b00041cb87930f3e15ac6a7838500e114060f98cfa89fb174c9054385875a1c9a0f9c6b70001029e57d8af30832106c57e827513e100062ed8385014e00042d483f107d607cc2c48d5a83e7176c0f986cb09fa140436c85ae8bb707cc62545a9870a4d6c038438580e20e140a28e2e8a0709d493f44ff96be2d5c20c841b16c209d4500447796be121c5ad4447971a07e459a4385870a07cc24086cb09fa140436c866528e10e160f986e90d7d07ce0f98071070a37743b2800d043e36d470f814d1a1638fc2b58e250dba1b2c28185d90802174c5824385828601c20f9d3ef00e318c427e8501092e190c0f985e300e20bdc1cc86cb0db21d9433185e7061a384c6c0803d199107ce053800109fa13fc23b84e909d6371c2d480710bc6088c01a839903e62fdc3a58723070a19ac3694385873201c42f1822309fe13f423b80a7000213a4346838507322fdc3a587230abe00d4361866b1c9507ce27f84fd08ee029c00084e90d1a16a403885e3044600d41cc8e45088e15740f98749103e1804323876488ef01c42f1822307320a242ed84770ec9176e2d485e30732029c0008d2107d6176c38685e300e2088c01a83990aba07cc3a58723277a1b0c3358e611a1e03cc72443858bba0e122d4c5e300e2384c3b285a908ed16261cc85891d4518c603882f70c61178e3b28cb300e208a418680a70002053467d8d211a86178c2d486471ae51c862ab8d6c8c5703848fb407180e2051c315456b814e000427f85030ad511de18683991992089c6f28745237e380c71f407188ee01c238bc745237e386a038cd5b19c201c43b245899a3603cc7354071873213f4281830d0b12089c6f2855300e21d1406e91bf279a16122f3c7650bce003238ac25b04951c3673e8d2b01e63b02379d1b91aa91ba63748e45089646e474946e988b211346b346d3873230ec722855f0d8511de315839909fa1404a38831b08ed1afe1cc84fd0a022d6418d94708c5734e466081b9036a13f428081a7035e18ac6f386bf092d1b0e01a874e8d7f190c01a83990eca0c341138d808d6f0e6459e4631836a069c0a7462b836a069c240814e8bff14dc30d45db8a02140c6ef852b0bb516be3309470873318c40a183988b0f174c2c043998c560a9c0538001073232f407e8a550ff90e661cc86310c560a9c0538001029a051c6e593611a350e662d7863107321d942d7800d04420c342a985ff0b0e1ac6a8088108bff088427e8501162116be2d7862b1baa03f415380a70002053452a8d2a8b5f16bc2ff469d806a014410c80768bff18ac6dd80fd054e029c000814d14aa34122d7c69d0bba18c415d86b11a86156c22987650b5e050c3228cb31a5e35b43cc86930bfd1ac615d80a7000234843bc469da372355474982bb1c0d18c6318869d1bf2376415d8d388d3b18c43158db9036a1b6400681f705e6467a315c6310c560ac41578d731a720e66053800124361d940a6800d1aaa051c67d8d5b27ea350c22581431966179c1cc462b84f618aa2d7c6310b5d18ae34e862b1a791a763188dd9028e382c05380012372381c0a6800d1a7a34149fa8dff0896050c9d38cc288c735542318a288c631a7400682f70db206d40fb82f30c621a7634e8d73056e34f234ec2b9056a3862318c2f7233e395c69a82a91a7918ae3158e19055e3752315c2b3057636ea314c4871829185e4f589e5097a279a28cc51915210a1e1858286814f029c25c86d30d961ab22f3c1f71d6e088465945a98eca003465d8d48814f029c2f385a927c1179e27e84ff080a179c25d84c1155d179e27f84fd080a2aac2638aa68b53029c27e84ff0b522a7c55045a989fa13fc63f40a78b5212e40d381af014d16a636986cb09721ab42d445e183ee12ca2dccc2d083a313a2d7ce391ab516a627e84ff0b17162c6248c53098230e22c5c58b098e12ec626458b987e12f461b458980a2014c1f144478bba177c71584471b8115b624492a08a9317f4266869a8a8f135c96945458dae1b242e485c50a2a19920d6cc5d0359150613f8e0f043634ea28cd41714e90216425878510921f340424517861e18c49d082f10d8a1c8228ac6110c12076227ace971a050e162af803d08a61daa094c385025211e2279cf651f120acc7bc418d898a0632247c70b25bd11de5ad8b5f0906) (ReplayFast.packedGroup 6 0x166c2cf45b98b722874510841b185d246e8c793ff0b92033a132c0811d0a099231dc4630c752466208840f272a068c0d8941a854b0ccc67582a4922f14d4296853d0da5245631e92f8922713242638a908b7316e450f491182ba2352487c6cf0d8a1982485c90b1b41243604d84b11b410ece8f583b2921712c42d14905a8a22faa3fec3f70ffa0ff2481c44f22e124065738b0d06a6291247fce3515151f6e1a98b9a891729ac551834714f10e1e4fa87db13ea0e1c24548fb95e22fbc2bf8bec91f315fc53848f78576503a27ec54d09f9073624281cc8a930d542a4408589820212012c1a300490c960e4832491eb1564413402b8de200aa14cc683053123ce0238e9c91e3070491b45478dfa151a2b6c6ef0ad923be1f79524866b17bc19a430d83ee0c3227cc4f926ed23b60de8c3491d70d5459548e98b2a2eda473c1072a0d169600d85a4850f0a1c5c2830317b1239618892008b3316641fb48e385760ac47e3412785e24cac093486190c2078c17648e18be2483491942fda6560bf246fcb0b159e2b9a46ec10503710a6614c833a8147028c99c921285a7006c16948d994862c041a98ae28f2b1e545d08353068a2b823caca4d297629020d3c6f1034d01b68938fe71e5a01b488a4447888e2bea1fac3f5168d00b6016879491af0d145d845a584a216921aec35d02d507e659c81f91721235604b824691a3141446848d394ae2d3c1a98b6491a3102c26384c9153518ce31987ea8d0309440dd44b5896a06ea1d6c6fb0cfe4a7c35682c3075a4a1a066c681039e19ac0668210919f1bec35648cd8b86526a465c66b042123260df837a918f1bbc2fd92a30ad92316182830b16c511c636886ac8797531435643759dfa0f2c58441fb8c4a1bc41ba81fb08e1230676d940f1e4d22fe45f8223043a3ea245fcedb042e3bc245dc8bb117b22f47f582231e6122f611282291db522ee8638fcd044e3c5244ec89d1f9a3ea410f8fea913b2274112821720bd22e6378837485ab48b41ba416182c20b5245bc557295616aa45acfd521ee089c78e48b1a3a247ba456c223042e3bda455c5bd0b7e14541a048a983ee083c186c27f0619229e2fb84e29147176491f8c7c89eb13d409748a1a08a088478b489f96022bec2658a42913b410c10d90c69137006c0c5804102b1225e7f48f2f044e44b244ad3a914890cd619a810505491c9e0b38726818f031c9f2489389962a12448cf1f111f43f41138fd6911b154464385808e3f0a4c38f488397ce220c5f7488ba08a3f3c10d90d29113087c1128faa910f170ca4f4883890e2faa440c36903710196569806490f7006c00786a88e6701141f14301949628f41808a408a87150c39993ed152121e636686df0bb121d601e856910e9198e9f7866290eb086c0a44873854e18620a5c22102950e961d28f748c2b14ac29b86148b330fa425483fc875b05a427540898b3202242008dc3075921be02882191cc912ae25584ec90db03e401847d18802109665387d108490be655e8ae305f22b32435c1e5026603e402481b900d2025c018486995ee2bd42418afa90cf04bc4d88d0290cb403c1148ee08d33083c106852b1b2101960328b6306161a62431cad515de0c0458f48618fbe0bc242fc7df260119561fe84d50b4516962d281d88abf1bb432a455b8ab6157c985901c90bb044c16d485ba582198c31a8214909f0f6c8ea48499f36191c7ce42df971e0b7c612484780020f0a41ec02701b516a62d4861b0a561902419c66b041915ae186856a8a4f189c293482380020efa3c8d46d15c62c043c88afa902f1be4231471f86224c0231dc30d042504a64048128896b12d431d81d88867071421986bb19fd01de38f80769003003c1a047a5a7461e923fec4a30b451fee7c186451f0d1f8e27887e307ed1fce19783c08fbf18f431c81d88fb31be412680ef0cb60204007459f8b3e06ea3e1c6ed0dde307a32fc65b0cbe06ea3dfc09301b51ec63d887bf2266192489347bf8c8e192c89547bb826a05040dc47b1a196431c32290c287231ea436783908f5f15d45ba47a98c1e1e6637c86a88f031b3c36286628eff2ed43df84248ef707248e147798ace05223bbcfe308023f820a4c5511bad04de0a481370371052e0288569239104e609c814b0371127e0ac81b888cf03f401840eb81d603940dc41958fe61fbc3e687d908ca119c35d8195093d02960aa866f01491dd602b921c8ed73574a5241e183c211e2332c6db0d9a199223bc47716c51d965df841d17911d7e199824a8ebb0e14150475b8b3e0fa23abc6970b591d565028ba908362eb23a8c9f108362bca17fca0308362e22115c2ff03f208aa3a7d439140d0cde19b82468713164c1c485550bba47fc90947498cfa05aa39ec4010f511ce65b08b5708322d7a399c4cb097a2a22398c1650e5f0584018462f8cca18bc1504331a37e0cc2365c045026204f42d786cb017e060402c472781320f9a390c2d301d91c361b5812303711bce75c94308dd3043408980d08dc3038479a40cd839e03340dc422b84561d448fd46dd8f76533236ccafd13e22bec3dd89428a2f0a4c28b46d3a5360fda365c01b0b5e011416780be8a271bf426b85128d870b1c0a746bf8dfa138428941b5899a06d235bc0d104cd19ae031805f0371042608485f1170518c61f181810371)) (q (ReplayFast.packedGroup 6 0xac476b48a1a86233bc919488191c6405c15790b490df21bc44082b11591220685982af202521be895909f05663f9a431c881054120069ca91a70b991fe65b08b5f083e28023a4cc07141e107c602474188a2451a379c6f3251108a676182291ed91af6149871f0d9e0cea345c8a10b55118e107830d0cfe118a28ec52b0a6a14dc4bf885e88c707dc13f820f041a20cc186801f00421d2220dc2230452405217ccab914760d1455d408d84e6118c20d808d09663b4c17c446392a6023220dc41b1da61d0220dc08d04e6118c24a8ed3083602f4578441b8e02118c24088011345023604682730222106c4b080648837106c046827503921744769851d0df609b499b898c8a3b106c04681110c3221bc769808d26a2106c139868a8837023476981890222174420d83cb8df60f2a20dc61908360a2e28e828b16c5106e86b910520a621d47ee4287850e237a046c96104e65254046421d9516106c541408d9da609cc10e808d131e50ec345c4630902262a180c68b003e00844a5421d843a3b4c578421d88c61204139808d0ba20c04383923f015219549009495043a2692180c99108c61204139808d04ea02a41fe83f7240212e427683d71da62b4435e830110c60e0c3fc878f0836362c572499184e602342318481132126d6324864b1f411cae4688a9518a50236395827525fe022c046846310f21eea395c045003602a443c8249240209cc057846303fe3b4c24081410e5606ac31882dd13491cae0549201298a0cfca4a85d129721caa4d9ced3036526b604987ba935300040dc800d01a600c24d3c0010372024c01849a595c62bfc5668b011486149c57a49a395c6236444f9266834f2a040d38ba693432ef45f28a0b17de2f9c0e68b54933b132451345e78126179a4cdc6e904cd21be1408f89220e3f7486b8f2520a6038443748478786211c00f816a9003176400d85bd0b7e20024ccc7010036181c30682510bb11a5690a91070d2a43fa4cbcbff1436106c6114995896213a24a9c01b11561f52096c12d12a50e0e0e283829327165429249878576435a41fc9ef13ee20fc4fe495381ae50aa469c94111a51d3e3a78bc68e8309d42e8874113e12286902839a843b261c10e88a112a612362ab848d1c0126467698991131727e44c549919da6263e13a85d1131b1d044f9498b84ea17443a089ef144e27da16ec01b0df60b723a0c98d1316038478b87411ddd262e7638f7f006e262c7b9498d9e4203847c3498b8ad23e1c0a48f7e87c34e6c75c83e08e57431c78a90bb208600dc395498995ce289c5834865898a327a2c2c037007a3b6214bd49d06760a5c19f8031035206ac03444638b0a09b4139846313162624a4a88c50246466c7ad814f03a621945718a4315ea2bec95b8937243252e24c5c58504da3a5c4c48f1d21f2433c86d803728ca22b49118fd4931316141368463014207dc13f8f5b12ba51c40e9870d1065257e8698f17044e3f3a231c7010f96499423188a88d6309b474b458592be2a741398585015252ba2c2c5d10b0a3b4c81645858eb643dc78e90f9209615a4a3285850d623f524c3cf2320a2088488149858b5e02fa3b6c76d29f114962ac852523dd25d65128975145e121451b498393060ae41568ed693073c4c1558ee8930344ac8858453223d249e2458a6d0912249a4bec24303b11cfe39f82c892f72f1c1858c20918b23145718abd12f30c1c57f4977941e301420d8bf292e7106c4b98489090631aa4bac489090628c24b9d3970836121c62d4971a3a207c24b7d0cf23f23f524b6d0bb23f23f32493d443124d25ae874864521d925a64f88af3083a2bf24b3c30d11951fb64d887ec92cb1c1c97b470f80920f8a15bc2b70e1d258e0e8870907012586054920092bf1f2c3ea47518ac24fca0d9c75115f506960d281b3029d25760d192ac8d7b1af44fd48c5918a2f2c1848b4e92b33b1c7c382271ec9255e7ec940f21a525467ea940f219d1fb690383bd193615cc179475b8fda51aa2e6c5cd0eb522d607089f0915b22d4432c865044a22b23adc0d904cd08764a88ec5045208747bb409181221d6a450c8a121a525569f183f692a7421c7808221204125467c38ec704423dca4a7c40f0826526a4a6c1ab04cd252e0b580008ff71fec7c448ad84463d523f6c8ad0fd922be2628a32814302841068e97041e04b44d747ed915e3b8215bc7ed1fce0adc809494982020a8a4a3c34906aa2eea4a2cb9d17a1250e1a183511765249e4938ba3069a2f824a0c93b179a0d5453a493fa0ca3fcc10d914e927b2fc45de8353150124be5e5857f1791122e497848b19e22f6a49dc351069e2a42345c68b078524e65e68bc7097a2f1249bcb0106a6290a49ad44f069e23fa499d3cf29aa2d920c6c429031924c65e08c0b06a62a1232ac65507ed24be9fc848a83df086c0f742dd85ba1762224c44916a229641a98b68925b24b415d82af215524b67fd82b11f8524ae7fd8ff3089a3fc2494c459089a4422224c44917a20d5453b4449869e1122493d44314f9249626d85a28d171a2c19748a391460fda25bc167096d248e36d86cd0cc1237629592c88203040446e46698db61b343344921a20a0acc84c491f959a277c57f42d18e060b4248ec553265a07c2470c8e116f12206082810111020a7a1f3c59f07cd0ece1d98d4a8b3f) (ReplayFast.packedGroup 6 0x32407282490e660e4445d84f1080a2242064c0ab092a030453140ab84d6032407481470192173c060930f016202ac0e780dd04e2006c072824903fe06e439980f911760a9c42e804b03f60cdc35e816b0a8e146219bcb8112ad07ee13a8497120a0e8c1dc823316f212b4a0640c9828a09d406081cf01da09c419b801b0192032c248885d118a2fbc5de8be517ce275447d81fa8b9f03045784337839e03b491c8a98818302dc13580c1028a48aa066c4db25a903060a280cd092a124c13880b70902073c13a923b01da030406480cb289e23fc19b801b10ba1ce449a81bf060a0dcc3c387590f161dcca3b92b7183e303c59a8c5f0b6e09642f08b8c866f073c07680cb0192512c411827501ba1b642e7885d066e24d455e40cd828a033254dd44f11fe2ff437881bf06f650dc3c687f51535033613880b7028e12040e780dd247635bc076944b0192032c54c8491261a208c066801b10ba186446289091e4a441486b90e30aa251fa066c04927c6119c29580cd254a3b4c4d24a998196032413a82710902006c42e88c528ee513c47f8bfd0e7206fc1a785fb153250da552c22504463cfa4abc95f12ae503c2a891f71db10cde47f944f15ea4adc57d4191812e06442d0833695472a8c4d249d593aa2d52551c51928f12a8637e86a8953f290c547857f1519298e0e78a62953727ec2b68944953327ec95b8944874704b41d1820e952b09d448249fb93f62bd2119c23323e52986a3c8ae31486298457e4a938d4a1a8c0c8455b8ab6456a0f1c1e300ce00c253fcabb253a2b12538c6af25565202150ca71054129661908ce8912329644484a7da40e12cc24b45ff8a5617fa470c8e123e50d763c1835c94f30c549008a778d8e0e0248dd42514e9040619981008533476414c48df91be0abc15d8f128e4f4ffc48d85350a761c9a51eca3d14e73b4c55e4a71a6a61d72531c27514c525164a28afa94db085c8334a6b839e0b4c07642679d66099c2e693e8904735bc915882294c748e4482416582ca529a52ec01b04f9153e2a790190aaa406a2a7c5530a9e153480e4299853207624e1c5d32039059680a821720e905860b28160928b51d460f494392862512094cd03025124b649689c293fb17dca19475d93fa1d723b3d2f90a3a4f52040c00f064e0202397c3390ece1cba468c10b049d098e13187be880b23442024a5988363d641128ee294a722ec4b64a4b95722b1c1a38aba945b318c516841d1919287615590ba930f0ad44c346318a7a18c20b1d41d02c50f862d883e083df154c0f742a5812e0a92435c05f1439119e0f384668e53125ca5a46d3828621aa2d4c6c70b5118c629a86d2814b131405244f9808a18c2216c72908590d8e1b184f8918f1224463487b8df221ea3d2c2f70f49291e31b929490cb21945568ab1097a2aa251ece791f7d0e1e7698386946f05640c5486590ca132c25f8ca2946703f42f74a31a322435a2f7ce790bde0a72517c45928c528a64bf8e790246178a127c1f704fe093a512cb6916a20d1c5a54a219f9a2cf485d49e1838a278222dc45b1ea125ae4b590e48203040414e41dd83ba51e24c7c41d177d1b7e0db86df23a91016202898e8dc31b847c9450980b61422208c1ab0e4e10424a7d1a7129d235e2098e9711ad287e20e8a82943b098c10649bb93760c7a504c43f082927f61b4829c909f00c421f884e93f7301c2bf8c0882c7006c42b816290472c5c4114895948e22524fcc31b230924666d08918928f024c03080da8697251c558834b14e121964328ca493ef2a045f284c317d124a64948c46907b487c1f1883d0229129e253898c93eb0b0425849f3831649cc46a40b9815a02e401849ed85c636c24f5cb49169e0d1452b49df868628fa4ddc7df13a1235e208840f01ae52123edc9bb13bd146628c88d70fb60c841a6851893cb2f2461383531519277e15d89dd9ebe086483e49cd98520d5454749bb85760fd6113821b1dfd07764e689bb0562237c7d282211f91046e7f58fe70c8a3fba016c3f503ba046c01647cf8f9e240a1fac11b07ea07724edc9f115fa107c57d443f81a610fa4ecc05f0829275e1a18a6888e7040423949d5977a0d3c54049d3a3162fb24e8d4c1063d273e949900c939b51e44dd894a93972a3c2428a869393401c2299012938f3f247d282211dad061e0c3818303712206097888123c12716779821b1e7d26de5f9841d141d26364db898c93873f7c84e82b3222517be2f7939a9383286c613841d17fd240e7f791f92225238e471890293770abc15d8f13044e42da471c8e3137526fe6058a85098a300a4dec0e11ecd10c644b8fe9101a44320abc43102ad26ee8048ffa91af235c5e64903a02e30f47fa47419fd2503c886445b9ea63ce42288f42886310c4481845b0e81240e218890322a526e61338278912b225458349b7936e115422b9112936f44ac22d910a934707244a949918d56478418f498b824a11ec363898a931f2f545508353191517b675c94310bd9055e589815722aa112c8b9498da24a44bc22c910c8bdb0cec19c85ed241910165368eb9080a2abc2608aa6929b006c14c8339050a253219ad40b0669262e36786d709692206440943092a749cc4bf48819d7248ca401c88110050cd61078833066a0c324a5cee9203608847db48e388b6113c80548df9dd2))) (q (q (ReplayFast.packedGroup 6 0xc5c18e80110c3e467c2f586610e0209e21f0c01b05060b82121c02302ba090c932833d233e199a1b4c01112ba024c06d42a182ba28cc19c4243821e042c011815d06d20724008801b09661c3433580d1087e1efc932939a8197467c317402382ba0da400d84950926008c0858111021e1eec068843f0486032c1f084430fce13a437c933d0caa052c02f84b30541090e011801b021605741b487bb021e10fc06894190222051c0a281c924e6093c259808d0cd2090c36893531cf20cf2334c6c504920cfa121c75d04922f72011c15d06d2072400d8145026a051c0858111021e1eec21f868109ba062433485a30296179c02f82430966008c4aa8e130a5e28f2334c68109ce043c0ae83690f76042c0688111028e07249cd8bdd0d8a28cc259866911951a060e493868cd30d5c96046659112222a32ac70106d200bc35186070c1a1964340464b9e4a0acc784416782ce111231dc59523fe482a318c5d31fb11876398927489772df43ef42378016012c11b824d0421039e36786c7061a039a0cac483085212ec0ca92ba89ef2a045d38345177902d61b084c30cee13dc05a457da4ca1f2c31d411f9d664e5408f436b8ab23af21a3c011028204d44c242359f9642dc11a9041043615a41a38f1308ea42e43a291bf1c050d1e1a38fcb216e050c84d80391ef600f485580111ba6051436590b30cce0fc432590b525de141c6104347846a410485b85691f96086c2a990b90ba615f2189c011298d08d685b8fcb0c3a3c4c11380350626096c83f824d04da09a423a87432172473c2ca8235214e174c575834706d5187685c831304d6016c12d907f049a3f2c03f8509007e42ac7bd8d4b23da34c227ecd31239e204c27e45e18aa6089c38b847486273f2c85b8e97215e173c78992f927aa15d418945cf8aa6089ca11431382864c02009c313002501fe008807e80f7038403d45c58aae1a2a2a7c099027115062a0835506a62aea2a0ca3b06a22902299c31f16f248cc09744e58cf64c22267c08d04f111c614293f6888f384ca849418885f09244dc44118d8e2e921d3d50913a50e8e00889d286d715644b842e9a7ce4a5433c86a685af10fc3dd42d38f021a9a13fd0631f520acc8194165a94e52a40b2427d8d82192c324901a847314bc2958b9e8457055496141f98eca281a0eac5950471073e868940f1fad06de01d842f265106b658e8add1492069e3be8d8a834b468486890f1089643d20b0c6c908e1056601a8d748297043c08581e5006205644d6411f996a276410a40ed97da282c20e8be280330064010807e81b7015c06d40e785d2083a072caf915ea130c52140cd8cd61eba05bc3f10d5d02ce3488c0a80fb1aec98a407b8ba6052a008c00d00f6044403e80b3028605140088669035a1864272902c80fb01ec1b4836b001a04449c183670166050c0a2866500ca315c6db8df716c60acc69b407b816603a4059807d00f600340e78131021602dc44d40b3801a02cc006810f021629aa065cc55132902de16981868157502477c408f8d921b44354400d839e02ac00686cd23b6004413a808f00d6032c33480b68197050c04740b7a05a09fc1b5836d06ce111c0fc84890195023e0e780ab001a06dc0d280ed013a03344918e13016e023c5bb8af0819b00340e780ab034a1b348ed80110daa0da41b58367063e40b4163854f0a8102c620889c91255025e35d864e801b02c40728271054e003403e807b0156073c066809703aa499452d86670c1e0e9c00d886d293a146409882d70a8613b43a04097801a01f407280cd00f6073c073935b074e02dc299886d012e0e62073c00d00fa0394066807b039e0e6408680e7114a21b413e8097812e092a075c2ed122a4c02073c0e5001a01ec03e8271019a0e6409881cf292a006c43682d702c20264a248bbd17de27dc0d340e5839e003403e83e301ce0032065caf517822ccc4fd8c0504562e2a058c143001901b680785d32021003605581cf001a047c0a7400d839e09ac036941927c602dc91d852b1ade003446580ab039e0124a0c80b727c614cc390810d04e203fc4c880fd247609ac13a93c31c2602c40ea946903ba1ce2058c0ab039e09d406e89d10d8e476ca3883750db101b605581cf023e09ac13880dd0036032c04e80eb016e02c4072824902a203ec1f189f904fa0a9c18882c10746469c107949b135e105454a84cf275a4bbc37186c509720cec28c806d15022e9ca2b93dc874702ac13a85c5120a0e8ca38837515e117160558275099e4eb497786c509720cec28c8a608197073c07680cb0226033608682d2819735bc0e79239015609d41358271019649f40ea883328d21ce449a94788197073c07680cb247202ac13882f704ea0c7c06685f30bfe18641e084cf1a0651c454d40cd84ea073c91c824b04e20c7c055801b04d60bdc2b185c50caa0fdc31887fd1216168c4c582e3019a51c41ba87908b8b275447d8bef17ca2d542fd9132823f047c0908a5d2895153e35489268a8f19fc55044ad8cce1fac30e445b95ee121457f4411945e24aa202cd9311ce2dfa1c8c32f07850cde4f581fb92360d3c4eb40c988b6088c47140c18ab2153a055c147018202ac0d68af081570304064807d00f602ac24a849304ea039c09c87270036241420885c50db9032605584950182051c0e782710b9e) (ReplayFast.packedGroup 6 0x1a609984470392004432d86f92442006c303860d25a20a1413681bb04621a8c33d91990316050c192815b041201a496683bb07f616e2192c133064901e603c936a833b01e40ce471b80f21c6a402c07910092456305861305b1244e2338126893f043c24f49058cd6084a449c89318462a2c2668c049127244c4498c0a91ff04cc09f84f891f324cc5ee88d28b5f0b8c4544389858a17a41c44391872211bc0dd454f808201fa05fc0bf02c704cc09f85ae81d303a40b14095812a153a39fc73f00591c4ea628712830f061c0a3801129ae1254248811124ae268226cc01b01a208f426c48e384b627ca45fc01b021e04c424f40d38036015c06982ce830f061c65744d983fe06e20c3c4d9030e22fc1b794d700220444a5f89a0917f535c91e8bbc830f238c092801b0392061c085810f0306018421f88bf08f614dc94a48e78d8e4a2a471c12508f2291c23e40a5837a029235ac1250392127c0209226885b1ad435e842d0e3d222e2fc91048e73156497181f08e234cec2bc87388aab15642aa8fdc8d97170438846659116199436548cb9196085c112907a9197406410f8fb48db719040dd436786ce1b6a3b8c3670ee10b9e1b382e6826f0d9c09b43e186ce0f821b6c36706d90d1e1b383468a9f0d9c2a745e786ce179a2bec3670af90e461b3839082970d9c0a5410186ce0402387c3670e1d1cce1b3873291930d9c465418786ce061a41ec367107911ce1b3847286030d9c180484786ce211a2d4c3670b5122fe1b389a8915f0d9c4b348a586ce25221f3c36707cd167e1b3859e8da70d9c36944b586ce12d23ddc3670f7504e61b381388fe70d9c3f9456b86ce15aa32fc3670cbd20ce1b388328ef70d9c3bd466b86ce19aa000c36700010cbe1b3832e8b6b0d9c2da45e586ce179209dc367027510f61b3843c8bb70d9c2ed45af86ce16ba2c4c3670b1114061b3850087c70d9c1f1439986ce0e621cbc367072d0e161b3838482070d9c081428386ce0a0a02cc36700b10dde1b3837684630d9c11841f386ce07ca07cc36701f106ee1b381ba83730d9c0dc48718e0e21c244dc05d0791223e16291b2911352fc27644b789da0fbc25b48798022276a43ac3670bce091a436c017239520ae02091b2904f487ca4247a98cfe1ea216bc3670216043c0c182d68fff24bc57145038a0624120ecc60b0c26076224fc3670392127a311c0430625100e20483f683eb0abc0fa4389934646ca1b1c5d310e9063e9738c0b06c609b40e98363263a135460183630806209c41581d3263a12e454e84910e0e1744a5f801100f217642d98a0f037a2f0460486e50cde0d4c6c593190f1a1e1c3c487850ffe20a497694450c4a188c0c7899f071120aea6b8a84880709cc1b1c40304d20d8a201d4d7150a4b9c60584031b162f02201c3630806301c41587c91805100e3c488290f1a1e143c394bf002201e40aa866f098a4baca2283c7082628b4372882b13562f5c630835f06a6063c20193890ffe188c1c4482b802226da1b1c3631045209e1af8365165d0d8ea5f92e729ae00446058b33150a302460380c30b6e06f437289b70f9226fc60181550cde0d8c5e0893111d90d8ea5f8c090dca241c6008363269e2e2a411c011141d1ff60238011017d1cbe00d824901761cba3f6d3e30a5e35da217c011085d1fae2ca85c48fcf1a8c352830c8fbf1bd446447bf8be228aa3d9c70125ed1ebe37f837d04b6118a3d0c08f11091df62bf8b008ee713b42d183f88ee30044a6388e70a011b062a686c08e4b28fc47c8a6e8c0b1554302882b1afd01ce07080330e4a1cb465880728d731a4c2aa8595104e204c8e787630d711d9619181768d73177c35c475d87d62432173c2e710651d163ac877123811ace5c78517175d09662db8258812f1acc04b474180222d8ca5f87f88e7b010c34a4739845e1ab2398c55923dd0f9604a843f07c9001600291ee89bf137ca1846db824a16bc006453b8dae14ea27cc36709f1187600d861c88e30794238422b898608aa066c6db01991cae0e88a78880b1244202469b822228a21c5c6fd0d350a9602f838a84c7017c1314105820a0a920e3c1c70022278214bc01b052d1b4e09f86d28b5307944d340dd81ba25ca29dc6db0b51003600692fe8a3b14ec28e441b8836223a393c9431449169600794f487bb07641ee85a48e431fb4681469b8cfa50ba324c6490d351c5e00d81c9146d1bbe02491ae8dc7247c55e46df8dda1b9c6144573917e52622a0c54115de2b1c1a78a4c88f711ec23c857307811b6636c86ef0de22f1a36ccc210dee2f2a36acbc70d9b107c5e446cb94da3fda2e4d4bf13a5102e395840a819f17248ea81a30356033c36f80410a011b062e984011b4a0ebc40a4681844e11d4243c745237e1a021d7c5670f4246fc3d983af0b02121c21046a781c21cf234ac05b00fd1a2e021807e8d03154c2e991d709f519a62a98ebc8cc30aac11a42679d661734a6d82668cab132c45745c782560bb2229c45314624402229c5c721e2114c86845c7a322114486644e58b8e13921b6d33b02c208c21b3c87906da0d9c317c01104f1187e00880188bc709249978269048d13a634a90cb218a1a4486444dd80222fe2121c4dd0b71008e01182430266043c008810b02ba178c068831d09d20cf4a6282788bd7484c04393d889d3)) (q (ReplayFast.packedGroup 6 0x9cc9e542d7a0263d5c8be836b20e50a862aa815d0d0e042c08781870392004400d82a104e60e043629197067e0b3c14183e10bc619ac16b83868aab0574085810f02220724068944710aa1c3434188628543042c08885550542092a2aac0230222004413c80d50c320574085810f0392006c12082cf0506012c3358ed3051602a417e80651fba155479242a18542093c35c46398c720bca35cc10b02224a940f2920085630ac435c449f9d660494085810f0036019c4d8843f093d1e969d187a50141099682190c71e2a01ec86440559e2a42fc84090c700aa42f2040c6f9010103360668264885b10b438f43cd88960f32193c5c1064d034e069895c85cf06a417341018356040231dd50914e10f7600d83dc83bf077c31d435d8dfe0d723b3c1430ecd0e161c28e7883330c2c0cc45518aa23202132c265115d12ee00d84ba8fb3232c43f47c180362172169c6f905a503ae09180ea8533006c14c4347808a0d1a080c19f02010bb614982ec8c7b0f5c46b4631895e150a298c53109260efa282c6311fb513ce00885050a06274c2e0888517e2131c5f242ad89e60ae41568f70885b18f421647bd84f612c206acc5504ea035401747b58bee10ea0bfc17f1b151eb686f864521c518e6952863912fd026e04d824a8f47133447642ad855a3d8a040c60d01011d1e9a3802c8e23115c05944df89be299476e80331ed1026621f8031013247521ccc399117e03ec08a46b38022533234dd4bf0be11a162b085e900d11a06a4285d88cf7070c21d4661a77e026604c81b88c97274c581927e88771bac21d8c308c533a5ca4d84148c3709d426845f180224f2a198c3311029142620e8c9889f709cc18f43bb8f9614c2195d3ef002205140a187b10cce050c284889d15fd0c8e02e83ba843f087c4b1925706560c8c050912710f208947f3432383a20e04363925706b60c8a195c1d107021b1c154835b12c60cac92b94c328e2028400884fb040b081450c44fb802213ec2f8841f13e2286c4f18303069a280c38f8a048be3309c57e8a8d069a0c0c35944fb95f62a2c6118303069a2e3438f8bac86570d6ca61832b03a20e04363896324ae530c00887f900220aa427d83551516176e4f1841f151913ee5808c23061218a4050432b939a2d8a10fc1d107021b1c92b835b298604444848619043e44ac191d47105530494195847c843f07441c086c7021e0c8c0858111043e0a74519815d04820f8210fc35b12c607441c086c7021e0c8c08894c30c32242492b8011232608d4371821f245251c43fc82a90141087e087801100fe531c02d937f28e241cc050821f22f507f65718acd03fa2b62219c7e70c290f3647e87c116510c8e8fa869524010ade2198af4840b4e4461241ef838e0e4c53d41e58d8e1b3c36b939b0bb507561e687a28143028410290f4814343dc0f290c30492421487c8fd50d2e23d4409881d1032473c3a6881f09f6000c8e381d5049a0c84191909701fa33a487d82b70fd207bc877904b0be2028494144fb9faa0794124908521f223d440e874d0c363c742ca855921861ce443e91ef054e0abc84b88d11055081627d81e5040a479227dc1e50492421487c859521863f5486791f10c95079600884fb03ca3f5430d8f1d0cc221f400c91e900b601040184661840a19848dd896e8cc3186c78e804312dd13ee7ea90f70aa642147c180390c363c7487c85d30b2a13ec640887d0e7a433a2a7d21f0a9d1956a5f93ca8c97254470a82a7055e1a5c84b936121e9186e87b90f9040a3f5401a868108ea3e0c3a587470f36480c9268da5219e460c872407b8066153403d42218ad2088470193111b4915560ac855d0aaa441a30bc64b1db106160c2824a8bbb12bc65b80f0820f041c97445a78d924752243c48729490ae615c866089f34e5448c44e5847e09e225ec493250510861fb8a80879b164c3da87ad240610841e684bd0b4d0156528840100aa1e8a26fc03b006e00f4761426b84d603c2267c0e10ab2373438e874b0016396225fc6a30d4a06ea255cabb144e2b1224dccf51b4910de8da80490bd2223c16284e70a45001615d855d0bba1fa424d8825105a1ef43a68005086d0cae008801b244e498402e91e9065511c654984aa88db2af4580835115c506160c284f8882f150c44843fb8c6a22a21e9c08b11fd0eee02b8416864f006c42740bf808a02fa192c5c107ae1a142368b0285f30be430b430da5c2125a17cc655146a12fc51c428583a61c32128c60d0c0e0a1440b421da8620f4a0f3c2f903ce29041a48ad683cf0d3c4ef414ba40a23d207bc21d13c503be186821081ab33a40ae933d01aa158429585e903ce03f40778b6b03921a6c087809304ee097414184ce81df467c99e80d50c26003c2f4813f05ca09244a984e709be03dc0a392611341035600785e90222186a034c01b04a1018612680ef0509003e0118061001e006c306824b0392042c08780690cb20c9c99d824503060f82034c00f03920044030824b0df2006c303860d0c1e4b442568145026a052c2f38471037608c499a826d04123b4c4ed4061801e006c303860d0c1e1be40c481812676058405684ad11a21eec16780610e21003e32d86f92442006c0088069015a02f44cc824907ce2fe427287d9001e035419240698392004432d813300d22fe41bb88750495) (q (ReplayFast.packedGroup 6 0x1444363938080fb01f40da415b82b6256200cc18b002205140a1804100fe016c6bd82fd05fe09e409e85010356006404386af011e104425c86b705522394164823b08e6528c37e830c85ff0bf40a181450ccd0bf6098814500220104a63818b027a050c00c807f00b6021c44785c71af6182c309860f05fe1dc423c86a30972140413c8061108a0bf426b830d89520c8c39442ff8c26182c6bd8011003609e403086b7047e4cec2bc81d885fb006428091e902d50bbe99f844305910b5e134837d0bc90b3e11e86b6859b00d438c869c8543416c82a844b20b10a6e2ac88b085230fbc288428b8d4a1862142cbc9083a281a141c1c3037e27a213bc7bb021a05aa01cc0390ed5098e52c8f0884b309247804245828203e2121c1d306cd08ae18b880109b9037624280dc8453021c377402d805a0caa100c2ff1719041e968800f074e0804273810684034b4428185c11109078611d85cc8393086c77641b7841a017c314419ba40e48040ccc6c70c6a0c3208ec23b0d79045e5e58353151d031e00a801f040e0bf2015c1b703fe52fc0158bcd182a2ec46148a910c4a12140aa80c711a6047461381170fbe05fe1858b00822f10a43c5878d0f0e1f343c28759076211a41158b930336045c336831105260bb442281f704b22cea08ec8d3297e30a45e6835f0022286c0e1826d11b22cec185828f018604743c340c7979a52fc61486f11522004450d815506be070c0638c2704da2ceca6c81cd01861e1c5b2811d8e3602a438f811d1725031e242862503860664580402b83fe52fc00884c100564f744e58353018e284460985f70cf5031e0bf8d98805719bc00881c913c629d45478a8714d21bac2fb93d30c4a295c0638a5f076210ac01540c78036048c188871f05260bb4a1686cf108a07dc089810d149e031c5048a82839300440e48d9903c21f845e58a190f1e1bac1a994d883ff12444738e8083c336643ee87c5085217dc22e41c99786304c0df83530f6906dea69923c835b4a740d641b18a7a0a6c12340dd802225d406e850918cd064e49489808317021c2a7416781d64f52081c1b90206059a0c2c9db09a206ca0c1c7a50303199c57f415f8ab23e9a000c16b0001057649283f682b708a411282231d9d055e07e80870229053e37c860f0c0104864ee894a821f3d6c4ae8284820f003c38940d1830e2f1a055c3410fa9024e88790550cd23c9a043c0930022006c085810f015610fc0438273030e02f42dc40938022006c085810f015610fc0438273030e4664121811102ba02ac043824b15da14f44bf81c90022006c08581ab01260a0c1ad93550b4214d408780d10362506c21f8947020e4a540908b6b07020bbc1f08fbf1da61b1c2408ab715862b1c55c8abf08fe064c56041218036051c18a837f03c21b6a055c08704d2044409081a9030a04840af815b030605740888087020e1cac9c1835b030e2354993935524a6053c0a180ab0dc5053e7df940902ca0a2c55b9101046a0b3483c4121810e07cc3dd821e820f021c0ae810b021e04440e488d1049609a40838911048a091a083c535041e0c5453b8290810f0484083808711a207fc0ae8111030e072400d826d0ece055c4f9919d0a6a14f40a7820f12fe146a0abc8d10495048604388d100221c5413c41078266021c46881ff0216043c08881c9020e46ec295852d04ee238c0c24107810e23440ff83fd010e127c09988d1030e072400881070372057c04d864a820f021c24f8133028e0574085810f0222072400881ab01a209dc41989ed135e4a644d04087810e042c08781870392006c1258181017202f409081b9087e140a043c1070022061c087810b039213640c0815f04da021c04d84130b71021e0438e1302160724087810709b207fc0c083fc810f041c0088187021e042c0ff81c909b206040af826d047e057408886af010e055c42683f90b71055e0089395298e46ec297897f13b602ae0ee80aa810f0724085810f020e13640ff81870302057c0ae811102da0ff42ad86af01361c9c2c58f8d2236443404381b6820f09240e481ff02ba043c0888187002227cc0c5853d09ca057c0838263028e050c2d088cf040214b48dd83fd02ae162c393843084c704440e481ff13e6004427285a1119e08040ae853d12fe1674296810f0e2e36840c38fbf04c60c8c27f4263a7c60232122c4d90bce048c41941ff830604440858a55021e072400d824b09b207fc3358833059e048c2f341ff802204440858a550392060c087824b09b209e40ae81870036098c2de82450b420b3c141800103fe0a8432f9354854314f44bf801104f212e415082d703ba0da4299946c86d3226443442d7828e10d429984768543051c17b886f06ea12aa0ffc0110036042c08781830392044452a824b04c609140ff81b9087e0a0c0ae853d12fe136413c84b9030e0da4952808d0902111c2918ed3271e0a82131c0110222042c52a81c90306043c12584d904f212e40ae818715da10f40f9870d0ef61eec04684471c264e3c131875b0543292c53f4263a71e199c23b415d8022006c085810f02ba0a840f9843f05ae2344131824a85af008c088801106d6155413c80d505420c7c085810f02ba04cc0a18147030e07241c38619121251c416b43879a0616a4440436b8022006c085810f02ba0a840f9843f030e) (ReplayFast.packedGroup 6 0x28e11b8feb0ab201cc798803502762bf41358249211616540f88743239e474c051871d083a03c2135cfeb099e3e3a078c0111b1a447417f80f0846f443c1c3813b84d63faa051c053046e15dc88b40739fd63cc42e891310ab2028c88788370f3a1e5c901920b2116092403940a39fd644c42ac94c51e6200d409d838f04da44c42e8801104923e3c07080a3223a0dc43ae890b27be12c489688cf1ae20be21c7d1310ba23fac798908b0b2a09ac1ce413ba26253147988feb04da09cc09d8f8f0492422c2ca85d1006a264c1ce82a7117651e46f887010b5d04ee1368feb22621564a6285d11e6200d4008809d01c2092c051911d06e21d7c1c790c7073e51e474b85af05c6320c380870710d6083c031813b135e25d4893439f813a0bb21c7c09d117a0bb21c3d1f91fd50c9e124908a85fb0bf402081430d2a227217ecfeb101a11540a2912683031ec40c042ed9fd644c47c782ed0656133c79842ed9fd647e4887414b82960e7a135d47911760bb4024826b263644ca176cf312262443c17691172822021c8988035249a1e7417e807380e63e3a17ec045028e46148d9912701fe428c1e6912085db3a5c3e9824d04be422c58d940f1f1e0a9c47f426b9e6200d4a3c88bb22620bb474b87d32462093484590a316360acc7c780870e6209ac3a1882f22390bb60248f31006a445c176918722620fc41f58f8f0d4e4472176c32b2262012444b82ed224e4c6c357871122650bb6195814711750b4e24c9502857b493c28142a9807e186a138c03f11361b720ebd23f0a0506ee0a28a9c837309cc03c41b58f522eba0ccc0110b910646008827902df05bc03ec07d184e48d45f6407d983201f40c38a8c80fb30941388a1700fa06446218b60832306f433786e511d6301a0b7c8db17d903361738191037101f60eb870b02a2054c0aa8baf18321a2403e925702de03343f28afc80fb075c385819900fa05440a98baf0d123ae492b8249019a0e9457e407d95fa09c450b8c07033206f46218b6102ea1cdc39d88351096462491e94bf184e1204612830900f9066692b817b184e0d5418c8b6081cb061c378836f1486066433681b50cfa19fc5d580e5297223b20daca4306de2c0446c8d8b262e06d20ccc64306de06640dd8abd06220314050849115ee50cc2f985f715422c020ddc1871486070c0e986f1060e17ec0e6935f029a1da457b878915f21aec24888290a2615245804199830e290c0e181d30de2190c1b7848108b618fc15482f706220a3c55e94410f1617ec1a781bb0ede0af437e827b0332219c27a815101b207ca142c4b90e9e1b2c49c426f8ce206d2115c2ed108d06665218ae311b21e8c5804195832a066417b8d85002201e40628ae3050a3b4c3478bbe832b00448f49495032a081c3e041998332004403c80c50d9a281a0ccc97b15f50656a4a807905ee480429f86d7032a4e4c2f84195830e01e4a4a82f7254a09ec09182ed0032146444e8194822f09bc56c40b5816a00aa03cc0c517965254462826d01521c7c5cd8275140e0bdc59682dd01862f3433886e5010e146453a81dd02a601e43f78843022e06d45de818f178d06565218ad91602069c57140d78036170468a841501ae2172062c0c50022006c46281990456308462885c117de0b4c00a80210232035c5048c13257e0eac60d819518110b4e086801118a2044c193422b818a00440cc9495118a0bdc1858afb03662bc411592070c7a1ac4119422b95ee08ac7598960845708ac56c8b0307ae2be46f68af484df2c040d38a42845702a438f4199840a0c2c4ed41178996192447840c5830e0044137949505ee2314115811706162c0446c8af1030e290c6c587891052063c26681b5018a19bc56c8af90e3e490414984d503320bf208bc1c3030e30a408b8a8f0dd60de43c6873b17de063c26682d31866306a169c01110e21f249cc426fa5ce2fbc1858af0845727c41858a1883bb06f40e18a7481a7034c35a411f9c260b2207cc1f301f205aa085c10b09ba384c0a1831b04de02ac4ad80110caa1fe44ed822b04b60772085c04904de4a6408591bb263614ac3338493068202ac4ad80110caa047c0b289da821702ac4ad91bb230e4c6c29582d30682199c24983870d3653241eb810b0a850e1e8c380ab12b6004432a801b087e46941b5c0870a8509be055895b0022012404380fd06d646cc447941927c609bc2978a5b0f020b4c25e8543095e0f5c32a426f810e01248d9836b0156256c00893e314b60514137436b81fa021c024838e86d30044280426f9122276a055c3690faa02aa0afc55d02bd02ae1b480ab06360044043941927c608a490f865507d614ac355826e836f4e540db43698156384c0a38538859f0044043813f1079009e0138017059d02ae0558e130ccd02ae24980ab27c65064709852b07d60d04a6440ab892a004400d86550e021ecc3ea80a901561a142de86632636158442f8015275626ca0cec15303390d9ea38849701410a6e349829a86bf46dc8de4335a972333c46c432389e64a72121c4f104850bc67b782271f3d090e2058ef881930324229408b87e247940c4852b09e200440c488ef2a465074045928b0486169c1e242ef8092055a151c2ef045106c60d8897d0545004e178886100264cec294430d85c60df41bf833485ff02f498742fd8a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x384c0398f030b2a174c79a800702f632e2003c0730aa63c0c2e980090b2a16ac4098815237e3cd40c881b30ace3ca43b188bb02ea469c9188ec905963c2c0be8007132506ce2c38072832319143238f2d028e3c52004c0730aa616542d58815237e20743a694791de232e474485690012077c2c185f51c263cd20c4c03d0aa105f679a82a7028e0acc78582e30472021c9c191e51d723cbc97786af0a85033612d80e704f20c3c1be837f10d6526c066417b854e0cac15982ef1e1505d674b87d3049a13f4781416f844a07c20b6c7011bc6499413683fa813b05b41e58275013a138442b82dd14a904261828978813b05b413a809d283a0f240b7409d82da0f2c25c809d0df609d426d923f05ba335407b84ff04e60554084874f00f21b649a5416f8df609b40b6827505ba48fc0eb8681049209cc0d980bb0c3a0cdca3c416d83120f2a0a7c67f119d05360e1837b0f1a1e1424294330be60e2c01789f7174e21445f4409187e602441fe41098df602a42ec8107a98a0ddc2df887a81c717dc31284851641034e5f88bef14162f9c5f2848513f9034645c83730386286204fc1c501a20772012c0e3297e038c03e8c07183e0534008814f179200946138107151a267424084830c663042012c14d183e053c5e491fb0f1220a43c687850e761fd43c587c50022038c9e589d3142e301c37b807d0036131c1c184810906304444c86ab0772109c0698a8d021200945b085fd0a9205f4328845f0b22027c2e2414d810e038c1ad814c829f0d6c071414d983e301c54684c90022285c0e28bc90dee274c9e58109253a0de424084830f1a30443c2802516c20c1457e4025803601f407186ab004a109c0a78545184e4694a228c1882132f2454680e3069e0d144f281b516c1038e6038c25010e2a340b68bc901c6307c24484c9133a4adc95c9211292a27945d7842d16c1038e0b68011029a2d84071819504f1038e0438a8d02da2f245f681bf184a1bc4603810909c2135461389e5183217dc071410982da021c546807d180e042461389e5099a43120a6c087151a05b45e48bed0022285c0e98c25180e0c1c0e6814d1822306424884d50a2105b60b78c07184a021c5468c1f091205d40bd8b611af6309c2fb83d5175e145c0b6417b984a05d41848afc82eb01f40ba94c3184d05d60b78c25180e17dc0438a8d183e12240e08cff25020f54746862116c22ebc38f8b8e82db2e3c1818afc82134b9c5f6407d80fa0bdc603801106320c6c1888a17179230945c781c3051e1e2c3c687890f9a1fd44148087151a15b45f68c1f0322042461389e5099a17dc137843b175e33bc60c410983a6301c0bd86bf1832120424883b1182101f603e8087151901f60a38b6102120d3c5e48349175e0d54613878300fa03be2f48c4080fb2d840848349175e12c457e8b6102120d3c5e48355184e0d245d7867f04d21bfc0b68c070286487c077835b06ea309403e8a668213301c5b0816d05ee050c0a38175013a2fb41258265009208dc0c9898d021221bc4968459226a014c3e74109a862228408484db09ba24243e7423782ea0274008824b028609ac11b85e9188209e2135c25b28f22bf211bcc07027e04cc0ba809d028e092c2f38bed09ba309411b861902a21afc9578c1e84cb04fc09985e7180e004450b814316c20f8c8d981ab04ba137461285fb0dc208de9aa8619250e091a0bac14302ea0994039417596c205b46038011142e06f409f81470266487c17b83d30e6602fc05d824908ce06ac19c8baf02a605d439a87f10f120dcc5e4923d06b608dc16b8c1f184a309c6c493ed10b1099676482559f2215347b3824b1d7a173c7ba87d31f1508de18e831505bd07561788ed0827b150c2768ef8827709947be40f1840601ca059cfe91fce141c03a8fdf08aa4bbc60240759fda01d47f3832b1db65064709811b0166004405583f1137a2862059cfef1fd21abc388407b8022288a03ac0751ece4c3c1f88fe91fda0fb4023832b1db601cc03d87ed26363f947f780b708a202ca03dc5d30a9a3f8c7f0877703aa294203acfed283201cc04e832b1db601ec7d480f11fc60fac03a824a81e301cc1958edb00f63ea42e9809d137a1f447f089b107fe109203ac25b1ece36844de80750fa63f8203ac5d30a9a00cc0358075117603c42d183ff0efd03c69db87bf0961037e06f803b03ee01cc5f68275091a3c0c12d86b104e63ca45de87790b8a282c59888bd0b1e31a206fc0731a9223a43c9879d0f3e1d3423a8fb90fa63f845da83ff0b621dda029c07301be3524474879d0e9a11d47dc87d300e635243ce874d08ea3f84029854d0c55037e25c803b072a02740fb807301e2092c11687d304b63ca42b394b30b8a230444687970b22480c00885ad24e2210c50b8b370eb2037c12940f1897200ec1ca81f700e652cc2e288c10f2e147c2ca85910b1e480c4468f030b5a17e4938825b09c6210c139875904aa2cb2051c25d04762292039c0a300e60cac8878feb00820bb4a078143026204f4863889d0556016c12590a30bce119a051c0730656443c7f580a32146503c1558143218d028e039832b007e3fac88782fd225a503c0c482a7236501ce8988237014651e417683a11fd6156405194791e6200d40f8874323a601cc57e82ed20be4474078841d1b1a0c9a078c6031fd5) (ReplayFast.packedGroup 6 0x3c5c791814b1e32164c0988f1f000e1a5c76c82bb248e0014a1088131e36000c8e9822905a605c20a6c03b1e2e04c40a584391e463c842a68f191e3e001c34b82491e021d9413181768297001c0988f1f00763c5c791804902960fb47638f210a9a174c3ab881d0e9a053479283891e1207d476c414d9e4604c478f85d30eae20743a684d31db1052e01d94191e2d04c6003803b1e2e04c42b0804907523c6421b8f0927ea3b1c7918ed9055e03ca098c03b1e2e23cc01d8f17009204c476c8f231d8e03cc70b8f1882630a9c0ab82aa80773c8c1ca803b029a3c7c76c8585000e1a5c098814b04b104c676c8045029a3c7c1ca844f1e3604c407f824f239a503a0a6c39500763c5c1598f211db20924a48818882633bbc7908f1706c63b6201dc03b0ba63c8201dcec71e2e3b6401d8557000e04c42d685ab24121a3428f8f251e422234a07864310e504c678b8bb9103503ee20584f11121033e11390668107034c0c380fb297e020c18c82c711f601cc27b85471279020e06994bf01f6051c91e8025030e0bdc0e98083019e04c2041ca81177a1f7c3c5876f16aa2fbc0a98155174e2fa42898bf10f7a020a098cbbd150200940e289d50dea23b207dc0d3028e2a72069c0d301ca52fc6c2925705c1034e0728d8503a6061c089810d01f6125409a81310a16034c194859b0a6a14f42cf85d90c8203b429a859b05fa0f7c759822a81a703ec24a80e51b0a061c0e38273177a2f940dc81c517ce2fbc06986f10299071e92b81c701d904c607d84950262310c0b0c1b9032a18ba098c0fb092a04340728d85030e2a045f28131088235141c58bf117de13340f64131a8322f940c382a7188611ac27b93b713ee073a07dd2ef01ca061c6c2923d0f6e036606c84ee81cb074c0208369028a039494540f983c218ba072c0fb026201040e986c901ca0bf402e809881cb06ec07640d983a6144ca5f8be5177a034c0e28bef292a0c2c07240cf89724bba04ad4190119024600a801f03a609d2040c00f0f3202040a387808103003c4878798801f2664040860f001e1be4048813f062e058435680950cfe19f426e8027019e036407c40cf8c1e003c0488081027e196c18b809502c21be4356867d05d21aac306830f0af2487c1df409181021be435680910c1e003c040895b1332183433f822f24ca14740a080951da621e204ad21f041a1c5412f8732812309ac442825104d616d433e93ef0102025404880ec812b094413585b50cfa183432c823127de020437c80cf012a0f9c13883fc84d71834303826b00d21a6a128c1430c1e181c30684ad26760206303860d05ce1a8ca5f835b0c5e0944040823f07410b9e034888483871b441d340d581aa0eb2062c36f0189027e0e1809e8517197414540bf810e02fa0d0c1a105cd0d1e043834686730ce427840cb81fa032a1d8c1471f7d0e9e3678470835f0d340d7428f851e0f721ccc04107310aae4c18616800b1144002423995fe2b2c11c937515dd07be479934d0d5d071e209862e83230aac0e3819103dd0bae175856a874b4a447ad8904874320042f8439f87760b2a1cec7fb136a21221c9c6d5046d06de8d381b6853f01d47ef429d853a2a5c14f438f81c23e12071c35301c50a0604380450092044c93b840b09e218641408449225d0e1e1fb86610b310ca62c683290f750e0e37d92f70d0106460e1819083f335a44f64011802207e2066c0110199034e00880d281a30044068437b8022176a07bc01101ed0de60088754850700444cb41b180220a0a00dc01b0361081600882048403004410041038036040a0c2c0110309076600d81d886ef00446284099803602620f7c01103dd0db600885dc86c300443a443498022139205fc011017d094600d82508173006c05c43458036245219cc01b096d0cde008874e8653006c1f2432780361692076c01101d90c3e00d836c860f004445a40db8022036a040c01b01010c0e00887f885ff006c4dd42fd8036282217cc01113810bc600d843e85db004441f42e18022268216fc01112ed0b6e008896885b300448f442d7803612d216ac01b11550b2e00d85148567004447742ab80220e4a147c01b06510a1600894ca84f30044a67427580360b82137c01b05b509ae00d82d884cb00449cc4231803608c2117c01b045d094e0088a008063006c0184239802227ba11bc011140d077e0088a1a83af00444f841cd8022284a0e2c011141507060088a0c837f00444ff41b5802228520d9c011142106b60088974833b004450c41918022279a0bec01113c505ee0038073044e01d20bac0730ba644420b7c3cf0a31053e7ee82272209030e87485d321d501f644f87950359014e5808a43099a2bd2004c3610339001e76d800700fa05ba003c16f05ee014c039800700123ccc11694c504e609b41248ec902ea05eca3c821b0fa63ca424d8f2b1b420fac0a78f2f028e3cb4a858507050a2cd46118a1501861bac16a825282f73ccc764848700e505d60398f3302ea51e424341759e661f4c34c8f2905c6126c4868f2a82df22ec03980071e6609242438ec880a701cc79985d304ea014c13a807d80e63ccc2e9807c80a722ec57e40099e663c9c01e8073249a1e743a683631de2174c003855302de092476480df00a60ff2003c0731e06001c793803d1e66174c3f540079e66)) (q (ReplayFast.packedGroup 6 0x170444281b7010e1acc4698043113a25b2016c2730faa00b418d82d481431a4c04ec94b07ea0482016c7d701160cdc27f85c30da21c04016809d05060d44050833d01560b6430f88870966036ca0a8139086902ae04580a70b861b4445d85af28f1028604e87d70116029c19b84ff05060d442e180550042092c1b893f707ee0b640bd409d8dae041a016c1a90fae16f402a8021033e0e1c04584ff066e029c2df86d101560fe4193884d0506021c0b48351005a05ea046c4ed01171c1c91f80550e0e17642d994c5297e02849a892e704e6063c4388a9d09224b842c484b900f201c4045808d012a306c60689fd1839025601583210cae14643f0878f01a102365e58bcd14ea2f145e186e50169022e0458bc508522f0a045c07103ba022c60d8c0d1512038c60e408b805610a419086771826305428c88a680e308dc0be81df039a06340d94055813a120454e808d010e01545788071062209cc0458503129e51e404a80d509ed0256045808d00e20c44281894f010e01541218af080e301c48da805504da008457880b30c5a025405640b3811a09cc5de809d09020bdc04581f701ce068474b847d010e07144ea8b3118d216ec5f18d71129e0c5c44140ad8042137c5788273011617440568edd1dbe3b9c2c985c4815b008426f8bbd0f72022c2e880ad1e6e3b2c7a085eb0b26030429240ad9a961e5c90180ad04361e743968bbd01160084a0780b303aa3d2c9fd80c1869e001a059c08b0042174490985ad1d9a3bd41a880de815b022c2e88f5d24263d22050c481153901c604e8481153a09cc04e8481086a01c4281409d810602341398bbd05ee2fac2798a26812b03840e2408d8116023446b80d30a05023602a80948117022c2e087d5011609cc038cd71177a2bc45f58bef09e601c45f2408b804216c4125408991be001a03ac08d02da01e202ac04100fe015c18981bb057900fe1258021804206ec0108143004201541398087066e0274141803f030a371444e806986a603da02ac2a9004100e628c817a8043008405f802100720c4418d8273013a0154383818712ca35c4a6285d9251622a412480bb0b7e120424883bd052e2a8a02ac039004209cc04e808700aa236418d8aff05ee2bec58082b703ad01562e880550492001c03982271fda01d47dc88e91fbd015604e802104e6021c28c94c500720924160833a8077001c1138072807300840a3802104e6021c022811501fe264490f803905ee0274a628a9d0672234c3c8800700e6089c0594039808a1c04136923f059d00860108701297e1ecc2ec923f068216fc0538ed30d02083c0438015111e4a62010c1b90042000c1398249013a00e498780bd07da00ec46c805480774c3c1f880bd04e6027445d841b02de4d641b54039804209cc136809d1d2e3b4c01c848111e64c3c0cd80bd134900e61368e971da6008404e80a10116542c8164021811a09b404e80450042185430c820f04220b1400f80a9024d0086022808d0d6209cc1368249013a294c2b1803b054a083c10888d10256007c010800d022a4bd459f806900720a3c24582770182069201dca53011a000c04e85d10a6a14dc2b88575015a007c010805f0416093c39f85ed1d7210541f480c108a600ec04440c1813a108c27640ad808a083448980af015a21b4a0f84f68113000c2e88fdb21c21784881403ba92222dc86b8fcf130e00d414d4039851e111200eccef0c5d00160018005003a434c86a85d3004900760dd80870016199457880a7030a48fc01f86fb24ed002e0208694800b000c00281450016028400e941907da0fc401d808925de0fc41f686230182036405e803881b302f406c40898c46028404490e680f701fc3ba85f08073190c01c8b110826235c03d40d987e2188c9bf86c70d9e1ab42a140c1901e17c201dc01d28320fc41f68623014206eca6280a9010e02749bf803b0112150c151836c811343f436090dc8077190c4b590e70ea218c200ec643003a188c054937f03760d9a00ec01d0c460284021803b0112049423e86d70d6617c2044c64328e101ee0b2862f2986150a01dc62325de07fc1f587b7030e4bbc91e80d8803b188c9f7801c80730374a3b401d814203043d6827d073a25ac20080f3168604c2005c0050006002c311801d0072030c7e990e921b23e042ac84870ace00ec2c0881110161d349018d9f241616b415390830d1a096c19592f909a614dc29190ec8073010c01c861b0152378c0dd8376807300e470b92ef02162ff201cc623272a010c317923d010e530c0858aff00f60fac1eb83db10ca059402d846702cd007600e83ed010e03a200ec6230016030c7e990e921b215642b385811016480c124920b2105002e0508593007214147ec854d0c460f1c00e8fd10ace0ebc2c087ab100e0f443cf800b0fed00e601c80890656188c1e3814b037602a45818de306ed052e04383c702960d6c0e8923d070214845fe414b878e18bc125939504761c5427b819707f203cc0558bfd25ce0d2a044c0390c46028404486c104361cf482340898492188c86f908701121cf482740398142052c01c8f8727de4414333941907e243f4283869108ae32249738c8e8073156401c414b8ba60cc46d24131a20a126c31190e2807741247e9821b21d10016001814500061cf43ec93ef0305000e0a68f250076) (ReplayFast.packedGroup 6 0x406409090028043046401041218b26369c1af8e148233009400780df0afe40b204dc5d3004900f6007802100c64fd400f803d205a00942bf80d1083e067201ec68d0f720ffc01e914322ae477440991d31b1a0924846403d807a0e6c90280ab23f202ec46b807b15d209246d388f5211d008603193f5001e007c34680ab0136048408c9169004245e2090c0ab227e4544010c0bb0041046601280df0afe47e204dc06d004900862c983ff0ab2477440991d3237a235c03d802080c7007c0558e1307ed00861ba87391f5e403c77082212001007e35186a5001e008404d83eb07de007c153861300c60f641a281d905ae1f9c197849728e20094036940f1f2a44dc8a79151127e3832031c09b07de136c2d1824a803f026c00793550bfe0fbc26d80210be6018c07a8119097e007c1cc83c30c7e11bc31080250496084c116803906ea3b4c57482f7063e174c2ea80df04d2193c41887590242107c2448822824300940da92511669007e35286a30136136c007935500c6007c010805d00ce04b424b947106ea00e200fc3e9003e1fca08cc407275e31ca031c01900c5045620f802480c7026c27383ef09b6008435186a5001e092c2d184f9272a087403184bf28de4d04a388039104e0dd2031d395001e1b5c20a81ab03464a1c175811500c64a1407c4115801e125c5bc919e813702ac010c2b309c2135c04d401d8042007203dc02100f503e601080f8821700841c9410780420e82008c021002103de010837a819b0084066402580420092079c021033103b6010810a81d3008434d40e780420d82071c02103610066010801881bf008410240dd80422bf206dc02106910366010872481af00843a040d5804203b2069c021085d034601089448183008454f40b5804227ea059c0210ffd02b60108302815700841d140a980420b6a053c0210f85022e010827880f300842f8407580420992034c021189d0196010862e80c70b0c17281290a75017e349807280ab008417c403f8042137201cc02110f100c6171829c80030004018402f855e08d2016c31b0ccd008601c806b005e09cc03c8005072a09b40178039010e0b640348065005a022c02a802106ce02a416e83f724ee1f8c27684a901b604e4930403984da01a401c802f005a008401f8ed3014e083c219824b00ca00e40178ed3041a083c02f8063003e15d429a91a70042056c139802d0116091c164875f0f7611f403a88ad000603840d6403f80d212e401f822d011600b4816806504e602cc4c4811103222bec0168aff0072216451387ef156608e43ac82570df648fc5724069816601a2053cdad1da501a601780ab00060194139802d0116021ca6282dd00d240b405a40698006224c20d4039805e01940458055016600e453e808700d21ac405580d705ba029c046c893112101a6017808b005a02cc1b391f304f6019401c80870c7e490453e805504e61ac49a0823309b612941928283066e03dc0d38378807302cc017802d011601541b391f3240e18fc39092610c7a50c2017c273010e02340328021005e0b7428c832b000e01cc0568273010e023403282dd007100be010806504960154043808b005e0b0c16e94c509620cf40cf81a903561dcc01680d104e6021c0468065011617040db84150c461b0c240813d134900be04680690b8200bc02186b2805f015406992dd01a206dc0108065005e092c120802d04e6021c17b808b0f8204f408c879080d30154010826d01a60fe4017824b048209cc0458087011a0cdc05382830b4605a4060806902f5034e017808b010e13b44fa806481430284574408d84e6021c04640c181b604da046c08b01820344016805500420ff41fb87a1011a0f5c251828306ee0cdc07b820105be0d4c4948526811b030402a80210f4202341fe40c180ca021c161802100ca022c02a83f705ba49dc06040d18622019205ac08b014e015401086cb010e0bb444a838e816709cc03cc02d00f102ae0358005072a015401083fc80cb022c02a802100ca170491f88850e12021c46980ab065649da055c0650b82221491f87090156021c4698073004251e400380ad860e0952032d4c5015202ac03280550042048c17a824b015a22143d088cf0d0a0572056c273010e022c05384ff005a0ddc055828311a617e430c94668157015401080ab015a1e8405a83fd07f2030491f863d0e120344059808711a502ce0598abc81a31e84045836b1005030601080c0816b02b4055808b00aa02d41f588d709fe3efc024826d059d02d602a802107ee02d4060c26d1216092a05ac05500421e84045808724ed02b601680ad0c3102ce39e817a815b531402a80210df60e0c4678015003e136c98d88a281575314032802d0116015417180ab015a0ddc27f80a713620c2430c88cf09b608cc1b340ad805a1704442861881571ac4056808b09fe48fc38487a1015502b63d0806505c600b404586b104e602ac1bb83371cba0a0a055c0fd005a022c2e0828105f9019601684fb0116015401080ad00d60b6404380ab04e6029c032826d049600149ea8395113a0fdc1fe891710a6234a056c0ad005a13ec04580b3036e233405385d9110a22ec384828306a20cda059c02d09f6022c0108ed3014e170491f88850e120194236813a815b00b427d808b09fe06dc53980ab805a13ec91f870900ca))) (q (q (ReplayFast.packedGroup 6 0x21459c8a4f00c601cc1aa802900ba2cd44638b3280c72ce42bf802480ab018c038805500eb087c032405580ca0d6c240808500ca530c0438ab5164e2ce40128b3b00ea0bec04b805480eb2c9c59c8b351676293c17d928080e301946218b35022a06fa031c065298607440438ab50246018c621851707021b1c179806923ea006c0464069a5f214d443a8dc50495018e00b91f501d6021c415405b820e019200dc05b028e006c0a28017010e0504089810d1af60d6c27884ed070200a4364826900c62bec54580d100e60d345d6851702d220cc7694063804a045420c81c105e2469202dc025028e006c0a284b9002e12040328011010e1ba402d81910f7602040a881950006289ca2981b515161e3439d838c80b7009437a84b9002e120404386e909da1eec67781510a32018c94e88ed0369006e24a801b00ba005c240802500521b7c0438c4303fe020c032801109aa4e540ca808b00e2027c43b878b106a01d42fb939f28e62bda00dc1470035011605094788037495c032850b0a1a017404384910106135402d4017812a005c00d84911d6602ca00bc045012a05140a3801705660ed47698038802f02ac00b8087243e006c04a80a50ade15dc03484030a6101a624b83b700f1005e0a08147010e011425c801b09021eec3998151002e13c42758597298605a40c88421177a13dc0bc83230e6a01a43c492d8802f050404387330f76487c09a801b012a005c1e08535070d005e0a080870e66006c04a945d008a02543dd8087243e005c14581c30721005e0a080870e661eec1f18245026a051c042824b07620ccc08080c512fe147412d852f002d01160438141008a006c04a80ab00f20ff41f984090e65011600d804507fa020a022c05d092a18640a380448037006c04a93e30a56506402383f901ea01fa00dc147012a0bbca0c83eb076a012498d8047028a021415582ad1da60c1a00bc015002e006c10a40b9849202e42f781e5018d02560a38085012a012498d82ef1f7d02560598147010e025406080d7008b01140ab809881af1c5490f885b0e0a0192060c147010e487c4368659001e0d5c1099299122633a4022875f054a1eea04ac147028202cc043921f012a025c30c85ff092e084c470828d199e232204ac087028e026407e918501661c5404a94c300c902560438147028a02140148909012a030445d890281830ad41aa80c1203502ce0a28147010e02147698a4301c202cc06b40e183ae0094240841f15f6017424a8d850509035ea61802906aa0d6c57f85f90f9d031631c93828167051ca61835b0c31029620193b0812b000c86b8fdd029e47e203fc08702821c3a02cc25b1da500ae552895e8023042ca5f8bbd046e027c5e0805d00520094373818714ea133403f8bc50cde05544758085179617dc02c80e1002202940d78519005603e474b811d036d01fe3e4801080b7099c11d830080b352fc5e5805915c601040a180e5028a01fc189805b018a4f74459405981663b940128083030e016402e82370052027c04a8a75281e4bf43e48bc4812b263c11b405981ae4bbc0738059016602545de40e783a6035ca5e405981ae074ca5e81d301ae2b8c073868b0c461cf402c840527ba050c45940e782862b8c005866481af051406b40dfa48a423206bc0d700ba00a45e084cd030e29d206bc0d7092a02ca06bcbbd1eb202560088f3f07d60252062c491024a11f46c98b7f0c6e135494a40ad825e1c54032409985923efc042409780ba125430c4085804a035c12980ad0dda190c02e80c529be2d540148b5b0f9218945ae8099169e48f4247848114ae2d644848d99010a1f749598835012d031632194df16aa1f245ae8099120e2d3a04cc05d00520dbc0c388d314ae1314484867a812f174c326407b892a48f203bd29527ce19e435440518406014403b405da5ce020a02ac57f1115011e0a3930f07e2011c98d809725ce01ec04c805509d201740084099a61e0fb403d8094812f01ec98783ed00f20256209806480f74c3c1f683f1008e210403c81ef017a01ec01c88d711263be201bc23f0d4100a601b8c23297e00f45e6802902fe30a202ed4bf018900a604b803d179a00dc61181871522077c01288770f161e343e6873b00aa52fc5f88c29031e1f2460e84c300522d9402e8c15090a10a431284650756025202ec1d3024a51046c281ff021a01740208098812f039c614803d179a077c01282f710ee1e343c2878b106a00dc61181871522037c59d8119083a2ffc2098bf1078e0f5c0c78c1d09860554250849d0d76025c226855e8233039c614877d0049039e01b94bf1845037e01e80a7849a019201ec025160200f405382f7062a0c745c98c290dbe189c2bf89090c9e09a441887451675029e01b8c23007a2d945808c0b014e52fc61440a7804a190c184857f29d61864882403d806e310c6114037822a077a010c037176e147c0a4401f803e1384041401f801e007c34685f30042120424b803d02320d1409380730b660ffc25c80250156037c05680a7056a194c41d88390f8e20842eb80e7065a1184213839502421e9c1fb90e9081a23fa093c00f01ed046600f840f08de12fa01ec00f007a03de01280df0afe00e201ec01f0d1a00f47098ff680c703dc545403da032400c1ff81208043007c1ff868d00c64fd401e80211fee) (ReplayFast.packedGroup 6 0x4e542e6815900ce0134027872f00122b6200ac00d002a00d4153811f00ae0014006811f14ca0a9c3dc91ef0e961e6c3a191b10496044401b808106b60194126871504761e5400380730056352482a4037806e00fe92b8038806f0014088800d023e01940b0823b2972294a01ac015001a0014042803f006300d401b91f91176008c1118030807f00540068e130131008e0028225044e000a00ac24b002a00fc18d82a7281e0334116807f0632019411d8022807f005418d824b002a0334153822d00a209a411d825d047a008c01d82c700921b4c086813f010e000428c84db0d5d008e0088025000a076c4618aff010e52e456c8a43000e01cc1ac86750ce60b342a9857b0ce21d4c8304015802a020401480530496001401f82690e2a08ec9e78022802b014c042824b000a1ee400a82690e2a08ec04381fb004700ec0118006802b0014532806506fe0214034822d001a00140438315002a00ec157806b80d601bc0e48f1080df003475e8227207901ae03287af11ba083a00ac02500aa16dc1b2800d000a075c8fc8aff03e22b3492886ed0e96189c3b08723100a19b445480150d3a001c1578f0c80d30034009892d007647e2029c0ed00a5016601d8e130025014e04280530496003402c82690e2a08fc17f854b0ac23af4009827e80b301947098085002600ec005c0170015014e00680051c260222021d395015100de01b82af143900de006909d056a425201ac005000e0ad40014031855e4262017c00d05722482011c085001a008c03982af23f242a2011c66923f2021400ac00d00d20abc81a4013801a0aec017400d80260bbc0068319001a004c00a8047043d00361608015049201940098047000a044416280ed004609840188037006a02dc0068ebb0a0500de02381d3021e0e942958de0806b001402388ad007603ec49383f1003a105a018c065000a04440238f5b0105008e0028f5b022201bc4cd81810da2023c19f8794802b005418c8015049609a40e883810d92495c00980fd00623a5c011403181fa004c02481d107021b24363925711ca041410f8023026a16a200ac2c10022019413d801500ba00c4043824b0476045a018c0050e2a3b4a00ac2c500260124008806504f60014125871502be036c02c823b047a119c076808700962bfc00a8159000e525c001402b81e2001a011c04905fa01e200ad20711ca51b425d802a8027010c0428013002a09a40088035006e00c46f88023010224ec01dc005007500de0098043002a00d4042800528f21f6c2f480fd010e01c201ac01504d2010c00987b9000a014c043806b063e202432180810a82001c03980351d7a056448e804b0aca084c150803680d7021c00a804300260b8c18b8aff00d617a407e8071827e028c8c2824a80d702143dc80710bf647e40354053828e004a021c2c100270054134801301fa005c0218ce90476092c05c91848087021400880050cce0424001804311760aec0a740438302021c7ad81e7199e1502009c2c5002500ae03e80108027005413480050026014c0438f5b0086023402c802b115a1bcc22c844b0eda08948ba408d84d2020e19a8180808700141538f5b010e199c0088b3d00860a1c0158ccf12022882029c013054e0054149808700a6015ea07802a80a709a4a5c818080870a9c59e802b0302021ca4940138026006c00a800500861ba404387bb02a2014c02c86f30191014e134801101ba1bd435781d7126e290c02988ec80870a9c0218af480270a4c14a801b002a09a413d800500261ba40438113026a050402b806f0192081c081405780221abc08b4013854e004402180870026291456d81a71619010e59e802a802b010c03280ef008601941bf8057002a0214002801701061f6c04391f5070a290c04783551601020e02b8083002e00140c991f5101101c603880368107015c0218065061a02143dc803701de01c203fc07f0432033a03fc005138901c615d80050fb620347a18ebd20d500de002800728f2203401b401581fa055c00a81f880d700148ac8f430cd241aa034c0050125015e021805186320192021c04300ca005c10f404380ca0a9c92b940f005600e201bcebd20a900b61268050805700ac002c0050315002e91e8038800b05140a1821f02860a9c005806b000a00660a1802d00c900160b082890009002e00582a700d6050c01b940f0009002e03480650286015c043801900161d1c44e403780ae010c0a1806900ca00441828225281e01c2016c041028a1ba40058313005a00dc1cf4071849a01fc332406980d20a9c0c5406980e2021418c804300ae01aca078005044a01a49ea824d00ff096c8ab80df1f2d01a6134831903a20e0436386c52742048c0344071810a0c6403880438e7a010c03f81d106d2187c16c832b072a01ac04380830052050c00287d9044a085c98d869320f9020e9f7835c80ff0cac311805700ca092c11d939500f201740c3851880c70dcc97980e280af050c6e2805700d600143ec809b00c6503a02bc2f7044a0f246e2805700e60ad4042807f00ca034c01b85cb02c20b2c1a0407f844a371403982b505ee087c0238071a81e1992031c06b054e001444d904f21be00941d9918d11ee0ffc200910500f20354061809703a60a42009c31102461abc3098ce9002501560328ab5010e015417b803f0632)) (q (ReplayFast.packedGroup 5 0x94006837f00020a9c18e81330012004c90f80ab09b601dc00a947124c211ec00f8410802b000c0364013863a494c357933b0cfa384c9f39261000651c480789cf01690026001800d063a009400082a7007a186448489c30011003e00082a7002e00341bf837d23b500360438001001e003407683170102016c07980e9049249da006c001001e0a9c00b8065063e0034a38899101fe22848c280ac801f0174a5f8003054e234c17b8909057e1dbc008878b00c5003600180f7201d002e2e980208003051c04283190286000c04282c70582000400590111f8a3f9c809800d04920ac47dd400d80063b84807824b1ed603340198faf005a0192005c0850002002c18d902c80170b1c02e808700060c6c57f88d902350026001901900be406a000c1430006021416082c700120924066837515d218b44e38045013a177c0058f050632019412e80cd0001002e22c8604800308f411d811128f20124163813f0da6043400085190d5e136c27b40098006021416382c100122ba4a3c81cb138e0ac404e4009810a0c64042800b00060b1c2b1806504be092c04382c1062202fc08681f3234e02bc004863b02d64e540458519094e02c2005c06504960c4401580be80131cbc14c820912990016153801680070024001800f000a008c01791b5054e002a002c015010e02140898003002646d43dc8005001a006c1a381350282092c2f3826f0096056400391f915023b2c0b98f3c801b0054043800f001a00147ad807504d22154a5c801501ba000c00991b5000a05d200ac00f0026000c8da80568027003c0068098801f003c00180be801f004c0078009010a092c066940f00fd004e00780090026021c00181630ff9004e001824b010a00ec043831900ca08ec27b400f8012000c01d8013055e0a9c05f824b03d600340028087001e09a41ad831500d5003e01d82af0026092c0f582a7001a001400880650e8e0d0c1a787150476003c06c806f1e2100265788003801a005400480991c261ee400582a700ae003404c8e13001602ec0578249021a1f04025800306b61824308806500c2266c0f18042800700140ac8003007e0582005c00d000a00c40424009802a002418c82a7281e0924005803b017a01940088025062200ac03f91a7272a016c02e802906a6287c0be402b808e0fc440092ef00f1002e188831900ca20040544009802a002405e8249001a00ec09f800b06fe09a4006803b0016021402c806903d20c5434f80050d1a118c0e5807f284e2ba2005c08511f24aac0fd4009810a0bdc00581d7017a290c0de80dd04920034002801100ca0d3c031841d000e01cc3c68af30aa6) (q (ReplayFast.packedGroup 3 0x49947ad8941014e0e5c009800f0ae607f2004c00306b6000c00380010022021c040894100720c1400540058c3e001c02080872399000e0128001000e00140048002800b00040038005043d001e00b835b0032005c040835b001a021c00080a7002a224c00388d90a32224400e8888800f000445d8006802b074c24a870304ea1f2c048857d0029005e0438001002e087ca619257028a006c44988910071005e01280170005006600c8084802f058404240038006141200ac02700a9004e15380ca801f211402a400d82260212005c0031f99001e0018073000e0a7c0058fec801304240084001810e00041538017001e) (ReplayFast.packedGroup 0 0x40038003000a002402e870303a612540c382d100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30794 : (runProg 6 (evenMask 217) (s30794,get4 s30794 0) p30794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h74 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7267 u82 82),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4816 u36 36) u100 100),Z936,Z936⟩,⟨(R u40 Z1978 40),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2987,(R Z6500 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z194,(R Z4024 u106 106),(R Z7423 u94 94),Z194⟩,⟨Z1242,(R (R (R Z5148 u36 36) u38 38) u100 100),Z1242,Z1242⟩,⟨Z2242,(R Z5844 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z6656,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,Z7684,(R u65 Z446 65)⟩,⟨Z1401,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6051,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z6781,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4594 u38 38) u106 106),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1655 u94 94),(R (R Z5598 u36 36) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2668 u36 36),(R Z6250 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,Z6974,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7295,(R u65 Z25 65)⟩,⟨Z980,(R Z4873 u38 38),Z980,Z980⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5784 u36 36) u100 100),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),Z4160,(R Z7584 u94 94),(R Z268 u22 22)⟩,⟨Z1285,(R Z5174 u106 106),Z1285,Z1285⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨Z3203,(R Z6683 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4462,(R (R Z7720 u94 94) u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6090 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z6826 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R Z4652 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1757,Z5659,Z1757,Z1757⟩,⟨(R u113 Z2744 113),(R Z6286 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7035 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3868,Z7331,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u86 Z1057 86),(R Z5062 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),(R Z5802 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z6566,Z3068,Z3068⟩⟩,⟨⟨Z300,(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7637 u94 94),Z300⟩,⟨(R u74 Z1317 74),(R Z5229 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2354,Z5984,Z2354,Z2354⟩,⟨(R u63 Z3242 63),(R Z6712 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4510,Z7744,(R u76 (R u74 Z604 74) 76)⟩,⟨Z1499,(R Z5512 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6195 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z6846 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R (R Z7216 u82 82) u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3939 u38 38),(R (R Z7351 u94 94) u118 118),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R Z5118 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u10 10),(R Z5820 u106 106),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3118 u116 116),Z6600,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4344 u106 106),(R Z7658 u118 118),(R u40 Z366 40)⟩,⟨Z1366,(R Z5257 u84 84),Z1366,Z1366⟩,⟨Z2388,Z6012,Z2388,Z2388⟩,⟨(R u127 Z3263 127),(R Z6759 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4554 u36 36) u38 38) u100 100),Z7786,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5548 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6220 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z6901 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5752,Z1918,Z1918⟩,⟨(R u49 Z2932 49),Z6464,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3741,(R (R Z7239 u82 82) u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R Z7279 u82 82),(R u1 Z7 1)⟩,⟨Z962,Z4855,Z962,Z962⟩,⟨Z2016,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2016,Z2016⟩,⟨Z2995,(R Z6514 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z213 1),Z4042,(R Z7440 u94 94),(R u1 Z213 1)⟩,⟨Z1254,(R (R Z5152 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2254,(R Z5848 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R Z6664 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4420,(R Z7691 u94 94),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5295 u84 84) u106 106),Z1409,Z1409⟩,⟨Z2477,Z6063,Z2477,Z2477⟩,⟨(R u127 Z3299 127),Z6806,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4604 u38 38),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5609 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6256,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3615,Z6981,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7301,(R u65 Z29 65)⟩,⟨Z990,(R Z4885 u106 106),Z990,Z990⟩,⟨Z2084,(R (R Z5788 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z3031 63),Z6547,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4170,(R Z7594 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,Z5185,Z1289,Z1289⟩,⟨Z2330,Z5915,Z2330,Z2330⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6691 u116 116),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4476 u36 36) u100 100),(R (R Z7725 u94 94) u118 118),(R u79 Z551 79)⟩,⟨Z1464,(R Z5447 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z6096 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z6830 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R Z4660 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u106 106),(R (R Z5664 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2775 u22 22),Z6310,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,(R (R Z7177 u82 82) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3876,Z7335,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5069 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2137,(R Z5807 u38 38),Z2137,Z2137⟩,⟨Z3087,Z6572,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4226 u84 84) u106 106),(R (R Z7641 u94 94) u118 118),(R u79 Z328 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5235 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2361,Z5992,Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z6720 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4516 u36 36) u100 100),Z7755,(R u76 Z608 76)⟩,⟨Z1506,(R (R Z5522 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R Z6200 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z6860 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4710,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1885,(R (R Z5714 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6430,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R (R Z7224 u82 82) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z139,(R Z3982 u84 84),(R Z7360 u118 118),Z139⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5128 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2212,Z5825,Z2212,Z2212⟩,⟨(R Z3122 u116 116),Z6611,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z391 88),Z4372,(R Z7664 u116 116),(R u88 Z391 88)⟩,⟨Z1376,(R Z5264 u84 84),Z1376,Z1376⟩,⟨(R Z2395 u106 106),(R Z6020 u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3267 63),(R Z6763 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z7809 u116 116),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5558 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R Z6907 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z878,Z4765,Z878,Z878⟩,⟨Z1923,(R (R (R Z5756 u36 36) u38 38) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6476,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3747,(R (R Z7244 u82 82) u94 94),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R (R Z7285 u82 82) u118 118),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z4862 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),(R (R Z5776 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3006,(R (R Z6523 u94 94) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z227 65),Z4138,Z7485,(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5156 u36 36) u100 100),Z1260,Z1260⟩,⟨(R u76 Z2275 76),Z5853,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3194,Z6670,Z3194,Z3194⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z4434 u38 38),(R (R Z7695 u94 94) u118 118),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u76 Z1423 76),(R Z5299 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2502 u104 104),Z6071,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3319,(R Z6815 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4618 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5615 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),Z6270,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3620,(R (R Z6990 u94 94) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z7306,(R u65 Z34 65)⟩,⟨Z1038,Z4892,Z1038,Z1038⟩,⟨Z2096,(R Z5794 u38 38),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6555,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4178,(R Z7624 u116 116),(R u86 Z285 86)⟩,⟨Z1295,Z5192,Z1295,Z1295⟩,⟨Z2343,(R Z5962 u82 82),Z2343,Z2343⟩,⟨(R (R Z3229 u94 94) u118 118),Z6699,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4484,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1471,(R (R (R Z5464 u36 36) u38 38) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z6174 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z6836 u94 94) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R Z4672 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R (R Z5671 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6338 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3689,(R Z7184 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z7341 u118 118),(R u1 Z91 1)⟩,⟨Z1142,Z5102,Z1142,Z1142⟩,⟨Z2142,(R Z5812 u38 38),Z2142,Z2142⟩,⟨Z3094,Z6588,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),(R Z4242 u84 84),Z7648,(R u79 Z340 79)⟩,⟨Z1349,(R Z5243 u84 84),Z1349,Z1349⟩,⟨(R Z2370 u38 38),Z5998,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),(R Z6729 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R Z4526 u106 106),(R Z7761 u118 118),Z618⟩,⟨Z1513,(R Z5533 u38 38),Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R Z6210 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,Z6870,Z3510,Z3510⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4718,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),(R Z5724 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R Z6443 u118 118),Z2859,Z2859⟩,⟨Z3725,(R Z7229 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4004,(R Z7389 u116 116),(R Z162 u12 12)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5136,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2224,Z5829,Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z6618 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4384 u36 36) u100 100),Z7674,(R u1 Z420 1)⟩,⟨Z1390,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),Z1390,Z1390⟩,⟨(R Z2400 u106 106),Z6026,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3271 63),(R Z6768 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z685,(R (R Z4576 u36 36) u100 100),Z7836,Z685⟩,⟨Z1619,Z5580,Z1619,Z1619⟩,⟨(R u113 Z2633 113),(R Z6231 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R Z6916 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1968,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1968,Z1968⟩,⟨(R u113 Z2958 113),(R Z6484 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3759,(R Z7251 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u65 Z21 65)⟩,⟨Z973,(R (R Z4866 u36 36) u100 100),Z973,Z973⟩,⟨(R u40 Z2038 40),(R (R Z5780 u36 36) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3014 u106 106),(R Z6532 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4152 u36 36) u100 100),(R Z7575 u116 116),(R u65 Z238 65)⟩,⟨Z1268,(R Z5161 u38 38),Z1268,Z1268⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨Z3198,(R Z6678 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4450,(R Z7707 u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1432 76),(R Z5307 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2509 49),Z6083,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6821,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z4632,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5638,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6280,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,Z7015,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7327,(R u1 Z41 1)⟩,⟨(R Z1048 u22 22),Z4900,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,(R (R Z5798 u38 38) u106 106),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6560 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4188,(R Z7632 u118 118),(R u86 Z290 86)⟩,⟨Z1303,(R Z5223 u84 84),Z1303,Z1303⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z6706 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4498,Z7737,(R u76 Z600 76)⟩,⟨(R Z1494 u94 94),(R (R Z5471 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6188 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,Z6842,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z755 79),Z4684,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,Z5704,Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3694,(R (R Z7191 u82 82) u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R Z7347 u94 94),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R Z5106 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2150,(R Z5816 u38 38),Z2150,Z2150⟩,⟨Z3100,(R Z6594 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4330 u36 36) u100 100),Z7652,(R u79 Z346 79)⟩,⟨Z1357,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1357,Z1357⟩,⟨Z2378,Z6007,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z6752 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4542,(R Z7767 u116 116),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),(R (R (R Z5544 u36 36) u100 100) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2548 49),(R Z6215 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R Z6878 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z811,Z4726,Z811,Z811⟩,⟨Z1900,(R Z5736 u106 106),Z1900,Z1900⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6452 u94 94),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3733,(R (R Z7235 u82 82) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4012 u36 36) u100 100),Z7394,(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5141 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2237,(R Z5838 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z6624 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4396 u106 106),(R Z7680 u118 118),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1395,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z6775,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4586 u36 36) u100 100),(R (R Z7846 u116 116) u118 118),(R Z694 u10 10)⟩,⟨(R Z1630 u24 24),(R Z5591 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2645 u116 116),Z6243,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3585,Z6959,Z3585,Z3585⟩⟩,⟨⟨Z922,(R Z4781 u84 84),Z922,Z922⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5764 u36 36) u100 100),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2978,Z6492,Z2978,Z2978⟩,⟨Z3764,(R (R Z7255 u82 82) u118 118),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R (R Z7269 u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4828 u36 36) u100 100),Z940,Z940⟩,⟨(R u40 Z1980 40),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2989,(R Z6504 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z199 1),Z4028,Z7426,(R u1 Z199 1)⟩,⟨Z1247,(R (R Z5149 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2243,(R Z5845 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3163 127),Z6659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R (R Z7685 u116 116) u118 118),(R u65 Z447 65)⟩,⟨Z1403,(R Z5288 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6056,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6782 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4596 u38 38) u106 106),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1659,(R Z5599 u38 38),Z1659,Z1659⟩,⟨Z2669,(R Z6252 u94 94),Z2669,Z2669⟩,⟨Z3602,Z6977,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7296 u94 94),(R u65 Z26 65)⟩,⟨Z984,(R Z4874 u38 38),Z984,Z984⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5785 u36 36) u100 100),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3023 63),Z6539,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4162 u106 106),(R (R Z7585 u94 94) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1286,(R Z5177 u106 106),Z1286,Z1286⟩,⟨Z2326,Z5868,Z2326,Z2326⟩,⟨Z3209,(R Z6684 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4466,(R Z7722 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z5430,Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z6091 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6827 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R Z4654 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5661,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2745 113),(R Z6287 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R Z7173 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7332 u94 94),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),(R Z5804 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z6567,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4215 u36 36) u84 84) u100 100),(R Z7638 u94 94),(R u15 Z308 15)⟩,⟨Z1318,(R Z5230 u84 84),Z1318,Z1318⟩,⟨Z2355,(R Z5988 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R Z6714 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4511,(R Z7745 u116 116),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1501,(R Z5514 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z6847,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),(R (R Z5711 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z6414,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3708,(R Z7217 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R Z7352 u94 94),(R u65 Z128 65)⟩,⟨Z1167,(R Z5120 u106 106),Z1167,Z1167⟩,⟨Z2191,(R Z5821 u106 106),Z2191,Z2191⟩,⟨(R Z3119 u116 116),Z6607,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),Z4352,Z7659,(R Z374 u24 24)⟩,⟨Z1369,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1369,Z1369⟩,⟨Z2389,Z6016,Z2389,Z2389⟩,⟨Z3264,(R Z6760 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4556 u36 36) u38 38) u100 100),Z7793,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5549 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z6222 u82 82) u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3553,(R Z6904 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4758 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1919,Z1919⟩,⟨(R u113 Z2940 113),Z6470,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R (R Z7240 u82 82) u94 94),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R Z7282 u82 82),(R u1 Z8 1)⟩,⟨Z963,(R (R (R Z4859 u36 36) u38 38) u100 100),Z963,Z963⟩,⟨Z2019,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2019,Z2019⟩,⟨Z2998,(R Z6516 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z221 65),Z4046,(R (R Z7441 u94 94) u116 116),(R u65 Z221 65)⟩,⟨Z1256,(R (R Z5153 u36 36) u100 100),Z1256,Z1256⟩,⟨(R Z2263 u36 36),(R Z5849 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3175,(R Z6667 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4422,(R Z7692 u94 94),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1412,(R (R Z5296 u84 84) u106 106),Z1412,Z1412⟩,⟨Z2492,Z6064,Z2492,Z2492⟩,⟨(R u127 Z3300 127),(R Z6807 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4606 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6260,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,(R Z6983 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,Z7303,(R u65 Z30 65)⟩,⟨(R Z995 u24 24),(R Z4886 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2086,(R (R Z5789 u38 38) u106 106),Z2086,Z2086⟩,⟨(R u63 Z3036 63),Z6548,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4172,Z7596,(R u86 Z276 86)⟩,⟨Z1290,Z5186,Z1290,Z1290⟩,⟨Z2331,(R Z5947 u118 118),Z2331,Z2331⟩,⟨(R Z3226 u94 94),(R Z6692 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4478 u38 38),(R Z7726 u94 94),(R u79 Z555 79)⟩,⟨Z1465,Z5453,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6100,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z6831 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4661 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5667 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6311,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,(R Z7178 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7338,Z88⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R Z5071 u84 84),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2138,(R Z5808 u38 38),Z2138,Z2138⟩,⟨Z3091,Z6580,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z331 79),(R Z4230 u84 84),(R Z7642 u94 94),(R u79 Z331 79)⟩,⟨Z1341,(R Z5236 u84 84),Z1341,Z1341⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z6721,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4518 u38 38),Z7758,(R u76 Z609 76)⟩,⟨Z1507,(R Z5523 u38 38),Z1507,Z1507⟩,⟨Z2541,(R Z6202 u82 82),Z2541,Z2541⟩,⟨Z3495,(R Z6861 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z787 79),Z4712,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,(R (R Z5715 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u127 Z2850 127),Z6432,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,(R Z7226 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z3994,Z7361,Z141⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5131 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2214,Z5826,Z2214,Z2214⟩,⟨(R Z3123 u116 116),Z6612,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u88 Z393 88),Z4374,(R Z7665 u118 118),(R u88 Z393 88)⟩,⟨Z1382,(R Z5265 u84 84),Z1382,Z1382⟩,⟨(R Z2396 u106 106),(R Z6022 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3268 63),Z6764,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R (R Z4568 u36 36) u100 100),Z7811,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5571 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z6912 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z879,Z4767,Z879,Z879⟩,⟨Z1955,(R (R (R Z5757 u36 36) u38 38) u100 100),Z1955,Z1955⟩,⟨(R u113 Z2953 113),Z6480,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3749,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7286 u82 82),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4863 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),(R (R Z5777 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3009,(R (R Z6524 u94 94) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R Z7567 u94 94),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z5158 u38 38) u106 106),Z1262,Z1262⟩,⟨(R u76 Z2278 76),Z5854,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3195,Z6672,Z3195,Z3195⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4436 u38 38),(R Z7696 u94 94),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1424,(R Z5301 u84 84),Z1424,Z1424⟩,⟨Z2503,Z6079,Z2503,Z2503⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4620 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5616 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6272,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z6991 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7321 u94 94),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),Z4894,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2104,(R Z5795 u38 38),Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6556,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4180,Z7626,(R u86 Z287 86)⟩,⟨Z1297,(R Z5211 u84 84),Z1297,Z1297⟩,⟨Z2344,(R Z5964 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4486 u106 106),(R (R Z7731 u94 94) u116 116),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1490,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R (R Z6837 u94 94) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z5679 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z6339 u116 116),Z2806,Z2806⟩,⟨Z3690,(R (R Z7185 u82 82) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z7342,(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),Z5103,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2144,(R Z5813 u38 38),Z2144,Z2144⟩,⟨Z3095,(R Z6590 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z341 79),(R Z4246 u84 84),(R Z7649 u116 116),(R u79 Z341 79)⟩,⟨Z1350,(R Z5245 u84 84),Z1350,Z1350⟩,⟨(R Z2372 u38 38),Z5999,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3255 127),(R Z6748 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4530,Z7762,(R u15 Z621 15)⟩,⟨Z1516,Z5541,Z1516,Z1516⟩,⟨(R u49 Z2545 49),(R Z6211 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z6873,Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4720,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u38 38),Z5730,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2871 40),Z6446,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3726,(R Z7230 u82 82),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4006,Z7391,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5137,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2229,Z5832,Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R Z6619 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4386 u38 38),Z7677,(R u1 Z423 1)⟩,⟨Z1392,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1392,Z1392⟩,⟨Z2401,Z6027,Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6769,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R (R Z4578 u36 36) u100 100),Z7839,Z691⟩,⟨(R Z1627 u24 24),Z5583,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6232 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩,⟨⟨Z888,(R (R Z4775 u38 38) u84 84),Z888,Z888⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R Z6487 u118 118),Z2965,Z2965⟩,⟨Z3760,(R Z7252 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R (R Z7291 u82 82) u116 116),(R u65 Z22 65)⟩,⟨Z974,(R (R Z4867 u36 36) u100 100),Z974,Z974⟩,⟨(R u40 Z2039 40),(R (R Z5781 u36 36) u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3015 u106 106),Z6534,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4154 u38 38),Z7577,(R u65 Z239 65)⟩,⟨Z1274,(R Z5164 u38 38),Z1274,Z1274⟩,⟨Z2300,Z5858,Z2300,Z2300⟩,⟨Z3200,(R Z6679 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z529 15),Z4454,(R Z7708 u94 94),(R u15 Z529 15)⟩,⟨(R u76 Z1436 76),(R Z5308 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2510 49),Z6084,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5653 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6282 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7028 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7328,(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),(R Z5059 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R (R Z5799 u38 38) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6562 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4198 u84 84),(R Z7633 u94 94),(R u86 Z292 86)⟩,⟨Z1306,(R Z5224 u84 84),Z1306,Z1306⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R Z6707 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4500,Z7740,(R u76 Z601 76)⟩,⟨(R Z1495 u94 94),(R (R Z5472 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z6843,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),Z4690,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,Z5707,Z1810,Z1810⟩,⟨(R u63 Z2826 63),(R Z6408 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3696,(R Z7197 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R Z7348 u94 94),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),Z5114,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,(R Z5817 u106 106),Z2153,Z2153⟩,⟨Z3101,(R Z6595 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z349,(R (R Z4332 u36 36) u100 100),Z7655,Z349⟩,⟨Z1362,(R (R Z5251 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2382,Z6008,Z2382,Z2382⟩,⟨(R u127 Z3259 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4544,(R Z7768 u118 118),(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),(R (R Z5545 u36 36) u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2549 49),(R Z6216 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3539,Z6880,Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4730,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z5737 u106 106),Z1901,Z1901⟩,⟨Z2912,Z6454,Z2912,Z2912⟩,⟨Z3735,(R (R Z7236 u82 82) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4014 u38 38),(R (R Z7395 u116 116) u118 118),(R u76 Z172 76)⟩,⟨Z1235,Z5144,Z1235,Z1235⟩,⟨Z2238,(R Z5839 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3152 127),Z6627,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4400,Z7681,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1396,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6776 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z695,(R (R Z4588 u36 36) u100 100),(R Z7847 u116 116),Z695⟩,⟨(R Z1631 u24 24),Z5595,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3589,Z6970,Z3589,Z3589⟩⟩,⟨⟨Z924,(R Z4782 u84 84),Z924,Z924⟩,⟨(R Z1975 u118 118),(R (R Z5765 u36 36) u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2981,(R Z6494 u94 94),Z2981,Z2981⟩,⟨Z3765,(R Z7256 u82 82),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R Z7271 u82 82),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4839 u36 36) u100 100),Z941,Z941⟩,⟨Z1989,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1989,Z1989⟩,⟨Z2990,(R Z6511 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z200 1),Z4032,Z7429,(R u1 Z200 1)⟩,⟨Z1248,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1248,Z1248⟩,⟨Z2245,(R Z5846 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4410,(R Z7686 u116 116),(R u65 Z449 65)⟩,⟨Z1405,(R Z5289 u84 84),Z1405,Z1405⟩,⟨Z2454,(R Z6060 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3297 127),(R Z6790 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4600 u38 38),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6254,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,Z6978,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3842,Z7297,(R u65 Z27 65)⟩,⟨Z985,(R Z4883 u106 106),Z985,Z985⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5786 u36 36) u100 100),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4164 u106 106),(R (R Z7586 u94 94) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1287,Z5178,Z1287,Z1287⟩,⟨Z2327,Z5871,Z2327,Z2327⟩,⟨Z3215,Z6686,Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4470,(R Z7723 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1455,Z5431,Z1455,Z1455⟩,⟨(R u49 Z2521 49),(R Z6092 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3359,Z6828,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R Z4656 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5662,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2750 u118 118),(R Z6288 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3649,(R Z7175 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3874,Z7333,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u86 Z1059 86),(R (R Z5066 u84 84) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2134 u106 106),(R Z5805 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z6568,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7639 u94 94),(R u15 Z317 15)⟩,⟨(R u74 Z1324 74),(R Z5231 u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2358,Z5990,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6715,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4512,Z7747,(R u76 (R u74 Z606 74) 76)⟩,⟨Z1503,Z5520,Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R Z6198 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z6851,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),Z4706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R (R Z5712 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,(R Z7222 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,Z7357,(R u65 Z129 65)⟩,⟨Z1174,Z5125,Z1174,Z1174⟩,⟨Z2210,Z5823,Z2210,Z2210⟩,⟨Z3120,Z6608,Z3120,Z3120⟩⟩,⟨⟨(R u88 Z382 88),Z4356,Z7662,(R u88 Z382 88)⟩,⟨Z1371,(R Z5260 u84 84),Z1371,Z1371⟩,⟨Z2390,(R Z6018 u116 116),Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4558 u36 36) u100 100),Z7804,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5550 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R (R Z6223 u82 82) u116 116),Z2594,Z2594⟩,⟨Z3557,(R Z6905 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4763,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2943 113),Z6472,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3745,(R (R Z7242 u82 82) u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R Z7283 u82 82),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R Z4860 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2022,(R (R Z5774 u36 36) u100 100),Z2022,Z2022⟩,⟨Z3002,(R Z6520 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),(R Z4122 u84 84),(R Z7450 u116 116),(R u65 Z225 65)⟩,⟨Z1257,(R (R Z5154 u36 36) u100 100),Z1257,Z1257⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5850 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3177,(R Z6668 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4426,(R Z7693 u94 94),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1418 u12 12),(R (R Z5297 u84 84) u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2493,Z6067,Z2493,Z2493⟩,⟨Z3317,Z6808,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4608 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5613 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6262,Z2700,Z2700⟩,⟨Z3618,(R Z6988 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,(R Z7304 u116 116),(R u65 Z31 65)⟩,⟨Z1023,(R Z4887 u106 106),Z1023,Z1023⟩,⟨Z2089,(R Z5792 u38 38),Z2089,Z2089⟩,⟨(R u63 Z3037 63),Z6551,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4174,Z7600,(R u86 Z281 86)⟩,⟨Z1292,Z5188,Z1292,Z1292⟩,⟨Z2339,Z5955,Z2339,Z2339⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6695 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4480 u38 38),(R (R Z7727 u94 94) u116 116),(R u79 Z556 79)⟩,⟨Z1467,(R (R Z5454 u36 36) u100 100),Z1467,Z1467⟩,⟨(R u113 Z2526 113),(R Z6170 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z6834 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R (R Z5668 u36 36) u100 100),Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),Z6314,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R Z7180 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7339,(R u1 Z89 1)⟩,⟨Z1129,(R Z5072 u84 84),Z1129,Z1129⟩,⟨Z2139,(R Z5810 u38 38),Z2139,Z2139⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z334 79),(R Z4234 u84 84),Z7646,(R u79 Z334 79)⟩,⟨Z1343,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨Z2367,Z5995,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z6723,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4522,Z7759,(R u76 Z610 76)⟩,⟨Z1510,Z5531,Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6203 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,Z6862,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R (R Z5716 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6438 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,(R (R Z7227 u82 82) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z147,Z3998,Z7371,Z147⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5134,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2217,Z5827,Z2217,Z2217⟩,⟨Z3124,Z6615,Z3124,Z3124⟩⟩,⟨⟨(R Z401 u104 104),Z4378,Z7666,(R Z401 u104 104)⟩,⟨Z1388,(R Z5266 u84 84),Z1388,Z1388⟩,⟨(R Z2397 u106 106),(R Z6023 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3269 63),Z6766,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z4572 u36 36) u100 100),Z7814,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5572,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2619,(R (R Z6228 u82 82) u118 118),Z2619,Z2619⟩,⟨Z3563,(R (R Z6914 u82 82) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z885 u22 22),(R Z4771 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1957,(R (R (R Z5758 u36 36) u38 38) u100 100),Z1957,Z1957⟩,⟨(R u113 Z2955 113),(R Z6482 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R (R Z7287 u82 82) u116 116),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4864 u36 36) u100 100),Z969,Z969⟩,⟨(R Z2028 u104 104),(R (R Z5778 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3012 u106 106),(R (R Z6528 u94 94) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4146,Z7568,(R u65 Z233 65)⟩,⟨Z1265,(R Z5159 u38 38),Z1265,Z1265⟩,⟨(R u76 Z2287 76),Z5855,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3196,Z6674,Z3196,Z3196⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4440,(R Z7700 u94 94),(R (R u74 Z510 74) u106 106)⟩,⟨(R u76 Z1426 76),(R Z5303 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2504 u104 104),Z6080,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,(R Z6818 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R Z4624 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5619 u38 38),Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6276,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,Z6996,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7322,(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),Z4897,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2107,(R (R Z5796 u38 38) u106 106),Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z6558 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z288,Z4182,Z7629,Z288⟩,⟨Z1299,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1299,Z1299⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4494,(R (R Z7732 u94 94) u118 118),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1492,(R (R Z5469 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z6838 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),Z4678,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z5692 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6340 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R (R Z7186 u82 82) u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R Z7343 u94 94),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z5104,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2147,(R Z5814 u38 38),Z2147,Z2147⟩,⟨Z3096,(R Z6591 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),(R Z4250 u84 84),(R Z7650 u118 118),(R u79 Z343 79)⟩,⟨Z1355,(R Z5246 u84 84),Z1355,Z1355⟩,⟨Z2376,Z6000,Z2376,Z2376⟩,⟨(R u127 Z3256 127),(R Z6749 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4534,Z7765,(R u15 Z622 15)⟩,⟨Z1519,(R (R (R Z5542 u36 36) u38 38) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2546 49),(R Z6212 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z6875 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z793 79),Z4722,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z5734 u106 106),Z1897,Z1897⟩,⟨(R u40 Z2873 40),Z6448,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3729,(R Z7233 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4008,(R Z7392 u116 116),(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5138 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2230,Z5834,Z2230,Z2230⟩,⟨(R u63 Z3139 63),(R Z6620 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4388 u38 38),Z7678,(R u1 Z424 1)⟩,⟨Z1393,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z6771,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4580 u36 36) u100 100),(R Z7841 u116 116),(R Z692 u10 10)⟩,⟨(R Z1628 u24 24),Z5587,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z6234,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,(R Z6921 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R Z889 u22 22),(R Z4776 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1972 u104 104),(R (R Z5762 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2969,(R Z6488 u118 118),Z2969,Z2969⟩,⟨Z3762,(R Z7253 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R Z7292 u82 82) u118 118),(R u65 Z23 65)⟩,⟨Z978,(R Z4868 u38 38),Z978,Z978⟩,⟨(R u40 Z2040 40),(R (R Z5782 u36 36) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3016 u106 106),Z6535,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z247,(R Z4156 u38 38),(R Z7578 u94 94),Z247⟩,⟨Z1282,Z5170,Z1282,Z1282⟩,⟨Z2317,Z5863,Z2317,Z2317⟩,⟨Z3201,(R Z6680 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4456,(R (R Z7709 u94 94) u116 116),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R Z5309 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2511 49),Z6087,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6824,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),(R Z5654 u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6283 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7030,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7329 u116 116),(R u1 Z45 1)⟩,⟨(R u86 Z1052 86),(R Z5060 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,(R (R Z5800 u38 38) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z6563 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4206 u84 84),(R Z7634 u94 94),(R u86 Z293 86)⟩,⟨(R Z1311 u10 10),(R (R (R Z5225 u36 36) u84 84) u100 100),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2351,Z5980,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z6708 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4502,Z7742,(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1496 u94 94),Z5509,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z6844,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5708 u36 36) u38 38) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R (R Z7199 u82 82) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3907 u84 84),(R Z7349 u94 94),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),Z5115,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2159 u10 10),(R Z5818 u106 106),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3109,(R Z6596 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z353,(R Z4336 u38 38),Z7656,Z353⟩,⟨Z1363,(R Z5254 u84 84),Z1363,Z1363⟩,⟨Z2383,Z6010,Z2383,Z2383⟩,⟨(R u127 Z3260 127),(R Z6754 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4546,Z7775,(R u79 Z647 79)⟩,⟨Z1553,(R (R Z5546 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2550 49),(R Z6218 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R (R Z6881 u116 116) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,Z5738,Z1905,Z1905⟩,⟨(R u49 Z2920 49),Z6456,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3737,(R Z7237 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4016 u38 38),(R Z7396 u116 116),(R u76 Z178 76)⟩,⟨Z1236,Z5146,Z1236,Z1236⟩,⟨Z2240,(R Z5840 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z6628,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4401,(R Z7682 u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1398,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6038,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6777 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4592 u38 38),(R Z7848 u118 118),(R Z696 u10 10)⟩,⟨(R u88 Z1649 88),Z5596,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2654,Z6246,Z2654,Z2654⟩,⟨Z3591,(R Z6971 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z934,(R Z4783 u84 84),Z934,Z934⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5766 u36 36) u100 100),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2984,(R Z6495 u94 94),Z2984,Z2984⟩,⟨Z3767,(R Z7260 u82 82),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R Z7278 u82 82),(R u1 Z6 1)⟩,⟨Z960,(R (R Z4849 u36 36) u100 100),Z960,Z960⟩,⟨Z2015,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2015,Z2015⟩,⟨Z2992,(R Z6512 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),Z4034,(R Z7431 u116 116),(R u1 Z201 1)⟩,⟨Z1251,(R (R Z5151 u36 36) u100 100),Z1251,Z1251⟩,⟨Z2248,(R Z5847 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R Z6663 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4419,(R Z7687 u118 118),(R u65 Z450 65)⟩,⟨Z1407,(R (R Z5294 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u40 Z2465 40),Z6062,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3298 127),(R Z6791 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4602 u38 38),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6255,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z6979 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,Z7299,(R u65 Z28 65)⟩,⟨Z986,(R Z4884 u106 106),Z986,Z986⟩,⟨Z2083,(R (R Z5787 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6546,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4166,(R Z7587 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1288,Z5183,Z1288,Z1288⟩,⟨Z2328,(R Z5887 u82 82),Z2328,Z2328⟩,⟨(R Z3224 u118 118),Z6688,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4474 u36 36) u100 100),(R (R Z7724 u94 94) u116 116),(R u79 Z550 79)⟩,⟨Z1456,(R (R Z5433 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u49 Z2522 49),(R Z6095 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R Z6829 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),(R Z4658 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5663 u36 36) u38 38) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2774 u38 38),Z6292,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,(R Z7176 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7334,(R u65 Z68 65)⟩,⟨Z1075,(R Z5068 u84 84),Z1075,Z1075⟩,⟨Z2135,(R Z5806 u38 38),Z2135,Z2135⟩,⟨Z3086,Z6571,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4218 u38 38) u84 84),(R (R Z7640 u94 94) u116 116),(R u15 Z320 15)⟩,⟨(R u74 Z1330 74),(R Z5234 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2360,Z5991,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (R Z4514 u36 36) u100 100),Z7754,(R u76 (R u74 Z607 74) 76)⟩,⟨Z1504,Z5521,Z1504,Z1504⟩,⟨(R u113 Z2539 113),(R Z6199 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3491,Z6858,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),Z4708,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z5713 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3713,(R Z7223 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R Z7359 u116 116),(R u65 Z130 65)⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z2211,Z5824,Z2211,Z2211⟩,⟨(R Z3121 u116 116),Z6610,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u88 Z385 88),Z4370,Z7663,(R u88 Z385 88)⟩,⟨Z1375,(R (R Z5261 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2394,(R Z6019 u116 116),Z2394,Z2394⟩,⟨(R u63 Z3266 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4560 u36 36) u100 100),Z7807,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5552 u38 38) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R (R Z6906 u82 82) u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4764,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1922,Z1922⟩,⟨(R u113 Z2946 113),Z6474,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3746,(R (R Z7243 u82 82) u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R (R Z7284 u82 82) u116 116),(R u1 Z10 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z5775 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3004,(R (R Z6522 u94 94) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z226 65),Z4134,(R Z7465 u116 116),(R u65 Z226 65)⟩,⟨Z1259,(R (R Z5155 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2274,(R Z5852 u106 106),Z2274,Z2274⟩,⟨Z3190,Z6669,Z3190,Z3190⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z4432 u36 36) u100 100),(R (R Z7694 u94 94) u116 116),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1421,(R Z5298 u84 84),Z1421,Z1421⟩,⟨(R Z2501 u104 104),Z6068,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,Z6813,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R Z4612 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5614 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6264,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R (R Z6989 u94 94) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7305 u118 118),(R u65 Z32 65)⟩,⟨Z1037,Z4890,Z1037,Z1037⟩,⟨Z2095,(R Z5793 u38 38),Z2095,Z2095⟩,⟨(R u127 Z3045 127),Z6552,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4176,Z7604,(R u86 Z283 86)⟩,⟨Z1293,Z5189,Z1293,Z1293⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6696 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4482,(R Z7729 u94 94),(R u79 Z557 79)⟩,⟨Z1470,(R Z5457 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6172 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6835 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6330,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R Z7183 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7340 u116 116),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z5092 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2141,(R Z5811 u38 38),Z2141,Z2141⟩,⟨Z3093,Z6587,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),(R Z4238 u84 84),Z7647,(R u79 Z335 79)⟩,⟨Z1344,(R (R Z5240 u84 84) u106 106),Z1344,Z1344⟩,⟨(R Z2369 u38 38),Z5996,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R Z6728 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4524,(R Z7760 u116 116),(R u76 Z616 76)⟩,⟨Z1512,(R (R Z5532 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2543 49),(R Z6204 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z6869,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4716,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5719 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,(R Z6439 u116 116),Z2855,Z2855⟩,⟨Z3722,(R Z7228 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z153,Z4002,(R Z7375 u118 118),Z153⟩,⟨(R u88 Z1218 88),Z5135,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨(R u63 Z3127 63),Z6616,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R (R Z4382 u36 36) u100 100),Z7673,Z406⟩,⟨Z1389,(R Z5267 u84 84),Z1389,Z1389⟩,⟨(R Z2399 u106 106),(R Z6024 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3270 63),Z6767,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z679,(R (R Z4574 u36 36) u100 100),Z7833,Z679⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R (R Z6915 u82 82) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z886 u22 22),(R Z4773 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1959,(R (R (R Z5759 u36 36) u38 38) u100 100),Z1959,Z1959⟩,⟨(R u113 Z2956 113),(R Z6483 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3758,(R (R Z7247 u82 82) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7289 u82 82),(R u65 Z20 65)⟩,⟨Z972,(R (R Z4865 u36 36) u100 100),Z972,Z972⟩,⟨Z2029,(R (R Z5779 u36 36) u100 100),Z2029,Z2029⟩,⟨Z3013,(R Z6531 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4150 u36 36) u100 100),Z7573,(R u65 Z237 65)⟩,⟨Z1267,(R Z5160 u38 38),Z1267,Z1267⟩,⟨(R (R Z2289 u100 100) u106 106),Z5856,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3197,Z6676,Z3197,Z3197⟩⟩,⟨⟨Z512,(R Z4444 u106 106),(R (R Z7702 u94 94) u116 116),Z512⟩,⟨(R u76 Z1430 76),(R Z5304 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2505 u104 104),Z6082,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3322,Z6819,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5636 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2718 49),Z6278,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3635,(R Z6998 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7324,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z4899,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,(R (R Z5797 u38 38) u106 106),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6559 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z289 86),Z4186,(R Z7631 u116 116),(R u86 Z289 86)⟩,⟨Z1301,(R Z5222 u84 84),Z1301,Z1301⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4496,Z7736,(R u76 Z599 76)⟩,⟨Z1493,(R (R Z5470 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z6186 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z6840,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),Z4680,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6402,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3692,(R Z7187 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R Z7345 u94 94),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z5105 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,(R Z5815 u38 38),Z2148,Z2148⟩,⟨Z3097,(R Z6592 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z344 79),Z4316,Z7651,(R u79 Z344 79)⟩,⟨Z1356,(R Z5247 u84 84),Z1356,Z1356⟩,⟨Z2377,Z6006,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z6751 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R (R Z7766 u116 116) u118 118),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),(R (R Z5543 u36 36) u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2547 49),(R Z6214 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z6877,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),Z4724,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1899,(R Z5735 u106 106),Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R Z6450 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3732,(R Z7234 u82 82),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4010 u36 36) u100 100),(R Z7393 u118 118),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1228 88),(R Z5139 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z6623 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4392,(R Z7679 u116 116),(R u1 Z426 1)⟩,⟨Z1394,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z6774,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4584 u36 36) u100 100),Z7845,(R Z693 u10 10)⟩,⟨Z1629,(R Z5589 u38 38),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6242,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z6929 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z4780 u84 84),Z917,Z917⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5763 u36 36) u100 100),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2977,Z6490,Z2977,Z2977⟩,⟨Z3763,(R (R Z7254 u82 82) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7294,(R u65 Z24 65)⟩,⟨Z979,(R Z4872 u38 38),Z979,Z979⟩,⟨(R u40 Z2050 40),(R (R Z5783 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3017 u106 106),Z6536,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z258,Z4158,(R Z7583 u94 94),Z258⟩,⟨Z1283,(R Z5173 u106 106),Z1283,Z1283⟩,⟨Z2318,Z5864,Z2318,Z2318⟩,⟨Z3202,(R Z6682 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4458,(R Z7718 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5312 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),Z6088,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z6825,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4649 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u38 38),(R Z5656 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6284 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R Z7034 u116 116) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7330 u118 118),(R u65 Z62 65)⟩,⟨(R u86 Z1053 86),(R Z5061 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2130 u106 106),(R (R Z5801 u38 38) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6564 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z295,(R Z4210 u84 84),(R Z7635 u94 94),Z295⟩,⟨(R Z1314 u10 10),(R (R Z5228 u84 84) u106 106),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2352,Z5982,Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R Z6711 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4504,Z7743,(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1497 u94 94),Z5510,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z6845 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R (R Z5709 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,(R Z7215 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3934 u36 36) u100 100),(R (R Z7350 u94 94) u116 116),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5117 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2161 u10 10),(R Z5819 u106 106),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3110,Z6599,Z3110,Z3110⟩⟩,⟨⟨(R u40 Z357 40),Z4340,(R Z7657 u116 116),(R u40 Z357 40)⟩,⟨Z1364,(R Z5256 u84 84),Z1364,Z1364⟩,⟨Z2384,Z6011,Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R Z6756 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4550,Z7783,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5547 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6219 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z6882 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4751 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z5749,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6460,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R (R Z7238 u82 82) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4020,Z7422,(R (R Z190 u84 84) u100 100)⟩,⟨Z1239,Z5147,Z1239,Z1239⟩,⟨Z2241,(R Z5843 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6654,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4402,(R Z7683 u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1399,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6040,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),Z6778,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4593 u38 38) u106 106),(R (R Z7852 u116 116) u118 118),(R Z697 u10 10)⟩,⟨(R u88 Z1650 88),Z5597,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,Z6248,Z2665,Z2665⟩,⟨Z3593,Z6972,Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z4803 u36 36) u100 100),Z935,Z935⟩,⟨Z1977,(R (R Z5767 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2986,(R Z6496 u94 94),Z2986,Z2986⟩,⟨Z3771,(R Z7264 u82 82),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30794 ok30794)
