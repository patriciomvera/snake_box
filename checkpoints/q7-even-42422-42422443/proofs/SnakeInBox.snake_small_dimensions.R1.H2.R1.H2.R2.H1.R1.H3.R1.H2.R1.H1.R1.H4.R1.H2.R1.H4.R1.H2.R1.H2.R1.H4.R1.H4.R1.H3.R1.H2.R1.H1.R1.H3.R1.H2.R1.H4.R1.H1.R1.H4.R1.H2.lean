import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s41767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 8707746001783609655338) (lf 57349)) (node (lf 368645) (lf 6420241635954756255760) (lf 368645) (lf 368645)) (node (lf 120410953375891) (lf 9150404810258172526636) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926083956785) (lf 1044949469739343952) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 9003001997752602951730) (lf 79790579942186610048679940)) (node (lf 11611234445) (lf 981870486713761816) (lf 11611234445) (lf 11611234445)) (node (lf 121510733439131) (lf 138550143057966) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 8560090965708674318344) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 819747502097350696) (lf 18143082815497) (lf 18143082815497)) (node (lf 2039991) (lf 6420223628153316507676) (lf 2039991) (lf 2039991)) (node (lf 1876163) (lf 1135043453861691464) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 7748515293456293724172) (lf 2023663) (lf 2023663))) (node (node (lf 1261025489527685140) (lf 136350381572168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1035945575395639430) (lf 6715389554328785485864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 882786897200971796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 7674755343157132083220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3162467) (lf 990889780730806320) (lf 1204363)) (node (lf 8486322024707362447522) (lf 9150368766067990708240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135043605) (lf 117659287601196) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 7231754255613330292744) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 954870333050617872) (lf 9002956971651933814852) (lf 2885902347)) (node (lf 96218677297294) (lf 94562832187416) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555816989) (lf 131953610063926) (lf 53332555816989) (lf 53332555816989)) (node (lf 2040041) (lf 8707773004689676255240) (lf 2040041) (lf 2040041))) (node (node (lf 79724123619464) (lf 878301994438541356) (lf 79724123619464) (lf 79724123619464)) (node (lf 138001260109995) (lf 8855211860285916020764) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 131956428636256) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 9003074034455920082956) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 1008922875703066708) (lf 14698111115) (lf 14698111115)) (node (lf 15772377291) (lf 9297942731852075089960) (lf 15772377291) (lf 15772377291)) (node (lf 15906726059) (lf 1098969576328912934) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 8707854076080038838292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 565253) (lf 3342701) (lf 1098987168514752560) (lf 565253)) (node (lf 11342766217) (lf 9150422809263519252496) (lf 11342766217) (lf 11342766217)) (node (lf 16443416725) (lf 9150566939844758159404) (lf 16443416725) (lf 16443416725)) (node (lf 8389566579) (lf 8117233999950018412552) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887652990688889487364) (lf 107214597963800) (lf 8707809067571555745862) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 12214255640) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733455517) (lf 1135009369000837178) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 6567707499954620760076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 100066027552796) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9298240000213807661152) (lf 7047274535) (lf 7047274535)) (node (lf 3490067) (lf 882786895388868628) (lf 3490067) (lf 3490067))) (node (node (lf 14832345243) (lf 774698303697911824) (lf 14832345243) (lf 14832345243)) (node (lf 130855843971214) (lf 131952670539816) (lf 130855843971214) (lf 130855843971214)) (node (lf 13429788193594314358828) (lf 120952655151152) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211591) (lf 1098969576328527910) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 1098999263142838320) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 9298113855443775946768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101255893) (lf 102266258800686) (lf 15101255893) (lf 15101255893)) (node (lf 1135041812513980628) (lf 7453250292487068925960) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 136352529055768) (lf 9003074071839315427408) (lf 1171471)) (node (lf 958485) (lf 14362001432) (lf 958485) (lf 958485)) (node (lf 12987084341976450695200) (lf 15033172040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980549853) (lf 7305676342096147333132) (lf 16980549853) (lf 16980549853))) (node (node (lf 116558232961156) (lf 1116999922186387510) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 119857237147676) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 1098953083654496264) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 9002812830075578630164) (lf 3490079) (lf 3490079))) (node (node (lf 778255) (lf 85771570872336) (lf 778255) (lf 778255)) (node (lf 131956429430928) (lf 783720897994670124) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194343) (lf 1062957271447494724) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 8560280133385698639910) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 9002902914162754109482) (lf 155655)) (node (lf 30239724216359) (lf 94567664025616) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206032956583854226) (lf 7896044227642150830124) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 1062964968028889170) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 92918464454791) (lf 107212047581200) (lf 7453376426261984362564) (lf 92918464454791)) (node (lf 129753983303820) (lf 1134992876326060056) (lf 129753983303820) (lf 129753983303820)) (node (lf 138003407855819) (lf 9298239972726016966702) (lf 138003407855819) (lf 138003407855819)) (node (lf 1693423836756623476) (lf 7674728314962298044424) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 44533509398541) (lf 11275624488) (lf 44533509398541) (lf 44533509398541)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 131955623329876) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 8560181039900245147660) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 7822194198753371848744) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621465768) (lf 945837291984273428) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359023) (lf 8707773011286746021908) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3342691) (lf 891820483057057840) (lf 1597587)) (node (lf 1384489) (lf 100065222246416) (lf 1384489) (lf 1384489)) (node (lf 16443416787) (lf 136350985551916) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 8559919828922833928200) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 1080953530431176720) (lf 8707908145663846449220) (lf 10403029131)) (node (lf 26941189365801) (lf 1080958476085461016) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057749) (lf 9298122883533751631926) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 8560226073697495678984) (lf 8255135803) (lf 8255135803))) (node (node (lf 114358941221000) (lf 94562832375852) (lf 114358941221000) (lf 114358941221000)) (node (lf 1532077) (lf 6862972507520915324956) (lf 1532077) (lf 1532077)) (node (lf 7852564549) (lf 138554572243056) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 8117315071340380995604) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 1135026963804553306) (lf 51129237069837) (lf 51129237069837)) (node (lf 16040730827) (lf 102265856147496) (lf 16040730827) (lf 16040730827)) (node (lf 16846250155) (lf 936842187357421610) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 9003074038853966594068) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 1098989367538040880) (lf 10000375941)) (node (lf 127554691580040) (lf 1008885487811231760) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 9150666019036560490540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 6272640657369000624136) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321394720907) (lf 1335320) (lf 9003074066341757288518) (lf 86321394720907)) (node (lf 3959873587) (lf 12482723864) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218653) (lf 138550948364346) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619420) (lf 7674512144379207122956) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 837755297430192156) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 666607515869544456) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 945837291111579668) (lf 3424537) (lf 3424537))) (node (node (lf 14832345229) (lf 79169669234704) (lf 14832345229) (lf 14832345229)) (node (lf 53331750363153) (lf 9150539916047970631720) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 134148203995184) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342663) (lf 7748515307749944885286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 7305793456577180106802) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 9298167898639304491024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136354475983060) (lf 9297996778346138517550) (lf 136354475983060) (lf 136354475983060)) (node (lf 8121147447) (lf 801715503818473480) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 774708756574732316) (lf 9003056058540317540434) (lf 11745239183)) (node (lf 11437512784544503578662) (lf 16643981336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101296848) (lf 963886874261880904) (lf 15101296848) (lf 15101296848)) (node (lf 1056887) (lf 9002776796880513089548) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276495052932) (lf 138548935098396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820872) (lf 891789698409218060) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 7748515297854340235284) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1237135) (lf 1237135)) (node (lf 63228026183699) (lf 8264925065921484406828) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 945864779774967878) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 801734195516145706) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8707800044979138199594) (lf 1138821)) (node (lf 100617059377319) (lf 9150359758868735950864) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045651) (lf 9150422824656682041388) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107217) (lf 1098999263142862940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 756683911430455428) (lf 878294295977984016) (lf 8560181070686570725444) (lf 756683911430455428)) (node (lf 26941189316623) (lf 837761893560287256) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126020867820241098) (lf 12214403126) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16712130805) (lf 8707745983091911983112) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429028706310520840) (lf 1008898686447255592) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11585104751532957843482) (lf 9297915703657241051164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925283) (lf 123159664394326) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8117504218126684389388) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 14631329882) (lf 6107389979) (lf 6107389979)) (node (lf 44535120437257) (lf 9150359772062875484200) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255283307) (lf 1098959680724262932) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 8560226080294565445652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 990899676335603760) (lf 1409359877)) (node (lf 26940786663433) (lf 8855256889685120040976) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785941) (lf 8265096202707324796972) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 6272559592575707807752) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 89620666875928) (lf 8707773038774536716358) (lf 13624270987)) (node (lf 62125695688745) (lf 837765192095219736) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861204) (lf 9298167919530025418806) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 954857689941966892) (lf 3422773267) (lf 3422773267)) (node (lf 16980074669) (lf 7895990175650529263644) (lf 16980074669) (lf 16980074669)) (node (lf 16443580645) (lf 9150666041026793046100) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 6567806583544469602324) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 1117015863829921888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040730767) (lf 1008898681950765096) (lf 16040730767) (lf 16040730767)) (node (lf 68727060930667) (lf 1062942977796333610) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 8560054953404329705510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539313) (lf 1062963868517138480) (lf 1105927)) (node (lf 10994736881380318609451) (lf 116557896908816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14430134471) (lf 819750794525327406) (lf 14430134471) (lf 14430134471)) (node (lf 139104664576213) (lf 7674593206973476683784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95117487743109) (lf 117658683621400) (lf 8707908148962381332554) (lf 95117487743109)) (node (lf 837769598262853778) (lf 589848) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1135028616763703452) (lf 9150593969139103825978) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245805) (lf 8707529812508821061644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5704458261) (lf 1116999921649516590) (lf 5704458261) (lf 5704458261)) (node (lf 1663171) (lf 9297996768450533867548) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 882780300131205128) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 1098959680723877908) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 1116971880478343184) (lf 270351) (lf 270351)) (node (lf 1513262256791027728) (lf 9298122875837170237480) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1080994218402152620) (lf 990889780932476978) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490121) (lf 9002893904764476096550) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 8560181060790966075442) (lf 13745036271623)) (node (lf 59926672416811) (lf 756690501989793816) (lf 59926672416811) (lf 59926672416811)) (node (lf 16644833494) (lf 1008901980485648430) (lf 16644833494) (lf 16644833494)) (node (lf 16712130775) (lf 936823494652854280) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 107212853280796) (lf 9003074078436385194076) (lf 11745222791)) (node (lf 12282388631) (lf 1135026961187029016) (lf 12282388631) (lf 12282388631)) (node (lf 827459) (lf 1008923970718318664) (lf 827459) (lf 827459)) (node (lf 1007727) (lf 936825693676109836) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1597512) (lf 14429642899) (lf 14429642899)) (node (lf 56630687883271) (lf 8855419025868775440412) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487591464) (lf 990868890211549196) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 756683907067609104) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 6863008545114027376684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 990885382684278826) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 9003056036550084984874) (lf 1138823)) (node (lf 127005875314855) (lf 783705504831881232) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158293) (lf 1080958476085690412) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124990184) (lf 5460866824533992112136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1138699) (lf 837759150552727568) (lf 8560226106682844512324) (lf 1138699)) (node (lf 96218744414351) (lf 1080956277062172696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126020317460381850) (lf 1135007169977581622) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2040055) (lf 8560181037701221892104) (lf 2040055) (lf 2040055))) (node (node (lf 79724190736521) (lf 1134999476013858856) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550758555) (lf 774704902646890524) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 123159932829786) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188948034) (lf 95668786282536) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 7181262891) (lf 945847187588923430) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 8560235087493820203028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106501) (lf 3195245) (lf 936857579513495600) (lf 106501)) (node (lf 7046832169) (lf 102264245534736) (lf 7046832169) (lf 7046832169)) (node (lf 16443482325) (lf 8265105209906579554348) (lf 16443482325) (lf 16443482325)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 94568939094040) (lf 8560226107782356140102) (lf 1155085)) (node (lf 62125695672337) (lf 1080959575597105176) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709890978005) (lf 12482838586) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 10403094675) (lf 10403094675)) (node (lf 2072733) (lf 9150368772665060474908) (lf 2072733) (lf 2072733)) (node (lf 16443547845) (lf 9150593986731289870426) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 8560054943508725055508) (lf 3457297) (lf 3457297))) (node (node (lf 10537361557) (lf 1117024662070427760) (lf 10537361557) (lf 10537361557)) (node (lf 16040648847) (lf 116559507521576) (lf 16040648847) (lf 16040648847)) (node (lf 110016824881924623630630956) (lf 108858027065392) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 936839987327270950) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 1062964968028782640) (lf 4765048839)) (node (lf 96218878664843) (lf 131951059927056) (lf 96218878664843) (lf 96218878664843)) (node (lf 14430036119) (lf 8264961095818015064110) (lf 14430036119) (lf 14430036119)) (node (lf 9298276040563618513108) (lf 9002758780282980319240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 774698310208405636) (lf 123158389325848) (lf 9002956978249003581520) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 131948912115736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 9298276008120105762874) (lf 778327) (lf 778327)) (node (lf 16980599021) (lf 8707610877302113878028) (lf 16980599021) (lf 16980599021))) (node (node (lf 117108525670533) (lf 954870335600754742) (lf 117108525670533) (lf 117108525670533)) (node (lf 11953868501719538221060) (lf 1116978477548503068) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 945830694914506760) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 7748434233061047418900) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 6420169578360718196752) (lf 778267) (lf 778267)) (node (lf 16175079633) (lf 9150666016837537234984) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 936856481008582724) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 9002902911963730853926) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 9002947954557074407474) (lf 22541666230281)) (node (lf 3288702989) (lf 837755296490422296) (lf 3288702989) (lf 3288702989)) (node (lf 51133398278171) (lf 117659421818926) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388695) (lf 1117024657037197336) (lf 16577388695) (lf 16577388695)) (node (lf 13060808272824844976194) (lf 1117015860944044104) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 909407) (lf 1098955282677366796) (lf 909407) (lf 909407))) (node (node (lf 963870385950048390) (lf 119859854393416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 9150666010240467468316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 747678908379611156) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 8117459186528457113620) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 118211795902611) (lf 7896026213243641315372) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186161) (lf 1044946171204460618) (lf 70926084186161) (lf 70926084186161)) (node (lf 3359063) (lf 8707664936990316838954) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7453376411968333201450) (lf 90117)) (node (lf 827437) (lf 6715389541134645952528) (lf 827437) (lf 827437)) (node (lf 8929206034056162730178) (lf 9297978762848117375020) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 1062963868517261392) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 8707908135768241799218) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 1008892084880637976) (lf 15906218155) (lf 15906218155)) (node (lf 138003542139083) (lf 9150593962542034059310) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122665) (lf 9002812823478508863496) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711606441) (lf 6715371533333206204444) (lf 16711606441) (lf 16711606441)) (node (lf 1876131) (lf 117661971955796) (lf 1876131) (lf 1876131)) (node (lf 16779231470) (lf 8560172032700990390284) (lf 16779231470) (lf 16779231470))) (node (node (lf 1261021641035644936) (lf 136352529055816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535120453701) (lf 6862963506918730334248) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063144) (lf 891794096455729172) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244331) (lf 7748542319452104507412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3195235) (lf 1044932977064558640) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9297942718657935556624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262509879364) (lf 119858310889516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679251) (lf 7305541231908302716936) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 8560280149878373056580) (lf 5033517067)) (node (lf 130853629149350) (lf 11543085080) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725718605909) (lf 136351656640566) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 9002920909869565952008) (lf 2056315) (lf 2056315))) (node (node (lf 936828446616682632) (lf 837764099630121004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001260109979) (lf 9150359765465805717532) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 136354475212896) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 747678905225494548) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 819747495990444072) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 93464864096298) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 9003001981259928535060) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 936859778536783920) (lf 9463472261)) (node (lf 15637749927) (lf 9297996761853464100880) (lf 15637749927) (lf 15637749927)) (node (lf 121510330671253) (lf 8855446056262632734764) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 8559955857719852957704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605194) (lf 107214866432024) (lf 9003002008747719229510) (lf 9887652997286160605194)) (node (lf 11216124826914795094032) (lf 1080963973643681816) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 139103053766813) (lf 123157785346106) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 7231790286609372577804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 1135001675037114412) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 8264961085922410414108) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 9298276029010826690656) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 891794094777827348) (lf 3326229) (lf 3326229))) (node (node (lf 10537312397) (lf 783705503086870544) (lf 10537312397) (lf 10537312397)) (node (lf 130855441318030) (lf 136350717116456) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091627) (lf 127550328922160) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227975) (lf 9002812839971183280166) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 1062977062656868400) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 9150548910053085855760) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16711868629) (lf 8264979110216524578862) (lf 16711868629) (lf 16711868629)) (node (lf 1135043461982748884) (lf 8560054936911655288840) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3154255887) (lf 138549404860440) (lf 8560280157574954451026) (lf 3154255887)) (node (lf 169332575715348) (lf 14630469656) (lf 169332575715348) (lf 169332575715348)) (node (lf 106390194929471084095471648) (lf 16107044936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980484317) (lf 7674611223571009454092) (lf 16980484317) (lf 16980484317))) (node (node (lf 954848892909928580) (lf 102265520717882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125358554259650) (lf 123155772080156) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642281) (lf 666609717040283660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 7305793440084505690132) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 7822122127965194256400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 95669054717996) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 1098986069003329604) (lf 1974511) (lf 1974511)) (node (lf 3244369) (lf 8707908129171172032550) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 7748542331546732412970) (lf 155659)) (node (lf 56627600613383) (lf 7895981161854204739600) (lf 56627600613383) (lf 56627600613383)) (node (lf 8929206034056095482002) (lf 8043618180232095678508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991730552880) (lf 1098993765584724050) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 92918464454789) (lf 734172510832263184) (lf 7674737355146901635140) (lf 92918464454789)) (node (lf 1433647) (lf 774711497837576216) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 9298276001523035996206) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693419988264583272) (lf 7748515291257270468616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 44533509398537) (lf 13087604776) (lf 44533509398537) (lf 44533509398537)) (node (lf 11584834533905444192282) (lf 8264898035527627112476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892515) (lf 136353669906516) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 14228676692) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453641) (lf 7895981175048344272936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621449384) (lf 990873288258060308) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440943) (lf 9002920916466635718676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 909834881834975280) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 7822239221555506102288) (lf 3288670247) (lf 3288670247)) (node (lf 14295916693) (lf 138550008840236) (lf 14295916693) (lf 14295916693)) (node (lf 16846332147) (lf 8707493781512778776584) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 1116982327450206224) (lf 9003056050843736145988) (lf 11476770955)) (node (lf 26941189365777) (lf 1116987273641295896) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332555767837) (lf 8265123229802647207990) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 9002947931467330224136) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 107213927022636) (lf 1204243) (lf 1204243)) (node (lf 1532061) (lf 783712101901647900) (lf 1532061) (lf 1532061)) (node (lf 958565) (lf 138555109113976) (lf 958565) (lf 958565)) (node (lf 3440907) (lf 8560036929110215540756) (lf 3440907) (lf 3440907))) (node (node (lf 51129237020685) (lf 1135026965952036954) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027415695) (lf 11274879016) (lf 14027415695) (lf 14027415695)) (node (lf 15772246187) (lf 945849386612178986) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 765703199339659302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 945870276460675120) (lf 13221601413)) (node (lf 1400875) (lf 1080943082922901520) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 9298239971626505338924) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 747672308155727880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95117487743115) (lf 1597464) (lf 9002947967751213940810) (lf 95117487743115)) (node (lf 3691405331) (lf 1080966172666970136) (lf 3691405331) (lf 3691405331)) (node (lf 1135030266232520916) (lf 8855392020763685584954) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14020102025499227553884) (lf 7748299120674179547148) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 954870335063883822) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 102265050841116) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 666607518017028104) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 990873288056373268) (lf 3473689) (lf 3473689))) (node (node (lf 990878240020267148) (lf 9663873040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 62127843385361) (lf 9298113868637915480104) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 882803389875388466) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375433) (lf 8117450189224807006246) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 8117450195821876772914) (lf 13356032135)) (node (lf 1417261) (lf 9150666003643397701648) (lf 1417261) (lf 1417261)) (node (lf 15034138836) (lf 11677532206) (lf 15034138836) (lf 15034138836)) (node (lf 7986667575) (lf 882780298319101960) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 878296495806578716) (lf 9003074072938827055186) (lf 1187983)) (node (lf 11437512784544503578646) (lf 16912449560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 981901273039798344) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 801717702841729036) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 1008913531397734458) (lf 5838675991) (lf 5838675991)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 909804096918732812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 8117450179329202356244) (lf 3260709) (lf 3260709))) (node (node (lf 10335993998) (lf 6346436645261274316816) (lf 10335993998) (lf 10335993998)) (node (lf 102158438020456222141603906) (lf 8855220876281263800364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1958119) (lf 990900776048754758) (lf 1958119) (lf 1958119)) (node (lf 3162451) (lf 882798990016774186) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 8117513241818613563434) (lf 1204357)) (node (lf 96218610196615) (lf 9297933711458680799248) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995624981) (lf 11543314476) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192074449) (lf 1062977062656868447) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 92368171745412) (lf 774708755769425936) (lf 8707755023276515573828) (lf 92368171745412)) (node (lf 61026049810471) (lf 92363808899096) (lf 61026049810471) (lf 61026049810471)) (node (lf 990912328639266970) (lf 1008906378532159542) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16712130805) (lf 9002893888271801679880) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429036952849072140) (lf 1008913530189774888) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12550824107) (lf 6420241642551826022428) (lf 12550824107) (lf 12550824107)) (node (lf 1990851) (lf 131955757547606) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707800028486463782924) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 15033720928) (lf 10537361555) (lf 10537361555)) (node (lf 57729259970569) (lf 9297933724652820332584) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 882796792805621798) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 8707800032884510294036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73733) (lf 3309929) (lf 1044942872669356080) (lf 73733)) (node (lf 57727649128487) (lf 9150404794865009737744) (lf 57727649128487) (lf 57727649128487)) (node (lf 117112149942421) (lf 8855392013067104190508) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 666607514862911496) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 107212852920344) (lf 9002920943954426413126) (lf 11476885643)) (node (lf 62125695688721) (lf 95662343831576) (lf 62125695688721) (lf 62125695688721)) (node (lf 12839366271999406669852) (lf 9150666024534118629430) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846315739) (lf 8560280116893024223240) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 954870334929666092) (lf 5570453523) (lf 5570453523)) (node (lf 16980074653) (lf 8043564128240474112028) (lf 16980074653) (lf 16980074653)) (node (lf 15638241477) (lf 9298239993616737894484) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 7231889370199221420052) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 1117015865977405536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16040681671) (lf 1080956277062434856) (lf 16040681671) (lf 16040681671)) (node (lf 62129722712109) (lf 1098971775352168490) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 8707628905994274553894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3228021) (lf 1098992666072973360) (lf 2617319431)) (node (lf 10994736874783114616842) (lf 117657408552976) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16577650899) (lf 100067235512366) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028069) (lf 8117315064743311228936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95118293082253) (lf 117660831105048) (lf 9003056054142271029322) (lf 95118293082253)) (node (lf 1089973376620322978) (lf 117653516124184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232471708) (lf 9298167921729048674362) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067245789) (lf 9002677717688710758412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5704491029) (lf 100066497462326) (lf 5704491029) (lf 5704491029)) (node (lf 1728707) (lf 10469572636) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 891787499385962504) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 1134986279256260624) (lf 778273) (lf 778273)) (node (lf 1513271052884049936) (lf 8265123222106065813544) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1135039063399415980) (lf 1098976173398679602) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162443) (lf 7453376409769309945894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 9002902918560800620594) (lf 22541129293831)) (node (lf 3020251149) (lf 774704900767711256) (lf 3020251149) (lf 3020251149)) (node (lf 16644833492) (lf 1080959575597318190) (lf 16644833492) (lf 16644833492)) (node (lf 16712130743) (lf 945830694041813000) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171591) (lf 10940022812) (lf 9003074085033454960744) (lf 1171591)) (node (lf 16577388723) (lf 1080987063388209176) (lf 16577388723) (lf 16577388723)) (node (lf 876647) (lf 1080981565829988424) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 990868890009862156) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 116559171977288) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504451858498) (lf 8855446047466539712540) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108807751488355205353373736) (lf 1044912086343999500) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211559) (lf 7453376399873705295892) (lf 3211559) (lf 3211559))) (node (node (lf 2214797329) (lf 92368640737296) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 819749695013699628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856913457) (lf 936859779543466058) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293523) (lf 1044928579018031146) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 9003074050948594499626) (lf 1204359)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045637) (lf 1116987273641525292) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124990160) (lf 6272523563778688778248) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1812045835) (lf 89619861930000) (lf 9002947964452679057476) (lf 1812045835)) (node (lf 131403384971431) (lf 1134999473395925016) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 116560447045686) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 8707754990291166740488) (lf 16712114409) (lf 16712114409))) (node (node (lf 114908697059469) (lf 1135014319756378152) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845856939) (lf 94568469331996) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 131956025983066) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9003001976861882023948) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 1486237360089219082) (lf 8264925063722461151272) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 16040960235) (lf 990883183862710310) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 8707809040083765051412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 945864778902454320) (lf 4630618117)) (node (lf 7046766601) (lf 7822257235954015617040) (lf 7046766601) (lf 7046766601)) (node (lf 14832803989) (lf 8855401020266358947884) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 107213926793240) (lf 9002947965552190685254) (lf 24740957921293)) (node (lf 62125695639569) (lf 1116988373152940056) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103322218715) (lf 1008908577555415098) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 9003074032256896827400) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 138550948757660) (lf 9297942725255005323292) (lf 138550948757660) (lf 138550948757660)) (node (lf 1099008067021611204) (lf 9298167939321234718810) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522833) (lf 8707628896098669903892) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 121506572230805) (lf 121506572230805)) (node (lf 130855844004038) (lf 117659019165736) (lf 130855844004038) (lf 130855844004038)) (node (lf 13429734148749317144620) (lf 111057050353712) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 990883183661023270) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 1098993765584617520) (lf 9597689991)) (node (lf 129204361732267) (lf 136349106503696) (lf 129204361732267) (lf 129204361732267)) (node (lf 16577650839) (lf 8855256906177794457646) (lf 16577650839) (lf 16577650839)) (node (lf 1135043461982863588) (lf 765686706665242632) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 774704907479523466) (lf 131952334995480) (lf 8560280156475442823248) (lf 774704907479523466)) (node (lf 417813) (lf 136347495497752) (lf 417813) (lf 417813)) (node (lf 1843297) (lf 14227767368) (lf 1843297) (lf 1843297)) (node (lf 16980599005) (lf 9002758782482003574796) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771907383428) (lf 963877534855512118) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940559313576148996) (lf 1134992876326420508) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 990866691188293640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 8117369114535909539860) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 6715317483540607893520) (lf 188431) (lf 188431)) (node (lf 15101206673) (lf 9298239969427482083368) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 8560199068592405823526) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 9002956961756329164850) (lf 40133852274697)) (node (lf 7315267629) (lf 85766739034136) (lf 7315267629) (lf 7315267629)) (node (lf 104576584825608357357961242) (lf 123156980039726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1098953083654111240) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854093) (lf 1080953531236483100) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 1135039055815114776) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 1135030259721961544) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 8707664920497642422284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143619751945) (lf 123156241842248) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504384708614) (lf 9298239962830412316700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 765693306889125908) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375401) (lf 8560181044298291658772) (lf 3375401) (lf 3375401))) (node (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 133605361361107) (lf 8043600165833586163756) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722499121) (lf 1062960569982378058) (lf 62129722499121) (lf 62129722499121)) (node (lf 3424599) (lf 9002812842170206535722) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 8560181056392919564330) (lf 155653)) (node (lf 1315106069726691332) (lf 6862963493724590800912) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 8043744303020015894674) (lf 102266124582956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184944) (lf 990907373118521426) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 9003056040948131495986) (lf 79791760605869319544422404)) (node (lf 130303739125901) (lf 1080949679992307736) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733373595) (lf 9298167915131978907694) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 7305793433487435923464) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44531361882121) (lf 92369916067880) (lf 44531361882121) (lf 44531361882121)) (node (lf 2039977) (lf 756690504137375772) (lf 2039977) (lf 2039977)) (node (lf 1925351) (lf 119860995244116) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8707745985290935238668) (lf 8658067577) (lf 8658067577))) (node (node (lf 1261025489527685128) (lf 138549404860488) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 57729259987013) (lf 774711499716657192) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461608) (lf 909808494965243924) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 8117477200926966628372) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3228003) (lf 1062947375842476080) (lf 1597579)) (node (lf 8486322021408760414342) (lf 6863008529720864587792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832804051) (lf 123156845821996) (lf 14832804051) (lf 14832804051)) (node (lf 7852679219) (lf 7748263089678137262088) (lf 7852679219) (lf 7852679219))) (node (node (lf 80396297311661228071944203) (lf 981891930814890000) (lf 8707854102468317904964) (lf 80396297311661228071944203)) (node (lf 130853629149326) (lf 954857684640038936) (lf 130853629149326) (lf 130853629149326)) (node (lf 51133398294557) (lf 138550679928886) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 7748569334452799012872) (lf 8389615707) (lf 8389615707))) (node (node (lf 114358941237388) (lf 878304193461829676) (lf 114358941237388) (lf 114358941237388)) (node (lf 138001260044443) (lf 9297933718055750565916) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 138553498501216) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 6567788569145960087572) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173196812426) (lf 100066832859176) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 8707908119275567382548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 1044946171204288560) (lf 10000343173)) (node (lf 128104447402121) (lf 9664266256) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206549) (lf 9150593961442522431532) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389599349) (lf 8707529810309797806088) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997285959254020) (lf 10939334680) (lf 8707908146763358076998) (lf 9887652997285959254020)) (node (lf 11216124826914660876304) (lf 1135007169977434136) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 139103322218709) (lf 131953878499386) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 7305577262904345001996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 107214061240366) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 8855256896282189807644) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 9298276037806919712880) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 909808493555744788) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 819734300642705424) (lf 121506572181645) (lf 121506572181645)) (node (lf 1712209) (lf 138549740404776) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 129749620351024) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 1099005860212703280) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 8265123208911926280208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16711950551) (lf 8855274920576303972398) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 138551552344088) (lf 9003002015344788996178) (lf 9731956875)) (node (lf 1499191) (lf 15033171992) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450596896) (lf 16643981384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1139548161054703836) (lf 8560054939110678544396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 116558702747780) (lf 107214866546746) (lf 116558702747780) (lf 116558702747780)) (node (lf 116561454579844) (lf 131951865233436) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129453998121) (lf 76972189679628) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 7453367392674450538516) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 8855139796094808195088) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 7822203208151649861676) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 909835982755938374) (lf 16175194287) (lf 16175194287)) (node (lf 3260753) (lf 9003056034351061729318) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293533) (lf 8560199070791429079082) (lf 9518817189505810874372)) (node (lf 10847144907794660253702) (lf 8264916043329066860560) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1744981) (lf 8264979109117012951084) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 1044956066809110620) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 7748524331441874059332) (lf 756683911430455428)) (node (lf 26941189349415) (lf 783718697226534936) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855771) (lf 102266795671606) (lf 138003407855771) (lf 138003407855771)) (node (lf 1693423836756623464) (lf 8117450172732132589576) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 82208726765350394861289480) (lf 963877533915988008) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11585104751532957909034) (lf 8855193845887406506012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990891) (lf 138552693194836) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 9002902897670079692812) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 14362894422) (lf 6107144219) (lf 6107144219)) (node (lf 57729259986953) (lf 8264916056523206393896) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 7748569341049868779540) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3506535) (lf 936856480001851440) (lf 1089541)) (node (lf 2751782921) (lf 7896026197850478526480) (lf 2751782921) (lf 2751782921)) (node (lf 121510330785989) (lf 7896161321232462676012) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 9002641686692668473352) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 9003074065242245660740) (lf 13624254603)) (node (lf 62125695688749) (lf 1135001672419213336) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057693) (lf 8855446061760190873654) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8117513223126915891208) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 11544059948) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 95667980976156) (lf 2072763) (lf 2072763)) (node (lf 827461) (lf 8265123246295321624660) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 1080987066810892384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16040730823) (lf 954855485617012776) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023324234301610) (lf 990885382885965866) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 7231889380094826070054) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 990906273405468720) (lf 13221666949)) (node (lf 32438747504683) (lf 1116971880478736400) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248672278) (lf 9298276000423524368428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 7231871349203642138632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293049483) (lf 116559171977240) (lf 9002956974950468698186) (lf 95118293049483)) (node (lf 3959840787) (lf 1116994970222805016) (lf 3959840787) (lf 3959840787)) (node (lf 1008927827197329564) (lf 8855401027962940342330) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020088513050675347548) (lf 8117234002149041668108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946361877) (lf 963877534318641198) (lf 1946361877) (lf 1946361877)) (node (lf 1614019) (lf 8264979100320919928860) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 747672311309844488) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 1044916484390125588) (lf 3490073) (lf 3490073))) (node (node (lf 270363) (lf 954842291477086224) (lf 270363) (lf 270363)) (node (lf 62128917192721) (lf 8265105207707556298792) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 891810589130145842) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424585) (lf 8560172046994641551398) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 8560172053591711318066) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 9298239956233342550032) (lf 3288703019) (lf 3288703019)) (node (lf 136354475983060) (lf 954858784151896110) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130803) (lf 891787497708060680) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 8707908158857985982556) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 1117009263874179096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 876645) (lf 1117009263874179144) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 882782497342357516) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1080966176089964602) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9150539909450900865052) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 936825694683004940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861))) (node (node (lf 2214830105) (lf 6420223621556246741008) (lf 2214830105) (lf 2214830105)) (node (lf 102157552558725185994768402) (lf 9150368781461153497132) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 1044943972181205062) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 891806189405732906) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 8560280135584721895466) (lf 1335429)) (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158341) (lf 963864884029227052) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057856721) (lf 1099005860212703327) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 92368641532038) (lf 878297594512916496) (lf 9002902928456405270596) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 11274616856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1126020867820241050) (lf 1080963973643829302) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16712130793) (lf 7674737322161552801800) (lf 16712130793) (lf 16712130793))) (node (node (lf 82209907429036952849072136) (lf 1080956280485314600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550824091) (lf 6715389547731715719196) (lf 12550824091) (lf 12550824091)) (node (lf 1990819) (lf 136353804124246) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9002947933666353479692) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 57729796874249) (lf 6715398561528040243240) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 891803992060379174) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 9002947938064399990804) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1062957271447273520) (lf 4630585349)) (node (lf 57727112241161) (lf 9297978747454954586128) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470319253) (lf 9150539918246993887276) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315731) (lf 6567707497755597504520) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 92369915805720) (lf 7748569368537659473990) (lf 13624369291)) (node (lf 26941055115281) (lf 11677319192) (lf 26941055115281) (lf 26941055115281)) (node (lf 105181121531399715726983196) (lf 9298239977124063477814) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846315707) (lf 9003001974662858768392) (lf 16846315707) (lf 16846315707))) (node (node (lf 82814444134824463330082835) (lf 963877534184423468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417373) (lf 8264925057125391384604) (lf 1417373) (lf 1417373)) (node (lf 16443613413) (lf 8265123247394833252438) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 1135030262339436640) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13624729743) (lf 1116985074618269736) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930605) (lf 97862910623792) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 882796790993518630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 990907372917112880) (lf 4764803079)) (node (lf 10994736881380184383498) (lf 119856431841296) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14430134423) (lf 7822239238048180518958) (lf 14430134423) (lf 14430134423)) (node (lf 136905641205973) (lf 8560036922513145774088) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6346382602072256233604) (lf 119859854393368) (lf 9003074068540780544074) (lf 6346382602072256233604)) (node (lf 1089971177395601554) (lf 119852807815192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794719) (lf 9150666026733141884986) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 747674507178983436) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980732527781374738436) (lf 12215148598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 1008892084880998428) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 909801897895477256) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 7305712375291212873748) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 6198808649475800924176) (lf 221207) (lf 221207)) (node (lf 1513271053890756624) (lf 8855446054063609479208) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1135037413930598572) (lf 891820484734795844) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195211) (lf 8560181054193896308774) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133315338247) (lf 3473789) (lf 9002920932959310135346) (lf 40133315338247)) (node (lf 7315234859) (lf 783712100156669976) (lf 7315234859) (lf 7315234859)) (node (lf 1794139) (lf 1116988373153153070) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 990866690986606600) (lf 16577880279) (lf 16577880279))) (node (node (lf 1433743) (lf 13087506460) (lf 1433743) (lf 1433743)) (node (lf 12282290327) (lf 1117015860944044056) (lf 12282290327) (lf 12282290327)) (node (lf 942183) (lf 1008926169741606984) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1044912086343614476) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 116561319460936) (lf 14429642887) (lf 14429642887)) (node (lf 12027664485213765386246) (lf 9150593952646429409308) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803303) (lf 1062926485121916940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 6509830169) (lf 7822176171160722800656) (lf 6509830169) (lf 6509830169)) (node (lf 120410953392339) (lf 100067101294636) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 945866978798223434) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 1062942977795948586) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 882803388063301680) (lf 1335431)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 1135001672419442732) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124957392) (lf 630578717843881992) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2885787659) (lf 107212047974416) (lf 8117513256112264724548) (lf 2885787659)) (node (lf 131403384971407) (lf 783720896249823256) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332555817045) (lf 117659958689846) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114409) (lf 9002902895471056437256) (lf 16712114409) (lf 16712114409))) (node (node (lf 114908697059465) (lf 878297596391964716) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845856923) (lf 7822194192156302082076) (lf 16845856923) (lf 16845856923)) (node (lf 7852597349) (lf 136354072559706) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 1486246156182241290) (lf 8855220874082240544808) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16846266603) (lf 1044926379995160614) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 9002956945263654748180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3260781) (lf 1044943972181000240) (lf 172037)) (node (lf 57727649128457) (lf 8264979093723850162192) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416773) (lf 9150548925446248644652) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 7674512142180183867400) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 107214061027352) (lf 8117513257211776352326) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 1135002771930857496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709890977949) (lf 1080966172667084858) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 6272559594774731063308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 1080958479508570156) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 6863008536317934354460) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 9150666044325327929434) (lf 1892455) (lf 1892455)) (node (lf 3358995) (lf 9002776801278559600660) (lf 3358995) (lf 3358995))) (node (node (lf 10537361549) (lf 702640708586242064) (lf 10537361549) (lf 10537361549)) (node (lf 114362766901390) (lf 119858042454056) (lf 114362766901390) (lf 114362766901390)) (node (lf 13429788193594314407980) (lf 114355585286192) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 1044926379994775590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 1044956066809086000) (lf 10134560903)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164807) (lf 9150404811357684154414) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863572) (lf 7231889363602151653384) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 774704907278172292) (lf 131954482479128) (lf 9003002014245277368400) (lf 774704907278172292)) (node (lf 958515) (lf 138546787188760) (lf 958515) (lf 958515)) (node (lf 12987084341976450695248) (lf 14362001480) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664527069) (lf 765688905688498188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 954848892909928580) (lf 1008913531129298998) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115941660810297348) (lf 116558702215196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1044909887320743944) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 8560090972305744085012) (lf 3440927) (lf 3440927))) (node (node (lf 516119) (lf 6862891436130552741904) (lf 516119) (lf 516119)) (node (lf 16174948497) (lf 9298275998224501112872) (lf 16174948497) (lf 16174948497)) (node (lf 7449960495) (lf 990899676537126980) (lf 7449960495) (lf 7449960495)) (node (lf 3342667) (lf 9002920926362240368678) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 8560280139982768406578) (lf 40134926016521)) (node (lf 59926672416781) (lf 10469212184) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510733439179) (lf 131953073193006) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 7231925392399170682888) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898509) (lf 774711505823563816) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 1135043453861691416) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 1117024657037197384) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 9002812825677532119052) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 123158389325896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15503909063) (lf 9298275991627431346204) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 81370236190740) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506473) (lf 8707754996888236507156) (lf 3506473) (lf 3506473))) (node (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 120410819158163) (lf 8264961094718503436332) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926084153393) (lf 945870277333106768) (lf 70926084153393) (lf 70926084153393)) (node (lf 3490135) (lf 7305793452179133595690) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3195229) (lf 8707755008982864412714) (lf 90119)) (node (lf 1368103) (lf 774698305577123856) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 7822257251347178405932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 1044950569250971730) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 79791760605869320014209028) (lf 89619861536784) (lf 9003074055346641010738) (lf 79791760605869320014209028)) (node (lf 15906218125) (lf 1116978477548142616) (lf 15906218125) (lf 15906218125)) (node (lf 138003542139035) (lf 9150666020136072118318) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515496) (lf 7453367386077380771848) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44532435656717) (lf 107213658587176) (lf 44532435656717) (lf 44532435656717)) (node (lf 16644489384) (lf 92369446043676) (lf 16644489384) (lf 16644489384)) (node (lf 1990887) (lf 123159530176596) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 9002893890470824935436) (lf 8658067569) (lf 8658067569))) (node (node (lf 1261025489527668744) (lf 138551552344136) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 40136939708425) (lf 94569274638376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 936830092729516052) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326251) (lf 8560199058696801173524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3309923) (lf 1098976173398310960) (lf 1335443)) (node (lf 8486322024707295297670) (lf 819734301850910736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916741) (lf 131952938975276) (lf 14295916741) (lf 14295916741)) (node (lf 7718199347) (lf 8117197971152999383048) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9003002007648207601732) (lf 9597722763)) (node (lf 130853629116558) (lf 1008900880973791256) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718605853) (lf 8855392018564662329398) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 8117504215927661133832) (lf 8389615675) (lf 8389615675))) (node (node (lf 114358941237384) (lf 94568939323436) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126002723126591642) (lf 6715398554930970476572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 893029) (lf 136355548954736) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 7231871355800711905300) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1008926176385433690) (lf 1286173) (lf 1286173)) (node (lf 14027415751) (lf 837761894499958824) (lf 14027415751) (lf 14027415751)) (node (lf 16846250187) (lf 909820589593149482) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 9003056024455457079316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 1062960569982206000) (lf 13221568645)) (node (lf 15637749897) (lf 981863889644355600) (lf 15637749897) (lf 15637749897)) (node (lf 134704470204565) (lf 9298167914032467279916) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131093) (lf 9002677715489687502856) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887652997286160605188) (lf 13086818328) (lf 9003056051943247773766) (lf 9887652997286160605188)) (node (lf 1466419) (lf 102259413696536) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 136351925076026) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025499227619436) (lf 7453151215494289850380) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 9297978754052024352796) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 630578720997998600) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408153) (lf 936830091722620948) (lf 3408153) (lf 3408153))) (node (node (lf 14832345237) (lf 837748699420622864) (lf 14832345237) (lf 14832345237)) (node (lf 62128917192777) (lf 8855392010868080934952) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 129749620613168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293511) (lf 7453367402570055188518) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 1099008059235991600) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 9150593946049359642640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16711950549) (lf 9150422825756193669166) (lf 16711950549) (lf 16711950549)) (node (lf 8121147479) (lf 9002776794681489833992) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 878294296783290396) (lf 8707908153360427843666) (lf 9731956871)) (node (lf 11437260579116744491030) (lf 16107044888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305041) (lf 16912449608) (lf 15101305041) (lf 15101305041)) (node (lf 1056891) (lf 8707628891700623392780) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 125357547602052) (lf 136349911810076) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500509225) (lf 882782499154460684) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 63228026216531) (lf 7895990184446622285868) (lf 63228026216531) (lf 63228026216531)) (node (lf 1958123) (lf 936857580520210502) (lf 1958123) (lf 1958123)) (node (lf 3293521) (lf 9003074048749571244070) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 9002920928561263624234) (lf 1106053)) (node (lf 10847144912192706764806) (lf 8855211853688846254096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132995625029) (lf 8855274919476792344620) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 1062970465587028060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174032212100) (lf 756694357259911184) (lf 8117459212916736180292) (lf 79174032212100)) (node (lf 61026184060971) (lf 819747494782369816) (lf 61026184060971) (lf 61026184060971)) (node (lf 138003407790235) (lf 8855274924974350483510) (lf 138003407790235) (lf 138003407790235)) (node (lf 1693423836756607080) (lf 8560172030501967134728) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 82209907356971112272592904) (lf 981891932425502760) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11585104751532957909018) (lf 9150341751067296202780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925315) (lf 119861129461846) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 9002920912068589207564) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 57729796874309) (lf 8855211866882985787432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1062930883168428052) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 8117504222524730900500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3178857) (lf 945863679390810160) (lf 872488965)) (node (lf 7046766631) (lf 8264961079325340647440) (lf 7046766631) (lf 7046766631)) (node (lf 134705007206611) (lf 8043735273822407524396) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 8560199086184591867974) (lf 11476787339)) (node (lf 26941189333009) (lf 819750793317302296) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718556701) (lf 9150593966940080570422) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 8560235080896750436360) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 13087637548) (lf 5570224147) (lf 5570224147)) (node (lf 12550774941) (lf 7822203199355556839452) (lf 12550774941) (lf 12550774941)) (node (lf 15906709733) (lf 8855419056655101018196) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 765693303735009300) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 1080987068958376032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14027382927) (lf 963862685005971496) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 1044928579018416170) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882786900221427845) (lf 3506545) (lf 1044949469739221040) (lf 882786900221427845)) (node (lf 10994520702001000833034) (lf 1134986279256653840) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12618104422856248573974) (lf 6863008546213539004462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641320661) (lf 7453232278088559411208) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321394720901) (lf 116561319460888) (lf 9003002010946742485066) (lf 86321394720901)) (node (lf 133603213631667) (lf 1135009369000722456) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520860) (lf 8855446063959214129210) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025498824900700) (lf 8559955859918876213260) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 8855274910680699322396) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 74773166424072) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 1062930883168043028) (lf 3522841) (lf 3522841))) (node (node (lf 270359) (lf 1080943082922508304) (lf 270359) (lf 270359)) (node (lf 1513271053890756680) (lf 8855401018067335692328) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007368016167084) (lf 936846585403932722) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457353) (lf 8707745999584586399782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 3391869) (lf 9002893911361545863218) (lf 1122313)) (node (lf 26941055131661) (lf 9298275985030361579536) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644751572) (lf 981880382318772270) (lf 16644751572) (lf 16644751572)) (node (lf 16712130791) (lf 909801896485978120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171595) (lf 89620667236380) (lf 9003056064037875679324) (lf 1171595)) (node (lf 12282388647) (lf 1008926169741606936) (lf 12282388647) (lf 12282388647)) (node (lf 942181) (lf 1135023662652096584) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 891789696731316236) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 56630687899719) (lf 8855401011470265925660) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751456828358694338600) (lf 945832893937762316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 8707745989688981749780) (lf 3326245) (lf 3326245))) (node (node (lf 2214830097) (lf 6715371526736136437776) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 9297942734051098345516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958063) (lf 1062958370959122502) (lf 1958063) (lf 1958063)) (node (lf 3227987) (lf 936842186350526506) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 8707908131370195288106) (lf 1597573)) (node (lf 100616656707719) (lf 6862972500923845558288) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734814781461) (lf 1008900880974020652) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1099008059235991647) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 92368641532036) (lf 819744752043212816) (lf 8560199085085080240196) (lf 92368641532036)) (node (lf 91277957943850287122137102) (lf 1008898681950502936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126020867820175514) (lf 1116992771199664182) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16712130793) (lf 7748524298456525225992) (lf 16712130793) (lf 16712130793))) (node (node (lf 82209907429036952849055752) (lf 1080971124227833896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845856947) (lf 6862963500321660567580) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 138552827412566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 12101532530700077023240) (lf 783718698971414568) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8255266859) (lf 936839988334166054) (lf 8255266859) (lf 8255266859)) (node (lf 3506485) (lf 8117513229723985657876) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1098986069003108400) (lf 1409392645)) (node (lf 3288670217) (lf 837748700360425488) (lf 3288670217) (lf 3288670217)) (node (lf 14832804037) (lf 9298113870836938735660) (lf 14832804037) (lf 14832804037)) (node (lf 16846315699) (lf 7231790284410349322248) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 107213658325016) (lf 8117504250012521594950) (lf 13624500363)) (node (lf 62125695672361) (lf 1008901980485435416) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839492372788973043740) (lf 9298276005921082507318) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250203) (lf 8707908112678497615880) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 981891932693938220) (lf 10134659219) (lf 10134659219)) (node (lf 2072749) (lf 8855220867485170778140) (lf 2072749) (lf 2072749)) (node (lf 15906676933) (lf 9150666042126304673878) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 8117333085738890510356) (lf 3440913) (lf 3440913))) (node (node (lf 86322065875085) (lf 1117024659922944112) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040681615) (lf 1134999473396187176) (lf 16040681615) (lf 16040681615)) (node (lf 13429788193594314408036) (lf 107758515421232) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 891803990382477350) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 3342709) (lf 1044950569250865200) (lf 2617368583)) (node (lf 102816082665643) (lf 123154966773776) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577650887) (lf 7896026214343152943150) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461525) (lf 8707610875103090622472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 702640716170477700) (lf 123156241842200) (lf 8560235120479169036368) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 123151745351704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 9298239979323086733370) (lf 778331) (lf 778331)) (node (lf 139105067180253) (lf 8560036924712169029644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953940565910847266882) (lf 1080949679992668188) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781927) (lf 936823495659749384) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 7674647256766074994708) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 6346382602065745772560) (lf 221199) (lf 221199)) (node (lf 12396716473473078722576) (lf 9298167911833444024360) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135039063399366828) (lf 909834883244310596) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3244363) (lf 8707755006783841157158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852209159) (lf 3506557) (lf 8117504239017405317170) (lf 40133852209159)) (node (lf 59926403964941) (lf 819740897712504856) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 116559910174766) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 1044909887320358920) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 954870333855924252) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 1135030259721961496) (lf 16577388711) (lf 16577388711)) (node (lf 942187) (lf 1080987063388209224) (lf 942187) (lf 942187)) (node (lf 974943) (lf 1062926485121531916) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 117660831105096) (lf 14429905047) (lf 14429905047)) (node (lf 12027736542807803314182) (lf 9298167905236374257692) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404841) (lf 1098955282677751820) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 7748524305053594992660) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 7895963147455695224848) (lf 6509830161) (lf 6509830161)) (node (lf 133605092925651) (lf 7822239236948668891180) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695729) (lf 990902975072010314) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490133) (lf 1098971775351783466) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 936846584397054000) (lf 1597575)) (node (lf 6715398561535624495238) (lf 8855220860888101011472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045589) (lf 116559775957036) (lf 64327672045589) (lf 64327672045589)) (node (lf 132506990739664) (lf 6567671468958578475016) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5033271307) (lf 13087408144) (lf 8560235113882099269700) (lf 5033271307)) (node (lf 131403384938639) (lf 819749693805658136) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 123157516910646) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040053) (lf 8560199052099731406856) (lf 2040053) (lf 2040053))) (node (node (lf 114908697043081) (lf 819749701120606252) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816351084699) (lf 8264916049926136627228) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 138553095848026) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 9003056020057410568204) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 963886881576763476) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 9150368779262130241576) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 1062940778773078054) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 8560280123490093989908) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 1062958370958917680) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 8855274904083629555728) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14295802005) (lf 8265123224305089069100) (lf 14295802005) (lf 14295802005)) (node (lf 8121131123) (lf 7748299118475156291592) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887580933094851559428) (lf 100066497314840) (lf 8560235114981610897478) (lf 9887580933094851559428)) (node (lf 11216124826914795126824) (lf 100060390408216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103053766869) (lf 1116994970222919738) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 666609713886167052) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1116987276527599660) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 819740898920677404) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 9150666047623862812768) (lf 7047274567) (lf 7047274567)) (node (lf 3424531) (lf 801722100888240148) (lf 3424531) (lf 3424531))) (node (node (lf 121506572230797) (lf 756683904919994384) (lf 121506572230797) (lf 121506572230797)) (node (lf 130855844003982) (lf 123156577386536) (lf 130855844003982) (lf 130855844003982)) (node (lf 13429788191944845590572) (lf 115455096930352) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 1062940778772693030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1062970465587003440) (lf 11208302727)) (node (lf 129205167055019) (lf 9150539902853831098384) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108003719927611542) (lf 9297978763947629002798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117027414004498644) (lf 7305676339897124077576) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 774704907479523460) (lf 136350381572120) (lf 9003056057440805912656) (lf 774704907479523460)) (node (lf 7852154901) (lf 14227767320) (lf 7852154901) (lf 7852154901)) (node (lf 12986944728738600452128) (lf 14630469704) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980549869) (lf 7231889365801174908940) (lf 16980549869) (lf 16980549869))) (node (node (lf 116558702747794) (lf 1080963977066709046) (lf 116558702747794) (lf 116558702747794)) (node (lf 11953940565910645915652) (lf 117658213859356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 1062924286098661384) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473695) (lf 8707664924895688933396) (lf 3473695) (lf 3473695))) (node (node (lf 778263) (lf 702640711539064848) (lf 778263) (lf 778263)) (node (lf 132506252353681) (lf 6715398563727063498796) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 1044942872669577284) (lf 16175194347) (lf 16175194347)) (node (lf 3178833) (lf 8117513239619590307878) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 8707854092572713254962) (lf 40134926082057)) (node (lf 7315234829) (lf 963856087935844376) (lf 7315234829) (lf 7315234829)) (node (lf 138003542139091) (lf 136351119769646) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 7305712368694143107080) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175854089) (lf 878296496611885096) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499305) (lf 6346436651858344083484) (lf 1499305) (lf 1499305)) (node (lf 1990885) (lf 1135039055815114824) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 7305793435686459179020) (lf 2056431) (lf 2056431))) (node (node (lf 10330320810210796666888) (lf 131952334995528) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14430036103) (lf 6420241649148895789096) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803241) (lf 801722103908155412) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 9002902902068126203924) (lf 3162411) (lf 3162411))) (node (node (lf 368681) (lf 9297915697060171284496) (lf 368681) (lf 368681)) (node (lf 133605361377491) (lf 8855256905078282829868) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129454063665) (lf 990906273606893648) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359067) (lf 8560172049193664806954) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p41767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2a187c33d061d0c4619e8310889b1364226444f89b2113a1cdc34907350e7e1a4839e87330d241cc43f186960fc292cc4d509c1137626a84dc89bf135426f436b869a0daa1b4c34d06d148060fc9200a1f30d3487c520783f6481a902c353240946be2ac91aea39307dc8e451e18b3247828dac639236946761a8919ca2a30d148a8514d83fa45328c9c33d2325461e1a3918686cf0d341b352578096446288ec5332239444e2619112a24b0134892426183f60982132c1fb04c9098e0fd8262a4ab0d4487c4365869a0d921b1c34d06c544260fe910888070d4c201422583f20892110c1f90441089e0fc822684cf07ec1335107815e441a168c1fd05a10b560fe82d488170d4c205440586a6101210fc1f9043d0e061a7838085b307f416c42d383fa0b4a16bc1fd05ad09a60fd8268874b0d441d2440986a61022881c351220547ce0fd91f2a31707f48c5525380961f6a2e0c1f90b81111e0268446a4a314c432d524f8bca1872926c12700c6088a925c0b9024149260c09247902e1d264308748821b07bc05d810d03ae06b2922c21f044a154c1525243827a058a920c5e5054948fe15080f101d2023291ec03f06b948ee220865ca47314c42c192378a0e196a3fec81d0ff91e76430879ca46b018c0f552338bca1862918c43b02bd0dae29b836aa45f170c2e38516a45b1c0c14f81eaa45703c4076802a86bb0d141ae52298a12007c111440786a6101a913c0e9227548960c581aea447106484e52218842106484f521f81ca07aa90ec52f0b0d486e38684ab241e48660f89217903e06bc3acc7b10eb111ee0c886a907ca11ea272c4d509c90da60238368a42b153c2c352138bc2177c28b5211902e217e430885ea41f13540f884ab09c148367d190a7082e4392905c6fd0dc9101e31c8406a41340dc7a8841720b5101e0a38406a40f0d442d585168f0f1ebc3c35205827a1022901d1ff2403017c11251ff8aae154c38151fd86a604f420351fb86a6101a8fcc8330e4f204439351f7808a024a8fac1f90a9e08828f9c5ab016e099a8f8c7050c8a1b228f7c0d3024947b62f685e90a2d0d661a28358a3d7027412a51e9948a2d4c05d8c12a3cf0e4c28f835ca3cb346c694849f1a41478e01d91dea3c3028c12a51df8a4a0d7a3ddc8110f75477634f844102be0ce432e51db8a6a1b7c32d51d98dc210e432e47438f5e1d0a8ebcead1d6a105474651d58a0a141c35e51d389fa13fc35e510d8ab244328e8c153035d473e1ed91cd81d60efa8e5c0e90249472626a870f079a138a8e3c3450a4a0d6a8e2c10514ad470e3bf8764a383469438151bf8146094a8decc250b6a34928ddc0eb024546e62958527215946de1168fb4a36b051c20542eb867e0baa8d9c7250f6946c601a835aa35f0bbc88651ad8bae00ac0c981ea8f1321f43c451ab845a3c8a8d4c815234f21c43a951a58d5a1aac28b51a38942308a7dcc0e9024d037e7dc822d1ce1036e06d801101bd088e0fc8222a21b07e488651a18a621a742c1519f81d6049a893c0f5224d467605683a4a3371acc1fd8494a33314bc2cf85d09037207440d519780924656894802aa3271aa40c8830ea3231ae48c7c5df0e05463635d870286cf01341b3518b8c72051c16a518981d204828c3c54500b20de28c2c22d230708148c0c08322ff1d9c392c86b0e4945f62f2861aa2f7047c06b51798d621c0a1e9c39507a545de10291758b7a45ce41d8768a2e31fe443e874487a704142fa83d2a2df08ec102516d8d8616fa8b5c02f020a03028b4c7130f65459e37185d2a2cb08e41368204a2c7164c2dd5161863207aa8afc771106d45761ad85bf22b71edc41dc859107545660d3815c8fa71f4c43487b2a2af1f4c4348764a2ab00ec13991538a5a08128a8c529007e10841af514f8c1e1c0a8a6c6370d760b5a8a5c7d310d21cb28a4c1ab018d451e0b58667228b06148a1c68d22831d3440e8864a27f11040af513d8bc6186a89dc5e5054d44e619f81690cd20bb434691378f3221f442d41658d5e12520afc1650026057a89ac27b04f238aa04bc0ab01a9025604b800f012944ce2c091318d2a1c0a2e0c54f04860bd403382248b7b170427685bca25f44a40ad512d8b2616fa895c4f30ad944a609c813703d5449e2f783be908b17bc1e1477980d200aa390c7210ef11dde3bb87c790221f1a3f8c6fb0c1621ec43e88448f7f21a43e947138e261efa223c34d088d1dfe434877e8e331c643f848318a7e0dda38bc71710611f0638b87c0a24b0d3421f8364a24716fc890c7d310d220da3b9c86b0ee5111e29c84468fb70d342998366888f111c1b4471d8e3a1f6a88fc77310d61e0288ec43f22370d341b4477190d21dc288cc34d06cd1e0e42c8782a22f1a34325511590321ce642687388baf05c40ba802a8ba7175c27e85d282e705cc0b7802aa2271abc888c1990929443e30d852f0c3944360358224a2171e9443e886ca21304ec16a46638112022c015410d8176043212cc2590549197633184ff0cb93fd67738edd04fe3fd2773c27b04f209b4773510783f20a64130510584fe09ec77c5103832a06641d242cf83f2141c1678226a20326441f2898ca107440481285ff210544062fd85f5204543fe67083cd148943f603190fb80ce07aa87cc04b06d543de0248162a1eb00cc01e80391c31) (q (ReplayFast.packedGroup 6 0x21fc69353418a6a196a99fc053041d4cf614185d2a5f717bc97d533b8506499a99cc07b030921fe195887ea66f16a4133487f8d7e331c43f849b066a174c61482b90b6a4cdc65182c9204a0b440098021032604ec06c81caa66f30a417f81ff178521fe35f887f1a460cd42e98c29057216d482f84c70cba342c324906690ff21fc19a8c289103220452d5335835e07540be5325829a07b40d748819a4e1afc992832901b6174c44082b918514cce35286ca91032d9c4408c28a6630acc304532d81b6174c77b5325a64a4cb45b3532f8e9a1e82996c1ef15d2328c663814d02d20b24353818b03020c3c995c7a70e8d4a4694881b4a6530534993c2c923cf1a9c0c5830f23ce06ba992cd2705fe2d9c5e182bb03de2ba4663814d00f21a9c0c58187012a1d1471987a5227e0c3c991c2dd1cf54c8669184ad16cd4c7e3848752a63b0b5c8a6863909294c6e022808ea63346dc04753178326055c0e551938592464a98ac2c9061d4c4e25481f526194c260b69308a62304ec168530f85760ae45c8530da4b24c2e8ef86c8a613136419e866b05924c1e17593058f461bea981c40b08914a2e384928aa6030a9c109821b060d4bfe91582a6a5fb0d4c1a88492a5f703d415352f983b60452956c66b05d506a61e492ac821f1ce40d4810ea5ef006c0ad52f58c92054c7d1526ba4d606b2953d2a702f9463e0b6866b231d4bce0ce81eaa5e3079c1df51e78eae1eaa43cc18b0d4e21e40d851c98e921cfa43fc5b505720f3438491c923ce2064378887ea5df1d6436452ed809203523a9c4ad0ea54bae0f384968ec71c5c3b152e985a60b440a1919aa4cf03d493352e78e6a1ef2972c56f25c71c5c3da52e1808a46dc01552dfa3be496296ec1e7024d4b6e0238364a5b301a422c855507014b5e2e5861a8ff71fec40b52d58326065433152d3819e46b2968c06f03094b3e0c9819500554b360b481848eb71ce43ad525d8aca01f492e52cba54e0452923c4e5248e061a964c5bf0e6a2102963c6750e054b163198702a5871c5c3b352c18076031295fc061011d4af62d48268a57712b438484e2a573062c3538310a56f168413152b38bca03a430e92b3024d3b8e13c8ee2a56b1f3c40c52b3848a44ea958c4e90392472a957c07b02294ab60fb807b255713949238184a3cf1c3c8f391c8a553012c1b245e985420a9c2f48266a54f1d2439b52a58ede1ef2951d11509c94a8604580d102514a7e35d8498a53b172428b529b81a2032c01552998932125c1fa84d2a52f3b8c1368ef0a52b012406b529384ae0a92948c7550e92060243cc6cb0eb31d6443c528f82ce07aa946c05f04453eae13a8faaa517479c27152898a9e088a943c53706c5132626484e8a50b066424b52838ab20e02940d1730b7d49fe0d186bb092d49f60a781ae8c1b0c4412582a48c0f18343758606a4f703a41525279a35206c293bc0e9248149d62988586a4e7010c938c0ad01b949be3578496a4db06bc935d1a70e8d49a640d884ea30b461408a52678bde0a92932c4610701498e2a79200a4c315342c3525f8a660d8a92ec115230a182a922c7190f71480e92c91e78d96477e41688148ebf1e1c3af51bf8e7a204a8dbc05b00ba07aa8d8c52f0b05463e0f18826a30b1cec428516d8bc60f028b2c5e30c2d45762f1861ca2931c24442c4ad24b1220e20a8f40910316d405d8ef690ff210c30447ad8f5a207a43ec7a5061d21ee0a3863905ad21c61e280b9025121be1a2915c90d707e4922486983f2480a430c0332309216611b91b689c31c342704855806e4522426c52322d911ee26b847a909700d48f346ad8d5a463a418c34523bd20761a291b0902316648df4803868e20c23d8c52122c90a561a0829489c713542714373868e0dca1bcc34706f10bb619f82ec852f0d0414b439d86920e72174c33f05d10b9e19f82e6861b0cf4186435b868a0d6a1abc34506ad0d7e1a2835e87df0d2c1f74375868e0dd21bbc34706ed0dee1a3837a87d70d2c1f543f386960fca1f6c34b07d91d063d887408f5b1ec43d647a38f621e8a3a7c7b10e9d1cee3d8873a83c720740f14135903a04d23fbc81d0fed1d5e40e87568fa3207440147af903a1f423a6c81d0e9900363d7800c8edf1ebc3b747358f5e1cd2394c7af0e511c6e408871a901b204440647e790221f9a399c8110e651fce40887f29087213442547cf909a1f3a2a3c8610a8d1cae430872a8f2b21843ca47fb90c21fea3e6c8610f9920b6438886e8f4f21c43d3479390e21e4a411c87d10451cf643e873c8e3f21f438f47ff90fa1ffa3fcc87d0ff11e9643e87a48f3321f43cc482b90862152405c8431015202642c88088fc721643f147d790b21f5a3c7c8590f1d1cc642c87308fc321ac3f0478d90d61e323b0c8690ec11c4643487108fd721a43f546fb910a1bea414c87f0df5209e44186fa904b220437d482390f61bea2a3c82b0a8d2086416854689f3209427c4763904613e23b0c82109f11d7e41484f88ebb209c27c41e38ec2078a3adc75f03c51d063b181e28e7f1d740f1473d8eb6078a09ac74102691cae39f81348e3f1cf409a40a58e560292006c71f00191c6e38d800c8e2b1c5400647118e2200323a9c1f109aa138c40a88710ea6062c0d7886f0d4e1b24409887d0f4a0b7c187525b809a110c88d430b867a) (ReplayFast.packedGroup 6 0x1db440687650fd61c4ca4983a508ea0fc41f5800908960e04a048f7508d6136c2738f7929471b0c25854a188ea0faaa4fc34b0ebf39147238e190c461d7aa4ec2d706120c4ca418e308ebf13fc28c82dd1c6a0b5416b82ef06120c4c7178e310a8216543af94828e2b0b8438a549b8a7e0e34a2b5499813e164c1ce54838b2a09dc8f5533f871a336a7f3c2ef04493b6e2a0933e8e2b13fc28c802d00261c547168edb1fb30b6c77e4edb9e421dce11d82d505ae0b9417783131db63ba42a0805304ea083ca4182048e2b04b427f802d00260d2c7ec8ebb04760b6c84382d505ae0b9417783131fce406c2a08053013a083c3b987149fb313fc28c802d00263f648e1c27f05b63a0ca4a82d71cb20c24189822f2386399aa4bc09f0e22030403a8cda9fb313fc27e851909f63f62a49c39519b53f66096802d00260044007827f047608143b287bf0fd60b6ca49800700a601547ec838108960fbc1f684f708ea0e941ce94969fb341cca4a8fd8a92f41d47ee949585de0b52a49c7eb0ee21c4c01680130022003c1a58711013a027ca4982d505ae0b9466d838d292a0e0422583ef07da13d423a820f074a0bbc7ee549586264022a49c011001e41d41d2847507da112c1c0907328130e344014f3989fe1464016801306963b3c09682e11e3f43cc78f8eb904fe00b400982db2926421417782d71fca0c4c1168053203250241024ecf9f4a3e9c7218ecf04fe0b74a4a8f5d05ae0bbc18483131e563ce411691c38b2a08148e191eaa92b0b7416a8f5ca9270b6c16a9084a92319f49bb5123813e164c891839ca91f00e40198e20a91b0834160948b8f1e1dd2a44c02101b9521e922835ea90b08ac10254838ee61d9aa40c47d240951fe01080d8a3b31a7c8ec547d8a6251ee316869b0cbd51e602180dca8ef04cc31383f0a8eb14d433054738b3e1752a38c2b3041951be34f865ea8db1a7c32e546b8d421602a34c85f0d1d1c8639087bca8cf15349f754658ee20832a31c5950b75518600c80d8a803010ca00545f8026008406b54378a5e50daa2ec27f0409516e2ca884ca8b311dc1cf545780aa0ddaa2ad1730b75514629f85f528a1514e1ca916b020a001c041544f8a7e513aa28c3890ad9513e1c4944d8bfe15b2a25c53f0ad9512602f931aa7f74fec3965447856616eaa22c62d23f5510e30d8580a8831b0c896543f8a4e16eaa1ec1c301b950ee34d8580a87300d41ae91b3010550de30a8580a86b10a48fd51e18b321d7c8f054338a0a1752a02c263280a0982a18c5050b9950be38b856aa85b14d432c850d0b9950ae08f931aa85305ac9b79427a2820602a12c5350dba1962a11c05501095086286865aa8130274a04541f801e006c0b0541d85a60b44283941b8036089aa0cc09d0181505e27383e0a82b0e3402a876528271c4c40154118b5602dc134540f8b320e72a06c12d0c460fbaa05c7190f8945fe8bf82048fe71fcc3b654098e361db2a03c55900d6089aa02c5050032089aa01c59f2339500604793ff8032035a221c04d08860d929fec76527f71efc1ce53f988a20e029fbc09f0eda1ccc06253f58a7e0dca9f9c47d23394fc60828082a7df11449f6c06107014fae04f80c4a7d314e41b153e789ce11aa9f2c59f0b994f8e29993c2a23b013488e53e1907616e29efc6bf0b994f7628d85f70b754f6e31782d2a7b3027406253d789ce134a398c7310ed14f56298865ea7a7071487b53d1815609821bcc38d0a7e01541bc53cf88a247f29e6c451279715341c053c98c4e04cc1f753c7827a05829e2c539087a0da29e1c04722314f063169204a77f44549ce53bd80be087a998c5db26614eee1ee916ca7730cf43538822a76f01041ab92a5a54a08129dac1fb03f20a8a9d9c57f0c314b1631b92c485d319a416482e88d971a9c3654259805648ac12c53b18a72495a9d7c3df09d14eb63338684a75716842e653a98cce05ac227477983d605043bc53a783461aec24a530d8e124c329d2c1f500f60f2492353a381ca039c01553a183161a9c187539f8e12127c271539d83ee0f24272539b8cd605b41765399865617a29cbc16b0cce11329cac79d0f514e4e3d38828a72340f41c39032a71f418c11b8eb6a71b477c367538b902e206442f88430d1a1bd4301538989ca4e0c3d1881ea32f02ac0fd9196a70f02ac06e538583e206342509279a4f249629c1c1690cd20bb29c0c27f04f63bd29bfd06304f23c728ded1bd1a414df660b8aa718862ff42b09138a6f715845ee53798b6a1b3a9bbc17708bd4dd624f8a88a6e71a94945537183ea06129b7c6670d114db60b4816b17f105160b4935a828305140a081eaa6d715941cb536987ea11c29b3c04701254d960b38184a6c72bac2568a7ca6c301140ae535f82d205ac64e535d802200640494b0b96162c7c15b8b72a6b71c34955c1f525554d66007801901b94d5e0cb81eaa6ab12f427452cd80f64b32956c16d25594d4e0559350a5cb4b941ad53518b4209929a7c7a506214d36691934b9a4e4d261e38ce4a68f296c69183cd1a4d4d16317865e8b13162427d858aa6870e041e1475b8eb6044a951c1f7254604528dfc04301a922060f7814d00f64b2c0c340ff89aa05ac8df84e481f7062c19e81ef01fe06b407d81030e7f1cfc3a4817c81ff1d543a887490e7a03fc0be487f9102))) (q (ReplayFast.packedGroup 6 0x1034038801300220f8c2cf83a508ea4d5c3bf87eb07e251dc27b86211d063df48bb8e6723d60c2416b53579e1e004402380751d46167c1d28475009a391c096840d00e200b400a8013001e0d341a583e30eca0b6c7419177229a3df41f494531cce3ae427684ef013a0fc43fa8787001a47ac9ab83090a2e0b44319914f0b160c0c2c05451a262161aa07c4f707e1502e30a85cd0a0a16742cd9131286d01d60088047009a391c16d8e8322ee01d475d809f1e1e01c40168013001e503ca2984ed28a21cb43df839f08ee502aa28c02d008e3c3c0268e4700220b6c7419177013e5142a07c09f0eca1db43df8733018a06ac75a8f73281e399aa29c2db1d060fa41028eb90452162c30792c51cf652541158e5880eb027c023804d1c8e3c3c016827f00ea514606281ab281710dc75a53578a9e153472c80591d39162e2c2858b0a0e152416b83172261435616b8309062643528bbc26b04fe09cc75d8e6721c316847ba50d5a906399a42bc31323e5214e29590d50d02192c42b88530ede20ec10285bd045217c42c250d58b0e160411485f122ed432e1c08e38a16716342cc8e310506099c18982dd1c693f6618982ef05a13e06a0583ea9efb16841418f73274e099a7bac31304cd3dce37187729e1f01c41b14f0d8d5e12423b9c5a1050617523afc5a10ba11c5633c851687d3148410282db045208bc7418e5907a70bbca4a850704490b062d583a4817b146ca288087a5860812038c04b008e013401680130022003c28c84ff0a7214dc1b0853307d20f4c20c871500e23aec8e18e2c80e3003c0088013005a0f4c20c871500e23c8420c8519082613f427d84ff010e189c3b98efc810f3c6c11d8087040a1d94389949b1e1a0e04225876910761fac09683f308ea0b6c77e83a529523c3c27393571e29021e13582751dd2099c1898fd880eb3b143964071801e0044009802d07a6106438a84fd0a3213ec11d82c100ea435405e82050eca1db438987270e66526c86483a721c20e5408280870106001c03840bd802209ac139901b04ce0c4c16d908680eb106403a827920cd01d604f8419082643c411d812d005a003c1a582050eca1db438887270e660154864838108ae01c403a80870206419a03ac0552192027c1ca807521c202f427383ad034e1d7a038c14f00e202f2160c00f0022004c01683d308321c5411d851904fe08143b2876d0ed21c4c3df87270e661e3c1604f1f820a031a160c419082613f427d82c129363c7c0a881530102001c05e4f1f82063c7c1d3904085833dcc16090cf20c2040c2dc4f738252187c78f85b92092432c2fb839514953c7e081810520a50b06a4d82c102063b3ea4c90488583139c2dc904921660e041d684570bee16e482482c105161d7c0d380bd013a403c134832f04c91d7e26994af09991c5609684ff0a320d2c78f45b9813e03021e9c4ff0a320f4c767409b81361c421e9c34b0ebe13fc27e851909f61c54a4b8f7d0b723e2c11d827f040a1d943b687130fce526c7bf83a707a63e522dcc4fd0a3213ec11d827f040a1d943b687690ece1c9c399883b0e2e3dd42dc94531f0116e62088f850e26139ca4d8f7307020eb41d7845908ae16e42fb8f44a95f1abc38154ad8996066426945b98b721c0a9f8c199093116e67c293f10b7213cc2b5868108e54fc635f84cb090e07aa7bac23b04fe08143b687330eca1fac38984110c460e9423a949b27e2001c004916b07e6112c1c08f791eea120c1d484e708d2524e34c8702a7e308ec13f82050eca1c4ca4d84750eda1c9c3f584110c46524c1f9844b07023de49f38f75072a4fc2a49c23b04fe08143b2871329361db43998411001645aca498f791eea120c1d484e729571c0ca52c4730ce211aaa49c23b04fe08143b6873322d60e041d383b51f1e121422c81ea9efb3ea47c486230476524c1d287650eda11d438987eb0e4e526c7be8381074e112c7c983f3072a04140048082a92f525c7d494a50b323ceca0494a0a94b524c3b287bf013e0e72a49c23b2926528616e8f5ea92f08ec13f8205267f1d94762c7bf29311c5627f84fd0a3213ec7688ed3267e10443b287691d9a20ec38a94151d891c56a4b83810896116438a8ec7074a1214a4fc3b503d51c563f587bf0c46164c9ab8ec90e2a11d41cf800b07e54d5e2c98f398bea16ea38ac3af09ce133416e935705ae3b021f4c4fd0a3213ec01680130022003c1a58f390e2a527c1f48ed11da6188c99f87650e261efc3f594a11d8e164c3b0853f1d8a0e0422583ef00160e72a50c3a508ea0faca4d844b07023b12a4bc27b1d7d4cfe11d84ff0a320b741028ec104ea502475e43e989fe13f428c84fb07d23ea4a4b933f1ef9525e11d86230702112c16e8f5f2926525c3b28f890fd652841d25497813e08eca4987650f7e336c1ca8f93073611d423b94ab1f41524e10282731e76502618982d687d313f428c84fb292608ec13f82050eca1c4ca048f9507d23e2c1d3949b1efd0fa611d827f040a1da441d876d0e661d943df834b013e164ca4b94ad07d20e7aa04c23b04fe08143b4883b0eca0d2c3119409295a4cfca5254ad8b261d842dd855f19b55296311823b04fe08143b687330eca1fac7b9838108960fbc00594a4a957139ca54c4cb099a529e19982d6a94b03040818f44a813188c11d827f040a) (q (ReplayFast.packedGroup 6 0x145a84cc2470129424603281eaa117422c1e483c714b1422e52b83cb1a413a6607381ea9d2b106c2108f9e9d13422c7449091071a3a62744d08b1d2a3a241c48e8ea1174264848908b1d31426674a8e84a11742441ca908a9d333a6484c509187224242a7bd4f7070a0e0c86f54f7a18e0e3c85d517f8a8208327abcf5705b60b8483c4f579f2a0b747ab4f559eaa0b7416d8f7e9eab3d541709072a17342e484282e11eb942e616e82db1f4d42461c9838721713a661ca838b21213a5674c8ea9070a3a5274cc38f07063a627eac393070e3f52040c22d22fe0202a7ad2c505ad4dde07581ea91a710a49bb48d191a2234c28b54f390121fba5b6ca8702a22db2a78c3e5094a3e5a86ec2c905c53e3e7c782e121b953be2f38516a9db02d424283a4a9d702ac13354e98dfe1b92306c18903ce1832a73c1f1035d5396386936ea9c70e1491e54e1893e2baaa6fc28501b153760e180ab05024bb2a6dc2bb022953663179494a9af18bc32d40bd84fe02f2a07c1c5227d3df623b940f1ef91f1e3e3876ca9ab04ec0b154d38a7243e2a68c1c325d9533e1779108a2f7010c055917aa93b011ca4e54cd84824802a63c049298d532e28684ff0ba93dd60558f74a993012409d94c78386056aa62c0ab04c9530e39487c8a9830bbc169544d8a4208e4a2654bf80820d6aa5ec6c30c9534ce3238d32a91b0a34a46486180a62182a5dc13b02b552e601c852104f208e410252e3a5c60d72a5bc393103952d62a08053046a08328b7c52122dd52ce2908204a963168413354a986961054425549d848249a602f809286d701341b54609a4d21822a4bc47728ed51c609d82d6a8b714d436f8772a8b301642a28376a8a707d4386925928a34844346543584ee4f62a19d24924b14f7e3e98830a727164c3f787190fae1ee41cf800310614dd609d9408a6af0ce426553078b2611dc1cc52e989f650ca941c53724ad478623b840f1a0946d629b9177886e0d8a86ac27728b5432e31782d6a167217c3464af780824a941af4af1809a10fc0b043e987d22bdc57784ad15e12bde25084a715ed38f6934860a9c6b1aa49c991929c6302ac2d085d3065a099a6a4c50d0ba92a06146820c90a704f4202480386a646d23c2c56d28e2020a3aec7090d9d1c7614380da8e3701ac94145dd89aa12a432184e10b2f484434443e995024dd4541436fa5c615b2167c1412869082e17782cf05a901d603a82e10415093e02c820c841701d4023804d0b16004402680470416177412780750a56188c787840d005a004c007836f040a1d943f583f108ea0e9471d847721950dc62f893de86df08a41b88fe706dd0dc628382d505de0dbe1b88e2e849f01d4295820b0c463c3c2068071008e013401680130022003c1a583e3026604b471a85dd049e1cb43b28837040a0dbc1d2914d07d21c6c72285970a0e14f4a4e82d70f060c4c27c85951c61165e11485971c8608bc7f38e2e8b2f16142c385e322610fa611493a705ae0b4428382ef1c5e08bc72186a10b0d0dbe2ee852b040a188c1a583e31c760fa4722871b1c82165c23b87dd0fb21c7485987870e321d743c283eb0a7a18dc22584910702337c1b78e388e3708a47b98e311c661ec41158e431c5e1a0e2a78fe687d3164c2dc85bb057638ca127c011009a011c105812d026638d42ee800900ea3c3c009877f0ee21efc3f5824f1c8a527428383e9074a38ec2c990d487d3188c2068071008e01340168013001e0f8c23a83eb08960e0471c84371c824e9c36182d110a60b941778e431c5e14fc117820e849f04b4026804700ea3c3c10587bf0e2600440998e350bba04bc004800b00e2004c1f1824f0dc639042cb8e3b074a4e9c16b8507258a0fa42f1946b1c85165e8598f7c87d30ea41d98e3d1c720e24401424f809a011c3b8877f1a92352c71a852b0c4601c401680130022003c1a583e30baa17343b9824f0be238c471985070c6618dc8a78e430f6208e43b387170e361d842b585990b2e1a0c71d83e9074a10dc71793a705de4ba238dc4f30a82094c717828b05de089a2eec26b04e63dd4718424f84d61dcc16b82d51c6238cc18482ef049e0a3471743e9841a083c2ee8669260d082e03a8f0f008e013401680130b1a0fa41058133025a38d471d871b0eca1efc86acf7d219710dc720478585ae0c241898e3104e647aa38dc52b0a1a0b5c16a831305de38c47178273040a0dc61158e3284173c3c03a83e90a1a1634311840d008e01340168013001e0d2c86a8e3b0a56027c1b887650b160b5c16a830906260bbc7188e2f04e647ac10291e10f0a082c38d43718a0a16341a587eb0ec21c441f7844b06e2432a86ac2e100e93df604f94589d471e9c18743e9802600b4026804700e20fa42c5c2dd05c238d21f4c50d0c460d2c16b82d5061216ac2d385a30b3e14142c682e10a563914718827f29060bbc3bf87831c5e1d9427c82050a8208a4a288e4280eb01c4023804d005a004c008800f1c8e01d47518f7d1d7609fc29390d50eca08141f482db04523ae4741858b22ee14142d185a728a145de11483a50bc6453489892151cb208ac73d50d5808e0134723812d1e1e10347be8ebb00ea3a8c00980110efe1fac16d8e8322ee0e9423a83f10c4243528bbc50d0b560b5c733830929053df602380751d460134723812d1e1e) (ReplayFast.packedGroup 6 0x563a7e7cfcf1fae395ab17d007071a405ab16ce652a42395a7ebc3871fad58ae0e4962987b613a2b13cc27170e589615885ef17c5162e2c58e4705b63a0ab10d6211c8558462988f56836b455c1cf41b3836607340da48778c8a1c1c3aa875710be21dc8f886cf0dde5842b11c03d0409588616d8e80ac3f1a3c432874d030f061c0e78182ac3b054c90d533583de12b495d9615102e20540818749234e4cd2b0dc1d5035d585e13d8ee704f2585c1898f2105ba3beab0cc46702bd585e27f84fd04f63b9c13c82671e42008416e82d71df54de60a88f60a45b564491651df895a4aec8ef93789ebf3d7c17082db20363dd48434f5f9f523cec16e94eb06263d7ab0ac4ad257646a40da56138bde2802b08c5f70d0d2fae5c282b913e1275e5f582b713ad2fae4ea82b915fd28064f68a01171e283c1578beaac1f17bcaec560d889611c2b05c47308e2109422f56098336198ab03cc87055629aab02c9fd05722f62b01c9d9029a270aa45c06704490b0ea4582c2ac0303ac09255ffa3b214ecafec43706c957ee64482ab14d92dfe0548b7eabf302b406c40978656025aafbc047011d54a6a989528abeb010c98c4195832a067c19d55f380ba117aaf8c2ad056e577c2b08b9eabdf2a4c0a68b04973b2f041548c7c93db2e7415c82ad056e27b2ad5c70101260c1c00d91b72b8a56aaaf6c0432bd7024cac491b6abd3010caf3c0e924d2561aaf2c2ff2bca0ab467e8ad919ee56fc64a55e598e231d455995e3ab7e3142af0c5b519cd31ceaef8bb3055231caaefc2ad056e2e5aaeec24909f617bc17f95a5ab4a5532aedc1a3064d57660358222ab23019cac855d780960372aeac5b51789574e3349143259957460299546aae303b4ab8555d8dfe55722cbc6450b2e1392abdc1f52af534ce3228d32aaf719a42ee42a183ce55ec15055cf9d3a3ae41c28e9290ff21fc6a255cd8346066419d4b9d973a27ec1548a1e973b0aac15a8b9cab97572c52c4ab9939e0aac55c55cb855631f2ae4c06908b20e02ae3ca4b055631caae2c31505ad570e5d982b5149556fe0fa95beab8305a40d455bf8cd205a438684e5102e3e4e3a4879d10be3e4aadec6a726113e4ea81818105be1a227c8cf931f2156ee1649502ab730f6c8cf55b79eda3a547d34f938bfe17ec7d24f919f2617dc7c855b58b6a191487955b385fe0c145548c3397fe3124607c1690bb256cc0c2818326e207b40a88c43164230cc19c832b1896303c23087050d4e4c2461d55b38cd21d143a6879910ca0bac1648c0f065a312cad8c7050c8a1a22ad7c045225d56b62e081eaab57017c02e82fcab531c34ad3c1f509c95696113800f00ce56249bb4b7f837a0352500cb7f05620aec50055538092554aad1ca9d05622a2a5efd5a105622f7cacf8be8ab432e045c6959f82d24aaaacec2b3259a2a72acdc9c1141a07d4a285599856601ec54e559783da0534a145595801e5622ac9c5ef2b05561e0498019236e561ca9d559185ea0892ac7c69f0a752dfe4f582b316fd563627386e4ab1710dc9545589815206f406e5587863217a2ac2cbdf0566280aa98c0112a61560eaad8a06ab032e1415d8a06aaff0154a1c557d884e524295ad2b509c91f3e3e78862aaf70c6405985e8aaf30c6413355778e1a5142abac2d505a60c5409f81eaaae7071c0af557181560a82ab7c14d2adb4924272556b865a0b5a987d30f142155a60c081d50359559e0e1815eaacb070c89755638bde5562ab0c1e90241557e1c68393212547e68fc8082aabb1314372555b85662f82aacca1105662fb2aabcc4d10fe2842aaacc370c8a30d2aa9c1c302b6008406a5291829a07b494855518392036aaa7c141081555360758120a8a35144272554b82a22c72aa4c7330b71275e15d89d6a16710e423940c78cd21a32061c6692165000e06380030185551e01a8083236746cc40e5545a4221392aa1c70b2a8319a4a9fc6030d1a54f642f8848aa7703a415055399032210c30155378d421622a9acb8f172215845c2553381560362a98c019011d54be3248647189954b60f38120aa57047ca94c04301b1549e1c791c686df0dbc1ad552189fa13eca90552590b61a223c2c0530f661ef43da87710e521c5c3c25523856615b2a90c29b0446547e00c8264aa3b0a6c131551b85623062a8ac4ff09f60bbc7f3801b05b10206019808084b34ed412c524783ea491a07fc1f501fd4c06078930090df149443740bd807202f2a5ec5232979177638285dc9e3f00bc78f4f398a363ce29b9c49f26e54dfe9c0937ea6f31c1c9bc53138e124c4a966c1f325994bd625792f4aa275454a8954f98a9253e2a2ec03928b9538e28f94e2aa3300ec1af512d8a4a44b2270c4d509c1541e3869138a97f14b4a5f516f848a541a469c67d11a53b6e019916e846b08d476d548f8082523a9e7c42b279d4aee0f892baa3c70d148f1484b868a212a9a9c28526a54f0621a93c0a77703ac9dd551783ce0492a8ac2af055623f2a89c88f0552224aa5bc51f296d54460259270aa1f11f41d2550d8bd20982a85c04502c1542603091f6aa0f14c434d9214aa0b15242a58702a9ff1304a7f55038cd20baaa80c0ab014e0a92a7fc3f5222153f603f9370a9f71c0437f863b242542fe28485010b013a5e85f839507123a5a85fd0bf07163abaa7cc59b0a5e)))) (q (q (ReplayFast.packedGroup 6 0x30ccaf28e2b878a467a619c4fd186653140948e2b1e0a0eb4aa04c339cca30cc800838720220eb48034e87a25205e2742c0492ac9399e16d82e69cc313ec17f82412b49395e387953909c913e68e4818083070b0c27c806f030656ca3c1c14303d5157e075855e83070b0c27c8183154201bc18282ff18362fcc385866902d21e0c60b856f26e217fc8a147838bf20b0c27c824701161e0a727c66902d24512722d1410309060e16183050305281638783c72555060e27c82c3048e17e404581830f070f6c300d5ff09d1060e16182ff09f20b0c12385f900de13fc07595751546060c2ff8601078e420c62282db05ba587a0c1c1831802311431fc1690e1e4aaa0c1c70b0ac218fc5fe866902d21a34432885b0e9a1e640c182db05d518fe0fa84e5248e205c17094688abf02a405693772b920ef227cc4f90abe56cc161455f89f217e407b82c30452146401982050ed21e3c16244f9982617bc16183050bf2553431f84fd07520eb42fc95b90abe0f1407b82c30452146427c94c50a6214cc12187831c8a39347428e87140a3972722c041040a1d943b687690f7e1eec3c7883b057a39142c9912d073a30a40518e669c8b393c1468e608abf17bc2af4781a6d211ca2afc519058608a431f85f901ee13f4adc83ad07521e0412485310a6615f42af94c52a99157e2af87828f0317e4161863f078a090c27c954c8c7f467c2fc455f806608143b287690efe1c4c41d87810c7e0d1c02a855f0a8a58341bd455f9f8e157c7d680a308e61c44212843b1f9204b4793463f9ffa3f1431f90888f0300cc102876910761e3c3b687bb070e0af43c0828d200640248968e5718511e067e98faf0b26028c3c047839f9e1e0c7328ea11d362816146824f223e20423c1c03300a608143b2877f0e2611c42258783125315141bd4783a00e42c431fc28d1021157e7e88fc728823f2a0cdc1a30336102227cc22909fa146412484f905165314adc919f075a0ea42b7855f0bee18fc7318e9f0b2a028c3c08e8f0a723ae427f82e105ba390ca678e808f0301049fe82048c7f146401982050ed220ec3c0863f1252401231fc519006608143b287bf0b2a028c1ce455f9c8a146401990d1040a0d243b2855f202e43140518055070e1c44854804b06ca44942138fa5025a439a2afc3490a32157c1c68393200e424c2cc853900960d943b090c9084e188c860456f982e0c1417f8aa1183656fc5f944f9849203dc114919f17c60ea41d682070a320a6c27c85f70c7e00cc2b782050eca1da43bf883b0f0640148068929870e3ffc29c804b06ca406421b944120291e0e4088781a15e0e1c84b8539224a434c1708f868c7f398c74f88110efe1d941028041007a3a3c8928e428adf00cc10287650eda1dfc393808300aa401440890ae89f30ea428c959b125256645028e9b1d6e3a842cc853f10221e043bf87830e2e1d9427c820500823a4429c856f0c7e3aeaacdc3a90a32566c722ce9b1d6e0e147488539224a3aec1708e44ab3700cc10287650efe4344408962ea1a343441c690b0ab3300cc10287650eda1dfc393808300aa401c40890b0a30300cc76d838d00aa4602ac7c70d2b0706148a086888bf317e427e85ef2b0609ec773827904c6099419583130022008477d815b2c6d560eac18c26857f0afc1024e1b9c363b841c68ee4ab0f1d240c342bf8ed21e3c15f5583ab0614c4b0b9558ab07556415c82ad04f23b9c13d84fd2b0617bc1d68265143254c454e55839e3a17fc78955598bde28241598be2aaaf10ecab95541870e3c2aa90c70b22715196a328764a7c3006c04752a59e3a3c141c28f0a9ccf399c72e8e578c8620c254ecf1d1c560e3478545f9858613f4a9485f9153a09ec1368ce30bde53147328c3320220eb4b184c33872a0e44ac74a9daa5217e45078c19155201ec17f830518652816732829b1cad17e6952827b0bf617e42fb80db065606f4aa8830505fe30a42f795832b0a2a7433484e9076207ac346816710ca216c3a687992b3a540c1648a04953b0bfcac286692b360accacc8a9d028a2fa2952c4ff09fa4a9413680db0656070ca758f3b05fe0b4cb1a52a58bb2036c19c830505fe555c38592a5078a17bcac195850ac25502952c0db065613fc17f82d30386072427485ef2b06422cb0882ff060a5614aac86690e16158475b95992b353ece75b90a9070e431276cc04125491e369f08768849f151412742c3ac263eccac3878d04f209ec77395211db208acb0083ad1e1601642a283c501ee13f4161828b04c60f6c196832b06262f545ed8b0d1df607c416d961485870b0c10655878f1a09e413d8ee72a425804aa6811d2b0e16249bf95f12bce0a84b1c81eb060e0bc477d5587aa4213fc27e83012aea3becb1c80932b0e547ab1cc0452c6f0b6c768478d8f1a309ab12c79905d91e36b12878cab433c9416e8f2c8f1b5804aa68b8f00de0f1427f851909f61e3494683db171a1c3cb168b9115162e34380935b2b42059c17e93772c67050cae2562d971a1c3c1808bdf15151e3607b828b2bce0af4016878d0ece0812952d2a5297d589e01c8731283157a601c80030e631cc41024fb3ac26589c13d826d2c6608ac11b962d2bd213f427d94c5251a3ecab1ac2db1ff158ce5e09627055a17bc5cc5631a00e0e341c3958fa02e14cc8004fd78d42) (q (ReplayFast.packedGroup 6 0x4cd63349334ab8f571c15a82a91441571e5cf82ab13f92f2e3238645179556ee3239554ab672e1c1578a08ab57205c40a885f105a1a2437791f0ab4b02bc1324cef9a02191c67755a3a65e0baaacec49903ca117a584c1511611566e0a88bb8ab3356fc64c54fd82d253f2ac9d17126e1561e3648759035d5616353830ca5bf4b7c365501184da09ec8085581952a0aa455a55718f3a0baaa9cc4712a7211caab2c265015e0482ab1cfd51f99395611c822b1ca9552e38492aaaa8708e47595541884e117aa7bd4f721560e2484a553f8e020eb4113806708bd54e61fa9490a49b4a34926552584da3992a90c1f50bba190c3779312a987130c942546983da0534a20d4270d114ff61898262a71b19a426b8e34a71331641648c62a6d30534b0a53658e1a139299ad3b92a494a3e3cc928ea60b1c24ae0528f8f4a0b9c146830ca4d756fc5fa52198e8a06028efd24909bd47260a69334828b178c0a2514394320aa44f850e782ee0bf20bfc14d257612b440b88150e92469c0bf81d529cd43165d082ab13fd2e763868645223d060e19685d2828b05140c18ae6972b568c15b82ad15192ade85c8f55071a162a0c1cab703062e748a14ab7a18a2e541568305028a2adc2f78aba956f431417f8b95055a05140c185af0bb217bc5598ab721ce2aba8a1cb9505720ab40a285ef13852e560c190c5060a05142d785d915422aac5ca82ff153e439c5ce8aa6972b43140a28183060a2aac55085af0bb227041e582ff172a2a7a88fc4ad271a4aea868c6e309d143160a290c5056e0ab486850e7878e2e52868c5ef151943160a28aa28bd355c42f450c18c8a477a590cb21161942c65ed82b514d940560a6815116d540260a6954aa0074c14a814c8f8e1a07d4adf84e5191e32d440a882d0c8a1a9c3634e61820606b271ac33f1c69138e90c84e296432c8415a89e4943b4c3c15b9604941f2fdcadf8c308adf01541bc94c3010505160c1856f028a287418282ff141e17bcae396070ba60ce41968b3703da053472b87a10e9a061c0c0807b02d228c272bce610556316c72b8c649cc328c451f8e5782d256ea607c6450e0a1d1c3a6882d10ca1b1c3778688941f30645078c4917fe01ec6074beb97b20ad45354b3793ca0aac59b41458ade060c50e8b9d09f605141e2919f2c02022c2e9833917bf157c06e41458a5e0c1417f85d3067217bc730824900de3484693870d028a491c0a68b44973b13ec72b4a1d943a15bc2f78b9c943b309c2b7c56f143a584a5cac5612a852c2eac082b717d528760c184fb1cae15bc50e85ef161528760c18a1d060215bc5ef82b7055a17bc5ca8b9b02d21c3c0fa83c709ca174c40b83390e922c047fcc14d03012f7e50e856f0bde3fe45ef83c718493fe603f8b8697bf0c04b168bdf05621c3c5f44a1d943a15bc61482b7178528762b78681060e17bc50e4e9f8c8a311a50ec56f030613ec5858a1d1caf56e47fc83db00865802585d5df170a0ac45f04a1d89f61c2c340856f030616bc27f85d90e02158472b8a1d00de56ac9468013008658041e286030ba6212419c956b0e922c2c17e81ed26c92876075954d233e0eb42e98339065a11c4239817729220fd40f58141015206922b7c56f143a0c1480a4c83855a0ae45104a1d8ade40240c185af0ade287417f85ef1905393e5fb846117f1320e2b081830b5e176464186691d3e0f148b384e89907561450ac2ad0572285250ed0090bb2158472b85ef14390b0e1e382c2943b287415c82b317d1287650e82ad141915be801818309f6022c7fc856e98a3191c906456f85fe400c182806f0ade314467c8c970e1e05a49a592aa98a30c142b782ff200609040378c51055a393c0b48a050bde320a857d5870f51393e62e8caf01d20a849478a0498a331148068c008adf400c03782ff0ade0ab47278c51212e17bc638509782d21c2c0a293710bfe42263a68865018d31462f78c509c9f15bc156870b05fe400c03781830b5e17642b08e571c9e05a406388650e9a06140f6908921270ce42e950898bde2cd2727c5d90ac2395c15685ef18b115be38582ff200601bc0c185af2112305c2b78bf303ea17fc72750898bb215846128e57878e395a801c3052006422480ad0152ac54226801908920134024ac95089a006060c2978249040e0bfc2fc9089055a0ae42f78a14a11317bcac2501985ba3a0280ac2ad057217bc510500d82d22812804c2ad057217bc50c5003830614bcaee5001829a2db272bc1f51cad3fe607583db024a157c06e84c90ba53f4ea7b909a9d1f08dc7474ea984723aa27e8c1692a053f3e24b8491033a47ea754c2371d513f263868fc89f9705a40a68ea090bb20b442e4fc983ea4e227e3c70f09c93ebe0b481809ebf1c3c26e4efb8e1e1d4a750c1ed24d6060274fc70b2a7d30ce25d84968bf31584a9042c38ac2395a0c1c5ef058617e4619808b030609e413d84ff09fa03ac17f95751d3e3b9c77d8263065644bcb1b4e9f89fe17e40c182c3186603ac17f957504da09ec7504c33830609b413d85f9058613fc61980e905fe462474295751ebe092414d8e9e9ebf13f474285311ebd3eb615081ea9f4b01041af4eb780aa47e4a254ea1811613f407594c52aca3a7e7fc82db1e7530ce2fc82c3186639841244c338bf256e40c1827904da09ec16185330afa) (ReplayFast.packedGroup 6 0x1c2c0f6814d28823e4431e95f09f2707b40a7864317c9180e38585b50c8a56d4345843910c613a442183c50c053cee1fd93a69d3f05a474f8f3b13ba278ca81864702a21e6c3c990dc9e773a7c16489dc9d3f07b40b48669029a58b40c08a3b0e8a0b24aee4e518126010c0924e4f84f609b479d4beba49207545f54c41898258c25f5c14f24352c860b486691f25275e4eb8b20943b28745f54c3da1620adc15c89fe8ebb07d438484a924b22054416864904f61d72606c2371ca130262a4858497fb44dc0634bfb8dfe1844ac64bf98dba17525f8d4f71fa52fbe1ff863a8eb3217c34541af835e1d648f84be582d219a4a20493586a60d3ca4889348d1f1c243474bdf8e1205349894b8983d2049a58fc22b1e59064e0c985e3184d2c760f4812496333b6c3e38378962f01bc0be4b15ab662f8a57fc4af2b0d24ce38289328327064c551493383e22c4a3cbc5eb01d60f6c093812501162f7a3c8c18b23a11a3e0fa8151095250ca0c9c1930bde0c14b0d419398525564075879103260f6c27481c90249064e2f785f10f220cac19c870b0326586c17f879717d2311c74f8c0d237a2ff435382c902d21b1c947886c8327556419583390bde1764347865d12660b4409f819326ed1e46aac87910a0e03ac58b9559162a0cb42f787911632194457f8bf502d22c7458f8c0d03da2c8e0a682c903024cbca814b1d9262400a57fc5ef05fe485c57f4b198e161a3cb23900317ca24c45fb4b15aab21e4428380eb162a2c5e1ed8127024a010c5ef4b158bde556458a8b170cd205a43858b1d163e3a7ca344b17963a2ff258ac70b05fe2e2457f8bef03ea2c4a2eec1f50bb91a3e17f868f171124c60fa81690e1656fc0a685ff211206023c8cc290f225564b20893106720cac58a84c72c512c5638595bb17ea05a4334868910b61e64a8182c9180924c63c896410be20514498832d154a2c8caae863d08c24db4206870b16321584345885b0f322c54a8182c9162e565c6044b15962a565c7274b23828a17c43c88931154a0cb438596410bb2197c804815f29d221c425d864717ee301c9c68c2e926359043858bf502d22c6c0f6814d12620604322874d183a2194507c561018d24c633481690e1651040a68b1a90e317c47d485f72c711e46b2085ef028a1bfc2ec89310f220ce4195865b05a621c45f68c4518023134608870f03ea05a435382c926124a3c61e881310da53fc620849f266617ec9cf487186560ce42f785d90e16283c3cbc70b2ab20cac19c86ff0f2e0f1c715806f212e2fca3cbc1f509ca56fc40b8c030f2e217c32294ff29ca2fe23cbcc0317e22fec32286a7093e4c323c8c9312c8217c42f7814510e22fb46228b2318020d0426a81f502d2053499a832d1822062c16494e72c7e18f486e87970f22078c3cc829105cd539e0c5849b097e539c62087510f4a464a99acb23029a31143878c4d262712b4ad5487192625564b208871163e2ff40f68169029a4c4c1968c0d03160b24a8187a10eae1d340d6817d017201bcaa65313ac8224c44388b1f029a2ff4334816903da1c2c74f9440981701240ad4b258b36173a438d55920062c74aac832d03ea1c2c37f814d164a18f4a148c0b031621c45fa4c0b8e160534ad584a109362fc46058c0910e20fd40c48494964b1c2c0a695ab093617c40a2963e90e31c2c84b956f1f9601bc4384b1da0061c2c58e8c03212e2c94ab75003962a3d7684b95bf164b01bc7154b1d83ea1c2c5894931ac8217bc0a285d912620ce4195865905a624ce4998c45186a313460886490d4e4c4a499c70b1266283e5f48c0d17fa311c74f834105921a9c0b486691ba6400a499c1f5126630dcb228c0292671354322952117ee4cd460349319262311461a8b230e1e2f92498c70b2c82051432f900902be591c0fa8b2512622c74b228b1492630cb4169870b0dfe56ac5f2849b126624c45fb8c070dca283c16494f90bfe3d72b23cc31163e58bc5fe564582d219a4b164b25ac8a30dc5f28b24ac8b07d4a908b131639590e2d294c4a423484434556418bde0bfcb0dcb8705622f8a90bc5ef05fe05340f692170e1605142f8964117122a94aae8bef0c8a50a4230961aac8305340f6870b0be217bc0a28b1317de56ac24d963f954a53a2b0dcbe705622e2aad5c1ed24b2205c40a8749234e586c0c04b13895a1914ad5925895ff2bfc1588b1297df2e4c1588beeac7b4ee4353886d0d9158ee25791e6ac733e9cb1bc5490b012e265c682b117d12a962cd85d08d1f1c3c5c48be5242e1a3c1e285ff154a01bc8cf521797da0ac45c8468f89b654843478b9306722bfa5f2c1f5029a4924255920f03aa485a5c4cbe505622e22a77c5eb29dd58d600b802501b958c61fd9110982b11846104b19963230540f6814d285218f4322955d183958be0b4866903da58b60a886472881585e24084ccaadf05a40fa956e928324fc4a08516927724e449d8516ac2706fc06e5611846e162ab06c043012549260fa814f2492483a552c151154958162b08567171d2a96323961e94e74024552815314e51a3e38585630c8e1a2c432881b0e9a1a3c5538151046e061a347cfc71ebe483c0fa84a914e60ce4556468b8d1e1ba434555ff8dc21972987d30f189157c637f958cabcf06640e555e58cd2031c164945110b6073caeec7992a05))) (q (ReplayFast.packedGroup 6 0x21943d78397078e420c66182c9193d4e560a68b52a0ef133c5768f9105b6420c8c99076a187318c08c829101a6022c8978247023e0cdc17f80b9011207aca13850b0a06009c0fe8515278605e432d946908c257249ca90c317e234cc7c882e117e151a628185150cb607f4285816708e6572422a8449272a126ca1988e3116224cc46b54338a06145432d9291286607f49cf543391f626b45ef89baa84f318c08c81eb0522022c123811f1a7e032c37f87010cc6175c0a0813f08e21806274860123b218eca77539f8ac242e29cacf5721723d542ff838919f94e360fe81430cc5430e4628973a18625ca69fc34f1a7d464e9908d2a9a770a1caa64cd39f962dca590c1ed193e2c844d587a91a76464c66953898e1e2d9cab78bdf196d2dae5b590b8a66718bc16a4d3f86a22db607583bc95db34fc57c8b7917be3512438c15f1eae17ec4388aed16d921c6a508870a30700cc8c1531380ce3f4a948d29116a50aa61548ad6a54b169413451df8a6258da8a1c5332c6d44de069812098c7318c8cf50fb9fa60922631c3db18c54006224846e95db40040a98aec98c70a44380847108e6553406585e701d6318c87d8b89077a117c1fa83a4a1f7553463185eb0522032c06880d308e611c42f182ff065243ec22a83f907ea06949bb50fb8e02117ca9f82492c6e42fc28185d6a187254c4778f9313090aa656d82a915b942c62979636a11312647ae501b8cae53a2803c5252a8d3f4e37f87969f5b429c877838521853d7626784489e7702a405381ea9d0b0a6c14e8fac93ef2f3c15c89f696172c2cae14e65a66a56948b04e5782860c541684a1994320aac8a14d3d8152584a69bc5a504c9335616492ac98c703ac1d68126943f09b413d9017200e0e3473249a9867217523fec0b303d51e5e8ff82268ebb07c4b0a46038cce58f2186c1b701b90a460c982910bde178c55a82ad15cd0aa64998a7a8523178c0c98c630552180c5e0879706720a442f1819318c60aa43018bc0852305142f18b2518c60d0430185ef03261bfc2ec82ff0f2e0cac99a875d0ffa26a469f8d451966335426a81f50e121a9c0b482c9049a4c241868d370f521eaca7f879d1a7a0b9c0c8829103c51ff650f85ef0326051437f87fd2c6e3b9c742811b037a47fc87d82268ebb178c30181931cae26a469f8d450eba34c272bc5ef0f2e0cac99a8a1f0bc605140c98b2507b61ff672b84e88f2f178c3018d27143e1e5c3fe4e859dce047c1244e5783923b9a71ac13d02b5177e2ef85d4994f012406e802102b92dc692b844896df05340d74b6b8c7a1a2a50fca1f03262dac15589ca96d717bc50f8ab48d97442c3654b338956477a50fc5ef143e064c52d82ab18fd287e59983390bde0cb40c986030bc6280459b82ff03da053472b87a10f361d5c3d38a1f055628fc518824d03160b241854a1f98ca287c0c580bb03592cce2f18b3305fe064c63182ab0c0617bc5368a310cd226acad88b3710b60cac3cc8e569667064c63182ab055227ca50cca19056a2e5a4d5c14d03da1c143228be48ffb178c4d483390326318c1548603065a1ff45ea8b73199e0bfc126818b195a0b247e8939506151ff638681f509aa0cb419c82a90bb23a145998ca10cd22c843d4881724b2126c4d58b4f049a0b2471a8fd106162dc43d081890ffa05941f183f5272e2dba4d5c1f50e1a05a4334814d135606043a2879905ba3f42599c70d03ea2ccc33481692c5a2dac89b8cca96672d145998ca69d0b0bfc5e049a98bc626a2642c705029a19140f68be5193d06be35284a7031a06ba4d5c14d03da1a24a20886503aa1d5c13c81ac935326a43018d209353318c4d486030bc6064c154834113560cac5e082ff1a521764650870d03ea13543348b21104a1a9c66249ab8e1a07d41548b7b161a191417f8b450cd22f94344885b0f320b6c7e849a98c0605145998c85034e0cec38681f50dfe053458995ab093612844d589a92426343479d8d1e935307ec0fe95db135126ae1a993a71355321638681f5162634a2631c5ef0c06178c63e4beb82d219a40fa86452b7e042cac74b338e1a2faa301c6030bde064c15682b706720cb45998b9f1672319c17f818b21623172599c6030bde064c2f8814518c62a9464282ff0e160cb419c82ad1d0a2c9c594866902d20b24a81879b0f321e9c42d91930d122ccc31e84bb29d13a160f6870b06720ab40a68e852aba18f42308be52852315a742c14d03da1c2c156815f18a605a47e981810aba4222642c1450be22a942f78603254a0cb499a833903260ab415b8b011dce05347278e850092039406e4c638c0617bc9528c8505fe0ce40c982ad18c62cd47ae8b2698c70bfc1968193055a318c4988c5298c7318c89b8c58990b17bc98946038bde064c1568c7f0bde064c1568c810bde05140c985f1164a321415685d90b6a406cb1b86030ac231aa80dc5ef032619743228c7726660cac99a826d20354cd62d28262a667057c0a88fa8990b17bc3858193055a0adc9998b9b190a0bfc62c866902d21914344885b0f320bac9c4832b28d22cd2999c193055a176464081f50b6a0b0c635531383260ab415b8b98a54b064c924c2b9055a286a90dc66702d6485ea13868ca37b09e49525137831642c613c8fca9f271c147c9500984f609e4768500384f63ea27e9c1690cd2) (q (ReplayFast.packedGroup 6 0x7f49484e3d84fe4a02666c6392185332e01e8e36996714ac5314c8b8b2a09dc04e92c9018131e61c3903898d340d481f83871cf1319e13d82791e25317e13f8ef098bb3fcc13a906298b33b9c0c94c5784ea3faa62ac2751fd92b0e62a8ac320660e0c81e4c55a05a40e41c2904e989f11442354c0f8e1e38f25f5c14f15c52cee239954108e12ce69a48cfc966b3f1c2b08e3c964f15843054b239f2e10547b54b138a5a3b62441c8831e912b0e1c4838f20512aee1c38f088c13182426f4aaf90861812531c2732c4d0fe623983f908e11eb695d87ad2571290e1fd84d2946b0f1430f4a338f2a43722cbc6690e1a165a4ecc9d92a0528b6a8181d5061d289625f86e493d3023c12449e586520bfc65289db1991277603d89b182d21a9c164817d251e1d12442c46118f10aa62f182a890ff016410742a985220cd4154487782d639149b742a985fe0aa2414c4af24f92096382888485530aa414885d906520cdc4d8887f104a2b0c19f866910ee2a145658afb05921a9c382882890ef0acc5574825904a32840f9870b05662c9c6278c5f029a062c322942918ae24cc62c846118aa12bc43b91d0904b176419f866913ba27945bd8b4f0e0a0b243538fd10f361e743d3882503b20c3a4f2c1f3029a276c66b87051f262fac3228ccb199e50a42308ccc93b705340b489da93bb05a433481f30bb21c2c15989dd167658b45f58a25165e118459a49dd856626ac0b48c69029a276e164818b01f63f4437989d99d461e6a43fcabb10fe3174659487f93b20acc43f49d982d2319c59c8c8b059205349d080fb0f521bdcab849b18bb228cc4d889cf138a26f44e389d30e160cfc33482c90d4e20a69d087a90f4e1e7441481df2a0526c62ec8a33136228c44ed8a350e1607b4589814d0c8a28bca148a2d08c227924d8c5d902d228cc3348a4313b227a44ee95b1059226c2521c9ab03da05a45918a4294672aec5358a3313ce290453781ed029a0b24353870723ce58ec9848c0f14be118453146cb8d964ae243cc5af10f12ca617a8248957b05a489c80c7040e219484b8248956317fc2fd90f2955f29d455e8ab116522aba994c85b2b614c4e0f69328a5bf166c2e652d183ee4d92569d39b15a54ad619b8d28962707d43868b13126228d2948c753005548d69899235044d487e260847298bb0acc62e50eda8be302a861c147081142be25d86e4a12f1d34968492980b224a2841c043011d3a7e322864714c12cc60fb870d079251421bfc37f00d92ca633495b103161a9c164887d10b528965938b29167656f459849e593ca1c2c74f89db145628d451281ed095e21dc3c8507783da0534ab44af993b624cc51a4ac395860acc5574abb95f22aec15989d09f2317fca834efb801e4ffa647c4910349318ea2f82d693cb29ac4f28a6d135628c2607ca6714de12b44f34b9d8dfe1c04ace4afd870a512a543c57b0b92187a154c5e305510b0e1c28f5485530a4419a8291055221c417f82c305222a1c5428af315f21c340f8833716262bea543c0eb0586318c15490b10b36022c148833706520a1c89785cd15ea049429a83c5150e2bf485c4b218e020bf4576c1eb0ea65712161c2c305220aa4438c28711990b0e148833518c60b0c15485af00de0a4457682ff066e0ca41438b210e1a21c46478b55878a545c9bb4af585a203ac3a94aed85860a4419b8aec92e712b496f42c385220cd4161487182ce2c741e292aa85870aa42d78c6300de0a442ec887105fe0cdc19482c30e1625cc2b08cfb16aa26ac649497392e6061c0a68b3516862d345bb81690592031c4d8c6a7251e216a4b9c74d181e21940638cb0858707d41619097193224cc59f487185fe0ca419b887116ea32bc6688d43029a0b2485793a090e34d2c9c447838a6a17323a9c13f0f050aa6631808b01120a44154833505fe0ca4123828912e621c4a0892a503d22c74010912f078a0b440bc89b1119a0a441948337066a2bd45428af915f62b2c57987050ea52bd61488329066e0cd437f8a8715fa4a6426783e915e92bf62b085f715ae2b745ce8a7a95eb3e7c16d907c950f2bd45438afd1df62b324d8c29106520a244b992a5004205e446689b099a705345ab49b185220ca41448973163a0f140b38337066a01bc4d88aed26b62c865b98d41135632b24d8c29106520a244b98b1d078a059ca08887104960cdc19a806f13624d6c37f929916412dbe0f68b6e96431c2c5908b62936326c45ba8cd11a8607b40a692b9265605f24d8c70f140a340465f875316b125ce9528871243d067e0cf9608919b03ac1ed81249163090417e487181664a92300d2b5072d0aa6631808b052202e406980cb023e046469f82ff066e0ca4123912f218606249c686010a06009c28a93c3034a196c15484e9097221c445888db11f63f2c4af48b19f2225cc4588153119925ce9cf897290e3140c43889b68553140c28a865b08e211cc1fa8449093626c4154939f11b6257c0b4943285530aa44a98169252126c64c089b71362237c1e393888c03318c14880cb023e34fc861938d0232034c045912f048e0ca419b82ff0dfe1c0433181410c0206740a081e5031202e40378701099e11c422f836d20ee334c15483e915ce158486d85fb21d9334e841939519a632b29cacd2912662d92841cf91272a15849cf863d0d16) (ReplayFast.packedGroup 6 0xfc8e3835b1c2e147c70a84d709b2135466f8ce119ba11fc2328453229e2f2ab50c03f082e0d64b4ed2452d255a6e0c78d912d36378c01f8391071e0e0c6b08e151be215349f684511c16105cb4987190f7214b41af569b831e3644b4d8d61072a0e2c70a8df10a66153488c800f00960e046bb8451020a382cb4e96932d3f103492f569d8a6613543f687e107aa17c42c0846324bd5a6e0c78d91008e594c70b911909f614642998e15071217d401e8df100c24fb42288e0b2d361c64b4c827b1b915a6eb49840d06c95a6626a876b0fca08141ea822901ee0242b4bc1ab2d2653cc2595695835612cab49c4d709b204b41f6569187365a3e3df8804ad130f3c2ff8dc8831f063c6f196892ae15a3609e802aad1717ec6e45689831e10fc6f1568780aa0dd21b8c4d709aa1fb43f787e110120f3c1b884b0acfb10fc1b5418facfa35840c782552d015a160e19270ad031354b40568389b2014403083751be15a06a5f967fac960f42b3ecdc92cfa3854b3f83831be2091ca84567f8a5a1354a5f964f0f6a1f841e882b905763b62b3ec38f0bfe593ab3dc3d70fc61da2b27c4d52c9d09560858dc8831f0e541c88e15223a378a050c77f014209540c78710a90b14b4a4247fb805e020a227cfc70ff6113ab3cc4bb09d159de326865329dd19ce3398702aceb199438082ed040e0a9a94ec5c5253959ce0f98079228d0b0605b82c0ace3179430e861b0a9a499c89385a1016e0e942f2910f240e4b14b2486310cea1acc31d566f8af215d428b566d828a443ab35c27904da3ba2a3fc01328fd59a600a802301b13ffe87e82269ffb143c28085d49ea70b8416e8f529cbb3ff47ff838d1cb9599e03f807d1395599660e864518354cde18d9336aca3179489d96510545598e28284fd0b0d33be96282d299db33bc324864519d95986582807914f5597e1ec84e8ab5b56b489d40f185460a940788224acbb0a0406d565b85c23d2a318c6350c621c0ab2cc6750e0618d422f56579a1a19146855655850e5542b29c537223159460768266ac9f52fcb2583cea573153c112510b83da07bc4e546c98e0a1a9c95c910b0d9159365688a4500f22eaab1fd63f07b245f2b25c7e30f6d58fe2f2963f07b21872b24c62b0c521c0ab23c65b08ce1982b22c229012959061208094ac7f1794297861509d21a84b1e8f73054558f61219214836307bc05d81b0ac771ac4193530b8e1212a432486a7261613728b8cb270dea1a32337c52f0b0111360a7818122e21132336c66f0cda145ab1cc1e9078158c61ec915ca67307cc99c4a0580fe2812b0dc70f2c35589e1d183c2ac3707dc1e684e4ac2b0f7407581252c260f7407593bb0bc60efc30d861d280615349f79112ac270f748cf560f8fc2201ab04c5e307ba03ac887861b28e60efaaf9c5550e052f2ea82858097932f2c5e455f1870e40daaeec71b0bde0a9aaecc40f083643a2915d3b5005648ac02f82a6ab8b42d491095b697932f243248bdca75b005400e80908c1715842ed860b27592c9e3858b26ab87128c1f290e4ab7b217436355bba05a413420e8f46ab6b141c2c055b38ac21a3285ad0b5215524ae493892b00553a96752903120c210847a5559d883a40baacbc4fb0a0a173a305d53d0c15563e2518643241901961c08065077d563681883931ce9561e8189055082e3d2aab8c04d06c955a62ce85ce93b3073c0e689d8aabb1bfc30c4b358e160f1c59a555989361382aa0c5770af64692a9fc52f0a0a16748988582aa43090ca9b551d846e51729eec59304f64f72a83c5492875540e29b85cca5930a6c9644ff39dea09cc7f94ff59dce3fd28f3c1c523cd30ce3578c32a163183c85854f98b4a5472a2ec52728b931063598c40a9871abca6154f78ab257628e1c03923851de61a78778a81714bca05525d87964972a73c0612be51326021811f0991303e6078fc6a9cb154cb07548997723c4c66d50c38c1e430a264c4c901b94e7e009801b01253fd69cf8ff504e63bdaa34c0472bf9514600a801d012550ce29785d0a84f14dc9e152c980be4b229ffc35f251f12c4904c8090f6d3c0620c8f00a16b43a420b8fa691074a3c44192089d4b3a947a8841b1e813a9620f841d206d3a5e74b90d7216a0e347524fe18fc220e42de4eb39d6608ec1168fe09f7b154c11046098e1e182272ace551f794e7e13a8ff4a7374e549c74b3383e2053c5995395847639e2714c41b06bd388e71183851c514e461c98387218d4e2620d840f1d613ace729822f1d654d9629b8aa49cab08dc72a534b8a56419a9a4c52121e542a629085270a5a42a2964c55304454aee83384211e9d4a469488e371c7e10547235291a522108420b8eb0a5233a4c20c8e8aa3cf012421892429f7b3ef48f38e769f7b08ec1168fbca51f4a3c90451e19e8a3d2c7a091e11e914a3e20c8421205d49f60099488a3cf08ec1178e4a9c93398c1178e489cdb39e413a8e5a98f331e481691e71cd531e663c91e7070639b263ccc791ce1479e1c583912051474682882751fdd430e2a4852f0b09425e84b8e71209e0e4c8165097a12e0e3c1ca8e6aa12f39dc1c890328103014c040503da07a39dc73683851cd540f69c8838d072640a27f6c993078e265a7d8c5e7233a2db27c9c4c509d13c4e2b385651a4d3c2611d822d1f613a8e14d8d369c8b))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3c6b45155838a057a88bc6f70dda445a320c4f70c8121be3d983450b2a09d43b086418c8221ba74cc519103a357c02091c69b231ee44058d911abe356c20d93d29b231ecc38984ff0a32136401a8df11b22106c2108e051b164f3cb438dea9b231ee440585191b5e4f4c6c8810b1b8136beb40810b1b8d33ae00585191aba33ac706841b1b22042c6e14ceb8a32002c01a8df11c0e13fc6d792051b1a10842128cea9b5f135c26a847d1bf220743d987b50f7e1f841b9839b07a20f3c709809f014603dc2f88d731b5e0a1406d84c30ba536860c7800b1b4133ae26b8cea9b43455427f851909b23a6402880611b420d5c3d987b90e261efc3f5880b06ea0dcc6f193d31bd237946f593f52489481621892049b433a64030805109b21054a5f87b30e260dd46d08de89d333a6498d9244a7eb10c4a4053d389ae1354a515245a2aa593c2fd91f785c235f28aace990a3201046f894bf0f661ef43df876f0e2647dc2978e09248a45549b0c2e11b1d4556281850109ae011409e802b01320e6c6fd80ad016e35d46d8915504520232922c4d900a201841ba8deea3ef52fc3d9871309b20b846c691f700a201841ba8deca3ef14640208df11c0e0114a5f87b910161ecc3df84d709aa47dc706841b0966069c71a51f78a06140427f84d7008a10c409e9205005611f404c839b1bf137c620a8df09d3303dc28c84d5008259fc1ad4df186ba49146f1c4d709b2188c1f54d9189aa0f44b2583568017140c280851909f6135c26c800b1bc60e441c783831aba37b4ae4806127da114470384150c460fac38c87b91be203ac1af9151005a00ec6c68d911ae537c6047802d06bd378e0058ddf07120e546ea8d5100c237c46f1808e9be3002c6ef83891baa0e546a884fb27da11446ed862300c2572426a80f701d637c46db85ff1d321fb48cac7e107a93a6626b84d907e60fac095812d081a4d846c04df18a0614040f592cf1bc701143d8457d8c46135c26c83f307d604ac096840d27a63602005c52f0afa378428c800b1baa0e2c6a88df10eca1db43b487bf0fce20ec1b98dd7232a359c6f18e990796518c2de8da50d86377414081c924e53a6626a8e98a32b13547058e999ba60f52705c1091b6d37c62978de109fe382c6b382e128ba360416e82291be2372c04a805d2c663a62705c52f1bc2140c28084ff00860b846c08e0b1bba36cc6ed842b027a490c8fd81b708aa3cec9704db389ae136431184111b6653cc1f54e0b838a48c26d9c4d709aa1b0c20884b0801715f43d8857d1b66376c2978de109fa146427d8e0b1aa200ccae4800b1ace46540358d93045a47dc3b2820504d609d416e8da51eea372a8fbc01b0092188c26b84d90fd60fac20684111bba07140ae400b8066188c26b84d9020a09fc8fb87650eda1fac39983f3001603028fbd45d05ba08a41168dcb235e364a8cac5030a0201248ac8f3b0055456609d8e1785ba372a705c6230a5e3784281850109ae136403080451c16359c70b802b02560fcc3f787d706e6375c1da91289c2f13ecae48f3a9c2b02b40154e0b808a188c26b84d904fe00e46f887650eda1fac39983eb07e61034005812b22b203126d9c57d1b6537c6022968928b9378e13d8db69ba717ec6db4db389fe4f3c3d8c2e11b0115f61c883830f6213fc27d84d709aa15f46a9804104aa35649e784511a960e04210915100361ee48fd880b084a528c6ad425589ae136412a457d89ae13642be80411b4237a412ac4150c4609544184da185c2360c2158d77827a542a674c41b084237ac8f38d828afb140c28084fb27da5724030845119d235dc20684211b125424022857d011e11cc07588cd1b233cec8ca4d77808213ec9f6845100c220c43de87b50ede1f846b08d6f28ba0b8411491f71b113586021808f09aa03dc1ea85fb1b7d33a628c84d709b2105431183eb0e321ee47d247b18a5e146427d84d709b237bc6af93ed0082114470484150c460d7c12ad24507d5063e0c7825486e7135c2c9839884ab09546748e14831f095470a818f1b22382c6b080310fd21dbc6e494b90f623b6c6bb8db304d609ec16d80ab1c2e43846e94255831e36447058d6100625a6c26a82550452090c6e48da10216014c1e880830e521fa212ace0b1ac25a6c26a83730f861f8c12a83d086e70dcc6f185332d361364350963d0b0e36842a691871be1382e1b98de3008e382c3ed8e149c175a6c70587df0e265a0c3f3883306e6378c023818f1b2238446f896531c2e17d428d93f50ada5a261148092a7eb15046d08241235e0b6c6e94e1189b24fd2705d69b09aa0f4407b8ce921323852674d69b09aa5a221b9c18f1b2200fcb4d84d506e614641ad87b50fc20f3c6748e150a5e5a2c70b4ce9ad3613540c78d91007e0dcc28c835b0f6a1f84b444373831e3644b4d96a11c1600fc26b84d52d46384420e83590f661ee43da871310161f8425983cf07a2069c0d585f101ee35dc1b98e150bea1c7470b437389b213541b98df10a9a11442c08cf108ce33a2b51c18f1b225a6cb508e0b09aa5a8c3da87e1079e17c4b538e170bea5aa470a437389b20dcc1ba91870a7a01546d08585048a3582b54c4d709b2135466f8ce119ba11fc2328bcaad4f135c26c84d519be338466e847f0976114c96f8702ad4b027c1cd56a3831e3644b4d96a11c16) (q (ReplayFast.packedGroup 6 0x14742ae83c5071e0a5c2be87df0fc21c4c3da864122a20d5c8e3881d0836105401d83d1073e0d5c3f2841519d237a2320c3891c210d861b080731b4e19027f0d4ef07760f0405680f300553b6638987eb1c22378c6f44e998b3e145a6d3cda7081a4a1a70bc2e11b15382e3f98de29b4f135466d813508c23382320c0730016063c1b3936089eb002c8bb407386c201cc020818f0a3a13546f8835b0f661ed438987e11c220f3c2ff84d91b7213d46df45b3807602943e9835a87a335bc3208d691a8e141c9f7439f9ad637dc6fa91e71b09028e26b80a30b320e7a128c5d10baa178c35787030cea1c52039c361031e01cc6a882511db60b7413582e11b9636040fe813b07a201240e19635225e4e8c06d4251847600cc0c784d90eca1c4c7088dd504a2376c27ac45119b909463b687270eca1fac26b84d90c460fcc0048251010501ce1b0818f00e6376c3d8842b1b4e13d2039c18f09ae136431182e11b0201cc6ea8e110f8a1c646f183f3081a16ca039c061031e188c26b84d9078a0114047807307e604ac705407381ee13543f687e100e5382e0228061011e0d3c0998dcb03fa00ac9d1815b019204921ebc5050ba10d86005818f071e0e241ca80711baa35441eb8da71bb60d8420884191bba36040229159038e05726d3c451080e385a2d9c12b2a150f5e1c7800b072a01c40c783d71bb610ac6c082e1031d0f5e20683619bc61fd43b788210b66359a038d11924ae4f0c1b18d4700ea36ba005c18f001614cc29b83d700e2384c1ca8d5f25b610fc9b0407186c214cc27f8da71c0e01c46d995fd1c19369e213836525b6004c6ae91fb071636862288dec9b23164c1b991210b6d35861b9968f27a50d862fa83950712146427d8d611b22369c1b08daf1b42374e2138de89b43103403093ed084e35bc13f80392bfa5a646d0880b27a536be2138d589b4f0d9496d800f1aa64fe46ac4da188a238126c8c0711b220d926b0c3950712012c9548d611b2357f46794d61a552109c206804b2bfa35647028de900c24f4cb078d6099e736cc675c2e1087e362a41cc23b0bea13541e787e10fce20e441985730ada191427985b68afb13541b983cf0fc21f521ebc00b031e15f4299853707ae33cc1e2861f0bea33aa679c3d70a6e14cc1e28dc70c3e17fc675c4d909aa33cc67b8461255121be00d815c8f1704ec0b043d787ae1e2c1b2804d0fd30b846b1478b8a6e35d426b84d9081a1e2c3f58de31ade33741fa8cde8f1717d426a85b18fbe0f3a1ebc5370a320f5c6e3856989aa17d413f83cf0fc21f9c41c88330b7616f427986450ad115f600585330a6e384c1e2861f1b86151e2fd8ce287a30f446b343d789aa17fca5c81092cf509460858db680e7151c1eb400b84a201cc0c7878b0a5e377c005857d07a2359c1438c1287a313541e888208afb1b8c2978ddf0016135413585b11bae174c2f883cf0fbe1fa43f5876f0afa359c410d4b91b6d15f627e857c8b6314bc6ef800b0b611e2e1288073031e002c26a8de10f1620843ef8dd3079d208627e87bf0fd60dcc6eb857da7e615f46ed478b80e61e2c6b343d18eda1f9c70583d08f1701cc6f0818f001613fc26a878b07a21fa439a827f00720b84a0c82dd1b0236949ba8dca8fcb338c1d986168f1701cc70547298c92448a128c073031e002c1288ddf0a5e37846ee86c30e5236da395c26b01b51ca626a85fb04f63f841e7471f80923602128c07304a2063a312c0492d0916ce17082dd1b0253246e542518016377426b84d909aa09446ed862308220fac3f687e1079e151e2ff8db684a313fc0058ddd04a237842a385b30c4a359c09a84511b6e3754a5c87c71c211896a01813507ea336a2d9c00b1bae16c66db84d709aa17fc1e787df0fce1efc419839909e651322a3c4ff0016377420f8d81279e13d66ea853f1c221c4c417944d1b6d094626a85f51b660f3c6ed87df0fca1c4c4058e1127a6375420f93cf1b0101ce0c7825100e50a5e26a85f5079d094600594bf0f661c4c708800b04a2593c2ff8db884a3146400582510082593c6f885ff1b7d0946228813589b23372052c4d72d4901ce0c7800b09fe3684675852f1d321ecc6c887bf00e6357c1b9804104aa35546ac847d240a0b846a540738f6a1f8426a8daf07a20f3c082810b01ee1ecc3df83730a3200d46f884ff09fa02940398ed904d609d417081351ade49146b14135852e36149f98d88814b0b8426c87b30e260dd407b87bf06e6146401a8df10f7220ac3de8729068a13fc0ec81df03c2151c38f8085045208b412884f50c4a21bc8aa80a50e2204d42d8826b28c60a5e88b80ad0156369a128c2dd0f16078437c82970f52136438983750f7e0dcc28c8df10efe0d1437981d903be0c3c2d985b1026a0034052859504a116c637c86f710ca20842d845b38df21bdc0ec81df03c209d42d980a50ec21c4409a88208e3f1efc1b980351be20d140ec81d303be078403c8ed904ea0b7405287110e3e48622a3c0f703a6077c3a4818110be136438983750f7e0dcc28c80351be21ca41a284ff0df21bdc0ec81df010a08a411685470b6209ac2d987610c4a1cac006809922aa445ca31cd6f248b4fd46b551559b0635fc8d78d78a22f071497646419ade49146b145b18a3237c41a284ff23ee19043b085b1222e10348aa8d6f248b) (ReplayFast.packedGroup 6 0x135c26c8d0e879f1194038800b078a26841e78d052cf2135c4c8898f0776115c1be91c0879f0f3c005846106c62684039818f09ae1fa46ef84bb082a337c70383831b4134162f1963693430f3c232818f0e5f191c3248d2a8e3f0eec1df845106fa079c1b884988c4b115c381448b973a0eea1e7cdf108ca11840c784d71a0a12ecb2b43718d661adc28b42518bc60efa038c3c5079e13a476c83cf00e6063c26b84d5091638340388ddf08363464683846307ea1c7a038c48b00e6002c87c83cf00e6122c706800b031e13540388e07084e341c88d841f009a3632038c4d5079e01cc2458e0d09ae34641d089931db20d44005818f1b6610447098d071bc6094421f87f506e209ac57280711b1a1cd403d88548917002c26a83c509164f8c929807119c22b9403d812914ad122e00583511db213541e78073031e0f1431289a10e5e135426b8d190746264c76c83cf06a2002c0c783c508a2100424583f507fe341ca778dd308360f046c58d7101d647149708d5a9343135426b8d1913262684228840107ea0ffc6838fe11ba6106c0248d8a93431354397c72f1a0e105420d8e048e5f1354231871f88922b94691814b1b5d189676c83cf06a2002c0c783c51bba1cbc6b3871f1bb618946d98de08e3f135426b8d191326114420083f507fe341c7f08dd30e3d1cbe0c78351079e3b6426a84d71a320e846ee872f1bc21b0c69287e38d5e1b92397c4d509ae34644c9800b031e094413582831b6e499c6d2852b0072042463d941914c61cbc15891948c4b500c2cf835109aa376c20887e308920a1c31247e393421f8a76cc4d509b23b6468850f9a4ae35ca76cc3cf1be30f142744dd38842107c6ee4daf8dee074c0ef86ed242d33ce6f683831bbd33a603f8714931303ac1e0497b88a2360a3f4ce0d0836107c6ef8d8d0afb013488d44858a5237c21e7c3cf09ae136427a84851a1d13d626c84d51a2112161e7818f097212ec26c8d030c92345a1e7c07300160f141e7848509ea1fa41d28011016244646ef897b0afa0f024bdc4d709aa1bfc2f18bcb08ca34623f4c485079e1f9227ac485079e13d43f2c0b507491c5637b81d303be1bb48a246418e020ecc22f44f589ea11541e781eb0162543a27ac485031e135c27a843b0c821054682464189ae15f46f4838319bd15f622c949e89eb063c24283cf09ae13548ce83a5016213d46c484211a32118468244f58a5210546f187190f7254642948d63007e07ac6f88459070635a2242c3cf00e6063c23e8483090a15f41d1864108c2119425e84f51c0e10546f187190f7236bc0398e0706a2002c67487e50bae07ac1da83b708be596438a47e5831e14a4039802d008a37c43efc3911ab913d61a8800b19e60d44005818f09ea10848a88cdb13121ecc1c187e10fd6378c3f28de889eb362420a84f48c83063c00583cf0afa120c1a884d50fd2103421d846312f6378c38c87b90c82374c4c987e10fbd374e0c787e9081a25ec6f187190f7210ec0398daf0af91906039800b031e13541e288390c8236be8a88d8c8c831604b1b87e10c8125ee3f484630afa120c23e83cf06a201cc00583c51c0e25ec6d785812c6e19062a686409b5f0d443ef897b89aa115c3f08de9070625ea3f4c3a3031e002c03983cf0afa120c23e85b1084210546c487e91c0d369e07591ee8fd313544c987e919c201141c88d589a5f422c67047e3850e09422bec48308fa0f3c1a880730016063c2be840d22ee377c6ed84191b021f8c23284bd19e72f2c2f187030fc233a600a802702b91f8e3f1818f001601cc23e857d22ee376c20c8d811bbe120c1e7835109aa0e8c41c87e10fd201146a88ce107161f946ea48399fda25ea3f4c3510fc2175c22f87e587661c0a3f1c57d081a120c2f194aa8fbf178c381457d8afa16c425f84630fbd1f862a586750a2d1f7e26a8d23031e19146924641ac72582a2d8c4d51a0d15f624183cf06a201cc005846108ca0d8c6ef84f5979654144c485e3258e145a1e7c3a10b46169c282800b079e13d41b185f100e6002c0c784d709ea0d8423285811bbe1c0c2298d05082a381a27ac4d709aa100e2308d18879f135c26a8d19079e168c2cf850500160f142329442879f168c2cf85a700e6002c0c784d7078a0d8423086170e0634bc2298e0706c610546ef436189ae135468c429788a2109423e950f0a1a100a039c07309ea0a5c1b0818f079e15f42138cf31c0915f614b83cf06c2063c28e800b06d215f46ad43cf86c2063c28e83cf0afb0e5441c43cf8016063c1e7840d083e0da488d804d1a950f3e0c7851d06c217d43618d911b660f3c1b6800b09aa4f4c403880b0fc220f41ea85bd01ee15a46d78d5524aa0b8413f83d08ad3011c95f4297879e063c1b082970bea16bc28e855d09b20f146ee8db30d86376c6c884511bae0ecc30b8d12879f063c1b082970bea13542b483cf0fc637521e7c3610bea15a40c7851d001613542be8369079e1f7c38986411072354a2bec56906c217d40c784d5081a109c76c85b08ad315a40c78361052e002c1c483951baa37ac6a98db31ba60da22b4c18f06c20a5c005856907120e546ea8d53086e0da22b4c18f06c20a5c28e800b0fca375421b85690af91f961b085f509aa1f8e70887c30fc60f3a2bed25b21f21fa21cfc04b015a035a14bc5f50b5e))) (q (ReplayFast.packedGroup 6 0x1022977c6672b654bae27e850d0cc1460611d9180a53f14bc30a85cca4f3106ca8c52758a0e13fc2c3526188a619fa92dc40d02be3a9292ac4ff0b990ff60c5830a833b06741fe8492a48b0c5416c5219881e074290bc0ad239e17ac2af41d18a5a546208bc0452d19044608881d1022d47c638783c72bc91d0619f81690e811d668f8875910e547beacb91b0a38b1b6438151958a3e45661c99438a2ab13ec2838660a28b098488bc0af0ff9232e27481c911991cbe39796569193232c464802aa1f3167c1d24e879d0e07aa7f0c5110a0617527acc6fd08bd3b6628585030b013a667a9906f05b63dc270fc50509fa160a70ac50b0a06160a6f8c5110a0617326e9c50509fa16026d7c53324c1368690986189a73040c0604d2f8a4e5154a2e4d2daa921db268ec0210022056a687c5410ad9341634d927499d344a4a8541cf839e589266fc5950b7d1c465ae8d0d095a341a04ec09d0e2130ce30a85d295ab0124a1e4a65825a106431183f0946728cc7b084151eb128ce210841720f528b60ce814893b3519410249b595320534586498f859219a4353898f2651268616489d8931f1e643d28a2c90fb0b249d0815314661ea23fbc0f529ed1f7e25681f126191d6e36386f10c091d46251847a8cab038c3ad464f8caa193c28b45ed8bda1c0a38fce1f05ba38b238ad2130c3919060f892788343068438f448b808638521e7c5310b010ede230865c826b01c41e0400b89aa122c09a800b076e10e468343b78916135426b8d190ea20f141db898f08a229921dbc75109160f3c0f383b719be1bf42298494879f0e843a8848b026a002c26a83c515de190437f862b13260d4400584d5078a145c29c8531079e341c6708d210caa1f7c691806f0ac21c545724641891604d426a8d070ea20f141fa849503ca1904682475189ea122e0058df10872122c09a84d91a05122e6f8800b087237c400584652bfd108e1ca9582876b382420b8de0826b0ed443e8135076a002c20693e908de1a4434d89a10fbe4fb427d85070bd652bc33043bd8a9a4fb21dac4d7076a0ef41b084651a390ef61da83bd06c10f3e29a85310c2d0ef6206800b27d2122c1e283bd09d2126c34083b501e603ac0f4800b0c7a1bdc37683cf0aba1a1443287f7136a2b5421183832132354a211c5310c7a108c6a883e3011e117c03980150dfa18a433c8751227a2f2a56ac391071637524dac6f709ae074c0ef86ed2c5a2b521e7c3bd078a0ed48ae83ce89170ef41e284e90d020ed4075840d0016135c1dc84572c921c0ca1286d30cb214c430b848a8fbf26d43ef8dde876b103400583c5076a119427484bb0cb90ed661983c5077a337c1da83bb07420d4433c800b2c92103400584d527d2264c28b853119d10ed637e845d0769337e07581e9078a1c0c66f834f06fa002c26a83c513260dc429a85310c2e34ba66fc45f09120eea619c3bd03d2103400584d50e0217ac2f383b908be0d4c3168c3308ca1a6c66f8ce993423382619c701077a07a41dc845f001618b41a983b70bc6179c2f580eb03ce103431e86f303b2074c37683c519d24d5461991df19be26845688b5319e6339a674c5e309aa34ba1decce910fa0f14577840d001613541de845108ae343c1df8ce113264fa4696869b1a72377cb2487510c2e37842fa8d209a730e3c703840f0e06120c7064d2d80161034a57865c9a1f103443e8ce9077a114400583c50dfe0ecc9f8898f0dc2134a4dac38f072a35421dec00b09aa0f141de83c119c24fa44da869b1341341631283c099d31194206800b19d21972679c4af25de20a2674c87d078a59e266fc5392236005428b4bd38a621962577c5eb06fa0f024dac00b0bc60ecc8ef89a199e60e3c1c48dd490fb002c34f887d09ae347243ec6ed03be074c26b86f7001618f443e944115c521f626b815115c51d461a885351d311c7e0ce802a876b079c1da84988917337c52a83cb1a350f3e26b83cf19be135c1e580eb14a90f3e26b8d1a8017135400583cf09ae3462039c3bb077a1c04038c1e908bd002e03883cf00e6122c2f183530016135427a88391341122e26c84d5078a0eec2288d1080e72bbc1e78071001613541e284f509160d3c03983bf0e3e079c4da86af093101ce03886ff27e20f141e784f50916115c1a7898f0346178c37f849b00e60f3c00586f303b2074c26a883916c6330ca77863b058e1e4443e875095df34140394a6587760ef437f92ea931f124424986ff25e1068e0d1929e831f0fd425f8f0c80e7263c1e784d51a0e118c1e2800b00e20f3c039818f09aa11cc3c08a65077e0eec0f3834f09261c7c25f89b494cb01cc1e7878108e6063c03884d50dfe124425f8d2480e70f3c03880730016135c26c84d5078a34d4696912708c633d45778d3919d229945e983bf0dfe178c1548bcb1b85063e1e7818f09ae13544c78d0f1a5a118c3228d3894cb135426b80eb14ca01ec38a4d0f878a002c03883cf131e135468783bb069e264c38f4d0f801601c44c786bf00e6063c26b86ff0bc6343c23183f5179612446fc8e07086e378c6ef92df2726384a687c3cf0b6126861ff94ee931f136426a8d11079f13641e7898f08ce26846878d051a05343e1e2967909b2345a682c649031d26861e787e8931f0f3c0c784d91be21fa425d84b91a2a345c3218d028fd3) (q (ReplayFast.packedGroup 6 0x3fd44a0891d126e2494382864509ae263c0c8892105fe24d4914866726de216c3d293b906220a3c1498fc0ad470d341a981c92d45497615d925cad9b130493156af869e0d4c33386692d5d5b2e2b095d2ad87038cb6148c386a20d4c461508d871a0e4c846490d869e0d4c486949112055b2607583c292d31a9c3528968ad8f0d04b615689ad120a22b62c5db2d8742744a756c18052007c01280171191252e84e894aad7f136426b83f295ef14b457b56bd84522c4a8a6d14d09215156019852728aa0812b5dc525103946ce2ed909d129102168d9808490ff151443f56b9869e0d44b4d56b7869e0d442f183d907755ad61ed8b6ca64b469c99256b3850249ea25dc4bb2d4d035606a8ff4a9b707cc03c94daad630bdc11248c391aa068c461496586a20d4c4b281a312f15abe4ae949113491d064c687412d5b52444ab56ab85b642024dcd6ab13661c3c4dc56ab8e161c344d7490f921e12844895021a0420b7483056a9866e1742b53c35106a63c32b47c6a7251523de47b968f11e15a9678d8eb502064182b51c1c308915a860a9864915fd42f625e9262a13b17bc1a7835101ea0f0a7bcc34d06a63de484e84191ed53de61a783532d420e1485e84171ef15a8687184171f3d5a6e2f183baad1f22cc00f834d002e2234047807b2c7259c474684171c8159c6209840f1c6d58e61a683531c7e3ab420e8e8aa5fb1a6c9ea526383324bf2847c38d211d432e1a7835101c6432a4acc34f06a605a40b58958a39703d4422495992b252444cf50cb908a252a806d0cb10f6050c0b247cf8c8a59aa2aac7f705490e761ce87cf0aa93f6e2578b6296d71c6c97d47cf812a03a41ee96712bb915562aa8589073a4bec18092628aab0e7497d855501291f36009801103820692300d08b175515561ce855500c201bc1b6960d119a40348e583c50c022efa3d7c70309123f32306c6d70e0515567ed871b221a05dca7287f70f9e40348d7809500c2583404980450aaa0e741b6860d074e472a306c095119a499c0379127078a07ac18c87030d4618345748d230f9a3392306c56316d6219442d87af0f4a0e5c3068cb8abbf14d4b1c500d860244323e6c1f50f991f3e7ed910d06020254030960d012601141ce806f201a349c466836d23960f143e795df0ace338aaefcb6b10ca206c3d795a9072e2b623e7ccf70ace2dac3e78396a01b46bc7edd2fb07393f36318840899d3573418e91d496ab186c30e854d24390e7604a94f700c201bc1b680f719d24034049960d005a011cb4784db16aa09ac0759659024a0f141d3839d0c032a545e08bc30c022eaa1ceced71f9a3f6c04f80c10e5a1cd4a4f87bf0f7a5464276839ca93f10342394bed88a211225aacce905220184b068b552d3615541834b55ad1e136c6748b55052201849ae960d201a01bc1b686192bbe2fb47fa826108e2116418c937697db2e3c5c88a8b078e18060fa860096ab33a4148968f00c2583480694f700de0db476b82792d423f8c30c8b55172a0ac42fd870f03ea2fb4b3d8be096ab0db460c8c491552527c38681f5187659ec22c8b54ad4333a414896a08aab155433e93ecad430184b06969b0aaa115c9f6569ba38a03ac09283dd0ba55a6636c92e8ad1f5a3c5df968f2d320184b0682b101d604941ee8d20ad3331ecb47c0612c1a2332aefd5df17655a361568b008c031c3c2b08600ad172c1498f8ba6abbf577c5c25689865209a2b3dc5670c01596607583dd0249403667485890a9a178c2c383dd221d33a63508ce89ca32f8c5c382b1184d33a6b3d8e5119d25a2cb44900ca51712b40f8928aa01b0eb4b428703023e04741ed8bbf17560184049804506025a14037900d066e0ca419a82892c9e1e0c2e684fb23a657249f681eb08c6121cb2c500d971e2a2c8068b80ad175a14b3d8e51023e0eb413587032d123b9c36c85d2ad134d74b428e51075a5a0c38156858aaa19c49f656838b520c6c1344ce99ca2047ca7b80611dae09e4b418ce91fb60e9c7285683805a024a674d4f71ca25a046748fccad0301849b34ce9823e3b5c04f811d01ee030439a87bd047208ac296835f081a1a7c7f2842119d23caab3fc47f0d7959ee1ee8e50acb32ee45e292f5160d3b5e11582391dad394603080eb1ca1595e2448448ac9f166c2ce8702ac9705a49b8543189522f129dbc4fb28614c3e29693b6943b28749875639a3da145c2d082a4ac6f40540a98a84a84313f4a105635a66e1c0ab12c83b0b79583e1e6931eab37566c54a49fd973e0acc4fe55ff8cfa0c1a129c27104a5579601d835aab67513496194b884a70a342ca917f000e094a7f1c23904563f8a137c26f2b652c960a28b24ab6700ecad94445888a55caa51c5a1294556ce0849418ab270a0c9a84fcd847208ac7e64fdb847208ac7ed5549807e0d6aa84c51f0a820dbaa79c2910c3952ae2f282a8a94752c413180af054d527e0b595932751520607482a69e1f3c3c1b2546581d6178c1ee83bea6d7168414294ea8f9b0f1c7e388170f9a0f1c9b55463a8c651944f5807f1381519603e807b1515518e5c28a0700f22a82873c67d21cd510e81382db1ea147c623e8ccc8d7315848f843278d720c9a7c0cf8106f150f62d38483074915e62bc866ca7f30b0493353938a0e13fc2c05375844a47d403182a4a65314cc8bb52f188fa) (ReplayFast.packedGroup 6 0x1b1646e807f122d185e1808024894b176445b84a5118d17662ec889d00f2241a2ecc07f00f62242252c07d111112761409336867b0c1400f801701250cce81d8387205d08061c99004832306440c5897911e25b3485e846a835f0d3c1a896b4810b03848654073806a0212012c073004a23d2039c49d00e60ccc4b340258bb206340128995035e08044c540258052007c012801711920d3c1a9833d2922127403981af12ce262c2ec8957066605a447a81ed029e12940c6926d0301182e252807b1c811776014801702ba23da19ec5dd067a0d3c1a896b716da266444f897113360d4c2b083cb217e435a2eec99b035e0d341a983c507b60cf44c5898d113e4274b5b8949133242fc4b882b30e161584305909f0836139c871433d835e0cf44c545d980e60d441a989670346264224ec741093a144c28081af0cb2266c1a6834f12e217644ce86432d6e42fc5f845d992e212742898501035e1964039899b069a0d3c1a8835312ce26740d186432d6e264485f84a309ce3eb219ec33d220111b61a0894a867b01cc1a883530346259a100d61d133501ce4cd87610e0a1a9c2898501035e01cc32c833d069e0d4c2368201217a262c4c8864309ae128c3c89491131a199cae1875110021ffc3e884e710be21b43d188270d0a1b144cc85d90aba16bc30b4201840223d2236c761133606bc1a783531316265423694910df61772236c1af08d91e464cd8761131e255a2eec029003e009400b85dd119108060d385130a0206bc0398659133600a41a6801706a6080426887611322262c0ae958e8ec301cc4ce420180e60804353899c84030d3c1a8835304021bf438086038932079c1e1420186a20d4c10084990dfe1d840c581af00e6266c014801f004a005c4ce898b113e1c1432181ef19e62322100c1a70a2614040d780730cb2266c00f8025069a005c1a9820101ae180c4ce898b113e12bc32196a526364832301c34f06a6079422f849b090e1c0c2ec860284031d043c882008c0701cc4cd81af133a262c4c687050c861364301479189ce34fa100c7410a2614040d780730cb24ebc85f81a7133a262c4b884af04011d060d7847280e701cc1a9911311ea01ccb53849b0976266c24e89950e1a07c49078815234e1e4207fc4d5069e0d4c07f8740893b06bc4c541638e165b2a039c073078a264435484d702c60cf44cd834f06a60f6c84e96b7129226644b8889f0bb60acc3858561093a1fc2039c16309d2058c03996b7133111ee22d867e80e706bc4c589911336126c35484d7067a0d3c1a883530f461f4423d807313191e8e385834f06a646cc413849d8cce19a4b56898c82c726444ca81af093a262c4cd81af0a2600a4280834d002e0d4c19c84cd0cbe058c628449d893a262a37dc66912ad0d0e7ca84151ecd0806014834d002e0d3c7d6815d1ef106be4cd8201035e0d3c1a9834329221bec1e296c12b7e255a37dc34f06860d441a9807287cf07d4ab6434388e208061008461131906be10081af069e0d4cb5789a5292223641f3888d137226bcb62834311f21bec3a688650d1a15844be46fb91b207b41a78353292225740b48ff8868725741a189a709ae5b1cb57833312d61aa416486fb0f463f42446c35128c90f9e46c834f06a652444ae81690686269c45381f307ce1d14966897c87cf229cb6184d72d8e1cf41f38191066625aa411c5e30c311fe6a5586188ec30d3c1a896c887cf23e4b6388a7031a5b0c39e4343897e5a9a171c07b2b05080e069918884035b040d78339035e208c446820103da23d2100c66702d6005c014815b112a4274012850f04ca1afc206834d06a606043a287470e9a1fe43c98865272e4ea445984492d4e18f4a14868b0e160d0c497834d06a2080c10082e31e663cd41c2835d08ee4a3a171c34d040607fc100826d05c60f9c1c28f4087cf0d341a8944b105e20cc3f587bb292e0d747b243438a7e0d0c1a683511ed63e1479b83850a3e01042cc835d0f661ed43b0871707ce15b40ff8936916713144ca4895869a0d4c38681f52882060431e87490892205caac488d829a23d2411c337035d1a960f681f3111906be0d7899c86230cd40ad42939e620b7479e428f8656056a0d7c2930682144c280850f0a1206bc470828f0e0a56c442d86a511b2118446884d9112a208c9dc8310912b176cb5b88dc8d4b0a3cad888651036216c3828341069e0d4426a893311665b3446a86a5093e208c26e85d9078a0eea0d7c89511ea0cd40d74895869a144c280865b06a6005c01481a702b611240d78bdf05260a2c44a92291186005c01481a702b605340f6830705ca22ea461c01f0a020d342848017069e26cc27389830b0e024c74448bb8e0a19147a89429163e243244ac34d06a6112424d8bdf029a07b417f88950e0a19144d5942912ba11844ad489592c24c9c194896e86231a944614293852606bc84e88bd0c8a1c141a78351128a0c444a78461129a05ac9b788650e9a4ce4b5a889486234274499833511d90a4e84e8950851f144c280850f0a120d3c1a986670cd22344a4888c0835f144c280865b0052143c1a68509002e0d4c147815b08920a4c45d894111d624cc0f6814d127606bc25c893685270a3c012850f213a099428080170baa03747fa428f8a020094287909d04ca5b34289865b0a120cac4b496a31ffa)))) (q (q (ReplayFast.packedGroup 6 0x1a7430c861d0dbe0f6448c8911260a2412476c8ed0d3a2372475c99b11d61b7c28583370672035447e91a111d92676182865a933307e44cc499b803a140c0fc850b002a1a7c2c089e893331a74124411383ee044a4bfcfed12fd265628a91db0c35250e9918e68927f053475f492b83fa053448fcf5105ba3cfa474c15b288522e64748027003a008c00a8305127e22e4386814d274a24aa3a8c9430ea2247a4c8c249131b007400a808e80d301a4848498b9242072a4c3c94d0395260e05b85ab04c925f6079802a92f34d6409046cf8d4e1b3a4bbc0ab29bd25d602a810b23f2513a4b9c59f0a6e153488c800f00220e041d283b30fc225c61b8870292df09ec589496b84f2040c0198d2d2a3910d6298843528f525a609683f092cf23440d2496586e20c940d2430d81520c324b0c5170d5a16022b9c1f300f6461459345718ae613ac2b8495d8aa257ca4adc54500b20a341bd8777049d005e00b95de92b3005c97f4579802e15e208bc017022d193e00b864e8917005c2454371802e0dc23f0c0170fc1255e00b8da08343005c0d04715802e1c524a8c0172455253e00b92d2929b005c967494b802e5502336c0170cd9252600b9676928f005cb374945802e4a724a0c0171c89067e00b819e9277005c96a4937802e53ba49ac01729f5096600b8258925f005c9d14925802e465a491c01723d9248600b92e0923b005c94d491b802e48ba48bc0172425244e00b91c0921f005c8d6490d802e46920b9c01702e5175e00b85d68cc7005c331402b802e00aa28bc0170a2d242e0c5814d03da19a40b482c905d61e843cd87570f4e06b4139830a920f320cb03490384da3b8a47fcebd05c23ba247cc6c30b7923de14d828918b123d613c827b1e0923c613c827b1e4123b60fc8e5504525142475c5150a061a7c32d48e783fa07e4ad048e59e123922470c6ff0c392376281850b0b0d21b60f8886c91b30f6c90b48d58e164bba468c6af1449233e0209484918f14c4a8348279d0a209a461c04122a5050e0a19244918314a493c48bd887a4fa245dd5130bb91276055849c916f002c6c348b3801636f2458c00b1bb122be0058d56914f002c70048a5801637fa451c00b1b2d22860058dce913f002c6d4489d801635b244dc00b1c0522560058df29123002c6fe488d8016379a444c5212385138e0f884e290db1c244b9417f83e205fa414cfb11311209e2d28e64904b09ac585481f83da4da2400c709223d15be1c6856e859f18b416747ff83da20922a9c55324691fc629285b68fa310a432f47a3a1ce11c23c8c503002a44623b0c03b27b11d4649f898f12451bee70a8e548d9f062cb5046cd913601e446246a583f2395206ac26b004607ec00a80d48c2f01f403f88868c17145428196468bbb251c2ecc1f925f5144eb348ff48a1f16bc7fa4509829a01e40c344df85c23d3a25dc4570701129638385b50d8d11b600b80eb02ee19f44589377271a02a409243e5898e072a1a9c6cf0dce1b321a8c30501290d3e228871a869b1a443814343815a4a52138c27129190cf6308964883bb414c0d7c2e11e8d06460238090821f1a8430e40ff8b4e0e92042c49909261abc269402982ee19f4b0540258a5e173200fc52906b9005eb60833d094a427400b81f51f8e207c387801f03b607540ee80fe803f009418281f5067a55b40a8814b2556176491480f700de00942898029069a0d3c18082d50d421a7c7aa8e992172395455b80550a3e50e200bc017021e009418281ff1225005e0128465067a043c2528029003e005c2338161035e023c1a184e703220d4423684bb1142256415c807b267202140f992ca83230094233801f002e06bc047834309ce11940c890bd07c90d0e00b802902c20cf426f88c7068625d21a8c10f04d60d441a981a324c65a9c19d433d92e20f1419e410f92e2043c19ec33d09bd0d0e0a88025069a0d4c7c6869f0685140638783e6821f0cf437d892f066a043a1f2c01700520584012834d06a625dc463897512f205441f28f691f2e1a7c20d8f9c89770d340a884bb0a0201ec45183e511491406b388e4089770d341a783532c723ddc1c38f6888db009428985010a1e0d34284834f06a6233c46888d507ca58e4350869f211a5712087c017004a119c014816109ce119428985010a1e14241a981af0bba064408788cf11a2054ca7888d50976198497a88e4821f009423283c50d4a0534305846d133e256445084d9030201ec042874b1c82043c27c460b829a0094232861709761d444d1860b11451d461a994f11321185e2898501069a0d4c330929125ea185a0c8c02508ce177400b802902c211941a98977118e25d40b586a5029a53c40c0897912ca1d1c25d8191234e20a44c346fb8df626523a0c07f1c850cf619e80248df7009484e830524521d0437d88fe8e8300941828335066e1bec473891b17be22da161ce99058642e230bc07b115d129601283050c2e129400f8509044a1bee012801f002e024c36244df804a0d341a786fa894b129430b89171206223444884df078a5ae226fc907116e05a499c81f30e92205c26f96b71225137e26d954b09be246c24d83392d4e243c47346fb8d423a22362c6a11ca912962528971004a1a8400f86170a1208941a6834f0d8a489c37d890b00fe22f410488c08df7558c7ea838d1f89) (q (ReplayFast.packedGroup 6 0x3e4618c80b329613a6e22d81789d233e447e449cd939a0ae4731d0152c6e2b7a523ca4f14924dcc523436f847a0dba72fc1e5033e451272ecfb32abe3a441c28e9a8403397473182011cbd398e1c283871cc51aae2ea86ab0a2d3e96b27860d0ba93e0e2ab96b0810b02142664f7d803625427bcc1bf03d53dde2d0826b0ba13da652782b919fd249674f8a5a802f592400b430d8092249418690fc9ecf05e40f54bf98a6a2fe27b2c13b17e13cd629b85d4922719b44894f1d865a4daa784c46107c13c161798bf09dd3592428b4ee3844e3ffc0cb9358812f09aca628505015609844f6824905fe089c007809686df147c1b74b9793e20aac5cb4ebd844e0922742c2ef280d3996297875e9c93115c38d4e45aa6246fa70ac3d70b01380e79d80d89c0309ac2e949e3827600aa4e6c9cd02a2054c4de49cd939a05344f14dff8a42149c78e4dfda20a419a62fcc6718be41426f9c6d92a09379e1b884909bb31c0430d4dcf8b26511a6dec1a503d536a6170944298ab315481f4da19fe209d482f4d978d4216249d784709b0f149caf44d6da67e5172406c80d107d347e13c8d1e8e6309e43984d1f8e6213b468f4d57a2e623e269fc5270a563ea2696d3a728211cc608480390e6216e268fc109013e4fec2dcc0390b7133ce13f85931a5d06d62c981b499bf4d441328d370a0a186c2c24c83a0224742481d2970172240c1398fee98a30b847c14bf1a58a0b52246c48d0e050c961928266977b0dc424b4b238d5e0692401c87b24fe200a58fc1252a2e05244974b0f872208dc4b74b0b836e46da543c3dd227905be0b78148824724bc091473f8afe48ca301c3a10d6e180a270c33f02d21cfa0c6c1f109c206349928814944b264411b82391d7127a6189887a93770eb438149b98a5a3e924dbc1470c7252524d9c43110a526be294923c8aab53942aa94f6934f00840b049a5836e07aa4d1c9a3134a3e7420d8f68934b103c2088f7093472c8c7d1486986024d7499b8868818f1c3406391412c95266e2f280e9244e266c0f595ad2b22186427d850523fe267e36c85d4933749dc2f28319016658d4a58826724661a5cb3147fd85ee0bd43fe96348fbf1a9c3ef499998262656af08ce29323419411d8e7a931b0a0c9fe498585364a924a6c1eb129a44ba4c0c11912a607aa4b6c65912be18a431589638c261c0a4afd5b50cb12556318954e92a706dc89749398b420a0c131898324fd24ae3179408924f017c1229288923345cc8b149118a0e13fc2c2490b8ece242638b944a8b0713fc2c149058d4258f23c2c2330f0923b617288ec91e710dc78748ef84fe2c4a341c2430d0523b634083068f0b0e4c3c2884a91d7008413348e9870a2c4a473c4390995238e00792f691bf1a6c9a248d78876542a464c7bf0fd63df2462c27519bd22fe13d823728a922ee022815a9173153c2c248b585de0c1a456c5610aca2c3a455c51f007e0d7a454c8190e72044a44cc2ff2621225e52e849f14a9224e5e2849f1779024602180d900320242447d4e115c5222e4458d251a32129c5b1488b91162da424f8b60911712842568d1e910f143427f85d090bb14dc2e84751801e518237dc4832cad1b3654389170e2a186c2bb89448c2f0b84a50451380863cec0154511884e497a06ac5310d3a535a011c023275a035428886170d991446447890500f622d206ac02301aa07f401380150b1623ac0ad83351175008e01181f90a2215fc4c8451185fe1bec01185e3003a07e400a808f0492157428886690ea2144c44388c51662235c1ec84e90c36126c2d786e311c61914ad8885d06a5144e06a8027002a144c03d889302b6222c477489386560ce44b1898f1309222e2ee892b13b60aac4b18329124d144e06a85dd03fa009c0fd80151126144c0ad888b029a0a4c14688e68a270cac19c85128ea303542ee81fd004e07ec00a858b11d6056c19c875103860aacb3586451159144600a801d011e03542ee81fd004e237c455851113011bee06a85dd03fa009c00e8015112e22fc04789530a2301ec2c588eb02b60aac3a84023803a07e400a802311721bec288888e8df7008c45c88ab0df6224e17f8897110e22a44568337065a0ce444988991216222a454c0d503fa009c00a898f0c8a226419588e88df7008c45c88ab1152177415682ff1126225c19b83290a2722b44c788988a23023437d40238046255445c851105fe00740fc8015011a1bec45a45118a22035445c81fd004e007428181f903f6005417f808d1c2a23ac72a88ec8a23008c2ee82b3055e257c17f8914804722e42ee802305660aac4db893d066e0ca44dd898f12d9008e45c82e50a0614440fd802306720cd43a885cf0a25008e06a8027002a056c00e802311e623223a8c339066a0cac3a84901a03e0b7482948fd9dd60b7477c48f3925623ca476c07b11da3fdca21815b02c2070c2068ef904e64c3c21f903691db01ec16e82e11fd23cfc0ad8161038610347758273261e446480e48eb83fa250a45cc01d002a0c14046850303f2142c2c28e551211035628a850311d6178c47688fd23b6196c4ca88b907b20cdc19c80d5127122e628a88ed11fa476c281865b11720cdc19c80d5112522e619b833901aa22e247ec98d133123b647585e30a2a23b48ed88dd0c3123b647588ed111e178c1808901116a) (ReplayFast.packedGroup 6 0x9ac00b8825073a1d744fd8095273e03a4092899b11760f148048f7b10d20a848db81eb26ce059c0bc846304fa1194599427d9dae09f47f14b33a6fe26d42fb91bd15262c145d88b331759388654a814d160d27ee412826b015651e2412c75d04d6209418082910c3209ac41283011dfe46243ae801713f5209677f8824957738847118393157520968c480170eba48cc4128a9d221a4bea4fdca1d104a4dfc89a85670ac23da403d89fa9dff09ac77f8301052240ee97d8fad85321ff27bec7fd054d3bfe97d8299093a005c1358eff26b23c0a7bdc017060d3bfe19581bd29d607ac282948a953b09e413d8a9c8ebb005c13585a10eba1b6419694b100323bfc3af81450e063e0ca514b03a4fa302a3aec26b002e174c974875d0bca3e4419594b1294656447bd475d84d60cec18d81ff0eb92006183867d08e11d7613585d30bca005c30e899b078a58fc2d78f7d0ce62f145df870913e61d745388b032b822c123aec0bb0eba0b844004f7d84d6174c2f28703002e0c1c17b92fa9ef703b40f549f79ed205340f6826b143a1c14322830728521c0c33e89f69ed326fc15c8a989dff0a2c2ee85e50b8e3bfcb2847ad960e1eb45d44f09a6ba0482781d1ff04493bfe38191ff04be0892710ceff1e060e347104ebb85ee1c0a00bc01724cd3ade1368e5d85b60b847fd4e399c72107c20e827b215938e613d8183830643c270dc41d134534c64d18421241933f61368e1a97df3a644d182db14651ad635a851695bb003c7be4a5f99f6297c6804017802e4bea569d2c70cf2145a00bc01705fe40ea530d2e30ae1297eacc8adc949f42e474c838f1ead273628682668f6b5294224845308e1005e13580170bca18647c88249053207ac10a89cd065647cc3da4a4d931e33e24e6c26b002e179430c8f9104920a640f583052c7e273474f87029477277c5278933149928ae5308a5f1456263c51d4ac78b1642e475b8f54948f272452381f5149128de29b8772944f11bc22d81ea939b1b644b2c31b06752556318844885d31414174490986e22fba422c41708423c6233dc14123f519de7618ed3082a3b2a24bc4971eda390c1c38f7a892f125c1c983851c71125e71b838d1ec5097e33d86770a2d005e00b825d84824bea0cad13f246223c437286451a51005e1248215060a09ac17f825f002e34c49bf91351dce0974195833912aa28dc5638395087a10fc21b8c6711e20654784884484bb092400b8d311dce0a6410a830504d60a4498082ff04be242412e843d087e10dc4788497108a00840598f66908b1c6c1358291266e58d4372867f258a2adc67e86451ed1125e773826b060a0a4424b80b7016607ac3dad5c91089125e99b96350dca116c8b0833a84bb005c12f8d31121210341248ee7053244d49bf8215040e0c14135829126020bfc11490a9158e23d467e8a270f6a19a412e847115a625943cc804f092e216c26295b11ed1097617f89cd0022008412e80b3225e2fc419d81eb2b92116c7aa8e498daa1c0a4e6d3372c6a273422b80131f5a16ac4224d3184920854135830505220bfca808e49037a0cac72e9266946f33f45138f69131e32f415c8a3695a74e0c56949cd88a6116c0f58319067606948f984bf0921255632e8d3111e1125e18282ff092e592433f96350e061b540ca449785161774224853b0c62255490383710342125a4b2c28b0bba44fc89792311d0e44a4215853b00220c640d2896523e61242484c9cd02be40223dac055109650e43da82b91211397614c963529d607ac286847a9c9309ac12f80da8d1351fc06c81791e750a6e2d3870284bf097c13582ff2119097e00b826b04920854108821304be499c14d8305231202ac24e87030d12575c24e87031c922afa64bc3f902912b1e9bf9135072623d255fc27b1cb9097e124821304220854135830523120a44a80927b2c6a1a24aeb825e8d1303a414585dd0656253ca7582e98a1a19fa12fc24904264624074826b060a0a4493d9501266e58d47dc8211042a005c174927d04be592433f84610cbd097e29d825f0676139c90542e984924624074826b060a0a4493d95012c6a3ee41e280b90422085410380171d765924174867e8cbf197432f832d09fa53aa174c63d0cca116c0f5818906320ba45748b591f96325a174d09d0d12216c8488799157e0ba4563509d8e161c3467b509190ca216c40d87992b524e0c6494ebb84d60a44a8093370a7611c422b92c7240e211212fc28b0bba097c18c851703d64b1c0bc456fa1e63aec2b790c88307108420f90a4802f005c1358241060a0a440c18feca11b0c14148948120770854a66501591921eca802c59d06993ff602189769ff31b64a494ff19d32162c1c990b89fdb528c1514fe98b42145a513cc950572289a7ead2c708e13dde0108178802f0c1400b826b05223ddc07a82a491ff09b413c88fe92eb42e42c589751ea93f16084810b0e3d3dde29b8f76802f09241098211042a09ac182829101ea005a67eca4d057233f200bc305051617741528f91002e07ac8b38fb308b61154b1a870304ba02dc36c95690926474a7d9c1eb08de3a1c0bc8fb18282112274fc45b08e134ce5378a6717be279a698cfb11a66297c15c8d309a673a7c15c8d329f6319243238a6f057235127d6c28b0bba099c2eb9160832b065412e81cb0675))) (q (q (ReplayFast.packedGroup 6 0x1af2270c97500ee380417f94270dbe09ac00b832d256e0ce403b8b9b09c20474ad788fe89c32cdc03b806f002e049448180e1001617fc1c78b25197a325456c814d03da062c270426d84da09e47704975a50601dc08c811f04d60a442e986e30dbe1b6419c84e90e0656bc3da42b980ee01bc00b8975120e1774352816905720b247e887a10f361d343d3817d039a2852330c535067a198223dd009029a5a344da42f9829a393a15acf3b01b90a3eb24934080ef01dc147861f1602005c15a8619060a286417c83ad143d0be65808017143201dc147861f04d6590c1d68a9c856b01dc147826b05221862147cb01004601dc00b826b147e0a3c19c86d90b8e170c19680db04c6286415a895d05f2178c48942f980ee0a3c5808023002e09ac51f86d90672036c2e1832d04c6286415a895d12361b8c14894f30e0618c46328019003601a41d38c8e851f0a3c29a826b05f201dc2ef85d50c224012147ca3f1602005c50c807704d6177c30892e905f211ec55c828f0a6e4464943800f0e3f118c1c0428f947e2c0400b8a1900ee09ac2ef861108f62ae417c830125d208841478b3717360e4c38f95c904d60ceca49831d16650a3e9a885a1131a528c0088021051e3fc223dd28308f51c7e1958cef04f21c7a5cbc0191eed0be603b826b0522187417c833d23b512ee25d964e85f3005c580826b147e0a4497482f919764a0c29b91191e6a003cb2782231caa2e5c25d82b4997709ac00b8a3f16020a4417c95c7197611ee51f8017160209ac38e947f0656070ca7a8ff12172162c11e8b9685f34ba47c885a10ee656945ca82f909fe07ac23d8702997707fcb35864521890be67c895a5172a07ac17c87029927003c3cb4c6d8c624b1c8004c6592ba0e0433a891a947f2c040118077147e1b64135830505221b8c12491ff1236597c7ea4a3f860a28fa62dc2ab18d92e7e7ff8248947f09ac97480770bbe184400b82ff173e1c0c62d85d50a1a19fc2ea859f08ae0f0c0798a3e98b709ac03b85df0c22005c17f8b9f09fa092451f94071562006403195cd074a0f0a5cfd2e90b3a17541248fff063a57348e94b9b84da09e476f4b958636098a5b8c63123f52cde13682791dc92cce1d781ea949b32ec5268c92965f324456895bf19c92c06b098076957739545d545df8c3a59b42ef4ab9856a28dc55d4a3f84924ba4518c2ff044d285e4c782b9857228fc1558c6485730ae41568a1680ef005c03b92492b952856136830a8d4b285435249c3abf60ae41568a2280ef01dcaa6497595720ae415689c28bbb177455c814d166d1a9651882ab18b5177615c82ad2c0501de00b80770bba0bfc4f645dd80ee0bfc2ee86a50192033c0de817326ed1a9603b82ff04d649f400b919f26b20c041488b010d4a0cb4a7a90e7122b0f6c23846a5802e01dc17f826b06020a4493e919f26b22c0472a89748bbb177435282ad12292c067c1822305ea1c0c79d8825063a2c8c6744077802e09ac03b804b160227b45bf82491ffe13ec92b4b0180ee4a0c025801704d6495cac484fb09fa3ffca62824918e6287c8cf809708b220923bccc830bf617fc13690168adf0534597409780d20e0203bc01704d601dc4f68249012e554c100822723fe1de436c86d50add1de603b801713da092404b830504d6554c10082272b2e13ec283865b0adf393c13580db28fe0cac1688eb68403003c5bf90fc80ef005c135856f00ee0cb419c927d05a231cc100919f075a0c1c5818ff10daa0d32285c4bb0e0501de2b7801718e608048cf811b00ee032406781bd0392070c0f584592b9213ec28583db0ef211ac238869f16e101de03b826b067501de00b856f18e60804a7b8e55233e09ac2e990a901ee0cac93e83ad1602273c4ba8b0315322fc434f8e4f00ee054474c9159217125d61e283db12e92c0613583ad023602ac18c81eb25b258d254ccb9515312b1e87e821e92eb2f041568b9f16022e6c8608ba08adf005c135822904920c14a038291040215bc1968339280a33bc9ac8b03044e13ec28291ff0ba21b5435790a9233a25d44fdc11b078525d64e78e4f006225d4641456f802e0924a03820104d60c140fc822913f6046c2e9856f0676032406781bd039207ac7ff90fd0bae13ec283865b1f6515be4ca826b0522005ca0380f706563b8c563935924fa2c0c27d850723fe273c7278bf10cb60c7401881eb02f2112c30b856e964b2cac1568b56958f127418c8ab093f7005c1249407040209ac1828291045203dc5c492dd024e3cec7ff8ab10eba13ec2839597139e196c8548c83164a0cec67781c31c9e00c44fd8ac6964b09ac195831716060374016897495bb209479d81a4957709e455d4abf8db256245584201802e2afc136935304010bf637e831705f92ac68ff8ffe943b506c16a49fb85c22ac24e7c27b2a4921a636d8702904b046c0f5475dab4a14147ff4017802e499a15ac27919f90a862e185c70db2059e12f870281e309ac07886d905460a940318f0281e3565c59280f0811b018c1124017802e20943ae826b02ce0c0414882a1011a03a47be408d84d60a4430c8a1d011a0044021804520120ad4195833904ce30f4a1082b78c8a23c215ac2b504d605344eb42b59ed20ad415b89ce82cf209400b826b02ce0cac04a935d01d2099c9cc850524010a8600c8adc82cf) (ReplayFast.packedGroup 6 0x23c40bd8d332aee1914534440b819e23ea1fac45d0e050ab6156826b019e54a2156c26b002e15fc148857b0aee033c0119253055a0bfcaa980db2aa251fc0de833906561f3c9e889cf1c9e38e41fa840b1456266c62d440b88c21124318840a93372b7c03d8a2a87eb0dc424a870318da4982156c01704d615fc148861b24a60f1406782ad0392070c19c832b0f9e0bfc2388cef08e6112422883f508f6266c13d8a47055631c4af18c749337033c4e482ab156523ee52482ab18e10ab613580db019f005c13582ad11f6033c0a2c98d0d2e287a067c99b055a29d400b826b11f605140678ee726ba4cdc8984a75819e4624067899b002e09ac090869701ca3b9c521cd372c69266e00b88fb055a162247fc0b304cd23ee47d82ad04d6266a47dc017148614bc30a88fb055a033c094826b2a2e005ca28939f26ba337c34e892111fd23ee00b88fb1487290c00b80cf055a09ac53a86132262144c7734a758252186c9ae8d3718b1290e13580cf055a005cb318ee704ca5694784498d931a47ba067c0cf04d6005c15686a1052254040748291060e0a9c93d82f72c6928fe52184ce943f593ca1940cf802e1a8406742e98a5e0ba2067c2ad019e162400b498d9be646c24bfd5052341033e1358017019e14bc307897f04db1a5c136913092ff005c06788fb855a237613588da819f005c35088fb055a005c46e897f019206f4067882502e60c1a4bfc8fb055a005c93a83df04d611c408d935925120c1c4a7c17715da439a47dc26b002e186c3508290828b051460448f583862c0a46dc52f2cc6161c6f985d4855b0ab400b82472a991f365978ce0855b0ab436dc1c304d62c0a35ac70b0d19198e38687051a8115be08c91290cc50ab61568305002e09ac2b78dd308b6005c135830505221ad412395651fe91ad68c48245290115be156826b060a005c2bd8247231204a4ab081210c2a0394773900904ca4514286832d0cb60b8447842ad84d60c1400b86b50db6116cb1586db0d6a09ac1828291002e090ca4082ff26b249f41fc8e4f055a11840bc8f3b0ade0cb47c9883311a20694412456f802e1ad418286db04d60a44121948105fe0fe46e9927d17e20cec270919d239d0ab673182ad0f9a15bc56f47cd82a2054c53a46db8db609ac18280170d6a116a36dc6b504d60c1414880170db60ce40e4832b0f9e494c6e984730f6a112438187810c621af236dc26b0db60cec182801705221ad46e9847108e61f3408d883311a249f48ce8add08b20f0a419c5310daa2f2a36dc305002e09ac148832d0db61f3e29896490cb51b6e3e6811b002e494c182847305fe09ac148824329021ad436d84711ba60cb493e8bf109c246742678bed07851f3600b8247233d1de65c493768db709ac1fc80168d6b005c2e7c2472c25132627e9132832b065489a41b3a35206ca243cf551d32162cabf847b9eaa3a641c3858a88b714bc70a43f99ba653121abc70323221ad213cc6fd099109b6b27899e832b09e447a838704f63c2a03bc26d17360e0c481401784d6005c03b8043032a57aa00bc077032a005c04a427da2c2451200bc357032a01dc00b826b273e4d74a288ee704ca09842828319251a09f41fc8a990656248423d43f984d601dc0ca935d002e0d5c7738d370c310d5e0ca801700ee0e749ae959307f24eec639419580ee09ac22d9529032a116c03b801704d60d5c30c848718b10d5e1ab845b00ee005c13586df0b9e0ce447f85df91c64c6a1abc45b032a01dc00b826b06ae3b9c30c8487aa6234da1abc19504d61b6c2ef826b002e01dc22d85cf06ae121c136435784d6005c03b845b0b9e06543bc8b37284e2e6c28f86110be208a4a2588330f760a3cb358ced081a0d5a3bcc07708b60d4236dc1950db618742f181948db7116c03b801704d6173c1fc848780ee065422d942706a2018404783af263609ac30892e92b924fb49f783d908ae11ccb2787030baa14d422481eb063a121c3e645cfaa624d4222dc26b060a0a4403b819508b6047c30e45ad81923f844a7445bacb206521fccee700ee509c4c64195860a065217cc45503450ba6b2785ce857303244a7419585f20ae4135829100ee005c0ca953105fe0fe4773963505d209921fcc26b002e065403b9531120e0be415c82911dce144c1328261258e13f4196865b056e270a0cac2f9119a0ae403b826b05f2005c773851303f64dfc045829108e2397c381845b03d6451408e831306560fe463385ff032a4d321fccb1d024a2c7c1fc892e8a2716a45ca44c98b5a097a17cc07712fe1f3c08c811f057213240fd877911b60ce4ad782f911f5132603b897f01121f3c1358291099211c419c81192b5e132408f84730a261b6c381845713111b6e36a86db089254448e64a1595e605345b944c9823e13247c98f3b09d211bc22d886892ff01dc021826b16fe57d2289c3f908aa144a3e7c0770232047c04482b904d60a4400b82ff0f9e1de4808897f142a0cea4bfc0c9039213a4238897f129d285603b811f04d60a441959273239926d609f8bf08f9f046402181fb093a397ca6280ab0e0607ac282850d0bae19fa270c6bb2bb50ae627087cf06720cb417f82b88f9f005c27080772a62564c00b84e1138626d4135890705220a3c3e749b584d6138403b8e01067239124c6cb3717360e141364975ac9e)) (q (ReplayFast.packedGroup 6 0x6560ca8ae884e31eb45e241a580a615041384093a6ba4e7c0498471236e539c3c081a498b3339465c8ce7131e324259fcb3f16b12d366918d25193e263c6614b439686263c5a64a4d949a33ea31dc3710c752a1ea03824884030804b2c8287150d315e0d0802b099e3ec259fcb4916b6263c59f4c3d99ce32e498f8b5298132d9c695931f198d2fb66808b59263e32fa5bfc0b304d12c965928e75045a3eea569d20d1a62488c4d144ab89b612aa4e1c1411f9912ae38884a909562da248dd6830511173e4a587028aa7171c48d890d258d12869748220831b12840c643dd823a07aa100c3dd040108660fc821884db2b4c381420184da173c100824104860bfc95992dd0aa618722e7c05f25ba43f2100c26d03f2173c7c192770bca03a492787fd0401173e926928911c247fa136c26d0b9e2dfa2d6c14b1b5109b62d689c304da09245c345ad87ba16b25cdc75305a12e565508c1b17e656fc60b45adacb22dfc30f808b01125194938961525d216b25c4caa117e6567c60b4b7f938609b45c34b738bca3ef259bc31705a52cce87e8222965f1b648ff49c38452270a595c2e120a52c9611b822b1ca52c7e23884730856524258ec70316070c5ca7a4975833225d2580c47f0995270eb2c93bb1386584a579d64927a92ae69b6818095670e2474e49758e06065c4ba4a9d8a6e175488c86af002243e254cc4710cfa2cea546d1ff044129d64ae8096926b109c49a4a479fd60e4c72d4a3b92264872515cbb7176212b45824a1f8342124a190c321256d196629a86588fcb06843f2426d84da2a1c50f85e31ff1287e135960894331c74a494a17960a2a4c5db8bdf176127e681e868f95262edc5d18bb1175a05a4347494f8e12480a46ec5350e3a0d3233cd1b71ecd09b613696128ab7592432c440b8cf2156a1efcef905f709cc7fb426d8bc60bec136861c85f704741ef840b26ba237427d84fd09fe27e417d927708e24a344a742fb950e09ac1489351266e07ac91382fb0e0527e6205830691bb2a1c20583df04d61c74400870284db2a1c46e860f0a5e09ac13649f7a06e27be16e901c93db216473548dd950e102c46e49d7802e3bb41398fea830710740c149cf802e3eaa014c02908e1272621e865c92ab175c0b9895493870184b0646a5802e1a924dfc5a904c526a629c9118933f0e4c73c499b99ca191467346a58d4a40d24c6c0171cd925562a5867e8433086447d49079dea3bb41c28eee8b5b04649dd946527da16b493848fb8b86171c48681668e3b1b642ce85d48817102cb0946a5802e315a205d659048e047c8ae419595d62b244c78ac081e3089cb4c8796819f147c28d903480ef149c9a5401784d6005c06781950a5e01dc35289ed131a102c1808aa501e11a96135801700ee0654182845a8ccb0cb495b440b832a005c13580771cc90fa62bb860f0c2a14bc01185170b3e0efa03bc07704d6005c0ca86a111b501de33283e9032a005c30a852f04d60bfc20584e90dc64764b358d49032a005c30a84e90dc646d42bb857f0cca0fa4307852f04d63e9433f846108ae01dc676440b832a005c2bf860f0a5e033c13584710d4a143420546a58aee183c30a852f0046145c2cf964f08ae0eea332c195002e14bc13586a51f2256b4057866529611a960ca826b002e14bc95b8665865a1dca2eec52f0ba9102e4cf92c687d309ac00b80cf032a102c29783e90bba153422e45dd832a005c307861507751176350921c8817554c30a965509d215fc23992830aee183c29780230346145cb2791db0f690fa62cf89a90e390ade0f485c1054d0aae36a9504852302ccabc4195802e1a840ca4201ac6a004400c8021257225620cac2011dce09ac14882ab032a40ec18342ab85561a8400b42ab84023b9c00b80cf032a09ac04a95c72b0208042899505226a598c50c8d0504c601ec03f88f1065a19144ff4201802e1a8410082ab24cd0ab651d8a48855709ac14882012a02005c0ca80cf093a58d41558e1f29d60cac19689d7187a07fc4fb42abac7e2002100c195019e005c13595530556080494442ab819e005c0ca809504d60a44500861b2cc653144e78a19046e0aac03d92752b8e1574727817b07b20f1423889f92aee1994334870313de439c0bb9633062e21ec0f583af29210aae0678a8d055626fa13dc41f1d19065613d819484c30c4c169850d29d50656182826b019e06541568ee7056e0ce4196914504c207a4008912f0bba402215bc0cf120e09ac148801713861f3c15b42ad819e0654483826b05fe554c35282ad1c9e177419c832b142e270a156c26b019e554c48394c527a213f4286832b065a196c2ee89c30c8a400a0cac19504f7005c12192fa834759244aa4195802e091c156826b002e15fc14881951dce144c17f832b0e0609848a2801900423a6a0cac19504d6005c2bf829107b2186a0cac26b055a3b9c4c18513002e15fc148857b0aee033c011847308e2068c22e87031d3e115c2298195086e10fc21e8de724164024478914507d20c4c16f827b20fd068e00b857f08e209ac1568ee71306144c89a8291019e102c30d8703078a3a7c33e8453228a0cb40d18a5f14761c24155810318de4e14595445d802e15fc23882ad08e609ac7738513226a0a44067855d00f6186c38183c50cca3a7c22b9145032a0cb421f843d2012) (ReplayFast.packedGroup 6 0x49a4140923f1229259e07f960d236e024c34f83011e8506feac584e8812703fc04a960d236e01740308119023e4e7c9ae809309d206fc4b3809301fe010c04a811f09d2583469e91b6812702544d180ff01a6010c23895ff0652024a4d1d5ed01fd259e1838dbd09721204a48846e91a71c2cb3948bb939e3efa42ac1bd03d509e638082788cf313ec91b466b81ae0cd406c45fda61e3d022f9cb2d05622d921f1c2010ba503fe07f945126ba4e7c45d431da252058207fc0ff25b603fc04a936700b601749ae804724d2509c42a8df3063a4f0c27e84ff07c61136233830687c72c84a4096891ca10c7607f809526ce46dc9ae804724d2509c42a93e31be60f8c2318301278a1a6418e8329051219e497d92a4863b395c00b819329260fdc85c86a3063a2e2c5c08b8f170617cc2fe930887c703fc9b3805d10aa0e7454c830681ff37cca9b80fe83372b4c4d1841f18c903fe07f885503361a7c23783070cba19f419b86d51fa9066e4b38edf09ce4e7c07f8855073a005c0cd8f7d060e11941fb82c3175a2e145d18a93175e0cd45f7866b160a0f8c226419b9dbe025407f8855073a37cc180846f0336234a4b3cdf32a6e03fc239869f01fe11cc180939f10aa0e746f989671522064c5108bf10585259e04a80ff08e60c049cf935d294a21541ce8e1b12ce2a4619b832905a20b0c1fb868e92cf064cb1a419b82ee066ca4843f7847242e207fc3f708ce03fa37dc78f057919e664382888c7f2a4454b40ff90aa02541fb869f0d323b7c9ae939f08c60474180867912ce0e741e28df300de1bec97d80ff066a3b9c777863e92cf3e4419c832d12cd03fe0c995cd292603fc1e146fba77a499c8e58e9b0df64fe2548ca9114e139965e182b11a4d24566718bab056231aa1fbcedf012a0fdc48a48d39c8a42e21fbcedf273e4d741838df30b12025408e8855073a11844698177292239941ee83f71fc63fe619a8dbc9fc7005cb1990b905862a6e5c28c1b0ac63062548ca91263e2a6a7f0cba5178a2c1c43e8ba89fab064c3814f7b802e08e49874855a6ba215245dcf7b1175215642a939f117651447bdc8d71ef5215642a939f278613fc29c8fd51fc521567f088549eef3d042078f489e17543c28692f090ab3ddc42a8edf012a3c2c4418ea509ce11ac22a83dd0382585a785c6a11be63c2a70dce1b2a753f8e16a891e938712344e14f0b99b62ee47858d088337066c1ee4f779eee3f8634f88548c7f2efc54a863f17493dde42a80951faa3b7c9cf8463023a3dda7eac30110a93dde33c8f439cae247a789cf4305c24102731c4fb0a0a3a5242ace6325b6398c76f8df30b12025407b847309ce3c4c7bb8e4520663d3482e841d10a93dde36f865c9e2716247528f769cc73c4c9e28f131cc64e7c9998df30b1239146d44e639e2610346f98589012a03dc21c8e631c8a21568548e5320663bd49bf8f4d20ba0d7c97388549cc73c4c21484391ca6103476f8df30b1202547318e4520663bd47a6904520ba415c296835f025a40527ddc75326653c4e6f985891e25398e1d38e6321f13c4e7368e459c8a3c4c5e0856117853ece14d83a49b7b0ca46de4fb186263fd2732c3012a7138e6adb8e651c713eae5f8891e9f230cdc0c991c48b47260c19494108537168c14d4f7d97e20b4419481929ef706e44c54f77a91239b27b4cbab17820f1c5df4b0d84d62c32785c5651cd93c260a681869dff11f42024e539ca600fc01d8ebe9ddf0ac46408ab518f605fc5964ee795ce3b966908d2917be2d92771d1c5276d3b8634f94210f053b7eb00809489bf137c8334ed785b6407a75bc2e11e89021e29080869d3f4bac3c145ed8bda48b274dc05f259219cc7814e51802e394274ad6a90b9929b600b8a6c9d1b316c16b4e6d9e9a0b84832491f8b5a247a5ecc04117b1322664480249ccb56dc74a841d21dd398e1ed95389cbf499c8f991ca9913141427e8584990f1c0ca40968297b300e401e8ec28053139c0144b0d93063fd2536ca09170e0aec61345838a0e160a535c5212bd1288600b8be12a362e12456c8ad16f2159c58649fd944227f2511ca6b05620aec5114a6b94da0abc6444a2194d60ac415d8a2094d7321c1578a6a93fb27f45ec4e539dda00dc7a04e4f855e0aec63e4e45975633942b18ce29c7342ac20f90a29c472d942b18b669c3f0b8481b43d789f60f5a70dc05f277a03a44354e018a1a49526fec56314b537ce10080949b533d3416d9022857f148411c82be8c9f1a4cb27864e91e323c46fe4da1802e368262ac01718a921f6324887c889b07b42264c5d802e317254ec59f1539098614082608ebb0a643ae48c58a4e23124acd3b512b10af600b82bc858b005c1624b378c6e2cda331c70b0cc5180e0f891488bcf179c3014d4980820d62467c017119d34ce1418f909a6311f421684fd074a008427f84089a5f171c2e182010046145a444c2e11111340626c918e99fb1c34b3d4cdf8e164e2a226c16b08990afe00b82be821b005c0864cbd8d423b6265dc27f1a5d32562cd953e991f3cbc1398ebe8327005c0c94c75a06a09fc7764c73802e3d3c13f8ebe98e33d0416d901c98df40dc1708f4084e309c45df4c6d978619145e24c3d987a3382633c28918b609a2632c4131c36428262dc3130511066e31c819b10f51eb624c842d1779)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4edc51549fda4ce501a226c2e1092d0dfe1bf86a106fe14bc2c0854b066e28821dcc24311710dfe2268a231d1227f419b8329066a0c041dc837e93fb11341418a2324ce425c0118a8713fa0cdc4ff86452156299a543c44d0506288c74492671151288e226833714462a1c1948335060242b401183e12156586423d4a8794460cdc2268329066a0c04856837f80464edc855837f1fe129be1c28e7e94471134537903d26760cdc7008a8713fa476c780864513ff288c5d08bdb056627fa543c44d066e38049db8a6f267609248ed8329066a0bfc8a9822711c60b0a537d33b089a29bc27d84ff0a6a0ebc54994f706522e0419a8a8695274cec4544a6f866e0a0c22693b71c0217341d78a6f0aaa476c19a83292c9e2e0422b90d70cfd2a1e86b830694df0cdc2e6933b0492501c17b964e94cf426c749838f07223ae251ed58d20b927d60828a62938f3f041168e7a938b1184981444d889a0cdc01286a11ba5234e9888e6889cb27144e38a66889b0a1c19b844d231254b49db8a2b21fe2aea226c4e5066e0ca419a8a4d089a0c044fa8a3d08c2234a51ec9f117662edc5828bb5152657bc0f787070c8a50a42308bae93eb27d432e815f0c67395417789e6889b139419b8329149a113419b8df106520cd44fa8a6f1caa0b4c3198a3c94df0cdc19a815f2156279a4fac9f117662edc5828ba7175a1c1c0f786ce93ab27fc4ea92f513e929a6a0e8cef053e2e6a526c305145f0bfc62c44e5945e1392524cbb72d162ec2517c28702520f1409080e72a5a462419a8329066e4edc51582231caa3df2515c2ff173d139619a8329066e432c2d78a4909ca0c0451583e11d5128ae5498bb717462c145159313174d139615684e5145d292617f83051483297c59f8a4d12662fb251ece57166e17b4a0e49e7ac22247a4e3c9e714de4c7c52049c5938a271cadf8af8945f28f452444e583ee198c50b84e5102e206451787490e7201e49b8818703b6536c6694a3d976233dc56b8cf900f2158c15d8e76945f2b645498bef19be2b6a4e9c1f109c927468c78f4a91530bfc54344dd915213724e3ca69145e263c51e49c5938a27444e3898f13a53c468268f1102063a9a8d6c649176d46a6273819a87eb18c41fa51a585b639a28cbc8832323462c48f518f9c82040c76650ff8242039c87f5185a05e40dc2089030a2e7499c16091caa2c3561c209959ca2b340cc11d8e6a81e703cc11350c1a18219528a9c2ef2839315e62b8824a15738049db90ab1d3d45266059141a1da04dc09c8824a26b1144203511f962640da880cb1320591c863908234a1ff4edc1114ea99d52413c11d8e70a1ef2c4c81850f3a0ba08ec73a46078ac2181ca9e86b486470bc417983230e05435e7f890e721ad42ae32793409fcb3ae41168fe49cb308ec1178e589d273a4c1ca90aa9f7b53dc10f8fbd00c60f0a86bc8e30701198e33187090e1e35124bec0ef12f9432e84590ff19c5426e86f909b07263aaa864c3c101de43e2469cce519c629145688cdd1c8a234a862c37d08154026a769008877333bc1dc8b9aa18306ec0f550bf860211ca4d3c011134d18d636b86352cfd429e2a5860c87eb481423f83f5214d42f62a089d8864707ac1918b80a16b2d4c5b38a7d16ca27840b18b409d1708ec74550a1a3ae08ec85050ad85a233bc3a9c3b10ea53f9e00d8fe6a14f18c48fe50a5a6f62f6a84fd5d9213d428e58384af1789427e84f84112155428687790a3082a438a745d3891d161044749486f8332124a32ac00f10dd0d061a086548eef1ddc43f50958dfa1c04136500192ba145a7b6d0010b752c8e11091ff0d62088410f8ac723fe006400d8b229e0f42d49108f99082a3db2780d5cf272242541c690aa864b02cc1924845977e50c45dc46778cee21147808f06a13b079c53a509188a61c0a846c9f31fb70f245df44ab94ae02ec5b143a189563f6c692425f8742097a342c70d2a8a1c34342507f88824f52835c2ab1a0941167da887f205101a603481eb01de00aa81dc1e70781405ead2827ca02b04eca7a501192961b923d7c4530f5d2f4e21c8bd286df0e4c1b75009875607aa344c0d900321a22569c3bf15a603cc1c0471f960e02ec4f9437f82be238c38f417582ea0dfa72dce5b04e63872802cef5072638723f8c7f11061400e10089f286ff03cc1bf40b181620e92800d15b06b521b65df8bc5160e21b45d44fe382ae06dc034802a937b07dc0f889bc8fe3456c3f84fd59e76035a5e9d64917a53df65d48b07178a4c7c5df4f43801e0e026abc5271aae08123c6c78d04093bbe2b28c489dcf387403a8e729dbf2d7405d8a509d3747fc5994e5da5b20f0a70dc3812bba547a6f9c54d012d270e4e181ea9b7b541428b4d3d8402036a643c54f26e9319673c827f1c392fbe56c856315b50b663a982d8971744a487b4b83802e16d43034b818ea60b5a590d5d517812b4e49b83ba952f10e426942939cba0a4a548c43b09d10fde1fb83809443593c01249cfa14e0b7483549a38e2651624b3c15302a229f218ac2f1062a07aa1fbd1d512b903fe0e081ea812703fcb06805d012a010c4c0896701fe025408f8093134606fcb0693e3236e08041808e5727623d5c1fb8f6893470254100953701fe583403089670126268c4e791b70d3e0c0472b82c2939f025407f82010086) (q (ReplayFast.packedGroup 6 0x1dd2072d54d18ae03941218229060a0bfc0ba8339065a56e48cf820127260b4c93e925308b642ac07b847308e210344688add08b2121a0bac201060a116c9c98ed924a656e48cf82290402046caba83f9215603dc2398471081a05d415c833b09c2133c2248451090d315e77180d301960344072824304021a8465e939305fe0cdc19482d32b7211cc23885d718ae4b740938c97125d3b8e92980e49d731bd4abb4c578236315a072c0e5233d287627d84ff14393aae29b837e95673aac1ca8ab29d57431c1c58eb897e73aac86f838d21752afe61283c7184d1f3600b8bf281cb0bfc07282010f9a0f5c55f952d049243cc7ff4abfa1e6039410087cd0ba6092417f8ee3001e2afa879d18901ca1f3410085d31e3a499a3e6c7cd01c9431600796529dc73f4c11385571dc527feaba891e8f9b0a1ca96918904020cdc4ff40b385e202ca0bbd0e702ee02ce05981ea889b113478046259a5616d469340e581ca22a48c48e9116d60eb431240e585fe092407b80e50f9a4624090875d1fea2be486247cd85fe092407b90f315f21f32879c2ff21e6098493350f381ee1f3648f80172189039617f82490f9a54b48c4812121fa03943cb47cd86520f6c08d82ff17360c141e28ab70f993a4637f849d24f52fce1008bf31836305c5508e911831435e85c85f70c2d43162c590b923023d52861c4e71d49315e2eb817518ad428e274847284f3115433d425f84be09e2306c66d0c1930361158c0c9c7b1bbc343495d8a4e38f4a2e491b92ba0e02072c0e512353a3e747915896ff2dfc1444b0587522c125abc3c3160b02d48518702915b22b45828b590ac62d5a85bc5610d1542d61008588a15b1b4c38146178c2e421c16d8fa8a15714b48dc50a3891e0e927e7c6af1f9d0c7e6218561188902ce059831f139a2e02850c3ad20793bbe36a867887f3092497d83f8953754d454d96051ddd427e650898f19891ade445904c89234e9c8f982670d6e124274ed0191d7139fe73f82dd1d3941f687782dd20f9426ea969189158d42261948f7ca0ff14dc2e88aa507ae594c2cf800f2685417675c82e11c854056833902505be3d3a802c357202939360e190ec9407280c508866913822834a298a10937b442c4de8b6293db4cd47fa485993da21641158e4c9d1f08e474750018a5a14848194fe9985230949358aa28423084497d4fc99c660b8473d4fbda32211227aecaa318522fd47e48c249e2b593c8004f11a5d2193a770c41b081e416a61bc1b902b530d6920808d0545301e29a94cb0cb52fde5fb8c35186e263c6034e9f954630946158bf5185255ec60f4e958d4e253a749c5350ab503ce07983c29d1712b452e4e2d8d3a48e270cceab1e2a040c8294cf980920582129c51f04a528fe87982372a85225e44b8a568c77133c51f863a88333c4467c84189be3415420a9060991f1c2c3838b7c95071b7474f4763a6c62a0a2ccc5990ec531d600b8c8e8f0b005c63a41a584620692129c0350f0908ce119825295273bec5494da78d3641fa69dc2011d2917ae2f590c48c6b167431a466389b6198a3aec1e70eb90a762d2829c93c707f44f14d0d83f63fa24d6c023040226b24cbc0230402265a49ec023040224f251dd0c314752afe1438abe8cbf0a0432f47ad86e21eb20d2c5f703490fa610083e8930301244c0496d8a6225b23c2c5410f0915ce1e585729a030cfc6804b038dfe2c0a1b7c03506dd0566215913482af05640ab802a99f3042c0848e2699bf4284745909e95af2b5c7e049bd83ea26f2669d2fb13050a7614e95a498b343f41124befa1461c421fac43107e92fb623b8a54976b0e3485b4ba385c238ca5d0ce1905c238b25cfd6ab1f452c6688691cb1f792be659b8e5715612b66b1981ca95af0b847914abba50e0dfa20cce75020a3bca12cd0551e9610648304213842609624e1ce7120722c64827437f86fe066c188c2470125066e1bf8093066e3b84188819b10e30a1cb00419b866a0dfc188811d05fe0ca4438808b033644bc85682c290e30cdc17f8329060a3162188c31106fe15bc17f819b10e20ca416882c290e30dfc17f8351066e2e8a188c37f0ade01141884783837246da2b7c01327c1154622a845313850c5e17983170e050ece4be83c083370cdc0cd859b0f06066c438833706fe024c6f88305075a369c2a893ef07661bfc2b78287119a545c84484728adf024cb0080cb0add21c60cd859b066e1e0c438494d974e3d1c8258417205921c61bf8061011e01140cd85ef0aa24fbc55d83ad04d6024c114887111062e9c5d0846114a234241e58cda90e30d44154419b866e066c56c837e83370dfc0498305033621c41bf833703362e7c22c845108e60dfc049808b00c237c4075894d15f2473427e87e515ae58024a6c08b07ba253449d81a11eb92ebe57b9030974f2bdc816419b86fe0d441bf8061066e024c700819b011e01140099341174e0bfc5f88a4e974f0bfc5d1c32918b12e8686581dc83370dfc030808f008a024c19b93b707c24fbc1c084e708c21194a16819b15be0cd417f90b51a1a342c4d58c9a973f4edc9f64af9a7ca473256cc061276e380474f838108c64d0256bc0cb0bae4dda55dc55127d92a4e011945f09152a1e2308cdc94cf11642384a2ba08257c473d4a23a00a3bb2510cdd31d290dfe69d837e93ff) (ReplayFast.packedGroup 6 0x5c83788c30ed21d9c41d871722c62bf483a907312de0a94842838f074e41e2482d027054a421411c8521002e241474190bf210e17dc905906f11861d9c38b8afd20e648241ce520b920a52747415209920a090474150bf920a3a0c85f942720dd42fe4828e83054a4214813805f0472148400b88c316261db41c783850e661eec83c90730ab20e9c0e8942b217d481e1529085204e005c76d92058ed220ec9ee490580de24141529085204e005c8c090731db61da43c78239057b0af414588a8920b0a948429027002e46048398edb0ed21e3c11c94f705160af2152c2a520de14cc48247fb8ed21e3c16242a5a04e0a9477e83111d06040c11b80170a5a230c3b687270e661eec85f916b20f21fec8c8c3a720e51fee02a83870ff545ae1c895e4a17f3bf42dc9074854b42fc81382a5121708dc00b9253162641ba152c90b20e601ac1218f8329ee1fdca7282a52a020a04b1a490b870e242a85fce83048b09147b6c05f2c19242e929906e906b148411d8edb071a242a28dc73322d50f8eb2a86e307c50dbe1c985f70a36005c1b784f31ed907467b088ab2a9228cc1c293ef20e5066e0cd80952132090484281d1204e3f0c41a876f119e52e48378f11a5063bf20cdc19b0622421478890268337509c83c8311210a0804837819b071e409c7e2c0170bfe3062788c0930482080407b82390a42005c08f91911dfa064c01c90c729021db439985b9283241d44c18ffa83a307447e18ef58482024a0e8d027047214842a081d120f25134a27838f1d1f41cc2b4906e83a3409c2a082070472148400b81d10ada17c48c88a0725f6556a0e8d42720de230c3b687bb0a420e1483980611dea420c7b08efd074e41d48e1815303a1254e02d800f12a646da73fd45d19761d9c279942e97130ebc42a49c184da246a1f2c09305fa064c1f28307226216742ee44a1a1fa4ae21f2c2fd1caa0f940c98bf100362cdc78143e585fa395488685d303261874100801707ca58fc2508b8928c63a744e08e7e971314142d08c3493830f1400b8f351d1e0e145c444a18ba60bf41838193002e17c449e96491e2251d21f2c2fd0942395217ec5d30402064c00b830101260a3c17e8e5505de518c11c8e9c85fb024c180819305fa0bbc1f2831706750bf629782fd03260c041478093138248541f249c1802e2c6c2e986150402024c85f814b11c6347494492ed01be439c7e28a0b142628444e0816b0cce1c1432281ed288142fe2e980930402005c85f42fd8ba6064c049926705fa3eb472a42fd8b42064c18080170be224f429782b702ce58f417e8feca407005c5c352018326005c30c820125062e1404880db28fe0ce419581c329ea3fc446ec8dd051d402e2ca8593201547e6220950aa3df248c95251eda42256a28ebca510792341a8e9c07b13e51e36293878c95b32b64a3f82d69e870d8c1b284fb1e8547465f18c270566282253ac45714e9473ea7582910395472e5ec835e84f309e40f55185a4120d7a6f8d1851dc237c21d8d26707621dd28e1c03927ee431a8e0c039006638728dfd337053a1c0a8dec69f268939760f48e5c9d7b238c98d8ebc9fcf46c48974323864655d26dec4ff09f63f9ca4a47a38a621b442e1860f2c9236f22adc5310e06252c2ad43e5866a395411487a307ca46f485a90bf002e247a85fd4630b150f9685f87a304520c1c19583350672395417982f110f646fc6d7845f07c946fe195887b04520c1c1798e550672035485f87a3089213048df87030bc616228dfd1d323aa161a8dec2291caa0ce48ddd27524a10f96299858708e25414674925307c942fe1148307217e08a4183832b1caa11bc873887b292215342c4921d23730f6489e47a3865646e411483071caa49d4a3887a2a373071c1148e55181b13a41ec858881bf303406f51658c2a50ca7f1c20725f53a1e3819179121a0854b2849a583b64a8a497c3d922c915ce07185db056615ca487c0890125007600e8baa88d7024c0934123812604a200ed5570039009e21593c6803b58a400e899f01d6024c090401d812608047dc801d0b1211c4239843f1d12299ca7b91b1060e439c0fe813b297624bc4d28122803b024c8d883010d42009c21f84631d1211ac00e801b11c6048c00c8fe288d703ac8dd912f036e3a1a013d1b1283e11ac4d3802702be03ac48747978f2e1c0a8d9c42b02bd46c602280492a990586182865d01c9009e00a802702c14646a13837e91d73fd47d888eb05a1273616882d300422732894d129186e3a1a8c7c3050125257e298895ea2b356947fa511595ee40da088d115022143fe20789b8a1e743241dd50df8e060bcc677466f8cf219ba863c039040925b634d896c9713307460b8709171142ee2e5837e9eb34b349978fd0881711442054ef580c24c6a771d1cb0786079c0f48f5915613b66811823b1cd117ae2f585529d7717ac1b84e279d5a01d47134e1585ee088265ece1d04763bd2601c1631805325e87e8f8298af558409080e922892c865908b8698174aec81a497981ce25e256ed2fb0bde3aea55fd0371cf60e4c83248f5850e23d24cfc1c322910fe638683f891a3267c81a44c98a0a13223cbc5a904c90396072954c8eeb1c0c17b87968df72afc60944878a5e0dfc70a40e581ca070c6058139026e4dda1fcc70f189105d6540828d0df6))) (q (ReplayFast.packedGroup 6 0x453c10080230aee14bc28b859f0c2a0fa40f38a752d350eee19a8b090c2a080401186cd0c1e0eec941929503450eee30a820100461b342e2860f14d615fc2bb822907761f840d1441992e2425423843bb8b8a14bc30786150402008c2139119001e106437e89c1077640ec24a43bb8b8a185430783a50775106629793c30b8a185430792d70b5e0804011897111160e9420c969b00ca09b43518a5714ba26f44a747e1881a185430792d704d60804011852f0a2e447422084710fc225c444592c515ee273a61bc60f23892fe68e2833a961329ac2bf847294d71854274436f806a0dba0aec43b02b9298e00b8ef304fe417a519c43f25b50ba6297959705d216024d7d1df0a6218b448b498181d211aa4b9c2db1dd525be02595f89127224c5df42e98d2a0ba249cc1e504f904e609c8c3686474b141914919807209cca0c490b8b3e21723b0c14d16111ace24d84e923251aae5cb91168b7f1bf48ff8e148b471b7421c8bf929964ba42cd94250a6a0ddc1a645798b86171c10080230c223a1c84a856d96d610161968e5e86ef167435542bf8a5e0804011914f2a0a15e42c3419b884226ba0c8c017046e460a0abc017046e2c4a09bc5312875021e34e8588800722a414582be800306447e1800320f2055c842822f0a8200047418033072a021a000c13702ae4214001907900020e3c1c48e8e800300040cd908680031014000802d026e06447e18157210a15041178521000641e42fa856d105e1c4c95f837720e510160c88fc302ae42142a0822f0006021c83c4137880a04dc837440583223f0c0ab90850a8208bc001907900820e3c043413783223f0c0ab9085045e14840019079080a0e547419027002e066c84385a32c4651747b08efd15e204dc4c045a3800641e40ab90850322409c2ff80f71f8608bc3fd440583223f0c0ab90850a8208bc0019079224a3d8401e8087a04e005c043944c82af06447e183111d06014c116800320f2055c837852d07221014aa34157a23a055a202c10b204d055e0ab83111d05055e0c88fc300a608b40ab8f61000641e4202906f072214b40a88072880b5a7c0abd02703223f0c00b822b02ae2bdc837415782ae4f8c20290750a6606447e1822b000641e492b8d1f1df910160c88fc31d06000c83c810b0a6608ac92b8efd0252008c4b990870bf61feca2e41579ec200f4001907903223f0c8398059204e005c115815720de4f8c741810b0716020c4d1872282af0e0c98740038006409a040c54d027a4f3c228840509fe1acc1d69132800706447e180170456000c843852701021d94467962320de44947b0408182ae41d404081911f8608ac3b8824f2321055e0ab8efd0102000c843852703223f0c11580170b46233c102906f0002494c84293dd22be45fa2d1c1571dfa000c843876910764f74842925320de005c0c88fc3045602043b28771049e41cc1468af70a4e458c2f885930b7e1efc97d83991732128c072941721010a3608f8043257d055e001908703223f0c1158d6c8103000c843852703223f0c115801701023bf4a2e876d0ed21ccc41d815720ea373c2dc415783223f0c1468ffb0516168a040c1911f860a347fd828b010241d414089828103000c8438081210a17dc0c88fc3051a3fec04c906f240a02ac0fd8003210e149c0c88fc30456005c76d96231d063d8496d917b12a6055a04cc527002e2464467408183223f0c1468ffb0156020474182812a550206929906f010241cc1c3890a810306447e1925320de233c3b4883b0eda1eec020828d1ff60a2c00190870a4e08ac00b83a720ea458c41885f10566020404c811b0ec253145c383051ba51d8620680d317164de204cc01705022822001c1911f86000c04c828b051a4d4c7fd409983223f0c49c8e8300a61d8430a852f013241bc020852d0456005c4ec853d28d524e60c88fc3013241bc46787650ee21dfc001822b002e047c02189771ff60a34127881120e60e9c83a476183223f0c04c906f210a3c442a088cf0ece1c5c3b287710a5a08ac00b8393296a548c4304099a506000e77e803903223f0c11580170ec2000c837852d119e298c3b68ffb0e66030404c92fb2b25000e3b0803903223f0c11580170a6e509c89291771d064a1c7b0908100a6109c0d5907b14d6000c1a5812d210a1cb404e86151ff62416141875e8ec306447e181031d06509c83788cf0eda1eec115801715ee103407b876120f628cc90c931b2102016c02e90c08ec306447e181031d06509c83788cf0eda1ccc296822b002e24143b092c123863fec04c90750b4243e497d950f127124160c88fc302063a0ca13906f0456005c57b840d034e0a947b0841d21021b8c9eb42a5808a38d20c8c2a5210a409c0c885f7210e24144b78efd02063c460cd8e8292df409c1529085032217dc84389050be203dc0e8928306fd074684980da83230a948428521204e08e40c8906f002e230c3b3871715fa41cc2ac876d0f76241407b896f289207424b7c2a5210a409c11c819120de005c461876d0f7652dc74141918322421c4829027284e3a0c0818f1083230a948429027002e42fc83988351d0625bc48280f700be09040c850bf92de42fc83a9209240e3a0a904d02704820e7285fc06b120a03dc81383a720f204240858efd1d06012c047496fa04e0a9484282390a42) (q (ReplayFast.packedGroup 6 0x17d40018e4704fe00e4023945d017a32ec3b2876d0ed23dfc27b85950b22163c3b887eb0e661f9c41d80611e7a16f40fd80b70d8200ac09580c506d213ec9f693ef08963e741f984a307dd031627b84f3081a109c7ce83ef07e2112c253849f08f20f5438d80c501fa041c79680071a02083a417c0031c8e02e47d394271f5209fc41788351f164b6c45f89130752000c72393c309fa3ea47d3804700be3d442fb8c2705120b0405b8427274e15bc4a88268922751743b4878f01ee3d442fb82c4917f000ca348e46906b000c72394271f5235b4417c0031c8e1f861148092836b027ca2e81b50b2609fc8e184a712b9055e29087dd0f7e1dbc41b94b30aca458a060c3950d99000e7a880c11da63e9c9418fa90bee08f400b806f00be00cc41a8f7f02ae000c5d94157a5063ea42fb83951f2a0e9c7c58593117d03067d38017005e040c0ab8f8b013e0304399876d1db5055e7d381030172005c0ab83a723023dfa0abc06f00be3e5409483950bfe292a05ac769095e589202fc05f1c8e3d440ab8ed3020602d47d485f1046e1feca8e46779ea20dbc7b8415782ae3dc43f08f8b24a63d4400b80b500be391c2f886768fc3017c7238f51046e005c05a8d3f006608143b4883b1f5217c48b146779f4e187c41a839c82af017c7238f51046e005c05a8d3f006608143b4883b1f5217c458791631f2a3e2c0ab8675870e0e761d38f7e82af3d4402f81571c8d0af67bc8efa816b3d4405a822900be391c118823d1e5a3e9c085c54f08b902d602f8e47040202d47698f51002e0af41ce89eb02163e5430a9200873b02d47698f51002e017c72392831ee21f844618f950eda18543dd94b71f4d0af60348fa71ea2005c02f8e471db61db43dd80b51da652dc9418f70816b02d402f8e471ea2040c80140b580be391c7a880b504d617c40348fa7106a3b6c7bf87690f1e040c15e40b580be391c05a8fa7005e08042f88f51002e040c41a89eb00063dfa05ac0b9040202d430a8f511f2a005c08489ea80bf0e740308f7f1226509c33a83111f4e0e7402f8f2d045e01847bf853f00a214842f88fa90cee3b4c01c8cbb04fe27642ca8593051615c233bc675073a08043a8467586223e9c1ce805f1e5a01847bf891300b6014410085f1284e19d489d867709fa20bc76983351df520be00c80b92d1119d611785211a1e504c417439d873a3dfc48980470402023a2b8cf3d13063e2a1cec3111f4e3d441ce85711da63dc4a5c87650f7e25c4a13867492e30c44a13861e873b3d441ce83110bc615c47b8928327661fe22b8c2010ae2420c769475f8b462c4a2b8c97106223e9c4e08f950ebe1f842b88f50938325c44e083111f4e3d4400b94b915ee1d9c38b8241081a25c41888fa70a4217c479685410ad61a041ec8472939f0e9c7c549c1873a3d424b8c3110d923e9a49fd5fd1f45244e7b883111f4e17c47a880410a42005c11c94b325862bf23f0c3c50fc23ea449a89131c8d24d65878f5092270c4430f47e184d61d7c1008f510a5a01043f08e470216064411b89f100aa08140348f7f0ed21e3c15e490992121d7c1888fa71f8a3d42484c26b0fc31d7c1888fa70d922c4a3afc391071e1c5672383111f4d15c6290855d078a005c2ff95b329721cc4279876d0ed21d9c7c587bb10761c5caf28f390ae23dc47d4868129e6242a366c5210bea44ac65d46c984723d4233bc3111f4e0e149e18f708ceb3ea41d394991f1517ae3af8f3c8b47005c7a845798b3e11f4a8783a900423f32038cb9d27e20f0c37e807081e74ba4a6585d51a1a167c4fe926701e5154e75d826c883314bc8588581214e4eda1ddd0832802016c02e8f7884330eec2e393c300d209242e584190c22086488c800f0af2172c0784419a786092488c800f0402008c30e8715249e19447e982ef12690eee371833900d20eec2f184190402008c2f544198bc608042a985c70b86008c20c858b8cda11c22a9c0692c6110662e5917917f10ef68f48ad1127e2d4a1ddc5e30b8e170c0348201004608645978d2f1226154c0d1833908e258fc75e43b3867247a2034c0b500d20804b2a40b580d2555c05a42fb8cea2422137c46f097211c205ac0b500d246d4307826f2c924b1474c40b580d2080401180b505f609ac00b85a307073afc1708ef885f702d403491b50c1e08a413786312c9219dc57b40b580d215fc30786150402008c05a86e317a60bec36692c51ead0bee29782fb0dc62f4c5048c291856191484c8e1885f73dcc48140b580d215dc297860f0402008c05a826b002e168c3f08d0d18ea0b8417d40b580d246d42bf85770a5e183c30a8229040209bc3189649258a0ecc5048a4525ae0e0c1c880b50b160ef47aa40b58402282424d80230cea0d5c1dd846114a2249405a88828777008c19a863a8767042448f426f80d215dc297860f0c2a080401186cd0a2e3e942cf8ad308ae5a6a05ac8c30eda1ccc296810904de296c52e8a390d9257a2034c3bb004200442bb860f0c2a080401180ef07660efc05a95c900420044100802300d10fa66128a090792304a1ddc5770a5e183c30a820100460eec1bb83e90a1a532c20c83a5186e0efcb4d90952139253e58d91a318491066297857707d21434535857f0c1e0804011841887d308041dd80230a5e15dc1bb83e88fc3005c962891e87d3) (ReplayFast.packedGroup 6 0x1c92398c229047608bc7198f23008e49a2216cd31085a446c00880131e151c7e08f871e8e4b1b8454b472389a65294434415d809207148a0815c8e3f254c98d41b58a4e06d238ac1e7127107ee0fd91ee8e0314948b146c98a3e2bf217dc51505f51b063808f048cef047c7fe46758e023972332c303012503be07796268ca30ef44bb460b8672182a1f1c28707c517ae2e48eaa877b08041de45b98f5e2dc2186c11b0619168e2c28b5485f7141c17d40658a9a01922c8c77728b1163e58b80e48b171abc85745858c3a01a430d4571aaba080401186e50ca2255a296c32b0652036a278c72f11e113b61318267056e445a253c0db1fe9128e02481c31fa9127e5808702891f0134219924289171c7c5c343f395662fca1eacbfd1fa10ef614185d307e603a41de80931e3a04821dec3f30506221c1ea83bd01ca122ca40819301d256bc17f89fe89170ef477a80e488f3115c5b543f387e64cf222eceab0b990fce19b866487df42542c543d586724cf21dec5350b4234ea1cec5a103f614bc2e580690c1e28ec15f854f0d623fb44df436f80d218721b4c24d11c90d462a6806908b90b3621b84e8841f0d4410082cd041e304a166c35104020a1c19b8329276e293464482cd17550d461b48337066a0ca41418a4d175629141a882af24ce31aa1a8ca4516a607bc65c8ce706a2339438286450d9e2b44b268cdb126621dc5438ce086a332e41a8830115a25934648814d1c660b24469436998260da41b785d32996304c00b8069073a32e419580db23d20ef4471931b05fe092488480f1060a23f42f2828e873b0c24526436f9826005c36f8339065a036c8f4836f077a057c10c888728e223f21b7c3691825083e13585d3065a32e419c8b530dbe2b440f6814d041e0da60ff8baa859b024c72a825da31254b4599420f95a20c1417f80e519ca324403781690cd20b24ad1817c820f34744f140c58a6e51ca05ac3c9277e044a04cd3f308fa14341d581410811017e02f81071f4d017e0628fa900063dc402f80b51c8d017e04c8f9500063dc402f8908820f02647ca80c51f52000c7b88311126a391a04cc0991c8e000c7b8825d1ea2005c58983871efe273c0628fa90132391c0018f71041e041c7698f5106de3e9c12e801716260e1c7bf854d2b92230c3b4883b15ee103408d8035225a1afc16684e71ef2134a166c0c51f52000c7b882cd1f45041e04c8e4704ba000c7b880c51f5223bc1c38f7f020e273a107c20f00063dc404c8e470ebe097602f823b045a09747d3420f841e3e2c0018f710132391c01a80c51f52017c1c983871f4e3dfc2a694171f46168c16682290b123f5c2c242cd8b2614941028af70eca1da43df883b225a128c1cc4107818a3ea404c8106841f026472380031ee219d40018f71297e1ecc38980991c8e083c7d3805f074e3dfca2c825daa423cb2107c0c51f52000c33b40b586de3d4204cc0031ee20c447d380b51da6047c021964501323e2cafc83a704d623a47bf4099816a3b4c08f83111f4e03147d480031ee259047968f510bee026205ac0031ee203147d48525041e3e8c05a9645036a3e2c0628fa904fe0c447d380031ee22c4c1c2839c816b03147d4827f00063dc402083111f4e149407b809304523d441028af72bd217dc05a420f86223e9c0628fa900be139c1f080930452244a062c00300be0dfc0624191921a44ca062c1911ea2031490141919ea208dc11c8714818b3d440c980031ee214b4020801700be08a4102876d0e66031407b80e504822424a408f95023e3b4c7a88017123216e42b840c580be07447698f51002e017c5048c2702060acc723825d17c502f61d985d2813b174c443947f294e036a041c033040a268c3b24003817a020c001831124a6017c04e8f950252422a04ed54d07c1020e00183111c8e027429983632232003c02f808300aa3dfc2a6838108c6160204ec0030622391c299805f045208b445c8f2c8107000c1888e4724a63b4c06285332232004c87a805f01061c8c392877f0ece51747d4819109da13c410783691e7a02748f582cd0612000416b8887066e38021b4c0030a66017c482420f80be09ac13985ea8323000c1888e4703223d42062c05f01ee04141f08f94817b000c2999119001e494c76983630622391c02f80bd018a3ea4107822928ba1d94389846108ce4f2c2c08f7f0a7a515a107c0030a660d8c02f84670b11041e723896b1ea10316001853306c6017c2338a20817b000c2999119001e0d8c1888e4700be02f47d480c51efe0e2c7ca84671cc650da05ec0030a6644640078363017a3dfc062c54d24c902f629380030a6644640098011001e494c76983630622391c02f838b1f2a45dc23084671f462f2c2c485811ba608a42a7945d036a3cb43b28f8b0ee20e94247887f07560b947b340038006391c02380bd1da6031408f80fd804615bc841940112fa017442a40c59f2a02f476992831f5203147c58fa70bea000c723804700be4b6c671899707123dfc030958b084e287c7d18f9d08ee346a062cfa7017a3b4c9418fa90bea000c723804700be495c27d84fd0a06338c1c48f7f00c2572424587e526ee15ba05ec0031c8e011c7d380bd045208bc9348f2c817b20bc7ca80bd1f163e9c29087311ea102f60018e47008e509c7d4893f1f4e1b247d3882f1f2a)))) (q (q (ReplayFast.packedGroup 6 0x4cec91941ef82c2005c5c38a6d07ca48ca0bfc1610bb2005c0bf81ef0c32172c2e185c7170e30a43368fa52c7e0ce4a578093129e28fa0f7c17f036607bc19b8a6c83df0584a408093066e0ce48c4830112f23a4478141b3802e0cdc614417f866e064a0b0c1b3122a0cdc0d9817f02c2080452e8c81055e2f120d9c17f02c2080400b81b303de2824615830506722c6c61482ff065a2fd44ed8c0483df0c1419b8161066a06cc0bf820114ba2da44f28d2a836705fc00b8aeb066e2a8a0bfc161002e07bc0bf81b315460cd453e8305055216141e28597a63e0b8e1948ac8836705fc182816103660b8c19a81ef03ea05fc1548b670b0a0f142cb872e85c705fc0f784db02c2005c0c98585060a0f144ab41b3802e05840f7817f05c6053425691c90c0604240d942e38402282419a89e112660c1452d417f83de05841008915066a265c0bf8bdf13c105fe4cb8161122a0cd40f784db0d7e21f41718919041e3f6c03d817e85c721f40f78997029a1c2415793a518d507be17185f310fa07bc4cbc9eb152921f648a8335165a0abc58341ef8be607bc1718a8106022454194814d1362314c630887d132d26c60f982af174a2ea44ee8baa8be707bc171830102c224541948335040227cc50d89cb13c228a451c8869221605344d841ef85c62a040b08915066a1afc10085f30e0a19140f789cb110b2784885814d139e50a42308a5283df0b8c2f986450e0a2a0448a83350d7e07bc4f582af00f207cc5968877110a273a0f7c6450e0a1afc5838a951c4207bc4e0c9cf28522702540c16104022a02171c1610402005c5598a09154607cc18282ff18522fd460987050c8a19a40b482e295670c1455983291a46330c4c782ff193d2ace0b0830505520f642c24a8788c2273a4d5c98f13562d2a540ca57177e0abc63d49eb82c2080455a82af139524560b08201002e2c522f9c1610402296c5e182af18fd05860b085f3122a29647278bc113d629d669483051a4e0bfc194909e93d70cdc2f949158be624544f58337190127ae48a816114360aec5cc85f313d60ca463049eb860a31fc17f898f18a524562f9816105660ac44f98329066e28e452e830505fe296c4c78a288be7058400b91d082c3005c0b085f31636394419c8305185630a41958c05131e0bfc5fa45f382c20cdc19a8b690be605841828b6706522d2c4c7872f85fe2d022f9c5f302c31cbc72889eb066e058448a8a8114ea2efc49984ad17860c041948ba526262ea253ac2b114e92a0663d8933095a31fc180832918a64c4c6304a75866e069c7724915950232020b0c72f1ca2058448a833713d62a1c6408c7d1732159453a846718fd2a1e39789eb1ca2058448a83371502119c7228a751cc92a0669482b1178929d60a681ed0e0a1914a14961f00fe27062308bba8e5f0c143978337138229c61948a3b85fe06524e0c72f066e0c140d3816103da270463f8d2b1a4e176c0a687071476464c6919259102a469c1949225198d28ee18283371a560ca417f8cc719461a9c98489ff88c234524e0c1ed0e5e0cdc0b089ff1a521c140a68645126650a44e08d2093ff1cbc19b81610e1627fc1948a4d05fe158451d8cc9194a292e16483d49477158438581ed08c205344d5921b193927fe19b89ff1a4a0bfc64249ff866e24cc49882ff19491cbe1828161002e309c614870b0e5e30ac4f1caa303da30a40a68645126650a460a8c248e5f005c55181ed060a30a417f832d17ea05346028931059230947e884610f421d3455c4161802e05843978aa3184e394460f830518521c2c17f962f17e91cbe0b0833713c505860b08e510be70cd42f94161802e27fc19a8339002e0c1432e872f1546307c0a8805f05fe058418e8e9f1443047446549ff860a2c6c53e8b5d16ce0cdc5b4864302be19740a8805e8be717cc58349eb95ce2ad41588a94939f069c0af8967139d278e0d3832902be259c4f18c771a120ac45dc8305139f1cbc4e749e382be278c02f872f060a0c043248fe11a520ac464049e38cba455418283011c5a08844b88fe092cf069c0a6896715bd273e32e805e9393081c89c49c188c2344a4d1c5af1469173e2e585cf0c31265e2338c7692ef0cdc06d42cf88a20b3a112c1f923fe059c3818225044219b498042a7846e390a13ec827054e09f24b8c229012639524b5cb45131e2de2060c0c1258651724aec41b00bd255e17f8fe892a70134a5d40658bc60194b4d4951812a425a373c6e70d8d24fe76f8c1e9273012c7ea49358a4e148483148bb802e22ea3cbc29d0f2d246648c91b9211124661e2913c922739545c3490d8bc60f82484cadf02a629c22bec57d09fe4f3a482c51f25c923a631693ce810b139c21c80850d3e11a2042c3af075a0e9c273843908a2116422b88e901fe0212474d0ad29592396273847291a714d448b834c917f1144a2246398c72533a434c22910d122e634f89c890d3599cb2648358c261f3a14bc451052d15160c9927b1ca108c602a854504622a0214bc4251dfe008414b482fa14a2eda3f3ca591bfa27ca3d7d66113bd1dde0178d38863b46c418e4767930645144df93350cea1c0a373c6e71c79196e31781fd0a621a6c4b0865a8ebf103444190c3189d1cc63af8731278638ca398c75f04521cc47a691ab0d4248523afc5330e623d32392c4e70392) (q (ReplayFast.packedGroup 6 0x96c0f78ae5079a0f84778425b818e057c4b38ebe83df11845688ae111aa216c196879919aa2b220b0c2ff060a053c063816902c2296c19c8b6701b602ec0a68ebf02be07bc7c98ce5078a22040eb8fca83df2d9c0a68d271a464d1c280416185fe0c140a7816114b207bc19c8b6483df02ec7e5818b065a33120b0c16103e607b419c89e082c31c2c334816906720cb40b0814d03021d143a6879910ca3f4434681b38592158465c416193c2058c5a9414f984e2fd45518c291412058c60940c7802e058406380d1029e2fd40d98c27154607bc0b48305067230a458d86690e1607b4498962d184a307c10dc4610ad907be00b80d103de30a4615814f17ea263c602821b06562c6a10dc1ef01a2005c0d98c2718561c1c109c9e3139d07be18280c6836707bc10381b3029e03440c980c702c2005cb1f861d060a0f147ae41efa5f605820d9c01701a20804504814f17ea031c0b0855d0afe304c6148669166258fc612414f85fe031a064c01100420322084c521217903ee33c83ce81db0b240c587a10f361d5c3c987a7035a4374659830a81a3031c17f832901a2080419b8305032a0cd40768d29199234ac652870b05923f443cc8a4d10b6283a076c305066e03b44e7819501f632344d58cc681f70c1419b80fb19464c4c35983db264103ee0a681ed0e0a24cc4c786450436327a076cb4116ce2d2c4c78b6881a306cc19b83350652031c17f830503de096c07d80d1021203b460495bf029d03ee06382ff06520cd419b81b3060a096c0f780fb0425096e52e8cc91a5632944ed8b6881f7031c17f870701f628a46518b4103e619140a689cf043750a42308c9c81f705a44d58a5b198e2d9c0a689cf01f613644ff421394ea031a0f7c0c702c20bfc2f8963f021203420d9c337018e0ca40bfc2ff060a0652084c0c705fe04246518ca5029f24cc5a041098212331c6958b6723264c4a084c0c702c256fc77283c50bca1612076c70f02c24d1c1e685ff25f6272451440d1993e295c5b18d2313b6330a064c21312b1031e06380c90d020584183810901d203440c985450ffa5202068c0d101da03240b0810901d2024c1948337226e33245a5814f1266330a068c09302c204248c480e901921a0418380c70bb2005c6138ae7066e44dc06880cb036634a45b2817300562dbc9798d1a81db0c2404981610212462407480c90d020c1c06380ed032615143fe85e881db03b4064870b012605840848fb9078a46240748681060e176419b913701a2032c0d98aeb16d205cc48e814f029a062c9798d251116138a076c6a701da03242b1809302c204247dc83c50d020c1c00b8645029e05fc55191ed184905fe0b0918901d2176489b80d1019605cc0f581b3034205fa0d9c21b050254ea0bfc6450d7e222c3ac414f812656e4084c0c90d0203b40638a6d0652053c0bf8a590fce272c38583370212191435381b314ae0cd444241b38e1647b434585fb2b7905fe06380ed14da0aec573807903e64ad40638ae701921a0435f87050c8a21dc689817f066a2a1c5b2417f8d7e2b9c19a8ee4829f331415d8a388213297415d8d2881db2a5406480c717821c2c00b8b870d0203b419b833518da2c1c71081ed138103b600b8b8702c20ca404980ed13e603a419b91371f720f147be40ed81921a045df8017170e0ca45d480c717821c2cb0d8817102a217c41680ed06722f1463686a70d1617dc36340ed977e031c5e0961b102a469c40b8749152a07d45838e210316398478440c7818e005c5c38335160e03240848bbf066e24cc5e240c782c2179406486810bb2031c9198971060e087447d933b05f9031e0b092670aba04240b085e50402032400b814f14122a8c61281f700f21c34063914717ea308433e8fad227603b48df414f81921a040b0814f0b9258f497d414f82c24bec0b0917d078a08040848335137a096c194824b0bca0adc2ae80c90d020a6418382f70e061a8c19b81eb031221a461e8b5706da33f41cb8cc3269e1f2a084d63f02c1032608486a1019104260d98bc3019242d469580171852058452d82bb1a4e58fc19483351a46464c6638b67137a1c2460483c5021221e48be40c982c2005c0bf80c918522f0c695814f14b60aec69385e50c3a48ccb1f8329066a0f142d78d23198e5a3c5b3414f81922f0c00b8c2902c208040748ae9012644dc5b38fb9231245240a68e45054d03260bf81ef029e0324138817f03de080e04995b8819325c4049816101d208041018fb90242064c2a2830d01920c8cb1a869313cd09c60f7809302c209c42f985ef07c917ce0f78093231205821f2d6b302c109c60b0801718562a8c58d8c251f7246241e280b9103d053e0f7827108ce2eac0498161002e2e1c8c480e9226e2c1c54a8bb917164aa40a7849708ca2daa138c1ef07ca2f14049816101d2005c5c39137160e2efc256820117821c1c93d929304962ea413885fb0d950f962f7816083df05840f783e5178a17cc2f2861d078a0584b1f866d866a42222f9c9f317820cd41948707152a2c1c5d481f32c1e1b3c5df846717710f960f783e5066a0ca42f982bb1a522b9c5b28cc503e619b425784ad1a12119c690466d95ce05349938301194117ce52c8a5d1396278451c870722161a9c0c5814d2d4229442f99327060228a22f9c4ad08ce295a1f2c1ef02c2) (ReplayFast.packedGroup 6 0x7468b48e10832f065c0c785c100463594459826b03a237048da82e11afa0b746da85eb06fe04ec58185c50c220a7a0e8c1d1050b36dc29b836723ed074645984d709aa230420d87b30f722bdc3f5880b05ba378c2588db51b7e1afca0589b712e1065e0c7820106fe03aca138120831f0a1c142819709aa07442e99283031e500c8cc83e3002e064c933839d116259e44538989182e0e4c18f8f912d0a22ba1f1c8b3031e0a148cc81d1250613541d3811f07b603946a7903d1b8608ec5d8439d802e047c1ed85f2831f074414285d325060f8c1ce8db7002e0ce40c78ca714e636021cec1d107c6046c2e082850ba613541ce8dbb002e063c2f483db1861063e1ed84d709b2135461c818f187d0e760e883e3023e17040cb82850ba61afc26a85b107b6499c1ce80170be7310c5f482b101ca480a1cec40d1b46028c3ec87191016378c1ce8dbf084a37022d8c11b0bd20f6c2d845e9910e0c7421084151afa36240c985510cf50f8e9418895116217041f1841b082a1084452889123ce22da1f1c197113e028c3ec880b050a174c35f839d07c622921cec4d709aa12c21b7c41b0842362a0e8c1d1050b0a1c14242af870a3842142c2850b82080406d81c323ed0a1614286150402065c26b84d5002e4a0c1b79267050e30fc50680db0ea251fc60b8be903320abc19592012106595447a931d115211ea1b7c3d9050b065c2e0889f1166005c94188b10a520dbc1438193050a187444a80a30fba01043c3876f1022233c102828b114608dc49388ae86df22cc0cb8287002e080426a8193141a499c5f482af06de2e32142c20128064d5406d41978b82065c328804923ed065e1428e3126a64dac14283bd073a036c1ec81970326005c26b84d909aa30e461f80f50d764634a7f8671144d0e7614281930b424d4c927910f073a17522ecd49922421c021bac4d900aa0e1c1ba45c9802e010426c823700aa0e1c10287c706e908ae26c822b12b517060638dc88adb5244771456380f64a9c0a745458126467a104d1a90412497c94387f88a030cd470144e39d123c3c74b43bf8dfe50f41df43e5a262598a0c2c07b03e6205c40c87490e7206140ed814e879f47841e6c96716b90e5e1648f3e861b43f4781430b84020c44072858885fb01fc78442f7802e16d430442b78626437a12cc52725020812104c25904123d24208805e853f059c5f8427185c2419a12ec2db000108fe88b933684270bbc59b420984b2104c20f905a83df240c8708c5e83671a6c214895e830f10744ae417d955615845544161802e2f8450382b31831053e0f992ae821707b47d7408d811a0bfc1828bf51852042c6158705131e301419582131635042e046830518522a8c17f8bf5065a03b46028201059228247ac8c12811b2a8c5c3808d00fe304a046c093018e042c04382010be22e1c496808d1546053c35f83390f461b8406d8b1b1cf22c9470e814d0b7a38cc41f8435088e1eec739921910b1053e34e91ba82170c445c3808d018e392c0858bf504124bec5f1410b970e031c04689c7060230a44a182e10c8a38cc615813b24ea55aa046c55d018e081c2a7824302162e1c0a7808d234205845fa94cd213628240be823f0efa1d34551816903e606120bec10b0486053c2a7808d23420584a66909b28c505865c380c705de024c551894300f20974504408d8486042c5c382070aba031c1008a0901262a8c03c823f0efa1d340468161030d02362ae80c70486042c5c38207154608045048079047e1dec3cc854f25722fd48fa808d16e600640b48c352cea58d20b0c0c705de46920a7c5c10486153c0638f3b029e2b5418082ef123e468410080db0ea20ce442a9289053e1f3a085c5c10486042c0b0820101b61d4442a80f525110586121810b029e0c042c4414fa5725654250410b829e090c085414f8b82090c7fa8827222e58d434b8c970632598c47f40ed85fe0c1419c832d01da2b9c5608ae91592053c0f78ae50d722b420a7cac115920b2453e80c715be057c4b386471e7e4f6c7a840ed829e0cb419c80f7060a0bfc11480c702c205f40768271036607b45a582c913423f4437886a90f3e2d844219679078a2c9c5a941b384520bfc18280f701da1c2c3348169065a0ce40d98b4b2c5a0b245ae8fd108c21e645a98b5f10b623520d9c22905fe0c1407b80ed065a06ca076c169067e0cb419c80c716ce331c0f6814d03160b2407692ad05d6345437b86ef08c20c3c0af87ab1e7e078c0708b9a82fb05a419f80f7060a08a415d82b716ce331c691814d03160b2426a80ed05d61bbc18787a90f561d243ab81e302fa06b4070806f24950ade15d80f704520adc13842bb83ea07b45b142b783662d2c5b186b916a506ce3858169029a2f940c0863d0e8a03943cc8311157a06cc7e8427196ca33140a681ed04e10a9e0a68271859203b47e8416186720c1417f80c7194632845a081ed02c2327c648825b966a15841e38eb882c30ce45a0832d191a062c6508161017223320b0c339168205340f681ad1d421d549af885f08c2326c32390b71921053e18282ff029e05845148ca319422b040f9870b04e2327c19c80db168202ec0a6825b08c2324464e8561243509c61e695a9102e20543a491a706722d0405d907682c30ce40b089cb060a2ba457382ff029e031c53e80db0176))) (q (ReplayFast.packedGroup 6 0x33aa264c4631bd20ecc6cc81f90992381c299854f212a0dc44b1858089930ecc6cc81f909b214fc1bc837b1ab2014402381a12bee175c1ee44b988c212e2240c4d924be4b6c7878e070902356225cc0f10b16065c04b85c109b20f641ed8cdd14a61be40e981e10dda136468b8d031a261b0c25c925d1c0a382ca2e44bf8fd20b041b084c91b5612fc86a880d27a513262308f0e897f139c702448f8f8a1c644058de327a6381417084431b1110660cb85c1012e10640c8448589ce341a20cd4990fb2202c9e987191bc6135424284191c09121627384371a0d1066a4c87dd0e6a00e413f82e127d6362c202c1a7091d06ee291827f0e51065e20685c1012e148c2028419032e06ec25f848509ce135c26a83a91a4a34648898722897f0ac4242cdd722460f8e00b8db6837710640cb85c1012e148c01d825508420fd415881bb07c50fd60638dbe8767136449441bb8832065c20693e708a211541d982a5008a06ec9bb93188767025c15885c10a460ecc00b91231aaa17246f243b3876636ea0cbc3f5032d106632485c0880b170432483f50b82025c89284051c2e148c892842d04fe0b8420c44058b82103489282e1080912061bc8de8880b3c3c6c443f5881a170420d8411083e0fd46ed91251b110fd604b85c10d86148c1fa8405224a360c1d383e28833448c6c2440581e2136426a8dd51b0211444298d110b16345a1fac3f51b021b0c01c827f1b6e35dc6a8951d0f8e136402a823706f613cc12c43f5a24a497c96d8d8d0736352a1f1cd85076709fc891439ba82a0e6204bc0f1012e37842e0912526c10a5e04f84d72d220afa04bc5c10a5203c41cd8def0766382422883a71bf6154c14b840d0836363c8fe8e0f1366141c2408096876703c41cd8def0b8214a420a8553074e37ea1cdc0f10766384c1cd838707c50e6e07883b31c2600ec2e085290b6612146fd8e090736383c46087b30e260dd41f1c3111abd0e6e26b84d507350ece01d85c10a5203c426b84d5070a0a7c2d98485083637ec7048e0f0737139c23e8cf4873309fc76d42c383a2471a158c4d709aa11f42738d1882c336940518dd681e305840788191818e36da0c7cddf071a3542078c0f10b8214a40c78553083606440cbc0c71b8106462e0852901e2063c2a984150b660ac40cb84d909aa0b0c45b8d8909ce264c688819108a236341c28d828587135c078818f013e0e6c3ee87350b8214a42a9841500760b0c44888b3002e16c49f588af034e0a92174c0c711650b0e2e0852901e2063c2a984150b66065c26a84e71326031c0c891670c22370c6df83f5070a36e20c7c0f10562065c0c785c1113a358c174841b1ae20b0c0c7889d0b82065c07882b11ac60ba420d8d7109ce10546b7813d09aa35cc46b8d4707260e6460b42e9913a13541748d7109ce10ec6188399802e3592174c4d709b213544dc87b30f721c4c3df87eb10160e6c1cc8de30962001c2798d6f0d7e0dec1748d68838f184455240f181e222542e08197031e35ac0b08dd7056236141d98df70876071a0c8c52f0c2a30cc1eb8aa503210ece26b84d51182106c3d987b90e261fac4058de3096637d40d383b31bca0dd41528d5487670a1420d88c10f661fac6f18df50d7e0ba6a6593ce856303c415880c71b750ac62e0818f032e03c40b082b305621f6405242b185660ac428e82970296135c38c8a651bb60ba43ee80a31b4a27a47a942e98ede147414b8820857f135c26a96948567031c6b242b185620afc1598d72857f0ba415f82b31bf10ba6210841f1bbe3774161c52f0c2a10641748695154a471215fc2bf0a52154a15fcddf056718542979165154a167426442b1913a22544588529052f10842a94161acfa050c0638d7c82870b842e040f1832e063c2e084d909aa167c078889d028622c429b890b018a509c54e9287223222bc10c8011002a0afc87c88a7097e178c11d826d2cbe2f320a1c143114e058435f82850dc622920b0c03b02c22294a6582b1053e223445982970ed652e2158c421082a22dc9fa8890852f1c646f1829682c323043de876f297222ca0a1c59f0bba167c35f8285114a1b5c1f1943281e3167c0cb818f0b82459407881430a6e0e9c0b0428589ae1354460841b251d05866b28dc31b6e36e401c8385053e1214206841b1b7e15e46e041438b3e45942e885d51aca370c0a18d4f050a08042cf91651b860e4c1d941438402008c308859f09b21354a1395311b6e43e41d386af07b236e4136838519e103c60cb859f074e005c8b284d709aa050c61f83a50be645cc1ed80192a62280417f80f10491050e0cb859f0bf60e9c29b84ff002e459426c86090ba60ac41d583db0286282c61d82b3080a2f9a0a1c3db03261abc381833909ce1184232867d08a6289c9d381431cbe05840af82c28563065c30485d30d5e167c2fd83a70a6e064c00b916509aa310c1f08c1707560ef493d8be906720cb4158920321be0394ad782c28c13065c2cf85fb002e170426c84d50b8e0f6461c8c470c9230c42318645188917ee0c9801709b213542e885d50be224f42f986af04da0f6461c45f389ae13541ec8c3e8bd30b846c245b1813e02948a58776852f0a5c4484553814a1f4ca8c43e380d20afa1cec26d0aa6120c1b8847f0ab215b20cbc0c7032d071e3718d85038e4f5a14fc385003e) (q (ReplayFast.packedGroup 6 0x2145ce83c280e3052c077817107a213541588d07080a13d4174801f09a60214038440589aa007c31e86f303b2074c3768f0d10de34941ffcaff16c50f4626b84d51a3205c600f844102e10e8e063800b09ae074c0ef81e115c60f6c2b18a5481df0ac4077817185d2031c1ed814b003e002c0e981df03c213640b883390cba119466e8ae10ac6294a0b8c2b102bd03be27a82e9003e135c26a83a9074e03bc0b893c1292232aa0b8c4f50296007c31e86f703a6077c37684d5193e5244244834d1a46510457240ef85d20ea400f80ef278212240a5801f0c7a074c37684d5069a0e8a077c2e9074e0ea427a814b003e18f40e986ed09aa0d84077817108be19c41d1cd2317ca2b920b8c34309aa264c06382b109ea0ba412a8355003e07940b8892102ca25b481e8ce086df135c26c84d507b234d21a1c445003d0b0e27382e88563110400f42a58566095401d838505850a7e36e84390c1e1a6c749427984f2363a14bc4d709aa37dc6c296971be909e670782971bf5095600f88bd0321094e2099692847b167436e8439069a19620dbc4bd2bcd028e70880a31ab904ce31381332d7d065e2cf86df253d050e26b84d5083a00fc29293fe822f22f400f40f1870a0744a714097810a007e04b801f022e0ac200fc01f032e17041708143003e0ba495484272b16045c92980f10b82135c26c8d8f1b1a36246c586231ac23e046c2819b874e360a0a1c01f05d24aa4213958b022e03c42e084d709aa050c6a58d8f1b12362c08f8de30d8635843f78d8510120e7c0d384b4822f449400f40a389b25a1a00fc0970b82095400f840d0146359c6ee841f2ace3602051c01f081a095404b85c108360dbcab38d70803f045c00f8255036e00d4216819b047a0a7c051423d84aa06dc08b8035085a007c0cd80f10686383a051c5c10a520d7c3d987bf01e209e46fd80a329ba36c20cdc255036e045c01a85c1047a066c12980f10b820a9413c80c71b8d0a9617480f11c1e0a141d38df684a703c42e08deb04f237ba11ec0f10b82362c13c8d8e836f17040788de104aa37746b08dd7012e359c00f829f0745045e00f802304aa025c07885c1047a359c6f08ddd1aa21b0c1298d611bae2a4c3d884d709aa069c0db84b5236e20143df87eb02c2378c08b8dda84a708f46a882551bba025c6b3801f0b82107c2088d81054a376a11ec01f04aa170411e8253083610541b78d5b1c0a0a9698d8b0b0549094e11e801f04aa03c41298e0f0286362c0208343850a37dc14fc1c30685094e11e80f10b82094c01f82791abe03c42e0803f04f2007c14f83111c250a7e02185c1007e09e4078829f257e37ba129c23d05d203c42e0804104f2363c38f8d5e847b170412a80971ae2106c020842c803f09542e0823d003e101412983ff0836025c0788d751a8e35941888d730bee024c11485c11b664f4c40383d10e2e1b221ffc43105d1094e17480971ae2047c6ad401f847a095404b80f1003e359c6f08ddd1b02012412983ff004e376a1ffc5c10d860ba426b84d51bc61fbc40484b5034e4522129c255047a007c17480971ace360408d840d0639007e04b85c104a6007c20d841506de35c47028049004d007e01a82e90b820a1413c8df7074e37ac1c3837522d2007a13cc5290831094e0788d8f01e20ba404b8d751b8e005c2e08e0f0836012408d806f09ae13641298e091c6a10ac0db913704f230bc1ff8c2c84a717040788e0f083600d429494871bc508f6219806f0402095407885c104a637846ee841f01ca36dc11e8ddf09031a84185423d89b213542fb823d17aa2f1c2308bce83370e1c1ba91690335094e01885c102960dbc294806f01e2135c1af87b30e261fac1ba8a65090237bc7048dc708a20d3c0728d9f1b2e094c70944818b8214a41af87b910160ba414293d31bee110e1d38dea8867052c12a82e90b8210141b7803f085a10c608f80c71a9d10b62e08529012e03c46ba8d71083346149e9440585d2025c6b3811f1aa1058605680ab02c10e6e3e083b284ab0954174839b02ba0e8e0a18d8084ab0e6c174815d07360ba4202841904aa0e9c0a18d4b070e360a12ac39b08320ba427385c1085a17a41d184d909aa0dcc14282551a221f5421087c11a9636241ba897a885b03c40a18d8e88330ba41ddc11f0775101617484e709aa33821d1c035007e352a1cdc0972aae0ac60a18d62850b4f7c1b94197881a4aa204bc0970b8203c444d82b1114a065c17088b6832f1b0c14288b1032e2244219839b0afa22321cdc19711221b0c14288b1086644746bb88a7073622ba158c0970b8203c444d81971122109415888b1074622548f882dd11410e8e29181bb0aa50ac60cb8891085a2254a4c87dd0e6a065c448803904fe0b849f58405116d065e0cb88b11b6623cc45241978076095204bc5c1012e0e8c01d825507ea065c1d185c1012e148c2a984d5028610641588d850862121220cc03b0a460d7c3dc880b27a61ecc3bf82dd1ba221ec4f48309290636b21d1c3a3032210640cb80970b82110c24081431b164f4c405883d21aa0b746bd89e91afd120621995708887110c21685e88747064420c8197012e17041d18df51bc61fbc40493d31bee110c2f443a38322065c04b85c109b213541d3848f097e120425c83a31a22179c24084c91bc61fbc40493d3086e) (ReplayFast.packedGroup 6 0x4aca63400b806608b41024005803e0ba40388005085200ec042896d0d7e09541c380a3001635542928373017e1f541cd8d4c8147002400f8043023e54c405180d6817f007c34d853122de153c6aa85810be23642042c07105d2045c004818f010a02fc33b81551b6e369411580f11b2502fe08b80ee810b0ba40048071031e047c01d8117010a375c05f87c30fae0dca042c2e9001201c40c7811f00760e146fc83730faa1f041d9808480770014038803b02c2063e0c78385070e35720c7c117031d058600f842928f9002e03882e9022e05846f08d5100160e346ef416180e20ba41c283871aba002c6af40ef81de378201dc00905d202b4a958005003e10a408f8a930146045c26c8161007636dc0788d9312b60a046d240f181e200220b0c00905d2007c0028429023e2a4c051815580e20e140638dc2800b00141fa4071800a01c41fa411586e61f4ca5f4071822e01c40c840a3867225b2038c071003e10a4316946e80e30ba4004801f0a6201c41d982af01463674078c11f2c8101c638987b3297d00ee1148f6d12e100160048005009626a400f4005800a007c01d8d81088201c201dc03b000a22c400496930fda1f041d98d9301e204546ef811f2936354208ac3b31b2602fc078c0a5003d02fe1d98d931bbe526cb208d50807700144588009003e1034038803b08261c946ee4071800a22c4004807102661fb43f787c10fae0ecc0b08d9301e202fc6a840f18766364c0fc80090092007c26c805506f20dec6ef853d0a621a6c2c0846f0402175c25140718296372c09d8070818708d46bc4071801233e401dc009003e534c6c04005800a103c20b840d007604cc3f687c100e100ee01d83750e261ecca5b800901860124078815d038a535445040f1803e38346e8853111bd030e00f88b71b1a362c34d88e4807700ec004801f018622dc3928d8a8187002402180c30f162282061c009023e15bc061403b801222bc6a5815d1ab5001600287b30e261facb498070800b007c26b84d900765a4c1f683eb000a04ac277862106ba0e141c380f11a96369c6ae40f1818622dc6c6800b1062363a061d1f9003d00ee3f687c1007601c615783b300e20c440048d8d114e367405fc11f289101c61ba80711a9500ee3f687c107660dd400f80f1007635746a680a58a621a6cb1e403b81e21fb43e083b3003e00ec451916f114d00ee01f80f10fda1f041d98009023e00ec042d6411b3900ee1d98009048a002c4188d9e80170a9400f400985d2021427380c3014a0ba41598255003e135c26a81b30012002c0d584b310161ee48f188ab00760e9c0cb8dec8077029417483a71bdd002e17480a500e2066a004c2b304aa029403882e9003e07440048d8d032e363c8f1823d0f65002615982550076002c26b81d303be078426c84d5035612cc402880f10161c4c3a187350f720dd4a8c835909d60dec0038009258202fc0aa8017022a1cdc3a493388367030c03882551b1606cc0ec8deb01e20c4470641b39ab606cc05282e904aa1d943898375088506ce00f869f04aa06cc70685312c7a37044678d9a83670acc00f8edb073209cc707945b1b59030e12a81b3083a07646f580c31c1a0e1470887c90ede0acca5c8dc0818709540d9841d082e3814061801e836701c40ec8d8303a206cc6c6423d8e260dd41d98d4b22de35e20ecc0a5074e0ba20e8c2550a3e0acc01d838503a20d6a0d9c01f00e209546c5840f1b12030e316840d25f902960ec807105d20acc12a801f09ae13540528df71b0a06ac20e82970966202c3dc88ab23c637e46fd86150dbe06ca052c1d900e20ba415982550076007c05287d91016030c1428279047a0a9634d86150dbe19ba11ec2550566154c28f80711c1a0afc6c640c385d20acc0ec80a50f7e1ecc0388255003e10341528d8b081e36240618d8d0a3e16cc1c2829f1b05030e0ec808505d2007c4b6823d0dbe0e8c06142a5881a07641748255003e135c20e84171c0a0a94706896d047a0ce45f58b60854b0ba40ec8255003e147caa483851bd60a7e1d782ce847b18b4298896d0d361abc7e78bcb08a6258a0ecc2c3010905c620b9692810b135c26a80851a31030e0388255056636146c785250b6502160ec82e9003e021426a899303b205c400f86f703a6077c37680c3085e11fc68384d3047a2524691962d15c908f626a84d921223442061c0c309aa136468881d902e20ba41598b9d2d9208f41f040c389aa338426c8d11018e07640b882e90566007c00586f90dda11f424183a9074e524464f834d1a4608f46908561164e030c424423d89aa007c10084ab184a0cdc54b41d982e213545b180710566031c6e081ab1af905c603884d709aa05c4af38d1882e3007c0b886dd11ce007c0b8853505d2135426084f5150617c419e85e3053e26b411e839c82e30ba400f80c702e202146dc417186c2130426184f509aa341c6708171018e0a94174801f12da370a0b8c07105d209541aa801f1b1e0ed420088bf12da37bc077c3851c2501c615883d101de10140b884d50562341c0a5801f0c7a1bcc0ec81d30dda34941ff8343018e05c426a83d101de052c00581d303be078494286ff15ca01c4b648a570ac63382038c01f11d201c2202d4c302bd01c615883d102e203bc0a582e9003e135427a8d07080a01c4369849903ce))))) (q (q (q (ReplayFast.packedGroup 6 0x588a0e9c2e118e6074a03acba100ea031c739421f806a07843099253223a091c87a88bd0af601a42bb8229043e000c63985f10a5608143b4883b03a6040c47c8f4e83a7080401185f11da21b0c3c682dd0b1a074c760421f83c2184c03488bd24a644742bd857704520b8410f80c71df1087e10080230be2040c8338cbb0b1a074c48f41fd97e20c5ca7a4035806a07ee03491b883c7596c8304035a65222f40f0803524a6091c88e81fb03c500d688e83550afe01a401a90f105c23e820fdd6a505c227420f1d25300d24ca453181e1078a080401188bd202214442bf855d08e252441008a03066a0ca427241e180d244f20efc897222227847458a5682b71e0c0ad41d980b621520e9d2c50a2d071623484530c62258424f418f838a091c0c741d18f0619520e2c0c700d241442bd85770452080401185f124a60d9c92f8ef11e8e103465d945d09ee16342c985950eca145c8218fef0fd60b0423a83fb12d2412a0c7c0c700d208040e2826b1906317ca998049031e07720e2c0c700d215ec2bf8229040244045d38c79081a46e42348451129a031c114836703a244045d381c518f21034078904a83a309acaa98c5e838b40b45d3841523ba414a0d9c0ab29a1066e00b8c64832f179c2664191822e31c43f8815c831f01a42bb8dd91e8e196c76b418d8a5238a20b8c9a526b505960598fba82ab456c462413f82e218bcb19816502aa209409f956a82ab1b54370818f09d206343398154831b1b84274862f03fa24dc329865708e5059645e80c702e20ce489f80f7031e18bcb1986e10dbe07f435f818d0322059405f82c1032e0f3432b82f3126e39220cbce531e9e3cbc75f8f410a4a322a0c8c62f028e55aa0c6c62f2c661b84937818d085233320c6c32d0dc20ce489f862f2c6649bc0c6818f05e618bc32b8e4905ae00840fd86df02e208040c786d529820cdc17f809312fe3fd4489418d817e0f3a0b8c33702e21b54317832d2ad61d4c86f41718dc21b7c19c832d0c5e0b5c010900d02e2063c36a818d04ce169486f418d89d20c047fa8c2916362a8c612818d1845063e19693da82e30ce40b8833101b505c6317833918c505861008023122d057681282db1e9d0556238867d1c91001600283408287001427c4133800a078a095c0050e79045e020803d1e81045643d891e821301a422d40ef815e52c2061c2ef123d02fe8b08f772b0d028e00b83de8133475c66d40978a7e3eda042c2010046021404b864d0da2234a04bc287010a14d4348964f0ba902160518305050e0804042809701b2012430886150ea21a64a3f83012c6a2fc4435809881470c141438201010a025c06c80490c2218543a8947f01ea0c045f8821f013325c4900891e812f0c141008287010a184430a80a72aa6540404b897124020c8c48f40978ea2036c111833925d102168ae860f2262080401185750a5e0a1c1bb403b86e257247bc84ce806b00d401d8085018e40c2042c0350076031c2c9854d2b9216bc042883710821efc3b78099012e1e1204cc52701324c1c8174099869e519c7da800b1cd5021629385f1010a16ec04bc26b171234f2042c5af0f0a50fa01dcdaf04524f8c2999257223a164c2d785f1117a1f6c288803b1c4e298ca2a40439d9a0b8478d403b818e06d41c14035874e00d488e88bd018e3d141709048806b031c815401f8a623ba2004cc1d142601ec5564005800a0ba404b8035000a007c298854d0d3616041008023014600241d38de6801300d4002801f0a62153434d85811a0a184c100802309ae13541b784570806156a002c0050012223400f803b0e4a37aa01dc005006a007c34d8531007637a431687d08077001401a800924a6375400f869b0a6243fc3d987eb02e204cc6c18dcd08824d1201ac0050012007c01d80352762375201ac005007637b4446804300120e4c0428d83009205746f58027006a103c6f44085800a00ec6f68043003e02146f48429013237aca3686bf0dbe050c6f74099800a00ec00f84290c5a1a7c6f68043072622340049425013237bc08a8de480e310a445f403b8086007c01d869f022e22c46ef809723ba37746c080a31bb6094c3fa876f00e100ee021801f0076229c05f88b7010a22442148451080e0b6c45040bf808600ec45383930012007c4748035281e224420788a48077007c34f809723ba00ec7068d8d017e042470340bf82e21c643dc90fe8077007c8ee80970d3e010c05180bf010a362c207803a817f010c1c98d891c0a10747bd8dbe8147042400f4043800a007c26b84d5014602fc0218d53115e025c8ee8d5b1a9610744dc87b30f721fac40581710962356435f842928d9010e00f80ef0086030c448869f021310a4078c45108dd010e07780090086001400f888d1bd2047c34f87e1008210a404a9641011e11bc6ca805100b636e42a8801705520a2c08440ef800a002400f80f1111a047cb2083bb23ba36546f58d831b7203bc12940f18012007c03080c32c1a477412088b71166228c0b880ef8fe6233a061c28d001102fe00280091bda229c1468d5c81470014004801f01464f14458828d1ba9028e004801f27623542042c4172d3a212a038c3e31db500ee00f84d709b2212c3d987710fd60fb4099812b1afe4ccc17282ef018500d628f803506ba1ecc3f5800909ae13647bd8dbf07da) (q (ReplayFast.packedGroup 6 0x8861108ac719d22a320f9c5ab05220c6c186415382a2054c53d41a9845254da003c1050a4e431c8c1876d000e146a0c4c0ff089105aeae48b888257000c10c8619203615c2086c7470e96469c39c810c81c7077c0c4820113c229f40958b5f01c62c1c0b5868116a606a42b38b632ce6597c382846f098a2da20c4c1df0d02038c5838e2314fa031c0f98b5281c729f417f80e3168104ae0958b4116a6077c34080c7031227841008b6514fa158417f8b0703e716240ecc07f036506265a981df018e06245b1870d07924e740c28a7c831303dc5a98a7d00f629f40958b41018e0bfc04a846116ba057c0a88e32825729f4071c1df16a6038c5b285f9040e04ac97d8b2c82572d4c0ef816903522d8c0718b65018e19a42b086b510c6210c0b189e10e160f5416385db164e0f1427495b92462476418890b881c7077c0b481a916c60cfc063820113c24b340f98f590e8a0b1c3c481d90dd61c145b4963f066e2cb458d80e3052a04ac125824d031258ec5a541d983be08044f0816903522d8cae9855d2c6106a60ef84db0e1a06a40ec89e104022d920efca7d04562d940ef8b6706022d040b48305160e28145a9422b96ce0c045a08a7d02d208044f08305160e01e40ef80c726e21d143a587490f321ce440b8b5307924e740a786e901c60bb47f18b2c83bf2d9c5b181df0d4258c20efcb6703be2d9210fc07f1c6507ee38381fb10be1b9c34388750dea2aba0fdc707109221cc3ad41df860a2c1c0638a7d01262d4c2b2807f0d4239da0ecc0c716c60aec12d41d382763f620d9c0931ced065e0018248832308044638480822304449684187810a1cfc00190fb2765060e77d805d03b1040e3b0890880d3021401dc6a1104500d602d83c2803f1c0c1b88fb28007040c0018183030e00d401d82470afe01a42bb8201004617c406a8197002e31cc531841d0366184c41a801f0d7e16340c841b3802e066c62f8391148a04144b94197832e00d40c181030076000c2bf82290402008c57994ab135e02fc57b4197820608a42068af6830f15fc01a818724a251b40c1803b0006178c0d1418784020ce439586bf0206061c11485f122ea230a0c7c13f29ad061e0c1803500d20354063815c8307477401ac03b00d2080401a80170306298c6d0906129ba596a0c1c57700d215ec01a81830c26061c00b826b0402008c0c7891f28fe1b041ab94f4831f0804aa94187802e23c417082dd18e6061c812827f11f9061e10080231eca0bcc8024183806a01a410080230076404408182470afe063c0c188f103360e444cd4183800600ec01a8017031e09ac081822904021d4427481d3030e26e404c87b31f7a11243b8824305ca4f3456b887f1e2503c60c38af6806b00d4114810311861da441d876d0f76000c123857f0be2060c57b88f9162643fc063840d145603c482d41838076060c0639060830717c4114810311861da441d803515ee19242de403580d200ec01a80c720bd00d6114810311861db43dd8041031a060c0348103007615ec2bf857704520804011906700be52ac57b840d081e00d487541838452040c01d800300d2060c57b41038076000c123857b0aee08a410080230be2040c0d981df032e031c8188e6b1dda387c293945503561634af48517020a18a431589632059065e0018069032d035609f80d483c30ce44bb41df818e040c0018e1f03be000c081814b022e01a481a81b3045208042f886bf06721e34b2e85951fd5077e0a580d518e106ce081800300d2080413580170f0a1a94a3f814b18de24ac6384103800601a4100810304d6005c3c286a503663d02081c0692372040a0cbc0c7206900d609e80348207040c063819683a7080472641978006091c2bf806904523d0481a8e6b0a4e00cc2388473040a112c206842b0eca40bc3f593c929924072081c03b000601a411485f1018e40c47a090351dda51743b491dd107623e481b403b8006091c0348229040217c40cb843b087242ac0e981fb1e8238dc0ef8033040a1da43c7803b1d86040c162403b83f6000c0cb843b03a610e40348f6f048e38dc0198229215608040f081df040a1d943b88f4109ce17c4309857b0aee008c01d9551050207247b18f3324ce3bec2ca82310f1a3c9c35f8227099e0dc412f870283f7000c0cb843903a6031c70f41d3832e1034114820100d210ec0e98af703bf09acaa88c7283a7065c21c840d00d208a410081df002e2bda01dc1e109ce0ebc2bb95c90c2615ec10080231ef2074c01d80da83bf077c3b687bb00820b84418906683bf230c170826b2aa223c201dc4570e06173c01d41d3ab920ebc15e93ca838b00cc665419783f6074c2bf84690af615dc10080230bc60714381826d08ae065c2f3935683a715ec2bb820100460dc44a584ca80eb232439693ea806b16e45b88fcd177a114c2464003a23a091c2bd80690aee08a410080230fb6494c2889329117a404401a8075043e074c00180c714ba416c361905880070804011822b03be379c0018bed048a1b0c52e424585c23e22115c2891fea2822001c00311e206ac6c380c720cd077e1008023058246e41b881de83a708a40348247223a1f6c9298511117a00d403a821f03c2184c87a857b0aee074c1158f20847b3b2c1708f18845701a4929857b0aee08a42f881d3000623c477c85270ff6) (ReplayFast.packedGroup 6 0x432ca748c8313863e3c0c980cd111505e6025866a82933cec5948b96825f119c95440758086012c929807528be035c77d80a9014e4aa423081eb165205e203ad2a924a6010c12481bd0386008c025842708c201d459482ef10aa05244be4075866a1a22021c07524ae13ec941958b224a012c4d4925300860ce419a85012b22597c4b880c7025b2c8426f4043a55201d4233925709f6449402589a924a6001c09689712b22010a096c0d70152029c18381eb05e2030655b8baa80eb4aa421392832b164494011804b1352494c0038075073e036c77d8a1f10460f848658ea9066e224c5d58ea7176a436a03ad2830672208c1f090cb1d5201d44498f8e80eb21bc19a896e808714047ea4007917a001c0218075086e3c3c9439125025901d603a85372232003c45e9125284e00540cf8233034a03042f1861d078a58c42f88a37025e004c008823d0e360e0448d84711d6614f43408b0306962e7c149907d0c460a1428e85990ad508f611984572c9e175422c81a506fa178c4a2861d258a0bec1d78ff8833f01d429b9119001e00540cf82338db2246c22b91c51e2a178c19b8886833f01d429b9119001e509c0608043000e067c0d282330e3645744b882492c620e9c11e93a710de21b211ec3f7065e222a119c0750a6e446400781a5033e005489288bd06fa25142f192c50377031c48f41a5a76e12ec2e6419f80ea14dc88c8015001e1c742e994cb25d2245c28541578b421dcc14182190ba104be0638043117a416c063912500860b847a44075a24a01d2096d0eb05c23e6a060c0c124bd01d600388bd018e137a021c451084e3d0a003c0432786140cb4092db0ad20a5c22c807507ba067ca348a33117a16bc00384fd08c2118c09682a504820bfc97d8b7f1fd101d60218a33117a001c03a412d81d65a040308047051a4ddc15c87e50342449c8e694e905521ada021c8bd000e010c787836309f60d94007838108a255c415788bd000e010c9548f0f24be0d8c27d8365001e0e04228812d2ae243d41d3823d18a209fca4c81bb19b6055c1708f98825b43a486c8f191d620e641d387651d8a4332021c04324ae13ecae4804b018210dc21f8427000e22f403a83a7075e2e2413c9589127209ac14080f701ca1554096812f0466438c7569055202606947ef4233a01625c436180c704b200cc739412f818e416a096c0430096030492b84fb117a001c21f95c900ea0ebc13c958905022e2449c80e50aaa25c413583a70a3204b4097805f2c461d943bf87710f7e4c1c8699049201e08cc7ee412f825a010c02580c124ae13ec45e8007081a10fcae48075075e09e4ac48281171224e4072855504d60e9c27f851906da0b840978f871c763b6c3b282dd0efe1dc4b198f251e6208cc79f412d917a001c21f84370182010c92b84fb2b9201d402583af04f256241408b89127203942aa80f709fe04b41708f9f1c823d2c79b81a51e5109e6ae481ea825b2bb45cf4043887e001c45e804300eb031c0ee404384f210fc87a80c1086e103400388bd074e010c14a82b100be04b40d582b304fe01d2159c0c720910ac6063840d06da148c0978eb6852b031c77c85af1bfe0db409782e1052904be36186230b2611dc98387d90f7e20ac38c880b106e52f41f883eb096212dc2db8667025e07c4227404380860ac475a90cf21de52648ab839885630ac4a2e82e105ba08a475991af1eb50ac63b287bf29320a1213cc437087e109c45e82791f2e0b848724279917a109c21f800704f20abc1d38c5121990abe7c682e121b109e645e8427087e030413c823d018e06d411d8e72852b3b241d38ec6850b3e3c17083a71f09001e00380c1052a0a144d190ca850b0a141e29600854b31cc17088f0852f4f0c27d93ec852b001c1e282cc850b001c1e282cd078a001c06085af0c3e0a5492b84fb2b92140c27e804b086e10fc45e90cb01d60a5c072806127da0a1423185ef05523cec4a0891e852f5a0451f8f68852b001c060843f117a031c73680c724ae140c27e84fb0096001c0608437087e16bc45e85f5052a28d46718d29072a53a47e48285ab920f1414242958bea031c92b84fb2b92140c0258007018216bc45e86bf0d8628d467183951cf601849f68461219647940d09376850b01849f6846121964ddc3f291cc818314cc2a687db04ce003c23193ca800f22f4954836306ca3c3cab8925f25b613ec007838108a20a1414a800701823894a2e92c30d990306060823c800f3c5c757827f000d0a5614a823b04723b9a142cf0f24be4b6c1b2800f06c613ec1c08451002613fcab892a9117a0a1414ac0c720ad0a161ca8e25111238fa13ccf9905c243a2133c5870006160212fc30114ee2a3c19a81f884ab149c13f91c2826f04dc0018d0484a7149c00542458cba2f240af805e84630f148f64221878e3f1a0fcc1f90452024c36241f3844244340f98e5e8443088419c8b2283f308a406381f90656094c12281e70462092a122c22904a6128434f80c70452024c1224253966e395c18641f9818e29a40fc824b8d3e247a0fcc69f0452031c0fc81b90126128453482459db20b744c841f994d207e4049833b1646091448f894311c608c4781910701d21b64aa98ff528c509163498e490c9a194c491423191c63474781933710d508ae0f38b5683e72c6419681f324ce))) (q (ReplayFast.packedGroup 6 0x1862988266806b018401a4071833a4532019c0712aae00ca038cf4700660b848ec9052806700cc0529053085201c47a3869f05b6197409f901e814b06bc038c0a500e200cc092824923ba18e448040a5806610ac35090a280e3029403881dd1e8e10340ad8176814b01c48ee905301aa0134816841b2aae4132038c0711e8e0294053804d01ab009c01940a7806610ac09e8125205a425c75491dd261e269c67c890104d607ba052c12500e23d1c88e8033085610d43509053014a31e40af833919d9029693a93ce80e3029c0a58071024a39c48279039071a3aa401981dd08522eb2038c14b1dae00cc0a3807103b900ce09280a50066414c220843d081a1a7c06a8ea9033d0356052803320a611040538f4680670294019843f035d00ce06f863d014a07740928e71006618f406a904f1d5252cc480826b2992317c481831301de02cc98840d5824a39c4816863d081a1a84480813b29922c0c3608ef1025205e4828886901a905e68a7848681bf1db43dd80a5081a049473880330a56037c1af902c81bf18f4052843f03b9029605281dd024a39c401980a520a6037c8278ea902f20b74a59901f04d604ec4d38cf903dd05e606f904f014a414c82581251ce21db43dd9125295240b206fc0a51202412c0529053223a40b420a80df034205e411486a11169037e829911d205a105406f81a180921e2a06fc12501be44740bcd02d15ee09ac0f780110f15035613f8af6814b029482591dd1e8e104c06a40a5824a05e406f80a51d5105e60bc91dd1e8d05e60a581a102b714e416d91bd203d049609287e102b605e40ee81a18d3e067e8168f4705b6407c317813f23b6508457b826b18be3dd46414179824a3d1c0ad902d0842414c0bbd1d92b75056e0928f47278a2caa092c125087e40b42068093011e08a457b814984d60032092c04523ba1e2c480408f808a023c00d804502b50476390884a81ab476482640a796560b6c06a901e813f2dacad28e1a80b3139c02c406d8a5e099a02cc191121900e61958c10801b01b48c7800d04021bec4ab8092801b3bd4036814900b2003408f811d25f63fd458687150a2609f401c87670cea0cac52186ab2532222c2678a62801b03ac8c78017001a01b409280930622022c0218ac314ce215415a4059a31e3bd40368149013e047c08e80591fe9027e049846d08e10036036800d01d60f148c78093011658042388aef2b1207ac2398a670abe115441480dd0982029a006d18f00da024c00682ff1729003677a8149012608a4045820102f2047c08e92fb1fea2c3413e86750072003202cc17708e100e61968766801b4bec7fa8513161a005c4cc8fbf1dee411c3b389bb00720d2404f8fb1207e409402c859128b21f24165800c82f3005c8288179067226520bccc5f270e320a0b9c2dd2049050686b891e80db05040bc806d0292024c04581a109a20c1417f833b033e0ad493982f902e5067e32e819e8343024c1828179029201b4a3684e9023e067e2788187939e2c6a0bcc46100da024c17f808b119a05ce06e8b9705690506049820101d901b60368149012628840928173063a4b6c0db8339060a0cac17f865d09e22fdc8d490c30282064c7e641739442024c044808b098e05cc17f84612252261c0db85150f22182c4e24173898e4c5a0b7c15f225e047454841498126080407685d2825f06e40f5412dac9a21a48e98a948237141427e826681fb4754a8240d9a262035ea828266819b031c29983672232004c35082670a92152c45e8b1d123d03069e28ef911fa02b41708ebe815b04ec57840a980964b6c92f8007117a0d942718363250e0fcc00984ff23f6102430f908b08ca162c05480ad0c8624941e58d26815b29441e58d08815324941e58d2880eb159c3a0404b80ea10dc21380070bc6597c1e081e70152179c8cd804b03ce125437e81e90402008c0038947167502a600380750bc60f04b4d80b10a0a13f42d380a92262099a054c075000e5a6c2f190c90c3d01d603a80432c0101d616690ca8097238424a81e722d9010e015946924ae140c96d84270096001c27e80750152010c08f8b6c81532a4c8ce8093023e029c04481a080eb001c0158043023e51a496d842724ae140c049893b014e20a2036c11f1195010e015804b01f900ae01595b92b16010c02589a900da4a0c3f1406d8086012c4d4802b01ca494c003807501520f1489292572552046c27d84ff0a06109c9d380ad03ca0684036951513ce0302056d3a70236012c1e280e5104a124cac880ad12e205cc16c80c1956e2922054d19f0055029e24a86ff131101d6021802b03321de4015804b1352034c94180e5018e010c0cc820124a6449492b882509f656444b8812c8087012c4d4802b01ca494c0038043025e0c1c0df912524ae046c27f807501ca0c1c31980c080eb0c545c04043a506012c4d4802b01ca494c0038043224a495cac584fd233a27eca748075018e078a03ac89312e236f44f34043800e20a4015d2a9087e109c02580a901b2035c05392530086092403a80231352495c27f81bd065e43f4a60802b02de11c40c383e121963d5a054c0a724a6052402140a7a4a6010cac58075000e05e40538b2906062a62053d2a9014e02b405580a90032112c9298249009626a40038427087e124c941925709f6089c920950107c2) (q (ReplayFast.packedGroup 6 0xcdc015833500ea021c02b82ff01c20534049811f01ee2f5c6a1856500fe1c2c80c961e81ef015c17f820281d311845e840e1812656e45bb4057801a0ca4043807500720cd419b8057191e2df45a38b5116b615845254057810e0c1c006811f00ea00e419a802b066e07b40a680571962326465b870b0ac2486c65480dd076e42e206ed1b11fce04e40b780d381d2037202bc03903da021c183800d0652047c03a833700ae3364660870b0ac22af202bc039029a021c1838229001a0cd4164818b02d20cfc0f680f70216050c3a280e10f321e947f382e705d60ff479f854300ae05d2043c0750072003419a802b066e0c041948af5010e330467d8b5b193204f40a680c7072d021e1808af5060a024c0438b4716222d4416480c700fe39a2043c3050126053404395b917ad021e18280930402031c2b2807f027e39dc8d894bb010e250a03ac039001a0cd401583370402034c67f8d4116f6053403a8305012604f409f8bda80eb003419b8201066a2dec0a6832919ae33fc6a2811f025232d417f809317b639542b3807f00ea0bbc8ee8e9c825305340b486690592568c08540d38072003419a820101a60c140498301065204a409e8ce3028e031c03f813f17460b6c73d93db1cd1051e1008bc0827f031c10f413d801a0cd4b0c4129801a0ca4180830501260cd4015820119ee28546678bd5195a031c03f82c91c6639a48d894ba81a7003419480390402034c11482ff025225ac5a741298402349c1008cc503da080407b82a71941034e08f820119c6031c72281d9178100e601580d3060a00e2069c00d066e29c4015803984062b92015c00d066e0804015866309b600e406981a703e204a40a68bdf2b56464c063825b1a5104a60068337005600e4069813d031604a4184954d1476024a094c1a70402198c05c812926c61902094c1a70cc6136c09491930c8104a60d384db1dca07c4094413d866e0ca409e8acd12662b3a09ec32903e20cdc1008bdf19b2335c094c0c704b5048e32290b681a7003419a80e2807300ac0068337040200e4094830901a60cd453d8b5b16b22cfc32282ff115a08c409140d381a62d4a094c329066a2d2201cc02b001a0cdc01c8329198224cc65f40398056003419b818b00720bfc09483c52c0202e46488fcb15a104a626d931f14bd00e6015800d066e024c0c581f10402553405c8ad1029a06b48d3881519ce1ffc59c931e80570034180802b15a20cdc673833516a60ca465c84ad26263242015c00d06520cd41828093066e00ac01c84db04023b9201cc201150a2bec5658e2b263d00ae006830100560f1c19b84db066a1c3c01c87ab1036274c3b18f5e80730c141e383370652136c19a863f0aca031c0948a77151229e401c82c90d4e1e84187881b039a0882094c33703e2303c37882e3263e2b14045c18b262900e653b8a8914f24c2c66a8adf08c629fa015c3c70e1e003419483350602136c0fa95a7102e204c3a487a50056031c2b28a0500fe0bf4a7e8c0f03aa491c59e82db0de20c3a015c00d06520cd4182801d866e3df2006c00d060207e400e8305170d003608f800d003a022c7158201025200ac17f80e5049218f4103813d027e05240a3803923da310a0a3c14702932a9c5558a9f0d1619a442d81cf0d09051e10080390e1647b49be4039988a30041fc95a702d255bc40b8b1b0f3a0b9c1648038827f081c3e6863d04020c7c0be81f5027e17fc7e38561102e30043a4879d02d2399c0c0413f83ea0fe46248bff02d219a421195be827b007404581290056039409e80e505fe0074238847323ba10a421e844b081a045ca5987650fd62bdc07b8e6b205e46049e49029203a22a40748fba827b11cc21e840d15ee40ca015c0c7005504a610082291caa031c54d830705de3b646d482dd23ba264208fc201061603ee41980fa81d754bcaaa40dd85fe03941248fff1dde2ac2045c3db01d656e446688d908d6022c46580dc815709bc48d8828805708045c68b8515162e445c781f504b5007600e802b025202ac075811f04d60c1c09e950d29f21ff209ec02b04d604a41de80eb003a047c18380b30126049c4cf82010b12005c18c832d03d60bd44b88b2102b9007608f802b025209ac18081f9003a098409e4129823e024c015801704d65584a96918918ae08fc413901706260cb474d83e512e20074a499421123d047e08f826b01d60034093411f84d6047c2ae8149049200ac17f875d024202ac75180e5060a04a424e96352c9247fc33f412984d600ac182811f02920bfc2ae82490eba039409080ab1d4604a485984730852124416083c308ae58d2094c4612c92197a092c2db1c65047e01583bd024a0c4408f937e824b0c1401583bd01ca04a4092937e8253267c072802b04d603ac0b28305002e36a4092c201027d00ae1008149024a3fd407581270252039417f8305133e00ac62e813f832220cc3e7402b81d63eec114855d049227f462a80171fea263402a838d01ee057413a900700563faa094c125040204a42c48e4518b904f600b824a825304940a4898d1fea03ac093826b060207e44cf81f31176014c4c68ff5002e080407b95370d3e00ac62e86a5232e4652092c14904d608042e988872a9a1b7c19c801704d623d493e956b123d037e0618ad681ab0f1402540a78a4e39fa052c0c70065) (ReplayFast.packedGroup 6 0xbdc378928a821702d419a80e301ee2b94030859715d502d607b8ae5000202d457340f795a2003408580f715be0004573806115d61c1c19a80e30652442c3678ac88217018457580f715be046407184af1546042c0008ae70b6a047c423882d0c920d4a08fc00115ce2a542b2806115d616d438380c7170618141e283cb0bb6272c4c08ab482330004573810b152a15940308aeb154616d407b8adf0e0e031c3248119108e2e0c30283c50796176c4e592b1156904660308aeb00022b9c41684a50d4e0cac564410b860a00045738ae90ac2018457580f715be190c55185b5018e07ea07bc0f700c22bac0008ae7018e042c071846708c22ba457086670c0e16d419a8aa28217042c4e5800115ce018457580c702322a8c194811f152a04b42b295370365047e030817e8233069c13585b501764cb2085c3db014a03de0008ae7079600344e540b5878e2b42030c33700c22a5400080ec80cb0cdc0764061866e07fc551400180020ce4071820113960cdc55180bb01b60cb406381ff152a000c03086df1fea1864919933480c323f477c82e111323afa000caeb04020004572806100ca0c1404a812d016a19242338ade816b031c73d406580c22bac10089cb018e2ba4322806501c602c417f8195065214b455180bb1df102c60638095025a39ea032c33506562a8c085819480c30004572806106521a7ca36819505fe0192030c00115ca1a7c33c8c0700c224ba000caeb0162069c19a832b15462b2405a849b0952223c56f80f700020b24560810b85fe02460ff8a948003080419a832b1882042c0cc800108820cac5648335154608040e5875100d206548ed86792842494417f91cf24662a540488ab504460da2085d47115b103de3228ae9060a2a54074c30103f102d63538201139607dc986864515d20c1405a82c904bd02d610089cb03ee1c2492c88130f4a3a542d786a7018e0c3cac281d7049a09dc26e8ab5078a45f2058c201139607dc57580e326c6180c40988150f4a469c0588aa306522b243ef93a105be4892058c603102a469c38482011396031c05d81b103ae02d4568406595a2080404a84610bc60f6427482cd01d209bc08d806529da02c46f983c081d3031c84b40e787421c4206ecbf1156d034e12493ab276e499c518404b8a6e001c8bb83632232109c008804b24ce45cc14184908097509c29b8363223222f406980c7084e010c7738201025a012ca1385372232034c308800f032e1dd437e83050096033406994272cfa22f406383d90c22001c59d8b29136a247a069c043284e553402585370086031c88c8363084e509c45e8ee7001e03341f08461025a09240ab926701a6540c96f859d0ee9034e29b9119001e0cdc36c83b120fd012e06380330a6e012c1b140898b4631e2038c539237901360638ac280930034a00402d864e13841d2401584d6031c022804d009200b400a80130022003c8ee807101ba0a24aab80d30a760cd4044925b222a2ebc57b9035206627bc6ab86c303a617c41248337105d034e06e804900e2034c121811b00224becb4440d380e2477418580c700920374022801324ea3a340694089845239541838f8306520bd44c28703257a0a6404440e5a0ce40dc77c899111dd037619a804d06fe171485d85eb00e2057c21d80dd14d658c2070d03d041d037621d842b018e0114026801508e20fbc2f180dd00da18542a6813481bb083c51e9097207a222c1d3837d1bcd01c68ee80c7008a0134009800f01ba0dfc85d86a1066a48c40af91b308ce178c08780e1157e28f481e888b074e0b74038894313ee0e4c81140e18d020c1450b8e5507a6339c0ef8ce1095a408206ec0490512004434c80dd2d061c0c2d2968881bb031c024828923ba011412b8301060a46c498880d3825a250a065c3e1006502ae850909681173a342868c66811308741b88ff8810f186491992a480eb4574300405794262ab460e8c4b1806313200fc3a9003d00ae38480c700560034504402b879206149ce401d8cfe593a006c01d078a5804006801d00ae0f1403a81270112032c1828335066e0ca401584e9010e0efc055846109a100ae006801d00ae0c1417f802b066e2d32043c00d003a015c17f832915ea0f1403a812701120cd47f380cb10e20c1408f92a10056080404384e9107211c43c0891d0bae28b2043c04315ea0f1410091d90c2e293c2a3891e80eb007402b8305023e079c08c80d280af0f142a2401d801a0cd40158201007201d402b83050652022c00e808719c1022e02b83050405015e02b80e1023e00e4015808b04022efc72280c703b1022e101805781c2047c02b80750072003419a802b05fe039419480dd15ea022c2b080c71b51022e006833503be003401c805705fe0ca466386a71946022c995814d0215039617f833501ca32bc5ba816903da05341948cd10d4e022c3d487490f2a163c31e90dc81cb0bfc19a812310ca1d5c3a680e506522d0a072c2ff066e41dc78480b900de04848c480e50492039c33c822681c301d402b8039001a0cd419b80e119ca191438380e3139e11840f6814d28523372070c02b19c1021e04980c70aca01fca9b8e7680af01d401c800d066a00ac19b8201010e047c02b832915ea0bfc17780e112e207b40a68bb717ba42941228bd70e16486c0744057801a0cdc6738039001a)))) (q (q (ReplayFast.packedGroup 6 0xec886903d142d00ae0708177018e003403a807d00520c1c147802b010b15543fb87fc80572c7c0614029801a00944b880ef01c205dc063807500fa00ac04980290be24ba497d80c509fa14d429b81210d020214043840d08c604d466980af013e0f0a043c845147a021c8304121801a00944b880e102ee031c03a807d25f603bc381802b060e11c48738321024251fc5814121812604b472d40ef8d322002062c0e125d205dc0638075001a008c2ea83772c9e524c400407d8046170c2e383ef238900a60bb80c700ea555c01440758c2200ca014c09301c201f400680252aa200a44b88075099e25c4974810f2b9a18cc62c407581c24ba4a65832b0382316464b81210602593c90f86bc805305e403e80e100ea0c1c8da802908e2299c1d7867d0e0603140ab81ea818b03840158093018e00940b2820e80eb024c070807d25d2003406385f1004a008c340803b01de133c5c38075081a04d429b80c52b9a1eb203ec17701c2031c01986d70b8e170c0068023038e01f40b3830682f305dc05240e1801a17ac07091190026003c1b3809502f20f4c0be88bd13cd05e6012897102f903860068179121a17ac2e2802502fa25c411280950b96008c19a80e1051e0c1c0bf8a3f11160dc43198559163d05fe267839d04dd03864b88301018e4434070417d8b9605dc3364179a2ba0096012861500d9009664a8025066e05120bbc3c5001a432c036800d21960f148ae416388e2001cabe4107820e08047b4409d812640f204cd3d7099a171c2e1807d073a11a2044c46508ce4a1c51193ed120d01fe48f807f001a027203fc287040251fc3608b03229e457203ec5c70b861832025ccdb007300e40068a508073012c684803905fe0c1464d8d0b02c60002025c0390006012cb188d06809708045288001018e0f240c2820114a20f2401c92d1060a342a01ccbb919b6012c03e807f00722942025c04b1772024c0bb404b82f2031c02580331772342c66d820114a201f42b381b301be0cd40be404b82f202641e280c70bc646e402580930112336a04cc201013105f60718337139d05e60008093018e52245dc800d14a201e42c48e7682ef031c18081f9066a0f340af8e32809b013410741098d4204220bac17514de3a020bac387072641c20b7c6df0baa166c087c6df11b903be077803b020503be0ad803b1782080404a869f17de01a426989d113a9021e8d68bac80eb1a84077830100ea0ca4141808708ca1aaa03ac30108ca1a6403a40ef86021a6407786ad066e0cb48f9826316325942077c699060203bc23180750d420a0c41140ef8d420c04081815f17de024c347882309a64a1c7b58f9f0726390203ac6ab14861794b1a403b97820cd4063815b06560ce401d8075256e03bc2d08d33296256b4b28830101261aac79a910d08c627e203ac3350672056c0158bc102b600ec087840d066a021406386810402024c350813500ea14dc3088a18826b523c4eb811f20020594530410f86720cac1808093026a043c04280c70d1e0dac3508165823e288c1398a46821f031c1008165021e183c03a41658cc2247a03ac075006500ee01d8bc080572e345458b9300562e120adcbc12cbe080423380c72ae60254096959b1c6504d62f18cee821b01e4284814d021901b635085e3227a168c036914f21e65a6c23884890269055e2d483248287050c0004035930634dc01a414b91e22bda0a4c5891222199416a41378a4e4d22036c54b00d9049e97c935a81f7247c0ae85d3010a301a078c69b026e0aac33c40eb84724e5206ccd2d0581015e1f090cb01490026046800900ae0ce435080df01f60c2c22d84a70d42037c22d80fb29d2046c276831b0dc9002600480170d42037c07d830b0b124e4c17f80d92aa614b4169891e81b31a8406f858905fe002400b80fb08b6548408d8ff5024e16b463980d901d60cac97d826281d7347497d8d3681b31a8406f9521023613b41958d1d25f60992004c6a101be03ec2c48057001214cc88e914305fe036459b81ba80af037c35080fb0616505a004c0c700121a8406f80fb06161624114939306220bfc02b8147029203c407586451f7a2844555910900f6250a078d06101e22bdc9e78df0829328aca978af6828f599488f40098d42037c22d80fb06160c440639037206240d473586c30011037e350800301be41ac41a40df8006031c066831101be05240a38e6a82930c442f886150006031c06f8149008208040a581471cf5052e063814b031a1edc41d88f928c639e20a5c0c728c639d20a4c0c72aae051c7e440df8d42046c0a480df0522052c14c95ac82974bec0a440df8006031c30a861304023fd41519553040e037c64341498c2a000c1008311029204b44c641498006185410086a102360c44a62812d0335051e10094628287309c5048c1317c615cc6144121992e0482054c3c5015102be0578796827f11742e9413d921e060a09cc041038904a6283863a81070e2c041412784d623aa04ec2870139048e1aa91ca824317b474d41098212236a08fc0171fe5046614d8b04821708dc8d54107a11a2eaa07bc6251851018672280930b12024403040b591c600540834091801a04b2030c0c71ced00060308aeb00022b9c0858aa301ee2b940488305016a0464071832b147502460858091154504660f884ad0b6a) (q (ReplayFast.packedGroup 6 0x34a9440db801a254206bc00d0a59034e00695f681a300342b440cb801a15ba011c02312a90326006965c818b003477d40c3801a420a05ec00d2a6102ee006945e8147003498d4095801a036a03cc00d14b901d624b82db00f1019634f80f1000e208c0304023801a008a01dc03b0095006e8ee807509ce4f1400d84e7001a0254095806480eb003404a80750146019203ac429231e197200dc0c70035010602086c3083601d2058c00d282d02be04c8ce28147001c41183370146001c06f917c81470cb419b809d000e002430d89ed0119027e4e38fc905c2042a04ec20103c101e60ba906d20d20e3473e4063814a0f640318335014a002404440638602338404c806316b200344ef81f7018e1ebc04f8a7a80c7000404e8ce500c607c404c80c7013e01e419b8a16813f56a440c8739024d018e0068062813b0264006809d013e07fc4f8409f8132027405d809f000202640638079178656a438688190e72044c0ed95ef07cd027e05d80c702222f0c0868ada813b031c0068a071542306ca31870d02e102660018089800e208a043d0cb0195021600683e080ff40f40b5909680fb1f74a4c407582aa20c2038c43d00e101ae172811c80cf14ac09b4063866e0ab202ec2f11f7500ee0a88000805b3a94025402b80020534071402581d64e3a00fc043207900764cc856101ed006e05f804a8027057c01d401195ee3d02007c0931c65001e0038013001e006c2d0832b04c5003e00e80070672004ca6592e90056004429b81610402008c1bb801b004a509c0cb800f0ee900760218011818e001c19c8013005608042d7805d0c2200440e180fb28fe07f2008c0250056001c00d801306724ba4a6580c70112007c008802d00ba00744cd80a280bb022401680070672004ca6592e90022031c012802b000600cc02e89d7023e028c1c7899a805b001c19c801329964ba4008801f018e006c012802b005a021202ec007038601fa016c3390452051c00ec003005a39b46378385003a3c4a016c00304024c6c0cb903d044e0bd41d7812e803f004c01582010ea2003a00ed5c900060e04b1883af08a20624239401b804a0c14012926701ea00ac00196310026001c1958d3303d6299c72f400f80260094015800f032e085c035806700c6001c19c85e301e60f0c27e910303d5004e19a8006802300ac10080232682193ca3a400f800e0cd40158201011e431402d802500ba006c00383392996003c0db8305180e03fc4e284e908120824025400f800e0ce4a65802b0402023c862805d00b60064011801b004a0c1460380ff13161ed42f18974800f007406880250056000c00e807d060a178c30e83c50402001c2ef82ff002a17ac1b385cb225e0ebc194903d1481001e0158075010a001c233963f0021001e00e802b010a18442e285eb0402008c0128305001e02641f780c9010e03d4003801f078500460158025000658c4007c02b003a172c308828f078a01d42e2802500060264a139653032e003c00880130eea2c0c37e91b5084e001c0b18471045615b406c802d01ba290204cc01d0056172c308828f00ea17142f582010046009400183ef08e21c0c04c809d08921e0419486bc813b0e7426740998e0618dc09481a2810f085497d4075803a021402580890056172c3308611250e080401180250006527c8d48631128a0264043846f08a2102c12080748133054c676805e81130c14012408789ce026200ec0870dbe0072043c025005608040428611060a0bfc14780870bbe15bc5f881ba810f00ac012808505fe021c044861104020c1414780db078a000c04e9267018e027c8f48a41062623f204fd03d08f22594381409d805600940cb82ff010a184407992e9000622a41138a1d0032018c9a883c321f2138419d4089805618440128537284e03cc0cb4087804a0bfc0158201004658fc97480870a6e509cb2983771926065a043c0c7041e00ac0428611004a000cb1f8201060a0a3c04388a92079021e17f85df0ade3eaa042c02b004a178c2c2407d80560094001963080eb38e478084970842107c8478f0104f6125a026c541120900ae01584fd027e14d400e402b80560dfca138025019a4464007833701a500ae0b785d3003b007485d800d0056008c01283050dc61b6427480ed04322fec2e185c704da11ba015c025060a00a410c8472803b0cdc0068025250e086418282ff003a0f8486585372232004c1b3936517e23d5a00ec21908c20cdc42e888707ae0072012c075066e01340128467004a01d419c800d00fa057c94380db018e025401584650d3e139c04280872186336a043c3d7028a031c0444085a50e051405e848b127e337c2038ff080fb0094868807580ea0094026846700562aea03ac02b0ba5015e11d8f4c809b0184015c02507b200aa01dcbc90206017a015c03b004a0ca42e5915d09d20d44350802b060d00ee084915d0076009408485f1001a008c3088971021e056c18382a118da02c201dc0250212031cb1f94f70b7e593c01d8611238a3cd404e820e80770094b1f94f7021213a48da804c805714bc06b826701fa18d4a48826e804b0094014c00d00ad0096014809302ee03840638075004a03bc015803b060e47141478085163e18ca01dc0e101d200ae0bb80e1018e01d400680ef2c9e00a404985f1004a01f479a802b0602) (ReplayFast.packedGroup 6 0x12401c8033072206a44774039804606a4892903728ba23bc3b78a2b074e01f48244031805e470400585271c3a3be40788cbd040a1db43dd84471dda288c40e402f805e4774478402f8c7a002c0179381033609fc47e955714c6002c287826b015a3ec44f481d31dda2734770806b1da900be005827f01e200fc47e4025804602c2005c02f0016023c73c401f803e419c8ee802e803f002c73c802f008a1e2c0b9400b809a002c831802f23ba419c00f826b1fea555c82f8031206a106c0b98fb103a600e44e6401f805e002c0378025003e449402c404d801601bc012801f008600bc36d8058801b119c006400b805e03c4833800b02e600fe01186db1fea09ac7d889cd28e20bfc18085828017008c00f803f206a52fc3de876f01e242ac83388c3001608a40b98fbf1b7a0ee201fd11d005d007e00f903500634494017401f804601bc017835507220e4c634803320c603c400f906720b210540119537001208a41358af6805f3d3c017906301e209c2017cf4f04e200fc2ae939b00aa00fc4689035162609ac0ae862f005e00c4a6094d9065649f2018cf4f007e39e40188055019e234481a95490f661dc42ae8fbf0492021c026402f80a6015401f8e791dee3ec401794c11f7d014e02a803f1cf23d3c170906702ba18bc00180531db601b47d894c080db0154067803f11a2157481a8e791f7e25c4ae840559e9e0b840ae807120cd00fe188809304523d3c01f87bd0ede02ac170815d20ce18bc02a403f807e3d3c9e2827080ab09ac06580dd1f620b5a01fd0351e9e00fc8a8906701e2418c06788ab06b6105c1c7838520b200cc14f903e80a71db43dd94b7206900be2a080f90202041401780531b8a01bc067903511a20d14482881d2a1201cc38587b30ee208d4106816926622124427879d02663f44098809a809f39647f2402380fe008c35080888047001c02780230006022400480a500aa0944893811b22b203a2027c0c704d6008c0018099000e17c4048804f1cf239bc70e85d91cd5013e06380070132024473c80231cde000c70e833501c600042f88cf3029a1cc44a984471285008e044806d019a01fc0118003009e005400440238106000c03680990d4249d408d83d9000e002414480b70582008c3c09009000e01b400180090512020c37e86a10132036456e83068107000c03683ab0bc6001c08c870301060a2405b95ad2d05020e004806d80aa01b2040c0d524bd01fe04c809280f7150404b406980f601e201bc1ab006e50d2007c0c702be003a032c5610e160194428886722e1019639d874f029e076c99c401b8d3e51b400d8472806b02a484b4019803200d2031c1c301bd015600391b880932afc072402d800e3a3200fc42b0101004e19b821a80230744051400586720252001c0c7000a00448ae83c500d2004c00280110086000c003802d00fe178430c40138be2018c057830680230014021802d0026007c02a80110091015684b83a72079012600181c300860724752802d000a0ce466d84490092266419781148093001c81a90631cf240544db918b007301ac7df401f800600340168013000a010c0e481c30d3e119c2748ea5074e007c66d402d827a030a009c0030392010c00681c300261a7c233802c8027000c0e481c3001a010c0088ea5009611842248803123d0046001800500860ce433c807f00c2035c51740058006004400681c9000a13a2008c00303920014274806c800b0cd400440038086004c17f80030092004c0088005013a092406282271fa613ec28385571c922672008c0130092000c12480bb018a0274032400581be06ea001c0df012a031c0248013045209ac06280f1000600340028039145631e486182e1002100e6001800d27964f342308883007100160638013012a001c07890ab0486037c08b8049045209ac06480c5017203c400382050eca1fac5898f41206e00149e593cd0896027a002c2050eda1c9c3b287710e2640d47f58f4120523ed473590450b2a0d1c02a9423230e093c430808302da02840bd8004815724d4b11409d8192499a032c20b22a5016658990348027031c032809500b2037c0218013013a024c00380db01561864058409d84d647645898c6e810f23b411a40598086001c078807700ca004c04980df012a09ac05d8117040a1d943f580e7010e28ac63c953709ce016404e84d3099e103421284751f920ccca3b8a6503fa3cfa043c065012a09ac00380f100ee037c08b82050eda1eec04980eb01da021c60540ed84d6001c0788077022e08143b687bb1a92387a073c065012a09ac06f8117018a039a075c0071c663d3cb5d8f4081cf001c0788077040a1db43dd80e71e824f3444189b881cf001c0788077040a1db43dd82e120ce40dc9e688831061027e81788832819019606f801323b20192043d1c718dd019606280931f9208ec04f8e6d0d06247a009c0930176001c06f8065010e004c350806906020b44075401381ce021c03280df0086024c04a80bb018a001c19b808901d621ec1e9844912e2004a075c9e702822f02073c08700ca037c0218093012a0324062833724ce4a242c4830701ce112443d93cd21ce11c427483c508f6018a073c013164a3034073408786520252006c00d010d03a600683e8811f003404740e1801a050a054c00d0151037e00690ec81bb))) (q (q (ReplayFast.packedGroup 5 0x48ec1358014801300dc0cd80010f0a005c1358393005e00249bf40259fea09ac7d880b31399005600e804a801b1a7c000801700160054006804a8027005c0094015a20a00462d78025081a00442d780170029009663984210f09004e13f8eea8003004c015819b002e002c0028025006e298c45c88f10d8601a40004013800a005c00580130057005c005827f0181004e0178036800b001419c802a800b001c135801318e609ac0024013867244fc009815e80530ce419a8028805f00cc01a80f1006600bc04080208047008c030403780462652016c0230492018200cc2e1003100760118013000e007400b800b0052189401680231332189400b8d2900f20f2c0328000805b000c32288f0803b031c0098c2b0046004c003800b005203dc6138645011a0074832402980460c0418281f91641004e0118029098a001c37286b10026119c4df8023067202547fa80e08043247c0118037007a31bc7e4839100661a84a9b80092726046c0018007005a316c144802105a60844134403d8046247c123939f029100de48f8c6f1cda0e3c1c9838500663f2478983ad019607f200cc03f003200f402080370fc2289201bc007001600dc81b404181262afa01ec007007e419400c9037045200f455f838f070a00cc789828d0ebe052a01fc019206e00e412382431cf63f0401e8391145600cc003800b001209ac12987650f7e000c1d38ecf1df100f61148007001600de47780031df100660668023000e002c48f906500be00fc0198043016223c477c90610356006473d8a251db609543b290490e260e9ca4d90408033008c0218ef901624184003800b11e200f403b87e11dea517406980d1019602f47e0807b0eda01444ec8733051600dc04580191fed00fe0118007001641942fa8ce3072a0e2473d80d11e2500e601195368063008c042402f80c6001c0638014801b008c0064027811e001c0318015801600bc018863d002a387447e80ad2aae3bb4779841b00822bdc76e822d03a63b5200ad125002a00c416e8027045225c476c82ef03a60c1c14481f8804f00bc01880152382002ca2e876910761dac415876d0f7618f42938027207a555c51e86c311f20634426903313ee13dc2b081591be2192a013d45d0ed220ec31e88ef13ee555c87b90d5036a3fac8158857066a02d200ac031005e18f401c8023223a1a8400495372726005411480272aae37c457b89f7027600b201cd11d006200bc31e800b0a4e00cc01c945d1ada1db439987bb007e27d478f916b1fd6069c4fb902b016a215a01fd45d0eda1eec73588c12aae39d201cc023035100c6011800b0062477473d9125206e) (ReplayFast.packedGroup 4 0x4c12482ff01ea2be2005c0030016006c00680012d7a00e2006c0c70041002e00d80070022031c009800b00323f2402b800c8023000400d8007004200540088e85042623dc23c870280230054009801f0726008c57b801105c2013a011c40d226a3c1a00fc01320ba007c57b804f045e0b84717401f881a44d4948401b818e31ba00ac44d0027003c00993c50026509c0668067002a42e448f86170bee005c02f82dd0036000c760401b80021f8486380a70ed21914b12401785c2097200ac0030026011ca1383652786007427f8c5b01960b5a009c00306220054009808f018e000400390a90fc22f64102876d0f76002c6d48c712a4e2bdc019840d00350056009808f0375004e06587e10012004c17f93328027023c06587e1001200043f082ff17e20b441948193003200848cb85fc801b23bc75f4009801a0024011400d818e041c00640119e5608b4721400f818e009a006c03100650026182809108ce001c063801f005200ec007400583d20172000c0070006005c00580050012005c005826b000a3fd4000829d03d208fc15b8013001a0044478923b05b631ca008c00100b60b7c0518c728003005c0088001004a005448f4001802200044784011800a003491d8c73002e002c01282db0025000600080170022002a00ac005001a)) (q (ReplayFast.packedGroup 3 0x60078001018e000e002891f01e236a2000c229002615741248015018e00042ae800f000e4764009813929661db43dd8521000600140078c710002048c58980bf069e0042003c0070006002a00ac00f000e08a402188bd0002004c87a94b30ed220ec00280170c2e247c02f85f705ba3b0405386450b790046002801300e9003600280132c41002e00280170026185c02f8e991fe20b744778ec0800b0014038800f001600140668013018e3f24736823b0011002e0028071000a033400982ff060a09240008a69065a0ca4195801d030d0016007800b0d3e03c4002818f002636f40164005800a18bcb1981eb01e2) (ReplayFast.packedGroup 1 0x1001e000a000c0010011000e00380f1000608dc11c800c8007001c07880050026000c76c823b0249001e002801313cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41767 : (runProg 6 (evenMask 217) (s41767,get4 s41767 0) p41767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h76 h82 h88 h90 h92 h94 h96 h100 h102 h103 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s41767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,Z7451,(R u1 Z3 1)⟩,⟨(R u26 (R u18 Z881 18) 26),Z4784,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z2122,Z5350,Z2122,Z2122⟩,⟨Z2879,Z6643,Z2879,Z2879⟩⟩,⟨⟨Z162,Z3883,Z7629,Z162⟩,⟨(R u94 Z1110 94),(R Z4916 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2328,(R (R Z5480 u38 38) u102 102),Z2328,Z2328⟩,⟨Z3071,Z6815,Z3071,Z3071⟩⟩,⟨⟨Z364,Z4202,Z364,Z364⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5058,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u113 Z2528 113),(R Z5788 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6995,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4582 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1815 u100 100),Z5195,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2694 u100 100),Z6131,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3519,Z7145,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7497 u88 88),(R u65 Z28 65)⟩,⟨Z965,Z4811,Z965,Z965⟩,⟨Z2156,(R (R Z5384 u38 38) u102 102),Z2156,Z2156⟩,⟨Z2912,Z6721,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z4024,Z7758,(R u1 Z211 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4942 u76 76) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2352,(R (R Z5622 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6861,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4264,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1491,Z5085,Z1491,Z1491⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5811 u38 38) u102 102),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3328,Z7036,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z659 79),Z4658,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u103 Z1911 103),Z5221,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u113 Z2733 113),Z6291,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7168,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3817,(R Z7538 u88 88),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u92 Z1004 92),Z4847,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u108 Z2178 108),Z5410,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u26 Z2972 26),Z6744,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4072 u76 76),Z7785,(R Z270 u38 38)⟩,⟨Z1205,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1205,Z1205⟩,⟨Z2381,(R Z5671 u100 100),Z2381,Z2381⟩,⟨Z3191,Z6888,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),Z4308,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5118 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z5870,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3408,(R Z7085 u88 88),Z3408,Z3408⟩⟩,⟨⟨(R u94 Z707 94),(R Z4735 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5282 u38 38) u102 102),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z2779 u38 38),(R Z6387 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3644,(R Z7319 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7563 u88 88),(R u65 Z118 65)⟩,⟨Z1070,Z4888,Z1070,Z1070⟩,⟨(R u108 Z2269 108),(R (R Z5445 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3016 u90 90),Z6785,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z300,(R Z4116 u76 76),Z7832,Z300⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2477 u44 44),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3222 94),Z6937,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4464,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1758,(R (R Z5160 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2664,Z6027,Z2664,Z2664⟩,⟨Z3465,Z7106,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4759 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5317 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z6563,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,Z7392,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,Z7460,(R u1 Z9 1)⟩,⟨Z922,(R (R Z4790 u38 38) u102 102),Z922,Z922⟩,⟨Z2134,Z5357,Z2134,Z2134⟩,⟨Z2883,Z6667,Z2883,Z2883⟩⟩,⟨⟨Z173,(R Z3976 u76 76),Z7733,Z173⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4920 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2338,Z5507,Z2338,Z2338⟩,⟨(R (R Z3094 u28 28) u44 44),Z6841,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z369,(R (R Z4218 u38 38) u102 102),Z369,Z369⟩,⟨Z1447,Z5066,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7006,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R (R Z4594 u38 38) u102 102),Z618,Z618⟩,⟨Z1824,Z5201,Z1824,Z1824⟩,⟨(R Z2698 u100 100),Z6147,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3536,Z7150,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7522 u88 88),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4829 u38 38) u102 102),Z970,Z970⟩,⟨(R u108 Z2165 108),(R (R Z5388 u38 38) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2940 113),Z6728,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4038,Z7766,(R u65 Z225 65)⟩,⟨Z1183,(R Z4949 u76 76),Z1183,Z1183⟩,⟨Z2360,Z5642,Z2360,Z2360⟩,⟨(R u63 Z3140 63),Z6866,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4275 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5090,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2549 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,Z7064,Z3359,Z3359⟩⟩,⟨⟨Z680,Z4706,Z680,Z680⟩,⟨(R u103 Z2006 103),(R (R Z5249 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2744 113),Z6323,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,Z7172,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7545 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4864 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2187,Z5415,Z2187,Z2187⟩,⟨(R u26 Z2984 26),Z6764,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z275,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7796,Z275⟩,⟨(R u26 Z1236 26),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2390,(R (R Z5679 u38 38) u102 102),Z2390,Z2390⟩,⟨(R Z3200 u30 30),Z6894,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z455,(R (R Z4336 u38 38) u102 102),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5128 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z5957,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7089 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4741 u76 76) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2048,Z5296,Z2048,Z2048⟩,⟨Z2792,(R Z6399 u88 88),Z2792,Z2792⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7588,(R u65 Z129 65)⟩,⟨Z1075,Z4900,Z1075,Z1075⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5453,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3025 63),(R Z6793 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4126,Z7841,(R u79 Z334 79)⟩,⟨(R Z1363 u28 28),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z5768 u100 100),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨(R u63 Z3233 63),Z6945,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1762 u100 100),(R (R Z5164 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z6067,Z2668,Z2668⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2102,Z5323,Z2102,Z2102⟩,⟨(R u127 Z2847 127),Z6579,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R Z7398 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7472,(R u65 Z20 65)⟩,⟨Z948,Z4797,Z948,Z948⟩,⟨Z2142,Z5361,Z2142,Z2142⟩,⟨Z2888,Z6699,Z2888,Z2888⟩⟩,⟨⟨(R Z190 u100 100),Z3984,Z7738,(R Z190 u100 100)⟩,⟨Z1135,(R Z4925 u76 76),Z1135,Z1135⟩,⟨(R Z2342 u111 111),(R (R (R Z5608 u38 38) u100 100) u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 Z3100 108),Z6846,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z376,Z4238,Z376,Z376⟩,⟨(R Z1471 u30 30),Z5072,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2536 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7018,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4604 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1831,Z5206,Z1831,Z1831⟩,⟨(R u49 Z2705 49),Z6167,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,Z7155,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7527 u88 88),(R u1 Z37 1)⟩,⟨Z976,Z4835,Z976,Z976⟩,⟨Z2169,Z5399,Z2169,Z2169⟩,⟨(R u113 Z2952 113),Z6733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4050 u76 76),Z7774,(R u65 Z233 65)⟩,⟨Z1189,(R Z4954 u76 76),Z1189,Z1189⟩,⟨(R Z2369 u38 38),Z5649,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4286,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 Z1535 94),Z5096,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2569 113),Z5850,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩,⟨⟨(R Z695 u30 30),Z4714,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u103 Z2013 103),(R Z5273 u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2755,Z6343,Z2755,Z2755⟩,⟨Z3620,Z7304,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7550 u88 88),Z88⟩,⟨(R Z1045 u17 17),(R (R Z4869 u38 38) u102 102),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u108 Z2217 108),(R Z5433 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,Z6772,Z2997,Z2997⟩⟩,⟨⟨Z285,(R Z4098 u76 76),Z7815,Z285⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2399 u102 102),Z5703,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3208,Z6899,Z3208,Z3208⟩⟩,⟨⟨(R u26 Z475 26),Z4364,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5137,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z5991,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7094 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z4749 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5302,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z2802 u102 102),Z6435,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3658,Z7361,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z146,Z3875,Z7602,Z146⟩,⟨Z1080,(R Z4904 u76 76),Z1080,Z1080⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5469 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3050 127),(R Z6799 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4152 u100 100),Z7851,(R u79 Z343 79)⟩,⟨(R u92 Z1370 92),(R Z5050 u76 76),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2512 49),(R Z5775 u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3238 63),(R Z6952 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1785,Z5184,Z1785,Z1785⟩,⟨Z2672,Z6087,Z2672,Z2672⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z762 15),(R Z4774 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,Z5340,Z2108,Z2108⟩,⟨Z2859,Z6599,Z2859,Z2859⟩,⟨Z3703,(R Z7407 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7487,(R u65 Z24 65)⟩,⟨Z952,(R Z4803 u100 100),Z952,Z952⟩,⟨Z2146,(R Z5379 u100 100),Z2146,Z2146⟩,⟨(R (R Z2907 u88 88) u128 128),Z6713,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z194,Z4002,Z7751,Z194⟩,⟨Z1167,(R Z4934 u76 76),Z1167,Z1167⟩,⟨(R Z2347 u111 111),(R Z5616 u100 100),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6853,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨(R u94 Z1481 94),(R Z5078 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,(R (R Z5807 u38 38) u102 102),Z2541,Z2541⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4612 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1892 u38 38) u39 39),(R (R Z5213 u38 38) u102 102),(R (R Z1892 u38 38) u39 39),(R (R Z1892 u38 38) u39 39)⟩,⟨(R u49 Z2719 49),Z6271,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3811,(R Z7532 u88 88),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z983 18),(R (R Z4840 u38 38) u102 102),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u108 Z2174 108),Z5404,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,(R Z4058 u76 76),Z7779,Z247⟩,⟨Z1198,(R Z4963 u76 76),Z1198,Z1198⟩,⟨Z2375,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2375,Z2375⟩,⟨(R u127 Z3165 127),Z6882,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4298,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5100,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2575 113),Z5864,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z7079,Z3395,Z3395⟩⟩,⟨⟨(R u94 Z703 94),Z4724,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u103 Z2022 103),(R (R Z5278 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,(R Z6367 u88 88),Z2775,Z2775⟩,⟨Z3637,(R Z7313 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7555 u88 88),(R u1 Z104 1)⟩,⟨Z1052,(R (R Z4873 u38 38) u102 102),Z1052,Z1052⟩,⟨(R u108 Z2224 108),Z5439,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3012,Z6778,Z3012,Z3012⟩⟩,⟨⟨(R Z296 u102 102),(R Z4108 u76 76),Z7822,(R Z296 u102 102)⟩,⟨Z1287,(R (R Z5018 u76 76) u100 100),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5707,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3212 94),Z6930,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z503,Z4444,Z503,Z503⟩,⟨(R Z1734 u38 38),(R Z5155 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2636 113),Z6007,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),Z4753,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u103 Z2064 103),Z5310,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2806,Z6543,Z2806,Z2806⟩,⟨Z3666,Z7369,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z158,Z3879,Z7617,Z158⟩,⟨(R u18 Z1088 18),(R Z4909 u76 76),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2302,(R (R Z5475 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u127 Z3061 127),(R Z6804 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,Z4176,Z354,Z354⟩,⟨(R u92 Z1377 92),(R Z5054 u76 76),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5784 u100 100),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3244 63),(R Z6958 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4572 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,Z5190,Z1789,Z1789⟩,⟨Z2684,Z6107,Z2684,Z2684⟩,⟨Z3506,Z7141,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4780,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2113,Z5346,Z2113,Z2113⟩,⟨Z2874,Z6619,Z2874,Z2874⟩,⟨Z3716,Z7421,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7453,(R u1 Z4 1)⟩,⟨(R u26 (R u18 Z882 18) 26),Z4786,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z2130,Z5351,Z2130,Z2130⟩,⟨Z2880,Z6647,Z2880,Z2880⟩⟩,⟨⟨Z164,Z3885,Z7630,Z164⟩,⟨(R u94 Z1111 94),(R Z4917 u76 76),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2329,Z5504,Z2329,Z2329⟩,⟨Z3082,Z6817,Z3082,Z3082⟩⟩,⟨⟨Z365,Z4204,Z365,Z365⟩,⟨(R u92 Z1429 92),Z5060,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2529 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z6998,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4584 u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1819,Z5196,Z1819,Z1819⟩,⟨Z2695,Z6135,Z2695,Z2695⟩,⟨Z3521,Z7146,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7498 u88 88),(R u65 Z29 65)⟩,⟨Z966,Z4812,Z966,Z966⟩,⟨(R Z2157 u44 44),(R (R Z5385 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2920 49),Z6722,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4028,Z7763,(R u1 Z213 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z4943 u38 38) u76 76) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2354,(R (R Z5623 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3124,Z6862,Z3124,Z3124⟩⟩,⟨⟨(R Z401 u80 80),Z4266,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1492,Z5086,Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7054 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u103 Z1912 103),(R Z5237 u100 100),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u113 Z2738 113),(R Z6295 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,Z7169,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7539 u88 88),(R u65 Z62 65)⟩,⟨(R u92 Z1005 92),Z4848,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2180,Z5412,Z2180,Z2180⟩,⟨Z2977,Z6745,Z2977,Z2977⟩⟩,⟨⟨(R Z271 u38 38),(R Z4076 u76 76),Z7793,(R Z271 u38 38)⟩,⟨(R Z1207 u32 32),(R Z4988 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2384,(R (R Z5676 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3194,Z6891,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4310,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1659,Z5123,Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z5871,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7086 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z714 94),(R Z4736 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5283 u38 38) u102 102),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2781,(R Z6391 u88 88),Z2781,Z2781⟩,⟨Z3645,Z7331,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7564 u88 88),(R u65 Z126 65)⟩,⟨Z1071,Z4892,Z1071,Z1071⟩,⟨(R u108 Z2271 108),Z5450,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3017 u90 90),Z6790,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4118 u76 76),Z7837,(R u15 Z308 15)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2478,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2478,Z2478⟩,⟨(R u94 Z3223 94),Z6939,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4474 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5161 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2665,Z6031,Z2665,Z2665⟩,⟨Z3467,Z7128,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),Z4761,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,(R (R Z5318 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6567,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3691,Z7395,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,Z7462,(R u1 Z12 1)⟩,⟨Z927,Z4793,Z927,Z927⟩,⟨Z2135,Z5358,Z2135,Z2135⟩,⟨Z2884,Z6671,Z2884,Z2884⟩⟩,⟨⟨Z179,Z3978,Z7734,Z179⟩,⟨Z1129,(R Z4921 u76 76),Z1129,Z1129⟩,⟨Z2339,Z5508,Z2339,Z2339⟩,⟨(R (R Z3095 u28 28) u44 44),Z6842,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z372,(R (R Z4220 u38 38) u102 102),Z372,Z372⟩,⟨(R Z1468 u30 30),Z5069,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4596 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1825,Z5202,Z1825,Z1825⟩,⟨(R Z2699 u100 100),Z6155,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3539,Z7151,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R Z7523 u88 88),(R u65 Z34 65)⟩,⟨(R u18 Z971 18),Z4831,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u108 Z2166 108),(R (R Z5389 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2943 113),Z6729,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4042,Z7767,(R u65 Z226 65)⟩,⟨Z1185,(R Z4950 u76 76),Z1185,Z1185⟩,⟨Z2361,Z5643,Z2361,Z2361⟩,⟨(R u127 Z3151 127),Z6868,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,(R Z4276 u100 100),Z406,Z406⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5092 u100 100),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5816 u38 38) u102 102),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3365,Z7065,Z3365,Z3365⟩⟩,⟨⟨Z689,Z4708,Z689,Z689⟩,⟨(R u103 Z2007 103),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2745 113),Z6327,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R Z7293 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R Z7546 u88 88),(R u65 Z68 65)⟩,⟨Z1023,(R Z4865 u100 100),Z1023,Z1023⟩,⟨Z2189,Z5416,Z2189,Z2189⟩,⟨Z2986,(R Z6765 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z276,(R (R (R Z4088 u38 38) u76 76) u102 102),Z7802,Z276⟩,⟨(R u26 Z1238 26),(R Z4999 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2395 u102 102),Z5690,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3201 u30 30),Z6895,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5129 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z5959,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R Z7091 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2049,Z5297,Z2049,Z2049⟩,⟨Z2794,Z6411,Z2794,Z2794⟩,⟨Z3652,Z7358,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7593,(R u65 Z130 65)⟩,⟨Z1076,Z4901,Z1076,Z1076⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6796 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4128,Z7842,(R u103 (R u79 Z335 79) 103)⟩,⟨(R Z1364 u28 28),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2509 49),(R Z5769 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R Z6946 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4500,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1763 u102 102),Z5175,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,Z6071,Z2669,Z2669⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z4768,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z2104,Z5324,Z2104,Z2104⟩,⟨(R u127 (R u103 Z2849 103) 127),Z6587,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3697,(R Z7401 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7475,(R u65 Z21 65)⟩,⟨Z949,Z4798,Z949,Z949⟩,⟨Z2143,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2143,Z2143⟩,⟨Z2891,Z6703,Z2891,Z2891⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3986,Z7739,(R (R Z191 u76 76) u100 100)⟩,⟨Z1142,(R (R Z4927 u76 76) u100 100),Z1142,Z1142⟩,⟨(R Z2343 u111 111),(R Z5613 u100 100),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u92 Z3101 92),Z6847,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z377,Z4240,Z377,Z377⟩,⟨(R u94 Z1478 94),Z5073,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2537 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7020,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4606 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1834,Z5207,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6255,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,Z7156,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3799,(R Z7528 u88 88),(R u18 (R u1 Z38 1) 18)⟩,⟨Z977,Z4836,Z977,Z977⟩,⟨Z2171,Z5400,Z2171,Z2171⟩,⟨(R u113 Z2953 113),(R Z6734 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u76 76),Z7775,(R u65 Z237 65)⟩,⟨Z1192,(R (R Z4956 u76 76) u100 100),Z1192,Z1192⟩,⟨(R Z2370 u38 38),Z5650,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3162 127),Z6878,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4288,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1536 94),Z5097,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2570 113),Z5851,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z7072,Z3378,Z3378⟩⟩,⟨⟨(R Z696 u30 30),Z4716,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u103 Z2015 103),(R Z5274 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2757,Z6347,Z2757,Z2757⟩,⟨Z3632,Z7305,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R Z7551 u88 88),(R u1 Z91 1)⟩,⟨(R Z1046 u17 17),(R (R Z4870 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 Z2218 108),(R (R Z5434 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3002,Z6775,Z3002,Z3002⟩⟩,⟨⟨Z287,(R Z4100 u76 76),Z7816,Z287⟩,⟨(R Z1283 u90 90),(R (R Z5015 u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2400 u102 102),Z5704,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3209,Z6900,Z3209,Z3209⟩⟩,⟨⟨(R u26 Z478 26),(R Z4430 u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z5995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z4750 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5303,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z2803 u102 102),Z6447,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3661,Z7362,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z147,Z3876,Z7604,Z147⟩,⟨(R u18 Z1082 18),(R Z4905 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5470 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6800 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4154 u38 38) u102 102),Z7852,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u92 Z1371 92),(R Z5051 u76 76),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2514 49),(R Z5776 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R Z6955 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4562 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1786 u39 39),Z5187,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2673,Z6091,Z2673,Z2673⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4775 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,(R Z5342 u100 100),Z2109,Z2109⟩,⟨Z2866,Z6603,Z2866,Z2866⟩,⟨Z3704,(R Z7408 u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7488,(R u65 Z25 65)⟩,⟨Z960,(R (R Z4804 u38 38) u102 102),Z960,Z960⟩,⟨Z2153,(R Z5380 u100 100),Z2153,Z2153⟩,⟨(R (R Z2909 u88 88) u128 128),Z6716,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4010 u100 100),Z7753,(R u1 Z199 1)⟩,⟨Z1168,(R Z4936 u76 76),Z1168,Z1168⟩,⟨Z2348,(R (R Z5618 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u108 Z3111 108),Z6854,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z383,Z4252,Z383,Z383⟩,⟨(R u94 Z1482 94),(R (R Z5079 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4616 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1893 u38 38) u39 39),Z5218,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u113 Z2727 113),Z6279,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z7161,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7533 u88 88),(R u1 Z42 1)⟩,⟨(R u18 Z986 18),Z4842,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u108 Z2175 108),Z5405,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨Z261,(R Z4060 u76 76),Z7781,Z261⟩,⟨Z1201,(R Z4964 u76 76),Z1201,Z1201⟩,⟨Z2377,(R Z5668 u100 100),Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6883,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4300,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5101,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R Z2593 u82 82),Z5865,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3399,Z7080,Z3399,Z3399⟩⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5279 u38 38) u102 102),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2776 u38 38),(R Z6371 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,(R Z7316 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R Z7556 u88 88),(R u65 Z115 65)⟩,⟨Z1053,(R (R Z4874 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u108 Z2225 108),Z5440,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3013 u90 90),(R Z6779 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4110 u76 76),Z7827,(R Z297 u102 102)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5019 u76 76) u100 100),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2454,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2454,Z2454⟩,⟨(R u94 Z3213 94),Z6931,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4448,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1735 u38 38),(R Z5156 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z6015,Z2645,Z2645⟩,⟨Z3460,Z7103,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),Z4755,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u103 Z2065 103),Z5311,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,Z7374,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7622,Z159⟩,⟨(R u18 Z1089 18),(R (R Z4911 u76 76) u100 100),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2318,(R (R Z5477 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z6805 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z356,Z4178,Z356,Z356⟩,⟨Z1387,(R Z5055 u76 76),Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R Z5785 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6969,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z576,(R Z4574 u100 100),Z576,Z576⟩,⟨(R Z1791 u39 39),Z5191,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2686,Z6111,Z2686,Z2686⟩,⟨Z3508,Z7142,Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4781,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2115,Z5347,Z2115,Z2115⟩,⟨Z2875,Z6623,Z2875,Z2875⟩,⟨Z3719,Z7422,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,Z7458,(R u1 Z5 1)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4787,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2131,(R (R Z5354 u38 38) u102 102),Z2131,Z2131⟩,⟨Z2881,Z6659,Z2881,Z2881⟩⟩,⟨⟨Z165,Z3886,Z7631,Z165⟩,⟨Z1112,(R Z4918 u76 76),Z1112,Z1112⟩,⟨Z2330,Z5505,Z2330,Z2330⟩,⟨(R Z3092 u44 44),Z6839,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z366,(R Z4214 u100 100),Z366,Z366⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5063 u100 100),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u113 Z2530 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6999,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4586 u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1821,(R Z5198 u100 100),Z1821,Z1821⟩,⟨(R Z2696 u100 100),Z6139,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3524,Z7148,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R Z7499 u88 88),(R u65 Z30 65)⟩,⟨Z967,Z4826,Z967,Z967⟩,⟨(R u108 Z2163 108),(R (R Z5386 u38 38) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2921 49),Z6725,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z218,Z4032,Z7764,Z218⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4945 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2355,(R (R Z5624 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z6863,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4268,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1493,Z5087,Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨Z669,Z4680,Z669,Z669⟩,⟨(R Z1922 u102 102),(R (R Z5238 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7170,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R Z7543 u88 88),(R u65 Z63 65)⟩,⟨Z1006,(R (R (R Z4859 u38 38) u100 100) u102 102),Z1006,Z1006⟩,⟨Z2181,Z5413,Z2181,Z2181⟩,⟨(R u26 Z2978 26),Z6746,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4082 u76 76) u100 100),Z7794,(R Z272 u38 38)⟩,⟨(R Z1208 u32 32),(R Z4990 u76 76),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2386,(R (R Z5677 u38 38) u102 102),Z2386,Z2386⟩,⟨Z3198,Z6892,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4332 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z5872,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7087 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z715,(R Z4738 u76 76),Z715,Z715⟩,⟨Z2030,(R (R Z5284 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2783,(R Z6393 u88 88),Z2783,Z2783⟩,⟨Z3647,Z7353,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R Z7565 u88 88),(R u65 Z127 65)⟩,⟨Z1072,Z4894,Z1072,Z1072⟩,⟨(R u108 Z2274 108),Z5451,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R Z4120 u76 76),Z7839,(R u79 Z328 79)⟩,⟨Z1341,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1341,Z1341⟩,⟨(R Z2479 u44 44),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3224 u128 128),Z6943,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4476 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5162 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2666,(R Z6047 u88 88),Z2666,Z2666⟩,⟨Z3488,Z7129,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),Z4765,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,Z5320,Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6571,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3692,Z7396,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3747,Z7465,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z940 u17 17),Z4795,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2136,Z5359,Z2136,Z2136⟩,⟨Z2885,Z6691,Z2885,Z2885⟩⟩,⟨⟨(R Z188 u76 76),Z3980,Z7735,(R Z188 u76 76)⟩,⟨Z1130,(R Z4922 u76 76),Z1130,Z1130⟩,⟨Z2340,(R (R Z5589 u38 38) u102 102),Z2340,Z2340⟩,⟨(R (R Z3096 u28 28) u44 44),Z6844,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z374,Z4232,Z374,Z374⟩,⟨(R Z1469 u30 30),Z5070,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2534 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7008,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4600 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1828,Z5204,Z1828,Z1828⟩,⟨Z2700,Z6159,Z2700,Z2700⟩,⟨Z3546,Z7152,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3791,(R Z7524 u88 88),Z35⟩,⟨(R u18 Z973 18),Z4832,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2167,Z5397,Z2167,Z2167⟩,⟨(R u113 Z2946 113),Z6730,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4046,Z7768,(R u65 Z227 65)⟩,⟨Z1186,(R Z4951 u76 76),Z1186,Z1186⟩,⟨Z2364,Z5647,Z2364,Z2364⟩,⟨(R u127 Z3152 127),Z6870,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4278 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5093 u38 38) u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5843,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩,⟨⟨(R Z692 u30 30),Z4710,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u103 Z2009 103),(R Z5270 u100 100),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2750,Z6335,Z2750,Z2750⟩,⟨Z3596,Z7297,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7548 u88 88),(R u65 Z70 65)⟩,⟨Z1025,(R Z4866 u100 100),Z1025,Z1025⟩,⟨(R Z2212 u44 44),Z5417,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨Z281,(R Z4094 u76 76),Z7807,Z281⟩,⟨(R u26 Z1241 26),(R Z5000 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2396 u102 102),Z5695,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3202 u30 30),Z6897,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u26 Z471 26),Z4348,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z5967,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7092 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z726 15),(R Z4744 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2050,Z5299,Z2050,Z2050⟩,⟨(R Z2800 u102 102),Z6415,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3654,Z7359,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z7594,Z139⟩,⟨(R u18 Z1077 18),Z4902,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5466 u100 100),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3045 127),(R Z6797 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4132,Z7849,(R u79 Z340 79)⟩,⟨(R Z1366 u28 28),(R Z5040 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2510 49),(R Z5772 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),(R Z6949 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4502,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨Z2670,Z6075,Z2670,Z2670⟩,⟨Z3495,Z7134,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z759 15),Z4769,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2105,Z5325,Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6591,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7402 u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7483,(R u65 Z22 65)⟩,⟨Z950,Z4800,Z950,Z950⟩,⟨Z2144,(R Z5376 u100 100),Z2144,Z2144⟩,⟨Z2897,Z6707,Z2897,Z2897⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3992,Z7740,(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1153,Z1153⟩,⟨(R Z2344 u111 111),(R Z5614 u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u108 Z3105 108),Z6849,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z378,Z4242,Z378,Z378⟩,⟨(R u94 Z1479 94),Z5075,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2538 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7021,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4608 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1837,Z5209,Z1837,Z1837⟩,⟨(R u49 Z2707 49),Z6259,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,Z7157,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7529 u88 88),(R u1 Z39 1)⟩,⟨Z980,Z4837,Z980,Z980⟩,⟨Z2172,Z5401,Z2172,Z2172⟩,⟨(R u113 Z2955 113),Z6735,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4054 u76 76),Z7776,(R u65 Z238 65)⟩,⟨Z1194,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1194,Z1194⟩,⟨Z2371,Z5651,Z2371,Z2371⟩,⟨(R u127 Z3163 127),Z6880,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z429,Z4292,Z429,Z429⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5098,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2572 113),Z5853,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7074,Z3380,Z3380⟩⟩,⟨⟨(R Z697 u30 30),Z4718,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u103 Z2016 103),(R Z5275 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,(R Z6351 u88 88),Z2768,Z2768⟩,⟨Z3633,(R Z7310 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R Z7553 u88 88),(R u1 Z92 1)⟩,⟨(R Z1048 u17 17),(R (R Z4871 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2219 108),Z5436,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3005,Z6776,Z3005,Z3005⟩⟩,⟨⟨Z294,(R Z4104 u76 76),Z7817,Z294⟩,⟨(R Z1285 u90 90),(R (R Z5016 u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5705,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),(R Z6918 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z481,(R (R Z4434 u38 38) u102 102),Z481,Z481⟩,⟨Z1712,(R Z5153 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z5999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z7098,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),Z4751,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5307,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R Z2804 u102 102),Z6535,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3663,Z7367,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z148,Z3877,Z7611,Z148⟩,⟨(R u18 Z1083 18),(R Z4906 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2295,(R Z5471 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3056 127),(R Z6802 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4156 u38 38) u102 102),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u92 Z1375 92),(R Z5052 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2515 49),(R Z5779 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z6956 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4564 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1787 u39 39),Z5188,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,Z6095,Z2678,Z2678⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z765 15),Z4777,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2110,(R (R Z5343 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2871,Z6607,Z2871,Z2871⟩,⟨Z3706,(R Z7409 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7491 u88 88),(R u65 Z26 65)⟩,⟨Z961,Z4809,Z961,Z961⟩,⟨Z2154,(R Z5381 u100 100),Z2154,Z2154⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6717 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4012 u100 100),Z7755,(R u1 Z200 1)⟩,⟨Z1171,(R Z4937 u76 76),Z1171,Z1171⟩,⟨Z2349,(R (R Z5619 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u92 Z3112 92),Z6855,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z386,Z4256,Z386,Z386⟩,⟨(R u94 Z1483 94),Z5081,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2543 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7034,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4620 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5219,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2731 113),Z6283,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7162,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3814,(R Z7536 u88 88),(R u18 (R u1 Z43 1) 18)⟩,⟨Z989,Z4845,Z989,Z989⟩,⟨(R u108 Z2176 108),Z5406,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨Z268,(R Z4064 u76 76),Z7783,Z268⟩,⟨(R Z1203 u32 32),(R Z4965 u76 76),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2378,(R Z5669 u100 100),Z2378,Z2378⟩,⟨Z3175,Z6886,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4302,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5115,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z5866,Z2594,Z2594⟩,⟨Z3401,Z7081,Z3401,Z3401⟩⟩,⟨⟨(R u94 Z705 94),(R Z4733 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z5280 u38 38) u102 102),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2777 u38 38),(R Z6375 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3641,(R Z7317 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z7561 u88 88),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z4875 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2229,Z5441,Z2229,Z2229⟩,⟨(R Z3014 u90 90),Z6783,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4112 u76 76),Z7829,(R Z298 u102 102)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5020 u76 76) u100 100),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2475 u44 44),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3220,(R Z6932 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z507 u76 76),Z4456,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1736,(R (R Z5158 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2647,Z6019,Z2647,Z2647⟩,⟨Z3463,Z7104,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z736 15),Z4756,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u103 Z2066 103),Z5312,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u63 Z2821 63),Z6555,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3670,Z7376,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z7627,Z160⟩,⟨Z1092,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1092,Z1092⟩,⟨Z2326,(R (R Z5478 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6808,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z357,Z4190,Z357,Z357⟩,⟨(R Z1393 u95 95),(R Z5056 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5786 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6970,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4576 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u103 Z1808 103),Z5192,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2688,(R Z6115 u88 88),Z2688,Z2688⟩,⟨Z3514,Z7143,Z3514,Z3514⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4782,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2116,Z5348,Z2116,Z2116⟩,⟨Z2877,Z6631,Z2877,Z2877⟩,⟨Z3722,Z7444,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3743,Z7459,(R u1 Z8 1)⟩,⟨Z917,(R Z4789 u100 100),Z917,Z917⟩,⟨Z2133,Z5356,Z2133,Z2133⟩,⟨Z2882,Z6663,Z2882,Z2882⟩⟩,⟨⟨Z167,(R Z3974 u76 76),Z7632,Z167⟩,⟨(R u94 Z1122 94),(R Z4919 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2331,Z5506,Z2331,Z2331⟩,⟨(R Z3093 u28 28),Z6840,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z368,(R Z4216 u100 100),Z368,Z368⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R (R Z5064 u38 38) u102 102),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u113 Z2531 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7000,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4588 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1822,(R (R Z5199 u38 38) u102 102),Z1822,Z1822⟩,⟨(R Z2697 u100 100),Z6143,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3525,Z7149,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R Z7500 u88 88),(R u65 Z31 65)⟩,⟨Z969,(R Z4828 u100 100),Z969,Z969⟩,⟨(R u108 Z2164 108),(R (R Z5387 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2932 49),Z6727,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,Z7765,(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4948 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2358,Z5635,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6865,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4274 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1499 u95 95),Z5089,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5814 u38 38) u102 102),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u103 Z2004 103),(R Z5248 u100 100),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2743 113),Z6319,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7171,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7544 u88 88),(R u65 Z65 65)⟩,⟨(R u92 Z1016 92),(R Z4863 u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2182,Z5414,Z2182,Z2182⟩,⟨(R u26 Z2981 26),Z6747,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4084 u76 76) u100 100),Z7795,(R Z273 u38 38)⟩,⟨Z1235,(R (R Z4992 u76 76) u100 100),Z1235,Z1235⟩,⟨Z2387,(R (R Z5678 u38 38) u102 102),Z2387,Z2387⟩,⟨(R Z3199 u30 30),Z6893,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4334 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2619,Z5955,Z2619,Z2619⟩,⟨Z3433,(R Z7088 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u94 Z716 94),(R Z4739 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2047,Z5295,Z2047,Z2047⟩,⟨Z2790,(R Z6395 u88 88),Z2790,Z2790⟩,⟨Z3649,Z7354,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R Z7566 u88 88),(R u65 Z128 65)⟩,⟨Z1074,Z4899,Z1074,Z1074⟩,⟨(R u108 Z2280 108),Z5452,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3024 63),Z6792,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4124,Z7840,(R u79 Z331 79)⟩,⟨(R Z1362 u28 28),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2491 108),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3232 63),Z6944,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R (R Z4480 u38 38) u102 102),Z512,Z512⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5163 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2667,Z6063,Z2667,Z2667⟩,⟨Z3489,Z7130,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2095,Z5321,Z2095,Z2095⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6575,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3694,Z7397,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,Z7467,(R u65 Z19 65)⟩,⟨(R Z941 u17 17),Z4796,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2141,Z5360,Z2141,Z2141⟩,⟨Z2886,Z6695,Z2886,Z2886⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3982,Z7737,(R (R Z189 u76 76) u100 100)⟩,⟨Z1133,(R Z4924 u76 76),Z1133,Z1133⟩,⟨Z2341,Z5595,Z2341,Z2341⟩,⟨(R (R Z3097 u28 28) u44 44),Z6845,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z375,Z4236,Z375,Z375⟩,⟨(R Z1470 u30 30),Z5071,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2535 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z7015,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4602 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1830,Z5205,Z1830,Z1830⟩,⟨(R u49 Z2701 49),Z6163,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3547,Z7154,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R Z7525 u88 88),(R u1 Z36 1)⟩,⟨(R u18 Z974 18),Z4834,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2168,Z5398,Z2168,Z2168⟩,⟨(R u113 Z2947 113),Z6732,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4048,Z7773,(R u65 Z232 65)⟩,⟨Z1188,(R Z4953 u76 76),Z1188,Z1188⟩,⟨Z2367,Z5648,Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z6871,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4280 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1534 94),Z5095,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2568 113),Z5844,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,(R Z7068 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z694 u30 30),Z4712,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u103 Z2010 103),(R Z5271 u100 100),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2753,Z6339,Z2753,Z2753⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3831,(R Z7549 u88 88),(R Z87 u82 82)⟩,⟨(R Z1044 u17 17),(R Z4867 u100 100),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2214 u44 44),Z5431,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2994,Z6771,Z2994,Z2994⟩⟩,⟨⟨Z284,(R Z4096 u76 76),Z7814,Z284⟩,⟨Z1274,(R Z5001 u76 76),Z1274,Z1274⟩,⟨(R Z2398 u102 102),Z5702,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3203 u30 30),Z6898,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z472,Z4356,Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5135,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R Z5975 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R Z7093 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z727 15),(R Z4748 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5300,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2801,Z6423,Z2801,Z2801⟩,⟨Z3656,Z7360,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7596,Z141⟩,⟨Z1079,Z4903,Z1079,Z1079⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5468 u100 100),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6798 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4150 u100 100),Z7850,(R u103 (R u79 Z341 79) 103)⟩,⟨(R u92 Z1369 92),(R Z5047 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2511 49),(R Z5773 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),(R Z6950 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1773,Z5180,Z1773,Z1773⟩,⟨Z2671,Z6079,Z2671,Z2671⟩,⟨Z3496,Z7135,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z760 15),Z4771,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,Z5326,Z2107,Z2107⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6595,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,⟨Z3701,(R Z7404 u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7486,(R u65 Z23 65)⟩,⟨Z951,Z4801,Z951,Z951⟩,⟨Z2145,(R Z5378 u100 100),Z2145,Z2145⟩,⟨(R Z2906 u128 128),Z6711,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3998,Z7745,(R (R Z193 u76 76) u100 100)⟩,⟨Z1154,(R Z4933 u76 76),Z1154,Z1154⟩,⟨(R Z2345 u111 111),(R Z5615 u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u92 Z3106 92),Z6850,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z379,Z4244,Z379,Z379⟩,⟨(R u94 Z1480 94),Z5076,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4610 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1843 u44 44),(R Z5212 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2718 49),Z6267,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3569,Z7159,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7530 u88 88),(R u1 Z40 1)⟩,⟨(R u18 Z982 18),(R Z4839 u100 100),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u108 Z2173 108),Z5402,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2956 113),Z6738,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4056 u76 76),Z7778,(R u65 Z239 65)⟩,⟨Z1195,(R Z4962 u76 76),Z1195,Z1195⟩,⟨(R Z2373 u38 38),Z5652,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3164 127),Z6881,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5099,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2573 113),Z5860,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,Z7078,Z3394,Z3394⟩⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R u103 Z2019 103),(R Z5276 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2774 u38 38),(R Z6363 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,(R Z7311 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3849,(R Z7554 u88 88),(R u1 Z100 1)⟩,⟨Z1051,(R (R Z4872 u38 38) u102 102),Z1051,Z1051⟩,⟨(R u108 Z2223 108),Z5437,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3008,Z6777,Z3008,Z3008⟩⟩,⟨⟨(R Z295 u102 102),(R Z4106 u76 76),Z7820,(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5017 u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5706,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨Z492,(R (R Z4436 u38 38) u102 102),Z492,Z492⟩,⟨(R Z1733 u38 38),(R Z5154 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2635 113),Z6003,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),Z4752,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2055 u39 39),Z5309,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2805 u102 102),Z6539,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3665,Z7368,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z150,Z3878,Z7614,Z150⟩,⟨Z1086,(R Z4908 u76 76),Z1086,Z1086⟩,⟨Z2300,(R (R Z5474 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R Z6803 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,⟨(R u92 Z1376 92),(R Z5053 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2518 49),(R Z5783 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),(R Z6957 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4568 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1788 u39 39),Z5189,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2680,Z6099,Z2680,Z2680⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z767 15),Z4778,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2112,Z5345,Z2112,Z2112⟩,⟨Z2872,Z6615,Z2872,Z2872⟩,⟨Z3713,(R Z7410 u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7494 u88 88),(R u65 Z27 65)⟩,⟨Z964,Z4810,Z964,Z964⟩,⟨Z2155,(R (R Z5383 u38 38) u102 102),Z2155,Z2155⟩,⟨(R (R Z2911 u88 88) u128 128),Z6718,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4016 u38 38) u102 102),Z7756,(R u1 Z201 1)⟩,⟨Z1174,(R Z4939 u76 76),Z1174,Z1174⟩,⟨Z2351,(R (R Z5621 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6860,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z392,Z4262,Z392,Z392⟩,⟨Z1490,Z5084,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7035,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),Z4652,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),Z5220,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6287,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,Z7167,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7537 u88 88),(R u1 Z44 1)⟩,⟨(R Z995 u28 28),Z4846,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u108 Z2177 108),Z5408,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u26 Z2969 26),Z6742,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4070 u76 76),Z7784,(R Z269 u38 38)⟩,⟨(R Z1204 u32 32),(R (R Z4981 u76 76) u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2380,(R Z5670 u100 100),Z2380,Z2380⟩,⟨Z3177,(R Z6887 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4306,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5117 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z5869,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3405,(R Z7082 u88 88),Z3405,Z3405⟩⟩,⟨⟨Z706,(R Z4734 u76 76),Z706,Z706⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5281 u38 38) u102 102),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2778 u38 38),(R Z6379 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,(R Z7318 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7562 u88 88),(R u65 Z117 65)⟩,⟨Z1064,Z4887,Z1064,Z1064⟩,⟨(R Z2241 u111 111),Z5442,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3015 u90 90),Z6784,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4114 u76 76),Z7831,(R Z299 u102 102)⟩,⟨(R u26 Z1298 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2476 u44 44),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3221 94),Z6936,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4458,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1737 u38 38),(R (R Z5159 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2653,Z6023,Z2653,Z2653⟩,⟨Z3464,Z7105,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z737 15),(R Z4758 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2076,Z5314,Z2076,Z2076⟩,⟨(R u127 Z2834 127),Z6559,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3689,Z7384,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z7628,Z161⟩,⟨(R u18 Z1095 18),(R Z4915 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2327,(R (R Z5479 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3068,Z6809,Z3068,Z3068⟩⟩,⟨⟨Z359,Z4192,Z359,Z359⟩,⟨(R u96 (R u92 Z1425 92) 96),Z5057,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u113 Z2527 113),(R Z5787 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6992,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4578 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u103 Z1809 103),Z5193,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2691,Z6119,Z2691,Z2691⟩,⟨Z3517,Z7144,Z3517,Z3517⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),Z4783,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z2121,Z5349,Z2121,Z2121⟩,⟨Z2878,Z6639,Z2878,Z2878⟩,⟨Z3733,Z7450,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41767 ok41767)
