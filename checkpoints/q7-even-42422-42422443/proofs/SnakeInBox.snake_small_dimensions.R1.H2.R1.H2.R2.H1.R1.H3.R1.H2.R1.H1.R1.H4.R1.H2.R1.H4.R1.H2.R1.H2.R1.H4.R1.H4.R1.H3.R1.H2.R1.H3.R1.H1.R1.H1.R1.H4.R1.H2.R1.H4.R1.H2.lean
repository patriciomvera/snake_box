import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s34081 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7748524331441874059332) (lf 155653)) (node (lf 1368103) (lf 981870486713761816) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 918836584202731578) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974511) (lf 738667308461096972) (lf 1974511) (lf 1974511))) (node (node (lf 79791760605864921497911300) (lf 107214463729704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617462112403) (lf 1135020364117164056) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 122604673761288) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 7231871355800711905300) (lf 16712130777) (lf 16712130777))) (node (node (lf 1204243) (lf 918841538850160698) (lf 1204243) (lf 1204243)) (node (lf 16845856947) (lf 1116988373152940072) (lf 16845856947) (lf 16845856947)) (node (lf 1810525) (lf 122606955888682) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 819734300642836496) (lf 14698127515) (lf 14698127515)) (node (lf 4899528713) (lf 7896107279136445759534) (lf 4899528713) (lf 4899528713)) (node (lf 1876133) (lf 6567779555349635563528) (lf 1876133) (lf 1876133)) (node (lf 3178821) (lf 9002983976757023670310) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 918841536031588368) (lf 990899677409542212) (lf 1335435)) (node (lf 8486322024707295297670) (lf 810743593928343576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583948877) (lf 1080973869248577608) (lf 7583948877) (lf 7583948877)) (node (lf 2007157) (lf 765688906225369100) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 131954482479144) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864357) (lf 810733698323644444) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 1004411577950584844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 7748434233061047418900) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 1080976071694614604) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 1116992771199516712) (lf 516155) (lf 516155)) (node (lf 51132995575837) (lf 14966161464) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473693) (lf 90167201693732) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 7600869285471334072336) (lf 86322065875085) (lf 86322065875085)) (node (lf 972888033719779464) (lf 9150422829054728552500) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712081639) (lf 9002758780282980319240) (lf 16712081639) (lf 16712081639)) (node (lf 3293523) (lf 7453376411968333201450) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 107214597963800) (lf 8117540285406610391122) (lf 9463472261)) (node (lf 2885984269) (lf 900819985864507416) (lf 2885984269) (lf 2885984269)) (node (lf 50033618231379) (lf 9150548943038434689100) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 1098955282677432332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112710479093899) (lf 963865988708352046) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239992635415) (lf 8855247889082935050268) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 1004421474092253204) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128732) (lf 882786898073387028) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 98966516703364) (lf 981902379597906006) (lf 98966516703364) (lf 98966516703364)) (node (lf 97926090784102505085681668) (lf 1117002666804314152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761945) (lf 122609103372362) (lf 761945) (lf 761945)) (node (lf 3522857) (lf 8117540260117842952228) (lf 3522857) (lf 3522857))) (node (node (lf 188431) (lf 8043681215233716191248) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 8855364995867386429492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 972852292208754696) (lf 7315742763) (lf 7315742763)) (node (lf 3408225) (lf 882803390747803698) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 107212853018652) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 109956800512024) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 1117010363385823316) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 9002983962463372509196) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 963877534721294388) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 927827290783072284) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191309338) (lf 1004396186532397094) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 1098959680724369428) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846089) (lf 918813493921251344) (lf 48932092846089) (lf 48932092846089)) (node (lf 118211393167559) (lf 136347495596072) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 6272523563778688778248) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 882796790993584166) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 1080943082922999824) (lf 303139) (lf 303139)) (node (lf 5167947789) (lf 7527109351664846848054) (lf 5167947789) (lf 5167947789)) (node (lf 7584210991) (lf 972852293551194120) (lf 7584210991) (lf 7584210991)) (node (lf 3178869) (lf 945864778902454328) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 7748542345840383574084) (lf 155659)) (node (lf 56628540153895) (lf 98959536488472) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 9150566947541339553850) (lf 7449731147) (lf 7449731147)) (node (lf 7852679219) (lf 7748371178268217606156) (lf 7852679219) (lf 7852679219))) (node (node (lf 110510650499205) (lf 107214866432040) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061901273753084066) (lf 136347495596056) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 1004418174752014344) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615731) (lf 747678909252026388) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 981891933633462330) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 918833285130780712) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 1004413779524010034) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 801730897383931940) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 79170474672144) (lf 14698373275) (lf 14698373275)) (node (lf 48933166948361) (lf 9150512897748741242926) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 7453223270889304653832) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 9002812842170206535722) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 963877532305375248) (lf 9002956972751445442630) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1116988373152940056) (lf 31338833158153) (lf 31338833158153)) (node (lf 647185) (lf 8855419050058031251528) (lf 647185) (lf 647185)) (node (lf 66528306045013) (lf 7969759128750899150860) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476885643) (lf 138551552344104) (lf 11476885643) (lf 11476885643)) (node (lf 12148170901) (lf 918820090991149084) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 1004423672578670604) (lf 5973401685) (lf 5973401685)) (node (lf 70926889558125) (lf 882786895388934164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83417800140907063963435012) (lf 963883583041880142) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 565315) (lf 927843783054671912) (lf 565315) (lf 565315)) (node (lf 139103053766861) (lf 1004421477313478724) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408159) (lf 7748515306650433257508) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 8855247882485865283600) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 7896107282434980642868) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175112393) (lf 7453250292487068925960) (lf 16175112393) (lf 16175112393)) (node (lf 3359063) (lf 9002920928561263624234) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 112161125400600) (lf 9003002015344788996178) (lf 10000375941)) (node (lf 164929563033612) (lf 963870381587218456) (lf 164929563033612) (lf 164929563033612)) (node (lf 133605092909203) (lf 9150666036628746534988) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498612) (lf 8117450174931155845132) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 112710479093893) (lf 1080959579020197934) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617327796375) (lf 7527109337371195686940) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 1004393987374891044) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 1080983770423492698) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 981896874993221672) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 122609640243282) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 9003001990056021557284) (lf 3457325) (lf 3457325))) (node (node (lf 1269903) (lf 918813494458548240) (lf 1269903) (lf 1269903)) (node (lf 5167996997) (lf 1080962874132299828) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 7305793433487435923464) (lf 16846250187) (lf 16846250187)) (node (lf 3514795) (lf 9002956961756329164850) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 878301993364799516) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 1117002666804314136) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 1117024657037197396) (lf 51133264076869) (lf 51133264076869)) (node (lf 9150697582724241866934) (lf 6125057704176870785044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 1116991671687995444) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119897) (lf 981870486714220572) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 1004413778718703654) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 7231871364596804927524) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252196339615170568) (lf 981863889643962384) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118210990497927) (lf 1117012562409111592) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 630578721870413832) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 972868784883171366) (lf 3211577) (lf 3211577))) (node (node (lf 1351843) (lf 9150566924451595370512) (lf 1351843) (lf 1351843)) (node (lf 59929625468997) (lf 7600977392753112088630) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 990902974870536248) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 878287698908119056) (lf 9002920942854914785348) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 112155286634520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 8855355999663247949896) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 9002749775282748817420) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960357789828) (lf 112161125400616) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 1117010363385823256) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1099000913752653832) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 7453250299084138692628) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 1080962874132037672) (lf 2072763) (lf 2072763)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326229) (lf 801730900873592868) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 6641611572038928285712) (lf 18143888187405) (lf 18143888187405)) (node (lf 110514274869385) (lf 1116988373153251374) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023655) (lf 738665112927502344) (lf 2023655) (lf 2023655)) (node (lf 3227975) (lf 945849385739550762) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 1116999919636250640) (lf 7969939306820854759498) (lf 2483101701)) (node (lf 1400875) (lf 918833285130780696) (lf 1400875) (lf 1400875)) (node (lf 925773) (lf 8855365009061525962828) (lf 925773) (lf 925773)) (node (lf 112434676557187077582258228) (lf 9002812825677532119052) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1155085) (lf 878301994572759086) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 1080949679992406044) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901719) (lf 1004393986301149204) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619420) (lf 972858889278521364) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980840616371656237060) (lf 1117005970372755534) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1614019) (lf 1116994970222805032) (lf 1614019) (lf 1614019)) (node (lf 138553297944780) (lf 1004418178912763974) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195173) (lf 9002893903664964468772) (lf 3195173) (lf 3195173))) (node (node (lf 14832345237) (lf 8855256889685120040976) (lf 14832345237) (lf 14832345237)) (node (lf 129207314784459) (lf 9298059832039456702516) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549855972) (lf 801715504221143048) (lf 136355549855972) (lf 136355549855972)) (node (lf 3539287) (lf 9003001993354556440618) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221666949) (lf 13086916632) (lf 1098997064119713880) (lf 13221666949)) (node (lf 1433647) (lf 900822184887795736) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1080977167783460942) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 7748542315054057996300) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379338) (lf 1135014320159031342) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252212596902) (lf 8855337961075482624028) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354006221000) (lf 1004410480049553444) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056439) (lf 8117513229723985657876) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1135043458626453624) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 113255335444520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1098997064119550015) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 7453250308979743342630) (lf 3408175) (lf 3408175))) (node (node (lf 1826959) (lf 9150503874056812068880) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 9150548929844295155764) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501035) (lf 8117450172732132589576) (lf 8389501035) (lf 8389501035)) (node (lf 3309923) (lf 1098976173398786098) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 107212853379100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974447) (lf 963882476215304216) (lf 1974447) (lf 1974447)) (node (lf 48933972254741) (lf 9298276025712291807322) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070710259515480) (lf 7231862348601457147924) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1187857) (lf 878304194132918326) (lf 1187857) (lf 1187857)) (node (lf 11511308765289616048152) (lf 9150566931048665137180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120410684874907) (lf 122606687453222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 747687705345048612) (lf 3260675) (lf 3260675))) (node (node (lf 1946378251) (lf 6641530507245635469328) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 1135043453861691432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 666607515399782408) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 7748515307749944885286) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 9298275985030361579536) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 963870381587464246) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 115455969345592) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 9002956971651933814852) (lf 1204359)) (node (lf 819750800901554310) (lf 119852807553048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998050958) (lf 8855365006862502707272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 7231871351402665394188) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 117658683621416) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 1135026961187029016) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1004396184787566604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 9002776801278559600660) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 1135017068199903304) (lf 14161436819) (lf 14161436819)) (node (lf 2072757) (lf 918834384642424872) (lf 2072757) (lf 2072757)) (node (lf 8389369933) (lf 122609103093816) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 909817289648832548) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875818004) (lf 6715425569931664982032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14564270277) (lf 819754093865517108) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 7231871349203642138632) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 1098971775351849002) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 95668450738200) (lf 9002983996548232970314) (lf 4630618117)) (node (lf 1053944579064422562) (lf 981883680853491736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 598033) (lf 1080976068271833164) (lf 598033) (lf 598033)) (node (lf 139104933028083) (lf 945832893065134092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5167521805) (lf 927837191689322542) (lf 5167521805) (lf 5167521805)) (node (lf 134702322458773) (lf 783712102706954268) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1004410478975811604) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 7305793440084505690132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85771907383428) (lf 131952334995540) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 109956800512040) (lf 1613893) (lf 1613893)) (node (lf 138553297830044) (lf 1099000917913403462) (lf 138553297830044) (lf 138553297830044)) (node (lf 3162407) (lf 7969903257133114802212) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 7527172381168909221904) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 8855355988668131672116) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549839560) (lf 882780298319167496) (lf 136355549839560) (lf 136355549839560)) (node (lf 3490139) (lf 972875381952938034) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 136350381572120) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 1116994970222805016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 9150666037728258162766) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 8117513225325939146764) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 918841538447507508) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 8043699236229295472668) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 1004421475165995044) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 972858890620960788) (lf 2023647) (lf 2023647))) (node (node (lf 31337759301653) (lf 810727101253746704) (lf 31337759301653) (lf 31337759301653)) (node (lf 56630687948871) (lf 1135020364117164072) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 134155384815724) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 801731996895559718) (lf 3522863) (lf 3522863))) (node (node (lf 270365) (lf 9150512881256066826256) (lf 270365) (lf 270365)) (node (lf 51132458688525) (lf 9298140896832749518900) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 7969903241739952013320) (lf 8389501005) (lf 8389501005)) (node (lf 3457393) (lf 972885277557686328) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926016521) (lf 1135014318951071772) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 113255335444504) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1004392885984198664) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259286072) (lf 8117306064141126238228) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9731956877) (lf 1080963977066709046) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 810743593928343592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8191345281055680184474) (lf 1004413778987139114) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 7231889378995314442276) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 6107389979) (lf 6107389979)) (node (lf 4899528773) (lf 819750795330633774) (lf 4899528773) (lf 4899528773)) (node (lf 7852564517) (lf 666607518889443336) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 891803992932794406) (lf 3506491) (lf 3506491))) (node (node (lf 125356406513826) (lf 837755296490422296) (lf 125356406513826) (lf 125356406513826)) (node (lf 120960038027460) (lf 8855401025763917086774) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 666609717912698892) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 1098997064119550008) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 7969885260326791331908) (lf 286725)) (node (lf 30239724216359) (lf 1080949679992307736) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960037978252) (lf 9150512904345811009594) (lf 120960037978252) (lf 120960037978252)) (node (lf 1990771) (lf 7231862344203410636812) (lf 1990771) (lf 1990771))) (node (node (lf 79791760605869319544422404) (lf 100066497314856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133602945179827) (lf 117653516222488) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587207) (lf 1004410478170505224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114393) (lf 7748380189865518874644) (lf 16712114393) (lf 16712114393))) (node (node (lf 3422724115) (lf 927848738104918074) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 819754091852234792) (lf 12550758555) (lf 12550758555)) (node (lf 6241869909) (lf 1099000916034355242) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 8117333094534983532580) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 900799095143464976) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964745) (lf 7600977388355065577518) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 738665109437841416) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 9003001991155533185062) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 927831143100301328) (lf 9003002007648207601732) (lf 1597579)) (node (lf 31338833174565) (lf 918829986595848216) (lf 31338833174565) (lf 31338833174565)) (node (lf 647241) (lf 1117002666804412488) (lf 647241) (lf 647241)) (node (lf 68727329415253) (lf 7231889365801174908940) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476770955) (lf 136350381572136) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 819740897712603164) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 1004413776973873164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 7969795161945964691476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 1080976073842098252) (lf 46731190542357) (lf 46731190542357)) (node (lf 516151) (lf 1135007169977434152) (lf 516151) (lf 516151)) (node (lf 68725718556701) (lf 134155384815672) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 1098968476816965668) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 810727103401459728) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 7527172400960118521908) (lf 1663051) (lf 1663051)) (node (lf 16175128777) (lf 765686707202113544) (lf 16175128777) (lf 16175128777)) (node (lf 3391829) (lf 891806191956049962) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 102265520603160) (lf 972892975481421906) (lf 10000343173)) (node (lf 7315218469) (lf 918834384642424856) (lf 7315218469) (lf 7315218469)) (node (lf 102158438002440724053245970) (lf 9298122895628379537484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 7453367388276404027404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720901) (lf 963877534318641198) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855654) (lf 9150395794262824747036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 1004423673115541524) (lf 5973286937) (lf 5973286937)) (node (lf 1056891) (lf 9002893894868871446548) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1080981571400237142) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1135017065582231592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585337443753328672) (lf 1099000918181838922) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375405) (lf 972867686713983012) (lf 3375405) (lf 3375405))) (node (node (lf 516111) (lf 8855337954478412857360) (lf 516111) (lf 516111)) (node (lf 8634058123378647646346) (lf 9150512901047276126260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181262891) (lf 990866690986672136) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 9002893911361545863218) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 963880277192015896) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 1135024762163740756) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 990868891083964428) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 981891933230809140) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 8043708243428550230044) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 91263693422630) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 6272640672762163413028) (lf 1056893) (lf 1056893))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127007486189767) (lf 138546787287080) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 630578718380752904) (lf 1990891) (lf 1990891)) (node (lf 3473719) (lf 891803990382542886) (lf 3473719) (lf 3473719))) (node (node (lf 319523) (lf 1116971880478834704) (lf 319523) (lf 319523)) (node (lf 7315628109) (lf 8043618185729653817398) (lf 7315628109) (lf 7315628109)) (node (lf 7449731119) (lf 9002983960264349253640) (lf 7449731119) (lf 7449731119)) (node (lf 3277173) (lf 972886377069330488) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 7969903274725300846660) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 100059182333976) (lf 56628540137479) (lf 56628540137479)) (node (lf 5302214671) (lf 7600977402648716738632) (lf 5302214671) (lf 5302214671)) (node (lf 7718199347) (lf 7969732107153134878732) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174032212100) (lf 109955994943523) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 138546787287064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1004421473286946824) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 927840484519739432) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294605) (lf 1004418177570586674) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195157) (lf 7231925407792333471780) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 981863889644093456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5973286921) (lf 963865983540953134) (lf 5973286921) (lf 5973286921)) (node (lf 7449927719) (lf 7748371176069194350600) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 882798990016839722) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 981891930814890000) (lf 972886378411655238) (lf 1089541)) (node (lf 1333096278779019300) (lf 819754091852234776) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7583948817) (lf 9298239987019668127816) (lf 7583948817) (lf 7583948817)) (node (lf 66528305913909) (lf 8117333081340843999244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 810743601377476654) (lf 13624369291) (lf 13624369291)) (node (lf 16443154611) (lf 927827290380107804) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882133) (lf 122604942622732) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366109) (lf 891794094777892884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840616371656237074) (lf 981897981551394894) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 581699) (lf 102260219002920) (lf 581699) (lf 581699)) (node (lf 121510733389981) (lf 1004423676336767044) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490079) (lf 7969876235535350530084) (lf 3490079) (lf 3490079))) (node (node (lf 14832345243) (lf 9150395787665754980368) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 8043681235024925491252) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711983305) (lf 7969759126551875895304) (lf 16711983305) (lf 16711983305)) (node (lf 3408215) (lf 945849387484594218) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 112163272884248) (lf 1098993765584830546) (lf 11074117765)) (node (lf 164933992267812) (lf 1080963973643681816) (lf 164933992267812) (lf 164933992267812)) (node (lf 1089990970954113218) (lf 9298276018015710412876) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135041812513980596) (lf 882782500026875916) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 702640716170477700) (lf 1080971124630487086) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 8855274910680699322396) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221000) (lf 1004396186398179364) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007727) (lf 8117477200926966628372) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 1135026965952036954) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 1080976068271767592) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 1099000918718709842) (lf 942183) (lf 942183)) (node (lf 3506477) (lf 1098968476817391652) (lf 3506477) (lf 3506477))) (node (node (lf 1826971) (lf 7896125277042280857616) (lf 1826971) (lf 1826971)) (node (lf 6241755211) (lf 1116991671688134708) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 7453367386077380771848) (lf 16846250155) (lf 16846250155)) (node (lf 3539297) (lf 972875383295377458) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 878304192388087836) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1135017065582231576) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 1135039055815114836) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 6272631656766815633428) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 1116999922052169780) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 1080949679992766492) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210760) (lf 1080943082922508304) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393151111) (lf 1135026961187029032) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 6051198663690790535176) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 990883183661088806) (lf 3277113) (lf 3277113))) (node (node (lf 1368227) (lf 9298140877041540218896) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 918834385179476022) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 6272559594774731063308) (lf 16175194287) (lf 16175194287)) (node (lf 3424633) (lf 111057922768952) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 89619861667856) (lf 7969939303522319876164) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 113254932480024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717199) (lf 9150503904843137646664) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 6272640659568023879692) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576454) (lf 113262784528424) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339638579237) (lf 1135024762163740696) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1004384090159480844) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 7969759133148945661972) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 927851487487967304) (lf 14161207443) (lf 14161207443)) (node (lf 16980074677) (lf 1116991671687872552) (lf 16980074677) (lf 16980074677)) (node (lf 6241820749) (lf 122608700391480) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 9002812838871671652388) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 7527055287578597376016) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270279) (lf 1135002771931168814) (lf 14564270279) (lf 14564270279)) (node (lf 1892551) (lf 9002749773083725561864) (lf 1892551) (lf 1892551)) (node (lf 3260743) (lf 972870983906426922) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 1135014318145765392) (lf 8117513259410799607882) (lf 4630585349)) (node (lf 3959808043) (lf 927840484519739416) (lf 3959808043) (lf 3959808043)) (node (lf 630801) (lf 9150512914241415659596) (lf 630801) (lf 630801)) (node (lf 112434528969722038816768052) (lf 882782497342423052) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957195) (lf 837765199141748782) (lf 1140957195) (lf 1140957195)) (node (lf 12148056213) (lf 1116978477548240924) (lf 12148056213) (lf 12148056213)) (node (lf 5973401625) (lf 1004396185324437524) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227553884) (lf 990873288056438804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 99516339626131) (lf 1135020368882270286) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630403) (lf 1135009369000722472) (lf 1630403) (lf 1630403)) (node (lf 121510666272924) (lf 1004421477447696454) (lf 121510666272924) (lf 121510666272924)) (node (lf 3260709) (lf 7969885242734605287460) (lf 3260709) (lf 3260709))) (node (node (lf 14832345229) (lf 7600896307069098344464) (lf 14832345229) (lf 14832345229)) (node (lf 120410282221707) (lf 7600977391653600460852) (lf 120410282221707) (lf 120410282221707)) (node (lf 131956832239816) (lf 7969795155348894924808) (lf 131956832239816) (lf 131956832239816)) (node (lf 3277145) (lf 1098971775352274986) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 117658683621400) (lf 1098999263142969436) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 918836583665713176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 1135020364117213262) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 7969903243938975268876) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 819754099167117364) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212596886) (lf 7600977378459460927516) (lf 135252212596886) (lf 135252212596886)) (node (lf 136354006221000) (lf 1004411579561197604) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056431) (lf 945837292856688660) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 702640708586242064) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 981897974504865832) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 1099000919121363032) (lf 1925349) (lf 1925349)) (node (lf 3440943) (lf 7969759143044550311974) (lf 3440943) (lf 3440943))) (node (node (lf 122056126677134) (lf 9298077826646756917264) (lf 122056126677134) (lf 122056126677134)) (node (lf 59928551710789) (lf 9298122882434240004148) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 882780301003620360) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244397) (lf 891820483057057848) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 16174669969) (lf 1080976068271767576) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610133) (lf 9298276037806919712880) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872528070710259515448) (lf 7305649324896429572116) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973577) (lf 900827140072210486) (lf 1140973577) (lf 1140973577)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 1099000915765919782) (lf 138003407855771) (lf 138003407855771)) (node (lf 3285391) (lf 9002758795676143108132) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 7526974222785304559632) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 810743596075876398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 7969876236634862157862) (lf 3391803) (lf 3391803))) (node (node (lf 3557105701) (lf 85764591550488) (lf 3557105701) (lf 3557105701)) (node (lf 112713566560397) (lf 1080963973643927606) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7748299120674179547148) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 1098993765584617528) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 837759150552727568) (lf 8117540277710028996676) (lf 1335431)) (node (lf 1035927981531652258) (lf 131948911853592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998018190) (lf 9298086864632337252424) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 7748380185467472363532) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 117660831105064) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412517) (lf 1117024657037197336) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 1004400582834143244) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 801722101290909716) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072733) (lf 100061195714600) (lf 2072733) (lf 2072733)) (node (lf 6241755165) (lf 122609640030264) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 945846087204667428) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 6862999522521609830416) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502109321) (lf 7896026217641687826484) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 7453367404769078444074) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 98966985670680) (lf 990902975944425546) (lf 2483200005)) (node (lf 1053937981793255562) (lf 1080962874132037656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925713) (lf 1117004865827668044) (lf 925713) (lf 925713)) (node (lf 136905641320629) (lf 972854491232010252) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167620109) (lf 927848737299611694) (lf 5167620109) (lf 5167620109)) (node (lf 1098977826827436180) (lf 6715425576528734748700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 1004411578487455764) (lf 8120901717) (lf 8120901717)) (node (lf 16980599029) (lf 7748515297854340235284) (lf 16980599029) (lf 16980599029))) (node (node (lf 98966516703378) (lf 131954482479188) (lf 98966516703378) (lf 98966516703378)) (node (lf 55531042086981) (lf 963880277192015912) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 8117513238520078680100) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 7600959357463881646096) (lf 270351) (lf 270351)) (node (lf 129206509461643) (lf 9150503893848021368884) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 891787497708126216) (lf 1925227) (lf 1925227)) (node (lf 3244381) (lf 97863783088178) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4764803079) (lf 136352529055768) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 1135009369000722456) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 9298239990318203011150) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 945832894810177548) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 927848737702264884) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813337) (lf 8855355975473992138780) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191374922) (lf 1004423674189283364) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1958111) (lf 9002983966861419020308) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 819734300642705424) (lf 31337759285257) (lf 31337759285257)) (node (lf 98530627489893313900199942) (lf 117653516222504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 7969795171841569341478) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 9150666023434607001652) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 909801898767892488) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3482023) (lf 990899676335603768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 95668450738216) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 963883575726948376) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1004393985495842824) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125068344) (lf 738671709997269012) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9731956873) (lf 1080971125167358006) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 927837185984806952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 7305676355290286866468) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 8855139796094808195088) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964805) (lf 837765193840148526) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 9002677715489687502856) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 945847188461338662) (lf 3522875) (lf 3522875))) (node (node (lf 125355399856260) (lf 918820090991050776) (lf 125355399856260) (lf 125355399856260)) (node (lf 990904631520952460) (lf 9298276005921082507318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211053) (lf 9002677717688710758412) (lf 7584211053) (lf 7584211053)) (node (lf 3416479) (lf 120953527566392) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 8117459212916736180292) (lf 90119)) (node (lf 25841275035655) (lf 1116978477548142616) (lf 25841275035655) (lf 25841275035655)) (node (lf 1695823) (lf 1080966172667183162) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 7305649320498383061004) (lf 7986913395) (lf 7986913395))) (node (node (lf 79791760605869320014209028) (lf 107214597963816) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619585683) (lf 119852807913496) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587159) (lf 1004411577682149384) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905708437720) (lf 7969741118750436147220) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570207763) (lf 107214866645050) (lf 5570207763) (lf 5570207763)) (node (lf 16845856939) (lf 837768490630152232) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 122607492333618) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 765702103854563364) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 918813493921382416) (lf 14698111123) (lf 14698111123)) (node (lf 5973286981) (lf 918829987132964910) (lf 5973286981) (lf 5973286981)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 801734195918815274) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 927848735286345744) (lf 1098986069003436100) (lf 1335443)) (node (lf 22542605918217) (lf 95663149137944) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198289) (lf 1135017065582329928) (lf 5302198289) (lf 5302198289)) (node (lf 68727597867093) (lf 7305676342096147333132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 136352529055784) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 837755296490520604) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 801722104780570644) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 1135019269370642508) (lf 46732801155093) (lf 46732801155093)) (node (lf 516143) (lf 900822184887795752) (lf 516143) (lf 516143)) (node (lf 68725718491165) (lf 1004411581708681284) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522845) (lf 7305793448880598712356) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 7896017190651223769104) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 7600959377255090946100) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999689) (lf 7231889363602151653384) (lf 16711999689) (lf 16711999689)) (node (lf 3424597) (lf 7969903260431649685546) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 107214866432024) (lf 9002984000946279481426) (lf 11074084997)) (node (lf 7315218445) (lf 927841584031383576) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 8855419052257054507084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513076) (lf 7748515293456293724172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112709673787525) (lf 981880387217866798) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 122605479493652) (lf 8120901657) (lf 8120901657)) (node (lf 1056887) (lf 7748524305053594992660) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 1117010366271782998) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 927853678659469352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1004421478253002834) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 9002983975657512042532) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850932691550222) (lf 9298059812248247402512) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8634058124478159274122) (lf 963869282075836468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 74774038904840) (lf 16040943819) (lf 16040943819)) (node (lf 3473761) (lf 9002902918560800620594) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 16040452239) (lf 981894675969933336) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 1080983764853276756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 9003001976861882023948) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1116991671687872547) (lf 11745222795) (lf 11745222795)) (node (lf 31339638497305) (lf 8855364982673246896156) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139091) (lf 122606687027238) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 6567788577942053109796) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054144109948558278664) (lf 79170474541072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 113812943986823) (lf 1117010363385823272) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 909818389160460326) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 1134986279256752144) (lf 352291) (lf 352291)) (node (lf 6241755149) (lf 7527172402059630149686) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 990866692060708872) (lf 16175194347) (lf 16175194347)) (node (lf 3309941) (lf 108858899480632) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 8117477227315245695044) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 102258474024984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302181903) (lf 918844280784126024) (lf 5302181903) (lf 5302181903)) (node (lf 16577896691) (lf 8117306059743079727116) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 109962102112296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 981902372551442456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 1004423672310235144) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 6567806583544469602324) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 12013707411) (lf 12013707411)) (node (lf 1532085) (lf 98961684070440) (lf 1532085) (lf 1532085)) (node (lf 68725718605909) (lf 1004423675128807474) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 1080943082922639376) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 981880382318870574) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 7969732104954111623176) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 891806189405798442) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 990900776921169990) (lf 872488965)) (node (lf 1333096278779019272) (lf 837768490630152216) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 630857) (lf 927853679062138956) (lf 630857) (lf 630857)) (node (lf 68727329169461) (lf 9002776796880513089548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 878300895061114926) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 85767544438812) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 1099000914021089292) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419804) (lf 909808493555810324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840614172431630340) (lf 1080977171206242382) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 981886979388424232) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 122608700719172) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522847) (lf 8117450188125295378468) (lf 3522847) (lf 3522847))) (node (node (lf 10537312397) (lf 9297969740255699828752) (lf 10537312397) (lf 10537312397)) (node (lf 129206509478091) (lf 8855337974269622157364) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 8117333079141820743688) (lf 16712081609) (lf 16712081609)) (node (lf 3424599) (lf 972870985248866346) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 113262784528408) (lf 990910672525819992) (lf 13221601413)) (node (lf 164933992267788) (lf 1116992771199516696) (lf 164933992267788) (lf 164933992267788)) (node (lf 981902380672499858) (lf 963883575726997582) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982748852) (lf 9002893890470824935436) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7526974222789667537028) (lf 1116988376039227438) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968320663) (lf 7527172387765978988572) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 1004400584444756004) (lf 14564376776) (lf 14564376776)) (node (lf 974959) (lf 9002920916466635718676) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 1117024662070427760) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878649893058) (lf 1117004865827602472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942187) (lf 1004423677678944344) (lf 942187) (lf 942187)) (node (lf 3522861) (lf 6567806593440074252326) (lf 3522861) (lf 3522861))) (node (node (lf 1237135) (lf 8043699229632225706000) (lf 1237135) (lf 1237135)) (node (lf 7315497035) (lf 1135006070466052148) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 7748515291257270468616) (lf 15772246187) (lf 15772246187)) (node (lf 3162467) (lf 9002983983354093436978) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 918841536836894748) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 927853678659469336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076821) (lf 1135043453861691476) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122617) (lf 6567779561946705330196) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892968591) (lf 1135014320561684532) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750364200) (lf 1116978477548601372) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003542139035) (lf 1004421475300212774) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 7969741127546529169444) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107194376) (lf 1116971880478343184) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8486466157489772093634) (lf 1117024657037197352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 6124985639985762959368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309881) (lf 91266713321510) (lf 3309881) (lf 3309881))) (node (node (lf 1400995) (lf 9150666003643397701648) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 9150503894947532996662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 6567707499954620760076) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 972892974139195448) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 107212047712272) (lf 8117513256112264724548) (lf 1597573)) (node (lf 100617059360903) (lf 5637472280) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 9298077857433082495048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 6567788564747913576460) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960827576452) (lf 10939433000) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339638579221) (lf 1080983764853276696) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 1004392886252634124) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 8117333085738890510356) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 109962102210632) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 1135006070465789992) (lf 16980074653) (lf 16980074653)) (node (lf 8389369941) (lf 122608834625592) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 882795691481956388) (lf 3408153) (lf 3408153))) (node (node (lf 10477894764999764770828) (lf 7600842263873569800208) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119310502125705) (lf 7379517383576880857140) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892519) (lf 6272640657369000624136) (lf 1892519) (lf 1892519)) (node (lf 3162443) (lf 990885382684344362) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 10939072536) (lf 9002956974950468698186) (lf 1409392645)) (node (lf 129204361715851) (lf 98961684070424) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583932433) (lf 963882476215369804) (lf 7583932433) (lf 7583932433)) (node (lf 112434676543674628493180980) (lf 891789696731381772) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140957189) (lf 900827139535339566) (lf 1140957189) (lf 1140957189)) (node (lf 16443154597) (lf 1134992876326158364) (lf 16443154597) (lf 16443154597)) (node (lf 48934106505241) (lf 1004400583371014164) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050675347548) (lf 81371108671508) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99516339626117) (lf 117660831105108) (lf 99516339626117) (lf 99516339626117)) (node (lf 1663171) (lf 918844280247222312) (lf 1663171) (lf 1663171)) (node (lf 138553297944732) (lf 1004423676470984774) (lf 138553297944732) (lf 138553297944732)) (node (lf 3309861) (lf 891802893421166628) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 837748701165731856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206375243915) (lf 918833285667848244) (lf 129206375243915) (lf 129206375243915)) (node (lf 136354878750920) (lf 801715507710803976) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359067) (lf 882803388063350834) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 117660831105048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 102260219002904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076883) (lf 9150548944137946316878) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 8117477196528920117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379332) (lf 878301994975412276) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252212498582) (lf 918820091528314908) (lf 135252212498582) (lf 135252212498582)) (node (lf 16644776136) (lf 1004413778584485924) (lf 16644776136) (lf 16644776136)) (node (lf 2056415) (lf 9002956945263654748180) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 79167521751056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878448541828) (lf 1080977167783411752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 122610311331932) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 8117333095634495160358) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 927820693713305616) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 8855419039062914973748) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 9002893888271801679880) (lf 8389533805) (lf 8389533805)) (node (lf 3285391) (lf 909834881834975288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 981891931620196380) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974417) (lf 1117004865827602456) (lf 1974417) (lf 1974417)) (node (lf 64327672045637) (lf 1004379691844468744) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950812216) (lf 7748371182666264117268) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1140957193) (lf 927848737836482614) (lf 1140957193) (lf 1140957193)) (node (lf 11584834533905444192282) (lf 9150666010240467468316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 138003407790235) (lf 1004400584847409194) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293443) (lf 6567806592340562624548) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 7600761199080276983824) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 9150395804158429397038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693605) (lf 7748299118475156291592) (lf 7315693605) (lf 7315693605)) (node (lf 3440955) (lf 882796793678037030) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 810733698323546136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 1116992771199762486) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 7969660049559096819724) (lf 16040714415) (lf 16040714415)) (node (lf 3219847) (lf 990910671452045368) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 878304191582781456) (lf 972885278900027460) (lf 1597575)) (node (lf 1035923583015338118) (lf 136347495235608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 963880277192114248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 7969741114352389636108) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 119857706909736) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 1135039055815114776) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 122604942196748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 112163272949836) (lf 1220629) (lf 1220629)) (node (lf 16980025501) (lf 963870381587218472) (lf 16980025501) (lf 16980025501)) (node (lf 8389369885) (lf 122610042732600) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 972867685371543588) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 7379508356586416799760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495625) (lf 8855256909476329340980) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 8117315064743311228936) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 7969876238833885413418) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630683653) (lf 107214463729688) (lf 9003002010946742485066) (lf 4630683653)) (node (lf 1053944578863022218) (lf 1116991671687872536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716463577138528272) (lf 1135019264605585484) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139104933028069) (lf 990868890009927692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720907) (lf 95668451049518) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 7600869292068403839004) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1004413777510744084) (lf 5973385241) (lf 5973385241)) (node (lf 16980599005) (lf 7969876226739257507860) (lf 16980599005) (lf 16980599005))) (node (node (lf 98966046916740) (lf 136352529055828) (lf 98966046916740) (lf 98966046916740)) (node (lf 46734412128261) (lf 981894675969933352) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827031) (lf 1004421477716131914) (lf 1827031) (lf 1827031)) (node (lf 3375401) (lf 945846088949710884) (lf 3375401) (lf 3375401))) (node (node (lf 221207) (lf 900799095949033488) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 9298077846437966217268) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449976939) (lf 909801896486043656) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 1098976173398360114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 138551552344088) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 918844280247222296) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 9298276019115222040654) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 9002956940865608237068) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 98966985932852) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 9150503880653881835548) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765561280206010400794) (lf 122606553235492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 137455464202462) (lf 990873289130475540) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 48929945329673) (lf 837748699420622864) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 119852807913512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 6051162634893771505672) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 801732000385220646) (lf 3309875) (lf 3309875))) (node (node (lf 270361) (lf 963849490866536464) (lf 270361) (lf 270361)) (node (lf 6241755205) (lf 9298239976024551850036) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 8117513223126915891208) (lf 1957999) (lf 1957999)) (node (lf 3506545) (lf 107759387836472) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79790579942186610048679940) (lf 107214061027368) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 1080977167783411736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 1004400582565707784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130805) (lf 9002749779680795328532) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731940489) (lf 1135007172595253302) (lf 9731940489) (lf 9731940489)) (node (lf 12550824107) (lf 95663149137960) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029609626) (lf 1004421475568648234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 7453250307880231714852) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 6125057697579801018376) (lf 2007269) (lf 2007269)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 927827290380009496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713499443340) (lf 7527172404258653405242) (lf 112713499443340) (lf 112713499443340)) (node (lf 8657969261) (lf 6125057699778824273932) (lf 8657969261) (lf 8657969261)) (node (lf 3441021) (lf 1098999263142838328) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 9002902928456405270596) (lf 155655)) (node (lf 30239321546759) (lf 1134992876326060056) (lf 30239321546759) (lf 30239321546759)) (node (lf 5302214727) (lf 1135009369000935482) (lf 5302214727) (lf 5302214727)) (node (lf 7852679251) (lf 7453223273088327909388) (lf 7852679251) (lf 7852679251))) (node (node (lf 110510650499207) (lf 102265520603176) (lf 110510650499207) (lf 110510650499207)) (node (lf 6863008549520194945170) (lf 131948912214040) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 1004413776705437704) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 8117315071340380995604) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 963877535123947578) (lf 5570453523) (lf 5570453523)) (node (lf 16845856923) (lf 900818886352863272) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1004411580500721714) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 9002776810074652622884) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 927820693310341136) (lf 14698111115) (lf 14698111115)) (node (lf 4899512329) (lf 927837186387722286) (lf 4899512329) (lf 4899512329)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 7453286339975785627690) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 107212048072720) (lf 7748542346939895201862) (lf 1597587)) (node (lf 31338833174537) (lf 963865983540641816) (lf 31338833174537) (lf 31338833174537)) (node (lf 925775) (lf 9150548940839411433544) (lf 925775) (lf 925775)) (node (lf 68727597867061) (lf 7453250294686092181516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 138549404860456) (lf 11476787339) (lf 11476787339)) (node (lf 12148170917) (lf 900805692213231644) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 1004421473555382284) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 9002812830075578630164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801187861) (lf 113262784577614) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 918836583665713192) (lf 1597507) (lf 1597507)) (node (lf 105181121517887267174711324) (lf 1004418178778546244) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3359007) (lf 7453367401470543560740) (lf 3359007) (lf 3359007))) (node (node (lf 10537361549) (lf 8043591143241168617488) (lf 10537361549) (lf 10537361549)) (node (lf 99740291179273090748661770) (lf 900818887158333492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712081637) (lf 7305676339897124077576) (lf 16712081637) (lf 16712081637)) (node (lf 3490133) (lf 909820590465564714) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 109964249595928) (lf 990907373990936658) (lf 13221568645)) (node (lf 7315169293) (lf 100061195714584) (lf 7315169293) (lf 7315169293)) (node (lf 133605361377491) (lf 9298140910026889052236) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 7969876222341210996748) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112710479126669) (lf 981891932828155950) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048106303450790821912) (lf 1099000914557960212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115943859833552900) (lf 112155823800360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 1004423677276291154) (lf 942181) (lf 942181)) (node (lf 3440941) (lf 990882085223497764) (lf 3440941) (lf 3440941))) (node (node (lf 1269911) (lf 7600977371862391160848) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 981883680853753908) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1098953083654176776) (lf 16040943787) (lf 16040943787)) (node (lf 3490145) (lf 9002920932959310135346) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 878300893853155356) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1080973869248479256) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1135026961187029076) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 1098955282677858316) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1116991674574110772) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119913) (lf 9150512887853136592924) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1004410480183771174) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 747687701855387684) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210772) (lf 963849490866044944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023060679) (lf 1080983764853276712) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 7969624018563054534664) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 945847186716295206) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 9150548910053085855760) (lf 417827) (lf 417827)) (node (lf 7315496973) (lf 7896107283534492270646) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 9003001974662858768392) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 972888576092618808) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 107212047581200) (lf 909834884116725828) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 109955994943512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 8043699260418551283784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 738667311950757900) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 109964249595944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 1080981565829988376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 122604674187272) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 765693304271880212) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 918844286085726280) (lf 14161191059) (lf 14161191059)) (node (lf 1532061) (lf 981883680853491752) (lf 1532061) (lf 1532061)) (node (lf 51133398294557) (lf 122607492759602) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293461) (lf 7969795170742057713700) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 1116971880478474256) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512069) (lf 1080959575597416494) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 8117306057544056471560) (lf 1958119) (lf 1958119)) (node (lf 3211591) (lf 909820588183715882) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 9003002008747719229510) (lf 1409359877)) (node (lf 1333096278779002888) (lf 900818886352863256) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 7583932489) (lf 7896134317226884448332) (lf 7583932489) (lf 7583932489)) (node (lf 112434676557187077582389332) (lf 801717703244398604) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 981870486713860124) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1004392886789505044) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227619436) (lf 945837291111645204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83418980840616371454885892) (lf 1080977173353726030) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 680003) (lf 1080966172666970152) (lf 680003) (lf 680003)) (node (lf 139103053652125) (lf 1099000917779185732) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178789) (lf 882795694166409252) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 819734302656217104) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455051) (lf 9150485879449511854132) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664420122824) (lf 765686710691774472) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3490135) (lf 990885383758381098) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 10939432984) (lf 9003002018643323879512) (lf 11074183301)) (node (lf 164933992218636) (lf 1135007169977434136) (lf 164933992218636) (lf 164933992218636)) (node (lf 1089988771729391762) (lf 981897974504915022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 891789699281633292) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 1135002774548742190) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617260679318) (lf 900805693018800156) (lf 100617260679318) (lf 100617260679318)) (node (lf 16644776150) (lf 122606552809508) (lf 16644776150) (lf 16644776150)) (node (lf 14093889000144529899582) (lf 7969939277134040809492) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159239) (lf 1135039060579942512) (lf 12282159239) (lf 12282159239)) (node (lf 918844288368394372) (lf 1135019264605519912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106994141370981130044981282) (lf 122610042896472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 765703199876530214) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 8855355968876922372112) (lf 1826967) (lf 1826967)) (node (lf 5167996941) (lf 8855401024664405458996) (lf 5167996941) (lf 5167996941)) (node (lf 1126030764498567338) (lf 7969876220142187741192) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260771) (lf 9003001997752602951730) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 927848736091652124) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 112155823800344) (lf 1433745) (lf 1433745)) (node (lf 64327403610181) (lf 9150666042126304673878) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305946681) (lf 738671706507608084) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7600842263877932630150) (lf 837769597188259894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94300641405253634983526424) (lf 1134992876326518812) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 8117315080136474017828) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1134986279256260624) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 1135039055815114792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 6567707497755597504520) (lf 1876069) (lf 1876069)) (node (lf 3326265) (lf 1098969576328593446) (lf 3326265) (lf 3326265))) (node (node (lf 1466531) (lf 9298239956233342550032) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 9298077847537477845046) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 666609714423037964) (lf 16040943791) (lf 16040943791)) (node (lf 3506553) (lf 990907372917112888) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 945863681135755332) (lf 1138823)) (node (lf 127005875364007) (lf 117653515862040) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 927851480038883400) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 747674507715854348) (lf 16577880243) (lf 16577880243))) (node (node (lf 1006739467) (lf 13086916648) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 1117012562409111576) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 1004393985764278284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 765693307761541140) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 1080973874818842696) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 900819985864507432) (lf 1482909) (lf 1482909)) (node (lf 6241820701) (lf 111055640977464) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 891802890870915108) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 783705505637187600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490512009) (lf 7527091336166825705524) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 747672308692598792) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 93465736577066) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 13086556184) (lf 972888577434910794) (lf 2483134469)) (node (lf 837765199679471754) (lf 963869282075574296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925769) (lf 981896874993287244) (lf 925769) (lf 925769)) (node (lf 112434676557187076642734132) (lf 909804095509299212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946296333) (lf 918841538044854318) (lf 1946296333) (lf 1946296333)) (node (lf 16443154581) (lf 7527055294175667142684) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882073) (lf 122605479067668) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025498824900700) (lf 1098959680723943444) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 810733704834072708) (lf 119859854393428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1728707) (lf 927851479636181032) (lf 1728707) (lf 1728707)) (node (lf 1135028616763637916) (lf 122608834936902) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 8855274904083629555728) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 8043699249423435006004) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549855944) (lf 9002812823478508863496) (lf 136355549855944) (lf 136355549855944)) (node (lf 3391835) (lf 891810587452309554) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 131954482479128) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1080966172666970136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 9298140911126400680014) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130803) (lf 909804097791148044) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 7896125283639350624284) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 1004418176631062564) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 8117540251321749930004) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 783705503086870544) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1117005965339246632) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1099000919389798492) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 765703203366191142) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 9150566944242804670516) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 7969885227341442498568) (lf 7584194637) (lf 7584194637)) (node (lf 3375473) (lf 945863679390810168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40133852274697) (lf 1080971123422527516) (lf 40133852274697) (lf 40133852274697)) (node (lf 16107552912) (lf 1135019264605519896) (lf 16107552912) (lf 16107552912)) (node (lf 51132995510293) (lf 1004384089891045384) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466033208) (lf 7969732111551181389844) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10035172900632860393480) (lf 107214598209590) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909034) (lf 9298275991627431346204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 1004410480452206634) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 765702100364902436) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 702640712344371216) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 7527091332868290822190) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7969660047360073564168) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 9002893904764476096550) (lf 3473723) (lf 3473723))) (node (node (lf 98967120789636) (lf 819740897712504856) (lf 98967120789636) (lf 98967120789636)) (node (lf 121509793800333) (lf 1135007169977679926) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855513644349823500462) (lf 8117234002149041668108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375485) (lf 118754504278072) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204363) (lf 900827137522073616) (lf 9002983993249698086980) (lf 1204363)) (node (lf 1035927981061849222) (lf 138546786926616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647245) (lf 981894675970031688) (lf 647245) (lf 647245)) (node (lf 9224480056519836713138) (lf 747674511205515276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 119859854393384) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1135043453861691416) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1004410478438940684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 7305712375291212873748) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 981896882039767116) (lf 15944596496403) (lf 15944596496403)) (node (lf 138550948823196) (lf 1080963973643681832) (lf 138550948823196) (lf 138550948823196)) (node (lf 68725718556749) (lf 122610311200824) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440925) (lf 990882084149461028) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875768844) (lf 7527082309176361648144) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14564270217) (lf 8855274923874838855732) (lf 14564270217) (lf 14564270217)) (node (lf 15503777959) (lf 747672312182259720) (lf 15503777959) (lf 15503777959)) (node (lf 3277139) (lf 882798992701292586) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 100066497314840) (lf 1098989367538319434) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1135006070465789976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 76973062160396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112709673787531) (lf 107214061338670) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 810733700471226396) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865689) (lf 1004418175557320724) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549853) (lf 8117450179329202356244) (lf 16980549853) (lf 16980549853))) (node (node (lf 810733704834072708) (lf 138551552344148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115943860034904130) (lf 1080973869248479272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827023) (lf 1004423676739420234) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 9002956954059747770404) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 7896107262643771342864) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 927840484922605620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742795) (lf 945830694041878536) (lf 7315742795) (lf 7315742795)) (node (lf 3375457) (lf 7969876243231931924530) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 89620666974236) (lf 9597689991) (lf 9597689991)) (node (lf 16040452267) (lf 927851479636181016) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045651) (lf 1080981565829988436) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 972854492574449676) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 107214463991860) (lf 9731956875) (lf 9731956875)) (node (lf 31339772715033) (lf 9298077833243826683932) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696388745191374874) (lf 1099000915631702052) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067577) (lf 9003001981259928535060) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846101) (lf 900799095143333904) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 131948912214056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 6124949611188743929864) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 9002812839971183280166) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 981863889644453904) (lf 270353) (lf 270353)) (node (lf 7315497029) (lf 9298276004821570879540) (lf 7315497029) (lf 7315497029)) (node (lf 7584211023) (lf 9002956938666584981512) (lf 7584211023) (lf 7584211023)) (node (lf 3539313) (lf 1098986069003108408) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760533807327459983364) (lf 98966985670696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 1117005965339246616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 74771019005960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 747678905762365460) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 79724123619464) (lf 1135014320695902262) (lf 79724123619464) (lf 79724123619464)) (node (lf 12550824091) (lf 1080959575597105192) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 7748398213060121411620) (lf 3260681) (lf 3260681))) (node (node (lf 12550643867) (lf 810727101253877776) (lf 12550643867) (lf 12550643867)) (node (lf 5973286983) (lf 900815588623450158) (lf 5973286983) (lf 5973286983)) (node (lf 1876165) (lf 6272631650169745866760) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 972868786225610790) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 85767544340504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960038027404) (lf 8855337977568157040698) (lf 120960038027404) (lf 120960038027404)) (node (lf 1657395039200723052) (lf 6567779557548658819084) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473789) (lf 134148204101688) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p34081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f2856ca2db1f0c3f5c7ed0fd545ae0ec85170a8545a62ca85b0a2cf010c045516584b608e26eec5871bb9458e761901f08b640628b0cedf20461194824515f865200f40968de70689113e30e844ea2bb14f4331836709453df67458f7d08ca3dda227c119089d278e5b08a8900ea278a8adc175088213728acc3350b9a15b285ac04d21690d561f88354a2af014c1aa5155821e11428a9c015003a022a8a8c0430272453e00c808aa297452c66d514d8a7a133a8a5ccd708aa33628a4c063043d451e29d853d089545162ce85990db909f60f3827ca2870cdc087844ea283450473a845d1cf1450623b84651e7544fe19b844e8e031ef4380513d8086024289dc0a101a600a40c58337066a1a5429484f6a2730ccc1c9859306e1401e8038407202144de0f58595043544d62e680ad047944ce36f86270d6117ce2f985ef0ad90d061948340a26326e405b8acca25f281405b896ca25b44b40b0815d1bdd44b671d815b1be9395672a912d1c920f4c731512d9caa44b41e88e4aa25b0f5c72ace571caa0fa4721512b87ca44a61f083cf2019449e6d18e8f02ba3e4a892c6e10d610f661ec83d52041448e01c912083ff07a40ff51218ae60d1a3c4c7bd0f1107f62c3805303f9447e3de870ea23b180436e41f7809607da88dc2eb0c6507fe02581fea2331afc323511786520fac0c990b72126379e3c587118efa1c426eec05303f537466ee8de708c6374288ac55b0aba1a8a889c5530aaa1a8a837c59f20dd44460938198a21f12ec2a1510583d20ae4882510d86520f7c2b98342a21718242398103025a09f43ad8708a2131a4436e5107866614fc29e83748eb71fcc3ad5105809e07f2881c0e301fd3d867b08229044e3ba27b0cf61044a3c52880d1010af215d481251019e5e15c479850ff8232114a162c323058943f6019834300fe43ee37b8782a1f312a42598a6ea1ef00cc1a150f5895212cc54550f3814a0efa878c53d20ea00a40bd81d2a1df10ec21389c68e9f201c3a750ed8f821c763fd871ca1d7131485050d58ca64352348c6930d2215b206ac5c50bed0346068800f01a908760f5821ca1d302941e0506f83d641ba873c5c907820ef401086990ad943960ba84e0883314fc0768418a1c702941e147c78f921f1a870c58121af012c0fd50d58646080c2f0825903820b1a868c68f02f20be2865c69f2193179436e50c38a761a8436e50c180a20d4285ec61d02320a2a849c29d08f6040c097435f8b1a01741af479581021bf639886f78fea1bf22b7c5811e3a3fdc2b790cb219238ec68e8243217a424c86a8f931ed208946e0804121a21bb607e808a8adf15fc7ec8ff707be15f47fc87350dee1e248718fb90c12438439786ed0f2a1d6c2bf8fd90b023fdc1948f1d007e07842b785590aae15542a9834721ae430c23190c11fda3f9c22885bf09ae0ea4004809d04fe3e4c179823ca1c715fc7ec8ff707be15fc7ec85810afa3fdc8648e3b06523c7401f8ff90ade42dc75882a9009206b486b813ea1c316042be8ff7219238ec78e8ff905220a9414d8eb11f72437e08690dca19715fc7ec85811e3a00fc0f0857d1ff23fdc2b785590aa607d412190bd2195424e2ac8553048642f48498f92a1bb01240d68136a18311ec23a84631d623fd47f6810f2181436e3c68780a183155c2aa8463218143661f08e3aa1ab15642a9824321a9435e19490b7068e3ac4231810f1fd9435611e8f92a1a7032c0d081d2a1a3018402f90cf8606074a3e9c7e70fa5432e14d90cb1f2543362ac85530475432e11e82fd1f711bce37987e30c6943261238f1ca18f199c0a982d2a18b3e4c71d82451fed430e2c08f1d217a3fda860cfed09c6114285fc7950fe61e0285ec243048e3e4c0518e3aa177005c007808ea173008c0078352a16f15dc01e847b068d42d61fb8354a167186c350828ca163119c082812ea15f199c0a984a0a15b07640e285430e4e201c3df50ab8e661c363ea870ca15319f436e50a7828e19440b590a58cf21c6638c87c90fdd428e1cf8092a1430c8c0a28653058e19e43af88070fd1427e34a84fa828316040fc413b8282004409d509d8146032a04ac1e903da35fa049c095001a024a84dc6810db9426619a85cd015a0f0284bc2b51d6d4226198839906a5000e001800121114256051909384b608ea848c137211f042c08481d2883317d420c508d8a7e17d420e434f86620d3a845c06d005141a60f782b120d14226304827c8e7714fc20c46f98df21cea843c25b04ed42162fc85b2a1071fcc3ca507f86620d523c6c6ed0f191e7e198907e8ddf1bbc3cb476f8df21dba3c7c6f30f3d1bbe377878ea1030cc41a9507f8b060d520fdc1e903f51ce63f98738a0fb07a42c081faa0f707a40ff507983d216040ff50778f8a1c163ed8704a0eb05340a88028a0e7053c0a58028a0e31a540c084faa0df01bc10f41c3838606fc34682fb0d6641b63b888070fed193605b80f68c8f19342aa864684cf07ac1338236a0d712f425d84a9152141a608686130515310653a84b31881419e8338feb07da3f52833c3db07aa3f72832c47508ba3fca831c43b1371418621989c2a0bf019c03581d2a0ab013482a505d809204fa82dc32908e20d0282cd05720b200b40188de8a0b3415c6b580371ab5415e01780350076357282ac3f306a9) (ReplayFast.packedGroup 6 0x46b613a8bdaa34f1bac3c047158e3a1c528cbc11d0369464e0df82faa31b02d4047517b82ea1a2c8b851218f8e1f72059c0b3086e10e48c642598bc60962869c59522911bc63c787868d131f5437846238d16137a059c1410d1202cc5ef8a3d232607748cc86228d13050489046238dc61a24253854317961f0431191a691d3150c35988e58fc61f02395c0c70369174602790788b17100c1fe83ab0a69081625e8bca8167050405941778f9a1efa059d12117be2c4c51e9193233202ca05ac05f00c2074a059c4a7061e2e8434688e911ca45ec4d581db00ea1b8c2a187bf0f821f143a787710fc61c1486986b30baa17445ed827116ea0364119825704a603dc17d858b040a02cc05a81770017002c395517b84ea45ec3708bdaa32728f45ef919903ba1b8c1878ba10d1a45ec4d58bcb097a3d042a181b30f7e1f0470587710fc602e43598bbb048a14ac17d817917ad45ee346826f04ea2dd45ed82330baa092c359874d1005458e0ec80b7033e1c84382864d087603645ed827116e944865d79163224145962f4841aa2c70e7c51e8ac302762f2c09184bd1ced44ee02080cb2247005c045512197be28f45618b1302762f2c0918d6b00ea26ac13a8bdb0baa39ea88bc5772325153e3ea854ea21f080c773510b86c2128a87ec04520f143de37190eb8a3a150a3bdc77b0f95439e08c861d051943560068019027d434e35885710d6543260e5913aa14f012484850a18092434a84ac1eb232d424e328917aa0b7079c885480d865243f2405c2e121a9202625b90a6900f404c8b148058dce443a3fdc2e321411fe617190ea8c9b075c32643d987b60f623fac3ed22451fce34990c88fdb07ac8b24355866a0d523f3c32922411f6e19490f68f9300f488b47bd866a439a3dcc03d21251dfe0f6909484af0c9412b42c786460b1a108c1e30421083e0f1820e841b078c106421383c6084a12cc32504b1094e1928252874f0cb41d342c386460b0a17bc32105ed0956192825483eb07840fa427f83ce09fa1a1c3290685110e01e905a867f0ca419f434786520d1a197c32f08850d6e195835a86bb0cac1ae47278efe1c9a3bdc77f0ef51d9e3bf87668eb31dfc3ac474d8efe1d323a0c77f0e8107163e481c48f4f1f243d347238f921c8a3bec7c90f711c1e3e487068e6f1df439b47038efa1c0a005c7bd00151e863de87a08fb31f6c3ec47558fb61d523a4c7db0e911e963f687a48f5b1fb43d647e38ff61fe23dbc7fb0f6d1e8e3fd87a28ee71fec3b947458ff61d123e6c8070f991bd640386f48f6b201c3da47a9900e1ea23b8c8070ee11d7e403875e8fab1f543f147b38faa1eca3b5c7d50ed51eee3f387ba8f371f9c3cd47998fea1e623b4c7f50ed11cb63f9872c8dd71fcc375479d8fe61e72367c8090d9d1f4640686ce8f9f202c36747cd900a1b3a2a7c7cf0a9d1cb63e6854e8e571f442a741c58e560712393c72d03891bd639381c480171bd400546f18de2002a375c6eb001546ae028907e85eb0c8417a42f986420be217dc32105f50ea619683a8888b0cbc222518b83da462a1a9c33106a5427e29d909ea29307ac8a450b5866242d28abc33122ad45660f69158a2ab0cdc8aa41f783d207da879c33521e543fe30e90fea1c70cd487150b7865242da859c1ef2165434619090d0828307a40a050e9866a43a21afc32b06bd430619890c0a35315fc84450718a5a41c20fcc1e903f1107629f841c846f07b411b423b83da08ea11cc1ed0471415619a905486a30cc41a844f78a7613da1a6c33106990f1619a83c4877f0cd41df43bd866a0ef220bc53f082d105629f8414883714fc20d444b866e112a10fc1eb043d086e0f5821a844307ac110423d83da08f2133c0a704cd0a1e0f78286851707bc1454453866e114a226c337089908660f5821886e70ccc1b944a58a7a1292251c53d0945128629e84a0851f07bc147428983de0a22146c1ef051908fe0f6823e86eb0ccc1ba437186660dc21b6c33306d90dbe199836e87830cd41e043c3866a0f0a228c33708a1127629e849c893f14f424f44ff8a7613fa27dc53b09f513e629d84f889fb14ec27e51878666461a8a3c337228d44d60f69134a20b161488241fd83d207f2857c53d215d42f60f790bc8f3f01443cf51a78ff61fe435851a58086453c09b51a38afa19128d0c1b10275467e0b3919d8f861c5e3f68716a3373c5423d8f22a33314545e551978b2a087a394c72903893a067408e8b1f0211c47bb51959bce0d12387c7bd0e1e04b239fc7ed0e7d1ebe3e487ae8ec31fb43b051938c6646461a2918f8f121f927bec10322bd3a0e7418f7ca31b2f6c13a89aaa3170974053823a8e7b1d3c39e5189a23e1f92135c6dd04d6074a8c3c06f0b3e0dd2074c0e901ca00a21a2c3290689461600a855703f5460e2af801d043943be21890eea027404c22c847308de3aea809d01308ce118c75e50139d9e11ec8094f71866e113a740ce811ee611ec7424e8188e611bc7404e83a3063a0c23d8f70a307119c2318e80a30307a42ca907d001a087a8bfc173033145f62339014a2f71b9c8b984410f6a1edc40387fb0f7e1eac88791798372121a8bbc6e70976145c8b581d922eb1f2c0cc87258efe1c928b9c1790d1e45c622084dea28345047948e7108c23cb21a9c04706a545be2ca85b48bcf)) (q (ReplayFast.packedGroup 6 0x46a602891a8a50b08e411b8553001e07ea941c04f20f94a063048103250209f43ae875b223e1f8488dd11b02594a0616f82e1231304b48c48632a4ff06bc82e527d814608da93dc59306e549e63058107065d0e6e087813c86a7160c1cd8352a4ef1554008907aa4e70e7493952758c1218ca939c57f06a549c63089154a4af12dc92b49c386421a343e649bb938610ec21389ba9387270c2148c18a4df112425246178c36185a936c68d0d6549ae01882290af20a8437ec0830dfa07d2934c0590066020c933d0fb0681422e0e99239211542968528166a4cb062435084fa91cb1b8c472526381be0384014526182e61a3417c525f87660ffa92ec65502920b1a92dc2331c79496628e819aa4af051c3288486a4ab1d843ba5253943e175450d52518a3a2d8a927c57b068916e60b985b91c794936839802905020b4a925cdc502ba3ad2924c1d902ea14248d6d1ad0a85487e0ec921ea4630b8c0a28653058d309e9188a89097229a2548ca91184d491e89a81ed09fe02a40c2823d0aca00a2548c4c3152149162ea86b6a487054c25252418a0e281a91fc1dd02d5309e91f8c27098a298a91fc4b1096629a2548c4c1095e2a4291ec6510ce944a68948e54a47713146205239822e044c0e95237a06e397c1ea901ca46b175c54e5233a466146428e89faa46729dc28d8a069847130c25e8c22a463130425d8a60a45f010c09c522d8a32146c2898aeea24b1a2c286912493b310cc20f89d8a3a303ac2f491d0a45706041d884fca4530a6474751df847617b48ef49eda45227b42148c58a45310ec21389d8a38b17d4076841a8c5f15dc1a1918f0c5d05f60be80e72389489e028813ca44b1dc417d4bbb8d1e2eea911c41f086610b44dd522182ea143c888521f82e61a3c28482fb0b7347cc0cd45b78b6e15442dc521d8082032a90dc55503fd48662e5823ca42f06f417d5215824207540cc52138d161aca908d1f30331483e28e851915b942ce14690b30c3a13ea906c0430119482e0a582cea40b14540ee9204a4130434143520782a6128a902c4bd11cb150c47286b0a40708cc0e15201866e0cd427c51ff8c5a049c76f51fd8e2a06528fdc4fd23f3072439d51f78d1a1a2c60451f5840a066a8f9c7230ef147c610286b0a3df012406551ed86421dc437a82f9028609e416951eb82ea137a8f4c1c909f9479e847813ca3cb010c05a8028a3c702d404551e191ca150a8efc5cd0e7547762cd8372a3b70d9420b519d83b212f4091919d22d5476638e819aa3af010c09e51d58aa6158c32451d38b0a07e2401c23b046e173440150cda0f207e400790cca3a30d9420d51cf8afa19228e6c7b70f81472e5e58344a3770e8c20c4285842a0a1401450f1818643c20bdc17b02fa00a28d8c1d3059209b28ced19d02d9466632f86dc8c2f185c36e4f558bc6095a71ec1730d1a0bea714c583210136b611982fa97bf1eb424448e78302239a5ebc04d069d2f2e39b878a974341cc16a44e1958613825bac6a109fd2c4e29c84fc819b01240664ac38f6a1c6a401c18909f91c9638e8728840b1c9440140b3840a0c6c05949ab82f21a3c17d444f9c52091c7d640b3958646ec4d591b103b2113c10280b316260c441388ba116ea02dc0b980d90466066c38d87210e9e1c14129822501ed2eee0bc84e0975f16548b14205889e02cc5ef91bb135609c4102830f23322dd45d0823308722ebc2198bbb03be2c4c5e58bd71c7a3e546d682231eaa168c8b1c063043938f611b913501820ffa5ebc0f5045238f47ca80c1046d2f2e34686e30a562f5c5e5817905f61de43b887c70efa1fdc2a184df08b21ac2102c44f237626ac5618bdf0a3a09c45ba80d903be1b8c58991630c9a1c143e282050a8547261d584f8a37b165410e51bb84ea113a8d7c18109f943262cf837297b7072407f4bc382ea144451ec68b09c11f763be8800889f113c18d87dc91cf0eac27e47dd958646c42278311174202cc5ed91bd158610ec4d58427178646ec21b8baf03b21ba40b988e721921f743e387230a86066451e815f1ff51f763bc87dd05f61b2c2ff50c9887626ac8d78a3c91cf038c5618ba102e6239c121824703361c6c3b882fb0d0e1a3c5eb85290756105c1ff84fd06ca03140c290c8a38b0ebc057444f97b62f7c227830f238a2e828e3c3ab0831464e3eb874f0ee2464c12b51c58baa1b8421d89ab04de2dd42f082332332070e34686b303861fdc3a78256889f2f6c2278437175d113e5ed91bd17be1b8418f85d50876109c4d58bc301c6113c51e4bd1875623ae0c486a109f9113e29f8ac311d62f445eb83ab03121a8420c873b082e074c27f86d70be20d841b2811302aa113c10e82d097a3076428e81750d161acc40087c70efa150c27084b307462f448e1c361082d47060918198a37f0d8420d86d7094508161028a3ca37708cc8dd51bd977610c45ed51bb84de2dd28b1c075147902ce059831b22c546e61198256a35b43b40cd5163958646c45898ac3147a46b44d580751796048c8b151b78afa16d28dac173033546b656191ad2363145c5e551ada36202cc8d6831104de2e845ba8233236a07dc05f82371e0546d61ff8403226a07f478151b3814a034a8d8ca3d158602cc8d791ad977610c48d651af8a0207642948bd7179605d409184bd03321c743e085430dd2) (ReplayFast.packedGroup 6 0x21560ec8854a76714249d953f581fa48729cbc03b272d4a6e192929a98471314611517b8a1e45ea8adc50f22b54fbe2bd93eea4df197c937522b8a5648aa473c52b11cd1fd619487f4a7e7011483e53f181c64592838c53b20e14fbe01f83429dd33bcc734847b1dd14fb602683f323654fae2148b44a7d315dc1c48344a7cf138c1e153e58ad615a483a802906d2128a9f1c3af01ce105a9f0c065072a44f2903c667240d4f7e2be8683073e45ba9eec58f0b221b72177c22305260bba96ec59525b9490625d9240858b194c16253db87a60cfa4ddd3d313754f660c084faa7af0a7c1518d92a0074f5c1c3838120054f5e6eb83791b9d4f562e283c4a7a710e421b842313ad4f4603481d2a79f10b421c8423138d4f3621c8437085a273a612d3cd184a12f453553cd8972130c5454e9f9d3e0a6c14c8ec69d3f3a7c1528fc4a7972c1c9e4c4b916194f1e30b828ca78b14fc07181d290ab14242a1485390a621542b653b189624ec24a2c4b312892bb6502812515d94f0e25e85171dad4f062f6856ca77f02ac27583c2a77b028c11e53bb8da61b029dcc1730dce076428485430f861efc3e087eb0ee21c7433d90d1053a06629dbc0c722054e8622d847308e24e8469753b382ea4eca9dac1d903314ece0ec819aa6134c2464f53b18dce48f28abc58722ad4ebe6a1932d1a054eb6304827ca7570a9414e8ccca75343cc69e53a7890649e29d2c1030532457a9d1c4b116b54e869838d26a73f0adc9a3539d848632629cdcb51084e2d7a9ccc585056a07e28b1c25b05fa458c2ad82389557109c5555397853e07d29cac6e724914e4e628842913c14e4612d8236a71f1a9429b538d85fa0c7a9c5c53d0a76451c22685552713004484053878b0a4dea9c2c47908da354a9c1c46d08c2351294ec02f25394d3629e853f2699339e29e853f19cd4e061c6934aa6ff285c2548a14a6fb06b48f75341a6822a229bdc04503f54ade082845b256d4de62338632a5f31d6c0f3872d04fe16ec97c537788462d529bac04101fa023a9a3c1ad0275011e0239346a6e712cc5e25371807604b263dc53d0a7e32148c38c7aa6df14f429f8d15230e3392980c53d0a7e4c028e5c03f23954db6051823a98af313c28a8c56a5cf11741e892e68dfb016437e536b8962131451b536980c64d9e02086eca6cb14ec29f80a507894d8e0269080a6c314ec29f83f321e5328e64c932d19454d7e6a084d91a914d7602781faa6b7007c0078138a6b344146ac53578c0e18ca9aac2910275340612382411a014d4e203933aa6a3120c68a5323831a4c8a9a7c1b10a764c929a6ccc9230e334a9a5c53d0999339e67391871a494d269858d26a68f018c048530d8a7a14ec9865345821a0a329a1c613021a0ac414652d78c264b5a3e7c6710fd61f3a9a0c4c50a7a12cc630533f897a313299ec3f521e54cee02e858d06b931562628c54a20f14f429d844d228e00642ae9106a67307743738543266f45b433c5335a33e150a999c2eb10114cc62a9823ca65f14ec1fb81b30a650e4629e853f07211bce3798786872301941c8836ea5a74b4c3c54aef8a762bbc2848c66a65b14ec29f932b815a17341e253298c260a32993c3f1077d4c9635f8534a6471a9429a5321802e032a98fc0f5080e258a1dfc53b0a7e0efc1de800f0aa641fa98ec41f084e29ca98dca6d086229f298cc53f14f2109c54341ff8b0a07fa98bc53b262d2a6629e853b21fd280650085090a3a2a6298bca850a1227fa98ac6130c953d5606e8f54a62714f429f8a7b084e2a3a988c45726163292987c53d0a76180c3038ca5261b043c22941018a7a14ec08081050206329464d861d08a54c2e29e853b26094c262318ca4a60f18448a35305821e1132981cca5193643fe19b90fea60332848c38c96a5ff01941b752fd8dc61ada97dcaef0fc3141c57440038aee1f843f2875b0f12000c1a250c980de4322920c5150c4a20148b686749403490450049e7898a279a97cc2f304794bde02e820e9b5f09046d74d6f9ade0a6c14e8d6a9adf35bc1528d80a5eb164c1b852f38ac608f2978c2fd22694bbe36984f6a5db1e843ae52eb85fa08f2974c69509ed4b9e26c8c36a5cb198c2b652e39876131453752e18ab6087296fc09703894b7612d821ca5b7003c11d52d9830213fa96bc2fd05194b5604c85bf07b60e9a969c7110259490e3339242a5a3012409f801f01a545562719154a59f041c3058444a59b15f432542ef857e0bba94ac3f525294b2e02492c9821e04e2963c5530ac6190a962c57d0c851be637c878aa5871e2485b52c18e72083a95fc011003e033a95ec017019d4aee02c815b00f94ae62aa855d0b691ec639387b124ad4ade0af812c8ddf1bbc1d352b5801a4202959c611227d42262be9088a56307d45e58342a55f06b406952ad8d0616ba94cc239253208da955c71902cd4aa630492a78faa18ca7bec47b1ef94a9602d8082a54700ec0ad82290df94a862b18644a53f003400c813ca397472c0fa529d80b6056c041523b8b9a02b411f47938f2648ec5384c418b860e9a3c9c481096231023c7c78f0f25279e4f384b312d94a6e06e81c4a533156c00b8220a52f058404151ab8afe46aa94ac4e321c54a4e245929180ca0dca947c3990b6d4a362c190b4a5170e64944c57f06994a1e08c861d051d))) (q (q (ReplayFast.packedGroup 6 0x137a0c1c6d30306545c1854205840a1aca8f9d517051d2c4e0c28b129893543462451298b2e519a17cd0d123e64882162c2c5037a0be272ac6250976145447243d99caa44a41ec83ef07d6403aa96c9a108462672a95d0e7248554a602e8210a383148c8e050eb8dbe1314875552785d21314a66515da2ba15b2a92c36109491d8e3aa8762aa471f8c3565521aa2e00a2a8fc11908a1547691193cf1371546e3e686a70ce15466020808ca9b336341c08f32a93f1b4c36b949e984f10dca6c46db8db61b5c16b81d32a2e309a268c15309a1478628e91e0aa2f1b6c0889066a9930ccca644c6f98de13142588a8eaa2b39ec14e8f10aa27184c14554c9866a5324a88c0e3082d543e14d8ea4aa1b10c42138c3280e3038403854f180d653c25d5cbb10a0e2eaa60fc5090a2e307aa85c01f051954262cb836caa071544a815507824e2a22a82c62b29362a2a33dd4b70cf5540e2a985f6981305d40b98c08aa0315cca0554c98abe5322a78c6d30db653c2a7ec5c507814fae050809f03a5261e9f594fd130d53fe02680caa19f1b6ca6f94a3219d53f620f8984a9f7108c4c354f9822a0bfc14354f78b8e08eaa7ac51b168d53ce05481d2a9e3451411054efa0a20a847a154ed8342034aa75c4b1150553a62e290e8a9cf3b6c8d0904ea9cb003400b80d2a5570b8c95554e38dbe131428c8542a8af048c29186e3097a515a902c68d240905de0bb8854a267189c3739132a9c314240ba90aca9070cdc932894aa4b31474a419258a9bf171c11c50a58ca2051c85254dd80c20552955c6df25552ef62ea85d717794aae0ea84bf0246189495554db82462c32a6cc42714bd535ea5781bd22ef048c8bb54d58b1e16ca74fcd6f07023a7aa69c55d0ac617da955c1450ca64aaaa68c1732535533e16982d1029e0872a66c6e302421474a2b54cb828a52baa64c5650bed44460b99110a98f0774920475d8e021d72a62c1eb03de0b42a2bc1d50a861f0c3e087170e3a515c0b35133a266150aa61c58f0b614846930817324214f062f893c0a9833b4c22b8ec0a97f005401180d2a97b3fdc7ec83ed1c7552ee29a8400a973012409c54b7866e0ccc24e54b583de0cdc30e856ca9670a0c16954b1853a3c3aa57c4bd03ba048c8cf916a8cf741d425146778cf61b1433b54ad83021142a55c0ef03a552a629484fca94f18ac3138b62a94b080c74151338f861f043f587e30cea1b24899521f8466487aa3bc4a328ee1272a51c0a704755286625862b1779527e27f81c7094952760928aaca93718943138a34840b08140cc54998c5a02caa4bd25b02e652563b98728a9271a3417b51e1a3c249b2a48c12302d9523e29691ae932b1efc3b8925a8e2b107c4ca41638e2a058a955d2ab0ce9523617e8238970710a42198b828d6f1b9c2ec86270a321adaa45c01f003203baa44c15305ad4fae21993eaa5fb478497e54878292121aa42d487290a2b02a43c12102462f22a42c12515d5520e8768542a85f1b9c5b64d6f9ade50baa40c30d28ff0a3c15d547d86220c641464aed82422bb2a3dc6e30a2a150aa3cc441090d51de0a68450a8eb02ec28d91b583b246d2a39c4fd09ee061489f4c4998b2107c6245471828a47f609091fca8df19442444f0d828a059a74fce9f1e1947f60ea91fd02cd153e2a78634a8bf517c389546d8966317aa35c03f068d51a68478154a8cf0d842fb5067822a074a71bc0e3014202949e28493082d1c668338e3f1c660f4c71b416b82d61c6433a546582a60b52a31c03f03e9518600c808ca5ef163497b545f8ebe0b1aa2ec115184d47d60ba91f52425516e20f8b4a9adf07c46b78d7b053236daa2cd42909f9067e1cf8090833b0bf415d416d833a06dc0cf416982da06e40b45457837a0662a2ac43f08fd514e27f853498df2a6c2598c6ea8a32f0421489a8a89f26342138986a89b01ac10f544b853a39aa786cf371ce60a74786541b8142506aa24c1b307f1511e1fc80cea88b4ef4187909ca887439c16b5441943612f45af5409a8123cbc1f08e0ea87f30e42ea8c3ca87b17542eb8c14a87714a43605437a86e50e61c583851b0950de6c683871e551d363a687dea85b50b454d84bd18d150d60c4830aa1f701bc10e4085a1f60212a19c5d50bae2d3aa18c059281550be6b78d9293af275c20f89ce97f3051c0a28bf8a85b131425d8a86a85706cc06554298312060418f449380da124c1b94c2785fe0a32611cc23184d509e3459204a84b1bec04054238bae02ec6fc5421898a4e52a0fc00f002e0242990c00d2641506e0d380caa8230124a084f25a8363c946c2837b1b0d3c961c183891e49507605081a701a5506e6c68f2b06fa3ccaa0cc02f1b09505e181823ca82b06cc068541380b6502a0bbc68f02ed50460d68137281f007c0654453a472114aa05c033281550361cb806525e9502e0408f27a1f61f6a703ce071e4e0f6c7014e0787da0f4c703540987be0f9c70154078146033a968c1af25a1501602080cea8072d2c2ec8b6ea80300f423d93ff8c12445a9fec25126d94fee0328370a7f31824081827ea7ef040c9d6528185464a02142c1ef05094f9632f93e4a577089c95d52418dbe4902951c29f254549163709244a4b3076492c52058dc648128ffc52323fd424e2589092a0b70a7482d53e988de4fa29edc57327b5) (ReplayFast.packedGroup 6 0x1292b15c69509fd47a620a84170da647a28fcc4f709f21b4c8fc4b7583122dd2b14c6990d3a15b2b13c0e3083558960289080ac47164c1b656218b264a42949c013004a04e23cdc25b21f51e463cd87908f431e843f24395872a4a4a972c65f25c91e5e3cc8796ac3f006409c561d83620aa409d561b801e022ab0cc0a5019d585e0d791eeac2b094413b561381fa428ab08c06325b9583e04f80a50e7501160228090a2bb0cc41a4915caa3b182c13e43a98b7e0ea2911c02d0101302ea8e92230852302a91dd4df24761cea3a0c7410fe1583631c863d2781582e32e86dcac1307cc2ea8f20a667076c03a93328b3f01bc2cf56078b4e16842b6505fa0be0882785cf0b054a0a6c74e560592fe01dc5045603945e01d44ce459f8b3e0dc2b00c07b00f22562affc6630945486618292189e1739c414e8f0aabfb156c2a985b4abf7185c14455f980f235ba4a8d5f9127e254431588ecabf3526449e862711bd526631294988c2b186430a86dcabef197c36e861909493ca622f8f289e77118c79d55f588ea11ec73c4c3b987a2ed43138c3aa0db41b417d55f3a0da1ac24dcca5d137201d459a55f18f361e12306c60f0c1a1b72af7c1d7016e066aaf6c609020e4eb4976832eabd71a2c28686ac84b3037412c4d1d9a3a074aaf4c6590cae15b2af3c651096e19e2a37c147096e51baae8c0ed0bea574420c55e58b4a16ac34855e386c24712af0d3f301fd577e6f4829d1bfd512ea258ef4abbb080c1634499893201b41b947bb8cb6128a0ffc2b503fd149e23c90b70f76149aaedc04d2bb315fc84055d58b361b72a53d4a72ba9575e2a983c48b0f161c84055d581662d843168b70aba707ac13655d1a26a09b21b7c06906dd42ae1218f90825300ec0fa90ab0251573e19a833107f15736308844aab970db41b980690e755726032808e869f01441a743bd8b920ef2ae3c5a30b521a42a21c153240e42bc87d94428263169c2d0869082570e7402340018262000409555998b260e5c2d954b38a2e566295dc02f2575424e2819092a59706bc965548f8cc252ca9f4c03327d1519634a948ea4df199ca3250fb8b3e43ea915c14d24dd422e34e922a9caf0ccc8454e439c86395a71fce3f07be0f9c7194e3f9fba0f8471f55c5848e3bdaae1c6e70a8554ce1e68fd4a0d7004400c8090928b41aca75953290b3570c4a28858ab8713142588852a9d71314a7551b38b1e15fc2d94ef987ea46ca711ce23048e091477c4e239c46090c701500f92862524220893a9caf395c1e783e1201d395e72583c91cad570659f8431166956fe21b842d084630c2adec58f0bed56ee1b09206a7f7201c809847108ae3b52207c597081e4feaadcc0632b01569e36986d7094a071c27d47bb8f761e12abcc0ab09e2062a958c57b007e4ac2722c4671c89516ea2d9565aaf239f2a2dc46308f639d2109c05d042546462bb803d08f6464431b4b45a8b610c45a25563aaca558a227c44f2b4d56aead58d7e965b05d40b98b2cab6f166410d546da8da2a1c2548a8ea8db12f4a3655b5a0d656ce50a84c516c156c62c795af8b0216caad6c5bf0b823e3aad5cef7048a3802ad4c5812985367e6cf8f212b5236426cfd5ab2b52088c6cf55ab9b8a08947b655a98452089c7784d7f9e4238fc1208f969ac335fc6b0444f889e3c041228e0aa8b7516c5aa4d7f848a091c6bf558d848a091cac68ef89c870f341f383df1c852d162138b44ab4f3eb472f82411e8556961019534ab472cdc2138b3eab43309c5335537aa6e3042620c09d1881567e22d846d20915676239846b08b23b42acdc46f222d377e23a845d1bbd56662818aaeab2f11d488b559582b60afc5054f6f845208947b75593844e3bcaac8cf3b1cf2119c7a4558f9872109c616558d9e0e11ec735558b906a12cc44c4eeb80b2016c77555899d523adc2318eaeab0f0414232915eab0b00cc9ff558388c6445a6edc3c907be376aac0c599043955fe2cc8263043955f60199116aaf755ec23d84651fe555ee7ef84671fad002e02e81e3013a002a6bacf6d04863d3a6b9d57b1ae635d42318d7aaaf755ec23d84651bbd55ee6ea84671b9955e62328f3eaac30894ab0557787be5402abac6070c6955ce85f83a6aae33ca473884671e61557e112955eaadf30842138c16aadb107c59b556b9b823c741128f68aad310b421b8920aacf17b487195109833107c60c55658982130c50e5563968212ec59c54a597ca3034a528b7c9ac335841218d5c9b5f35a46d78d90aac301643ca444f8486113aaafc0592abb15d43ca555b9cee056c78e479580621e540fa40858fb600cc0425559aab2115c237904aaab341442319042aa4307bca904f7980b601647bc5557807a11ec88b551f8c3a547aaaac57503e9554e2b99100aaa30164a80554f9b46090c6c14c139f16090c78a44bf981a297425f8c12aa9b08cc7cb554b8b1e0352aa4c509186d551e61c851715b555163bb87551ea9550e56a84bd13f5550691c844caa7f08cc7aa553d9da2118c75f553b82ea14249da5539880e244aa9bc4271815527ea4f84ce97c705d40b98be2a93f527c2995175a2ea150aa9ac2c70ec609529e1c12327851f663ec85feaa6731842598a88aa6318fc342552f8756105aa8bc0bf018a41caa86c1cd01fd519e19983310741488634581750a22)) (q (ReplayFast.packedGroup 6 0xe5c881422f942a28d40f982e714aa1b9451285e10e8e1d0c39f87eb0e9e1dc411782571eaa0bec17a807301ae29e43648279220619cc91d81f728950b0e125874d0bfd08ae115825584ea2a1a115c7df1516291c18c8a35142a0b640f9958905861b34a79820304aa1cf41155589863228d413d950586222952161c7df151628545238319146a0b6416194f384de2892161c5e104060b0c12a525f837e14744ff47df84ea2a1c2ea86e1148e28541378a250406178412a874f0fae17fa3a8c68d040608cc3a882f70d9a1ddc3aa8254837f1f7c5448317063606fc543827504e20c3c0a08a2514aa08cc4b280d9146a28540f9925f046e08e40078017003e154c2b185ad011604f4325828d2bf2298292fca8b14aa1a345128a15146a3bdc16c8a470cba497c13c8297299e3c1ca4dc5510aba192a92fcccb05ee3bd43bb875504a6095c10085dd05aa052c9e341c3816206b40fb80c1049208dc3a18ef71cd61dc414a82f6837f0c6c54586e10bf2213c428830f14aa1754a4d8a25037e08cc2f08a6f03864c6421d850112ca031c2838427150a29e40c0925f276e038c0da908f23c9526e1379255887625923efc31724a91d9e3b387dea4ab0c6c5458a35293619ac3238a1503e60b9c791907903ee07e4187800f1c82154c11e8fff0d8f09147cc41bf942a289418d8a8b0bb20c3c18b8a55146a1a3411981f304961d0c3a4874f0ee21ffc17d82f7037e09e413d825304ae291c10086c705a21abc32e950515111d4634682330ea206fc0e082fb24aa0b1a90bc43314dd1d8e11b80a729e51d46119868d04a61d4c3a887610ee6485c16342c38ec60b0aab9c4e508955476abd9588a9832d3c3128b4ca94b529459a54a18ab6158c14694cea7234e4473383df1c9951a6a3480b305d62c22a34c2e505d22d3261dcc3b29325282a23d51f2485212e2ae85550b612126425884900515086220925687cb0f941f18e4aa73f041ca8e539187c20f9c81253718dae56e416a52d7a8d2074a654c3df1951419e0f88f0b1f860a647614fed9fb23fb42328eb0a0870f9c1ef8e46a02f175c2ec8c6a9f3f156c2a985b08e13101c3844e238abe155c2d84d578ac215642d84d558ab6154c2d74d4783da574a69fd0af20dd34d690390fb24dd34ae0a590671a3f19741694d0d8afe164c1c785b499b7388c7cf8f2f0482392a661d0e12bc132a61f083dd1cc516ee34191b68b0f161c76c901d08ca410a2c3d4c108e2116c80b439195aa147461e436d86da336c2c08d0d1a5616ec2c38ca9007241f40fc804f0722330a2ddc3e10b7632a2686c36d1bba336a67fc0b7101933be34184ca87230e44148836d19b659046778d570aee590c85b87810f161e1c3ad87110faa04b431982a71a1a347c17193ac99df0db415a8cda87230db466d83911aae0ae49838cc308ca351a2c3c36d21c2336a029c0530b0d323629e853f071e588a2ddc53b0a7e0f1c1e490f31a7d111600b961a872311ec231964b19850db62dd8445191a4dc46778cff07220fe41b682291a3d33be02b805925ba33ba1b6c3911a5633fc69f8d5507a634d49588291088a32349b8836d2a0203c4a0892bf19860a6496b8d0c99ff4cb49b84445888a32a46aa80410722090c67f932d014603f4a234d35872234ac29f8379070e34d4a068c8c87230db42c1839106ee11149b18ca887230db42c18d55048e32a402683911a6a31361c7908087230db46aa82471952090c67f80a3072215d4626939f1985353615b813a989b323402d92a31a3d0e469b08d3f260e351c29e853f07220d4c9fa8d351a9a06b420384831986116c626436d86da4dc6b228cfe8e130f24ab993ee86db0db42ddcca9088b091c6aa436d9aae59241529641265a34fc19696430af2028c22285bb1a1a1c243ad92f904fe16241b682f3272233ba384c2a5007615e439781f526e21c243bf8ceea6e315e4152803b0e5e07d42dd81cf0db2156c3848cef04b60b4c10d4709844a49cc64645bb81460a9401d932d1a7e0cb4b21857903c22a6417e8d47047a08dc2dd855b04b633bc1b6872d0e121cbc85881f5031a0894b23436d8a7a14fc2c68d35071e0db2222c0b11aae5924152803b2c824cb469f96430af234ac23d964d1a1a2a646a38d5507a61f9c3c0878b0f0e1e7438887d5088a42c49b894210c655936b248d5708f60a9401d9641265a34fc2bc8d5507a61f9c3c0878b0eb61c4439b93ad26e207d416f8d1eac974c2c6a356499aae330c99696430af235541238ca9014601240d693f501a6323468f83f900620a84114930b235255546a38d4d0e66116433792a6ac8f4fd4646564584863552b20c10502065902b21c6090c0e59066868a991a8d4bf637192fcac7f181c2224ea1ac7e3a9c2318ea0ac7f11ec2328fc8a3d7286c558812116210b1616e827b0ca61a3436f8627058a1fa433942c58ebe1dc416247b78a3a076447247ab8a1e47aa362c65b0939137e36286c30882121c26f87b70f5546b60ec91ac830f0aac8634185830e0612b1ed081001a4bd2b1dc4d5099e0d84b16d62d083558e6b14856d076e13f2a39c3612c6147e6a39861123f158de0268363210158d632d84c9221558ce34184d4a3e3148c8f891c0869b160c1a65465a8ca04ea0c2c185005158c624f849d039a1b5c20d562f882a105c36b962d839a) (q (ReplayFast.packedGroup 6 0x24f2b46c9350ad2155c2b2855f2d195a3e2d68276acbb12a4b2e8850ad1b12f4429568b8bc224bab44c65d0d095a1e7918f9904823902b42c3252cd222b2a9cc1cb0db9519e1238e3aa2a7008c2b2823b230a375c22780fd22a5518e2bd9462a63719741685237acd222fa85fc379080e4c7485f92d4a017544449343d586620cd41ea901e9bb34c6c7ec43dba46e376480583db1c8d49667dc829b1ff1236e40c962b11b537661e98dd8a0731b8c92c4e53acd222d26ecc3ed1ca5375e1988333200654e419a8dd90666375ca3385570abe40e2a9cd18528ce5a144478333066a3f9c7f1956b2306598ca9c5685911e155c2af8333066a08a479c8f33207316ccb3c953887ab39841ea9038a0630cc419a83372016118c8184f279e4e020ab41c6d10d0954a62c69528ad030cc419b9013203e59fe76d8465208959f647f9243128d59ee29492e8ac570ccc19a9510a7f70cd419b962aa39b129c9fd517b8a3a076437184a922f647342a1567986660cd4b3051f183aa23b44a891f111bd59a61379668acef0cc419a80c70a5e1002b39c1f300ea0b946c1566984e259ccb319668aceb1754936567384e259ca918c761246159ceb318825084e20bab38c80f102252bc413566f8aae157c2d9566d8a2e140c4089201105559ae37386e9129919ce499841f1249036e46a88db107a036c3395669885210ec497487390d2490c43952e9866a0cdc97448d991b2219c47180b301724e52b33c51d0a2a21c2b32c4c9296f196ca5b56638bea0ccc19a80ed083948060c092008a17147c285894aacc317a420a565986660cd406c80db2cb1597626284b32cba24f432d8934acbf0ccc19b8145028e596ab2ec4a7096652dc49a508d81da4232b2dc8f7248624d2b2cc927211a22fa84fd32921ce045484f56578cba0b4c16881cf029e55fc36e56558cba0b442ca94cea1a305cc0ec86e7096221543e187bf0f821fac3b8871d21a2066414a829d24790d3e5eb834f0369281e57b82eb140d594e7988fdf053e3b0a0d5c011001e06ac0c556518dba13bc8cc44c18982131451755f1abe210f2a14d429060e4452b27c1730a3602ec8d6564d8a2e46b2b25c427166d2ba6282851b0a262ba2b24c5cb060a08fa833c5190a262d8a785cf0b20cd591e262814505c648faa55d3eb2955586e31684bd2c355916308864aac873b6c73b829b1d45590625d8b0cac37145497e55b3897656caafcd4851406049c51d55e196be286c9e18ab0a94f529c50d55d389c614d2950c553254156262148b54aa5704648575505829a12821ddc0e7077553ce31c863d0ad953ae21989a8a94f2db41748b10a91312ec2548b64a8873f5c22c8fde9d7f3b0c2358ebea7734ee476c846f1dc14ee6238847b20a14c761f08039068538661f38e188943196c2504b13962614da98dc3df1fed112607180df07810d9e1998367029a112238acb830e29112625084490ad90eee1dd873aa39715ec8e552e1885229f2952c56f0b614a5e2978402a32b0e5c8e24001a32a000292fc6672911419e8338f30a4ab138ca8f524586c2589a363cfff0d8e390291dc1612549489602c92249a7f34fc8c35225844e4a5a8fcc5c909d20f0a8fac5a72bd146fe05685cd0475466630a8450877b13a41de51898c223d56271845097bf0a44a534abd8a2247d2545d52b218d2a1611b80e724750bd60b987bf0f821dc438e91b5048a0bd252ac5530ac6192a523c4271579082e3ad81e30c12040c39686eb04164eb24ffc53d2331213e912871a8fff185c14747df8a4244423d1c17305e91d36303810523111d1e130821c8e7f0bfc147472781c646fc1b0950d07420fcca8846cd84b64b843bf46738646051439342c3a63a4c6a12ac7a30f8108ae115896504aa2a1c0df8a890b5a10e453041bf8456259416181bf150a1a5421d843308522a1c5378a7909c30eac29485e923f506fe161822b12ca06fc4ff80b7109e21440ba86e7087610cc21484390a122a1c5378a7914c214fc2f495c70b521b7427094eb235913861b092e5075a1052161ca8b04aa2a1c0df89ff0456259405b851d086610a421c8a6f14f229842f482c3082a0e8c1d58a8502ea1a2c27093b2858706fc4ff851d0dbe08ac4b280b703ae0d5c1b08a8329d619442a192590f8606f45ef4255a4aa08ae115825504de2894119830d14a909561378255151608ac51282332a0909561618254849f02ec2ec824e858709bc51285e1037e1754370925f02760b0c3ec87fe8587175450a8a3503e649140a08e7b05465822115c22b1516497c1378a2504ea285454386e10bc217549018a55061a28d40f982c2845709bc115422f995e4eac66f422b845628540df822f0632197409d8a3503e60c44339873d02821b3239ec2370472007ca5046cd999639ac77b960b05461aec7834673837e27fc1888a5502e6285451a81f302761974512884f10a2537c2c78141299e39ac77b827905460bd478387772c1a1d547aa8a78845f09541158a15045e0c6451a81f315120b9c0df89ff0bba1b5c37282c30bae29bc21b842714c229e433986cd0a522a141888a552772129ca2194ea8d9b0c44a6f8f948ce71b4c280850927762a141d591f905f70d84a88422f951209d45438a15037e27fc188831914aa04ec51a817303e608bc12480b1086e109c5308a792c4e) (ReplayFast.packedGroup 6 0x490c47840db866a0f1c0118331002a036c13a80cf1c85036e49d8333066a108449384352a22209a005c0db0ad2155c32185250bba06fc005832712a20c5c438432786620c9c2ec9024864f0f242ec8335207d002e0df85dd0ad2155c06d864305e620c4013801d0046159419383310abe0ccc19a83370c4a147c1ea828f2cd208fc110800b037e0f1c06d84890a71002e81e9049204640bc7e78fb11f06182c083833b067a16342e1800a89130cc419a81b31c850f560df85dd0a3e20c431285690aae036c32180270662005419b848907aa48043e7c13922c10f561998337248606fc2ee88310c4a0f1c2b4855701b6190c29c84cf127a0f540d79680891306fc2ee851f106218942b4855701b6190c1988335091240f42f1d02307a6414a244c1bf078e036c29841bf837e149441885dd10e21894b3386df0d1a122472a86b1036e41b2244c5252cd208cc43241bf837e48042ee88310912178c49b8507102223dc162831711bd178e41885dd0ad2155c06d864306620cd419b86250a2a45840d683fa891348042ee85690aae036c32182f31062008c2b2891d123e25343129669047e22dc1198fb0837f06fc2ee8831123a1894013801d00460054902884888130b8ca6341bf8a0220c42ee86df0d1a0c8449e840911b22144b348927117e178c3e887c70a8607740df44098a0214ac24488310bba1894204920510811026b34852b0f9e102446385e30bc224acb3c89488f9f189436f868d064224f43e74409acd20ccc19a8337081258bcb4d968b117510260bc85010d1a59e431286df1caa1ac40ef88010efa28f42048275104912262ee8831091218942b485570aca157c3ef920510a5122641885dd0dbe1a34190893d0911204641885dd0dbe1a34190893d06660cdc92188110913236449b893502f2214449384890fa2178c91b44898f8e1ebc3be8543147a06e4203848890a358acb3c8827087624ea408c5dd10621894199833724860af436f868d0fbe25040bc86b10fee59a43b88dad11611f7e2ee88312126194431286df0d1a395435881df0fee20acb3489c32c56231c2f1892a8a171404900850a8bbb036c2928879102220c4461893f06420ccc19a86e710a2252c281883d0f7e1f342ee87df082a24ca428c0db0a4a21e490088510a5619ca3efc5e30fbd214606d852510f20cd419b92d90da60ccc20a483d900a077442e4811866a0cdc343868f25b2252a292c52501b620c449f817322ee21723efd66911a114960c696670a4a214429292372cbe07540b9925b0ef21c8c94d95ef0f97249cb1588268a4b20c436f868d031a15a42ab80db0c86009c00a86250d621fdc3b8926104f204e429288310c4a036c36f868d0d62200439187fd0fd605cc49e87cb242a216c42086748f9747c441e4525a30a0aea290d62f126505de0bb85250a4224fa0bbc9250a46247206dc1772cf6036c13a962b066e41c4a5f8331066a390c20ed6991235036e0bb833720e259ec06d886d0866204206dc1772cf64fec0e480db10420ccc19a8429082e246a06dc319004e0cdc0bb9071002a04e476592e927f607240b7967b106224f42b4855706660cd43249681293e133c20e92430dce07648b587c10f961c743ef80db10313b2e0bb92e90a024fec0e4816f064220c449e88272cb21b9c856965f10a124c61988335066e403481984651d9523664188333066e596a0bbc83102ee2364373893d06620cd4498891f2cf224ac214882b07fa59dc1fc80b110ea14040b991ac926309d4219882a91b305dc13a8177126225348dc8831127a15a401385570662005419b831b063214cc324813f22c218ac46c8818a373247413a8433104d25362818505123924c60bb833506620fe429783fd0046005413a80ca82ef20c41998335066e59ac4a6893112762524849894302ee59a446585e32c5e24ba0bbc333066e424c4a1924311f6194c3478503064224f40bb87cd10ee1efc40281df2cee20ba498c94d2cd624c449b91b9125658acb4f51b9ad3a1d3c2ef9669118e03748dc569d927a1efc8b5843b10ea59dc41554878882521a498c43b2d3a58acb5085df1261596e32886532cb55a86b35843b2d3a109cb158321106224f4493909311ea194c0bb967710dd5a764188333066a0cdc41390931052109cb178824929b5a744a68923087620824a6c83106660cd419b841f129a10c449d8949212658bc4a1569f887620aab4ed62b129a107cb4c569b8bbe178c4655699884e248a4a6c92f0862246a498c5e12cd222ea418d699129a10ec41884272c5624c275cc4071d715a6613a9679126210a44185697835e0ff275cc33106663b1c2318eb89d8b0ccc19a83371d92101c7624e5188f639440d78ec8922f207c214843b122659e448b50d18a124342b4ac80f2c562132461c333066e194446148a59cd63a3414d8e9890b7216c45282e9106d21062b485570aca157c19983370ca2194c429924310815a4e2ea820490b75a4442d82e710795a4617282eb0165538e0ee94e291eb0ccc19b88f5248624a2b46c333066e051c0a2967c9187194cb3e48b186660cdc4589243118521ce19983370ca2194c4395523aa461f02b2ed47d059d510e1998335084e54444894ff3a88611bc22b8ff2a96f035cb2c493dacba5a3449e84a7296e12f425d885a927b214426284a7296e))))) (q (q (q (ReplayFast.packedGroup 6 0x7400a808d06620ccc21a8889102a223c43e80770466369c1bc8da4886b59a48c291830046036c2b2823f003a00540468331066a367c19d80cf086a390c4884435802a008c067807b1ac10cee0118331002a0cd41fc942b07f90c9e6b08dae84431da439841778cba0b5206dc30f01b621c419b833516ea59a4188830f01b60c340bb81d504420b94090833b113e05d4193968d11a220cc19280d9016e1bd438d8194864f07540ba8511242a1c6cb2f8327104e52dc37a44098dc6150a19dc2751152227c45085110d1605d437096928443075419b833516ea0ccc921800b0cba0c3418896690abe23b447188ad2d0a23842888175028e06fc40c82752306533c16a8301039e5324b0541bf81b21c94af7417791ee0b7c16d888081b70c341889669066e0cd45ba833301b6490c0bb812505ca009c00a81390ad2155c32580230aca08ec83d88a906620ccc19a83370c5a3b0c7668ec71d3255942e1809d06f21c220bbc8ed10ce238c8bd88e081b715a418885570c96009c00a81392cd20074198855f066e0a2c1108e8301b60b6c15f88671d42048c74e40db8ad2009c14583110aae192c00a813911fe21a446a862d02463a9c149907b1cf9002e19d8337066a002c5ba80db0812077441886e7127a05dc4388873086a4cdc402400b81b6002c4358177863605da06dc8310dce10240bb80db001624f42448905120245acb3d87c312121eb429094af05c650840df45218812002c0a28147037d122619b833516ea20c43738409127a59a419d8489064e24dcb2f88bf29c2036406e87ca8a1758ac493448990621b9c204893d06660cdc8b587c30fd652bc8ce814300e6375c26784a50c9e19e219dc409001620c417582e9067510d6281851710e910260058845062205da1eac0331e4d0cee444830d11010c9e192923682ef05dc42889270852109c4138275127505de193843508ca0f54204833b02ee15a42ab86430016009c00a8333066a0cdc29a8b750912240c20381391d8d10d61ea8409067605dc2b485570c86002c1998335066e40a4203853516ea240cb3c951108690f5619d88310c4a21e419b8335001624345ba894b02ea0c9c23d8463004e00541ea81391d890f5643c8333066a0f5449989472cc6544420b88d11066035c19281d710ba5a343d8440986760c9c2b485570c86009c1988015066e1024285845d0f9d142e0138015066e412423b81391da910260138015066e11d4231847b02723b4219dc0db0676142c204920102ee15a42ab864310620ccc19a83370a2a40bc82484070a4259e4a88962f201e10ecae788208a43182c220892a8813148419dc3271062140419d862508c611ec42e88c3127a0ccc19b81dd2d1a20143e187170f5a059c24382e32cf90cee0bb85690aae190c418893d06660cd419b833b208a40a420384cf090258bc305433b867614c419381770ad2155c321883108ca10242f184410bb910261988333066a101cb4b8ec68677036c0058335066e1022193c0db00160cd419b833b0a4a1024292817710620cc419983370c5218944a583272002101c499962b2cf220cc21d894e864f18942808467064d18a62b485570c860cc419b9019066a0ccc80385e3088220c42eec5dd2cf2182a2eec8310bba182e49988f5067a21322eec333066a0cdcb15962f0bba20a22f1c333066a0cdc495962b2cf258bc41585dd8876403a292c33b02ee15a42ab864301b60cc419b92010a42408c80c84d92b9e247a290c0db10621894285d5cf12490cee0bb85690aae190c418833106660cd419b833b0a1614942ee862510f2520c2879015200a11042038521128d177619883372046406426c88750a46520a292c5690aae190c00588310662243448486250a1a408a285c5690aae190c005883106620ccc19a833716ea47a448689030c4a401a19dc5690aae190c41880270662005419b833b2032189443c813910ba048c75d433b8ad2155c321800b06620ccc19a83370676401c29a8b7512061226b159679086b207421d890a87ab0ccc19a8337090258bc47a893310de4aac426433b82ee15a42ab8643001620c4013801506660cd419b862508ce24345ba894b0882251cb17893302723ae20bbc5690aae190c005883106620cd419b817720124044312845f08ce24345ba894b064f11044a38333066e490c47f893d10ba20f40ee968d05c6467a0bbc5690aae190c06d800b066a0cdc19d8177206a117419383d5081314ac5ba890087ab15a42ab8643066a05dc19d8337206a117419384651d9a06bc19883fd0a610cf6329840882ef0cec2b485570c8620c449e8333066a0cdc312862908ea40c42318327204e05dc1bc931d10ba133c3c08481248620f43c688ff0f860d7c918433b804e005419a83370676118c23d81391d910cee2b485570c86009c00a8335066e40d423281391d9905de19a833708c6394206dc0db067605dc2b485570c86388cb3c83c7001620c41988335066e0cf45ba85310ce60c9c31285e28677388cb3c83c700160cd419b833b067a2dd418a8532867b107c481433b86620cd4895833b1c4659e41e3800b083e240c19e83c91c920c54a5f433d9c4659e420f800b12060cec06d8027002a24c418a81388677144c06d432786620cd419b900d2066118c81e4177878e05dc28f850b10f106fe1998337120e) (ReplayFast.packedGroup 6 0x20e416f8357062e218c18c88cf028a007445981eb056e22f409185231cfe08940b14357862e218c41c85e303d23c8c15b86731cdd05ae0b58137115e007445986b3115505ae4668137115e20e418c8317119e15944314137907207bc0f5925f1182051c00e88b3004a07a40f6801326360b4416788cd0c9e1b5c0e684b702d6233c18d831910c604dc455817302420ba473791fd04823a3a0b5c839119a12dc0a385e3003a22cc34686df02d623243578839003a22cc19087fd0fee1eb43e6946f0bbe0d5c314416b9072178c13a881710f6076c03a82eb02d51abe37085d50d5d1ace13d86b28ce7048c45e45e38ce622ac2f188cf0c4e233400e88b303de07ac98d88af04f621ec359c1ef03d20b640f98f088bc7178c18d88628ce7178c18b88628c53106c45c45e38bc6233c3148319115518a641c8629119a0634012801305220ba4090813703de07a474d829b1cdd18a631085e3119e0c6400e88b3031a00940098839026e182a2f1c18d0bc622f2305c1ef03d207ac98d82bb115e22ac16d827b02423a6a2f1c62103de07a43169293057622aa2b4c6e12ce9058e0ea816322fd0076186801c8acb4aac45e401d91560c3c431801d118a05d401280130622233c288868b107204dc90a81210e46200446788ab0ad607bc0f4855903da22f4325862d114a39f412186b4803b062400e455f8bde09b22abc4c52265148611985e1232617fa285c00b02624472244c1d524c214743bc92110f8e057c20444258e921dda19dc57b070e558219bc48b2191000e30480030c650cd651d85d5147d0cce33f86dc819b06bc05280cc866312ec9d142f5a026201c8e6967e811b400c011c3850045009e005869b0d3e581a011c38b06fe372200ec1ef03da1a8418540158a3a1aca005c023003a023419986e9066a122400588811136225c18b8147295e2182005c2f500160cec199801d011a009c1988015066e01d4212831702721a0ca8e8827084e142a212c335091200743748333004602342b480270aae0cc400a833711c2237c09e8147295e5474433831b0c950cee00e85f90aae157c2d9833303ba0074374808d127a1224213843b0676051c91f87170f86150c21283172cce59c4b1583191265109601188da883b3c5c2038f18866b155c2af908500390cce00e8333084e5a52199c43b003909ce2bb8344811f3c747fb82431f25008e011841d003a023c21d8489104e182c1394023803a109c20e8333066a5444489848904e6249c2808503004624aa20ec437003909ce00e8333066a109c21d9695067609cc8058826867724a4b15882884e70074374808d127a07740a381252669023ea21891680470cd49749201066647a4148801d0ad2009c2ab8015027e192c213892710de47fc499401d84e61484139808f0046007413a881e803b007400a8275083909ceb37833b04e623ea047c08f0a4210940478273927a12241398023011a250c42b8655029248fcb34871311961d7caee4425811e002c19d85ad11f5023e0788023003a0cec00a808f084a18a44794425802a0074078808f04e6008c19d855f043e02342128d970406394a212c023002a0074078841d811e18a2139c023067622844428273102a15944478425083909ce191808d127a0ccc9f88273112621f406e85e30912226c41b81470caa48fc0ee88970e261c5c3d486f50f86521c0b7947b113e4fec45445e386664fc4449801d002a02442f1460b8a0259b2011c07300461594305962b0a4224bc339841f124519ce2908857127a375c00581dd09120cec5fc893b011a009c1988015066e1a0cabd951d02ce04e438b96770f8651ec4a7460b8a42215c03a882e8acb002c2d688a080470cec339966f00460e043054023803a157c10f8273011a008c2b2888f11e622d41019185047635d477346738e4a20dc33988468e4b1c9440f8075111d1c9603d8077102919ce03c880e8c53023419883331b720de46dd460b811a0cc419983871fa5178e0468333066a10d66dd84071b790cee005966905ea19742b48027004615942af823b086a460ca67918502ee0734a3e85e304ea023400580230662005419a85ad0bba0cec067871919b60e1c48845e3a30a460c046800b004e0cc419a8337114209dc4a78d9f0d06176449180ff07f224ec0d994b92a391776aa78dc4886b0bd400e8015033d0bd649e966922a5036e28b9110811b023406d83772cdd0236046827505ea203a20ed67911250bd606d808d2cf2109442640db81b60234423800b0b5a0234407843b10ad036e046827510ae58ac213884c811b036c0058569004e157c046828d086a1974b3494ce811b0bd404685f92cdd023617a893d083a375c1998337011a490c266452584ea16ca046c08d04ea23ec16f88a085eb036c013856905ea0a3c49e841d1bae002c00a9185062e04e434182ba85eb0c642929669011a107429095cf0a02002c32e893d2c56036c2ab855f299e460c13c81772a1a435c06385dd1b3e178c485894f10ee077417a84088bc7109c2ea89328bbb228421388928a4b1074005808d2cd2460c18b8177297e5432290c5ad0015107600e80150122023407e800b0b5a0ccc04683352a220cc419a8e4307fa1072244d66500150236046800b2cd25a3a21ac43511020b6c442443585ca0b7c46a408d8046036c2b29669047e)) (q (ReplayFast.packedGroup 6 0x14fc45c842918ad22e64ef851513d522d629e8683099d22be45788b5265a340466e88b7848a332a45ad35f048e22a2457ccab192a329412184d9194522a666a84d919ad0efe1df88a8915b0c8406e83cba92a36b21dfc3bf063a22e21dfc53b079622ec457853f116a0efc0a0822f116e4cb4879879f99ba332c1228c94845f14f429d930b1532573411743bf8796140436a853b077e455c66a86c1260e1e7c66b88ad195d22d645a850303e62d2245dcbb70a062ed245cc3cb0a7622ba45bc53b19ae33449738cd4916b07cc5a348b3a1f229c425e8c34916331142818c38915f22bc28a8503188d22be61e8507186d22b626c8461186d22ae4558cc7195e0a6c65a48aba756344414c8cde91530f2c29d83ef87de145caa443ef95b2140c56a43eb801a4af21e5c3eb07c60f2c6a043eb8a7614fc87983bf07d634b41f78c9e87d70fa41f58caa914312ec8b5489f8dae17c42f6889b90261a1200ac6e10baa005244cd515054a543a44bcdf9054a383a449ce6704823eca443c4b3084e4cfa250c4a7110e109c543942d095212845474887894e29e425484bb14f6128453f485f8082478a409c6410c7615b235ad5b316c212f450e46b38d6629fc2588a7a8d6712cc62a43718b1e15fc1c792b506e10cbe0828465065d19ce2bb847507d21aac37987e68ab30fd4a0a4013812a004a12bc2570d9636b2009c0130ab2229a009c013063221fa2acc835002621fc2ac831710bd156640981db0d6a007406c801310fe0c941869497110d004e009809503de07ac2ac82e905b6228c98d88828ab3025441a4013802602542ac801d061e19cc35940138042004c06580950ab207bc0f4881310be02dc447ce011c820a6c7174889854a3a6a442c6952875220632d868490fb3bd41228f1090f709147a546b383de07a40f68f851dee0a6c7cc451182ea14422acc6b30ab202542d6887a8ab30a442b585590c9121ee4098439111921e604a889090ef08ccaa2925a8e5714ac0c0872a90eb2ea42548ba690e701b49e848718b5616942b6486f906606d2436c17b036921ae075802890d3141c59e47f19bc20e1c80e47598eb21fc23f2c0a129d910be2bb86332aae1f9421792c290cf02fc07f486580a20e6a431c59503d615f4854860d0b9615b22cbc5972ba9218625586510a0611048bc88048017002ca79485d801647d242dc00b2c712166005962890af002c972418580160612429c00b21e105ee005817a90a3002caf24131801604c2426c00b2bd121260058ba0908f002cb0648458016571a421c00b2c0d21060059520907f002ca8b483d80164f0241cc00b24c520de005924c8be7002c2f9428580160a12419c00b23c9179e00585e69063002c884469180161a42417c00b20e520b600590748053002c014456d801615b2413d36b0165208eaef8e1090370a8c3ea870d22351c961d586f48c530e4c2d9456186524c7401c91a6896f090c1238e1282d315cc4064095812a15840b484b701fa177c00e81eb03da20a441181f31aea080c46944b7812a15840b482750bbe18a204ac169003a006c0f480210026022c41684b701960c3c04a82330e4a206cb398842812b07a40f581ed012a3b8a25bc1e903d6367c41681ed096e208c11388259bfa09147714561904a05a40f781e90ab207ac2b081ed04ea16c498d8629033e113a412c16903de15640f5856101fa09d42d8931b0c5300740f481eb105a367c3148203104e3b9a314c01d03d207b446988f9107e175417288fd1dee0c4411988ee812b07a40f68ef7044e02520b4c169003a006c0f481ed00260c3418c8629011603f40cf82751046113c2ef882f104a080c11988f911fa17547824629862e0c641868169003a07bc0f4855903d615846cf862904ea16c498d882f040623e42ea88fc905f00740f481eb03da3b9c7718233104918a600e81e9004207ac0f68013019618a425b88230466089c77141698036004c0b4808b105905a60b480fd105b07a40f581ed1b3e090c4168225045235d2416c1eb03da368c1118d9482d307ac0f681690486091c71082231c2505a60f481ed02d207ac0f6882b9eae090470f4829904e20fc17288d2904f0b7c16c883a904b23bc16f8842904707a40f695aa8ed31da41fe480f83b2203a410c1d92071036e0ec80da903f15cc85f481da79e302a3e8c25f0fa1206615b91a0902f1864ab9473f822a1cfa40ac695295120460519218877717b41dd40e98016094400e80e8901f1b8c8f0480785b651c23fed5672c4d1f7e0ea91c08fa3171c86747cf8dce535a3e6c4732b3d1f2e0ea90ea8f63090c6d54769880614ac1e2419f8036004c0cf4725803a08cc46b4713871e105237ac0e30e751ad60f781eb028a051c441925f11311aceb0a801c8a23144490a46af83de07ac98d46738466221a314c81b108601d425b460b844e3bb22f1d25f099d177e0f781eb24be15ac2ac85670ac24c6c42c41639cf60a54788401d803a09c40b14565897651ea0b1c5650bc600740b1843b0bbd178e00e856502c620b4214892c8bbf109c411456584de007225bc1e903da0c9a1abc5590ac216ca0b5ce171c0208946b14169844635fa0b1c0ed0bea351a09bc07502d1007643d8839026e22bc2f1801d116600940f481ed05be05ac35988ab062e218c0b1860b29725a1a0b1c137115e) (q (ReplayFast.packedGroup 6 0x6c49aa43318a7a5224198413f827e236614881408c5f003410e413f827e18bc45a88e3027e240c09f930711b223c447783bf053e14f429f890b230e32fc2418cba91df14fc113822319ae31e4241940d19a5236647882d905ca073c29e86d911b2080416a8a4891b304fc31088f105ca064c1b6853d0a7614fc35f8a8d14f62a4c34586e30d621fdc3a7842904b2259c1378a268c5f240c09fc291121223bc08691d7027d0efe66b8483269904fe48488ef021a23c4173829103260db43178c79044e06c40c9836d0a7614d4299813f0d4a0f1c015805111b20efa317c2a1045232421dfd30b19ae337c66883bf08c618ba478c29103260db448391a1121123be47788f11a21241e45a86d9039e241c169890d8c260a4496681930d7e0db2483c907260e14f429f89031216461c869890d198232fc65d8c770906058450b490d920e240c48590d3260e14f414f8cd919ae4d344578483142d242e658829f1991241e148819306da241c48486bf121a0a7c149890b19692436483819306da242435f8291195e0a54666890b8c264b32484c90919be0a8c6574909853e0a8466349078db2073c10082d50522240c47789070542344490482fd1ab2090c6814907920623bc0c9836d05223334086920924fe0bf43cf49058d0a14f44a2490383264d3c1b649019522347247fc2a921bd23f614e8f7c91f7348c47d8cc691f342dc3c0875b020623e247dc15b192123e630493f70aee42dc1a9878705c64a9a47bd0e1195d23d6466853d02b6134c1cf8c8491db14f429f88ec91e7057c8af48f185423332477c2970526337a476c59306e91e3e24188cf0f1e49e2464c1d1039e072c46448e399b20a7c66048e186fe0e0464548dfa1fe34c246dc5950b6523669a68c7906fa334246bc53d0a7e588a46ac2bd0515000601e800091a735244678d3691a300f40978de70681233e241835e919b14f429f83932c450e963038609074a335a454c5bf0b8233549968cca8a9f14f429d8d0921fe34ea26ccca127ea3212235c53d0a76343c87f8d48877f180c303930d19ad0e9654c8ccc86a742dc01e92d28327064c26c422fa8c615ec5e5946a832711ac18c83bf0a9e064c11781d1039e072c1d2835311510efe28083bf0a9e08bc20183f9014a4fd2454c13b115222ec1728d1c8a9f07440e781cb08aa153c93988a9117623266458cc102b6347245dc8af196e058463b48af82ba057c64048a9832608bc98b47e1884e2b8226cc193045e14ec26c43318a7a0cc45b0454f8a9e08bc6a644d9955a14245ae445587324d2a0c9c54f045e14f40c9846108aa13643f0839919dd1f866a68cc08dab34242038d0689b3064c22e84610a9e08bc6a68cb886a7153c1df85010afa1a0c324856308064d941fc41938a9e4c1c11781931a4e11dc1a941938a9e4c1c117819306a7353465f41938a9e160c11784d9260e0efc9c183531912064c65283f3009a34ec8408407071a34c20c9c1d10a7602c40c980f501fe140c4bc454f88d6140436a86c088d708bc2a7846b15dd153e281853b0a2e145457944d989b2143c29d853f0a2e2b8a26cc53b0a7e140c571446b845e14ec28e87e0874b08bc29d8bc70a122afa117c3bf0a02072c45781b50a9e08bc1d28501039622bc0da930708d6118423b8d3b26c2349a235c501039622bc0da9307045e0c5c1df80c7019211ac45d84d911524d7c9b288ab86362952454c243063629549b2944519f1136628081cb115e06d40ff822f062e33549b285530ac619242a0868319b111ae28081cb115e06d40ff822f062e1a9452a936508d63352117c4d911560c5c1df8501039622bc0da80c70a7e22a411788bd977e10a44d148a989b222ac1d183bf0a02072c45781b5018e14ec29f88bd1152313c21489de917b0c5c28081cb115e07dc0da422f8a7a14ec225921b045d22ae1d28501039622bc0da846111564c1c0ff8cd691570e94464938489b3136428a84d90a060c5c29d88ab03e614ec18d8b6a91570c6c5ec44d988d60efc28081cb115e06d4063853f063622f2235c3170a76141c46743a5862e14040e588af036a14ec23583a5197e22ac0ff8caf119a32f426c88cf978e07cc5ae48cda65a32cc1218cc4917714ec18d8c66915722bc1df8501039606d42a7c0c70daa1b0445d43a588d60c5c1df8501039622bc0da80c90a7a14ec29f8a992b9a112c8838cb5198e180c2b185551976079c9b2907b065632f44558caf178a2f1c5df85790a0e0d641d2854e88d70efc28081cb115e06d4064853d0a76233c65f95cd198e233423548cf88be115422e8cc71982422465c48c9915e233423c846108ee352c4648d2e919b331c22f8475197e32e4464c399271511ae2358cc09183180c3038609228e342a457c53d0db206b494188af05220adc46488c10d0a251466c88cb848e353a464c53d192a32b498788c92352133c2668c9f0cd60ddc01f9596919314f436c8ca7118b1a144a248bfa29a329a457c8bf25064c2c0d688af1189231e007801f0279231694181ad0a762f1c1df850116ba07cc20191a90a823362461c57f080522fe98581ad077e1404461845508be22fc6538d53220a353c123914a91874c2c0d68ca5118235142358d4b220a35241238cd691830efc28088bfa352100a45dc53f1176140c28388bd98a610a44f248bb8a76) (ReplayFast.packedGroup 6 0x12c1bc83df1a6d1cc609f804b28c61cd43c4857b007a443498e92b119560f244958d408e1b1e2c3c387110faa1c2e025847b007a04fc0c9836d0a7642c499195748def14f4630453393b204a6619842913a1012e025812888ab09c41dfc30d0471074689180ce825300bc0948d292c2604a469483bf1a5a11540e8853f193e0ff4123881d1986334222ac39f005d0efe4958c9f125a34b2158c55d0aaa16ca0e5c58d0e5904a60948901094e34bc36c8d130d0a19bc9a04129809604a44818cb88253012c45a8d29260e349c017853d0a7e4e84a068d250906344c0af8a82809749cc017c19306da012c0178c83077e1bdc9468c74805f012c22a8c8b0a7a1b64462802f007e012c0e58533044631ec22a8c8b025204fc9838c8908ae493c3c0878b0f3a1c449d392b718fa31dc15888fa8a67012c0178533124d1bde0258925005d0efe0258455077e322a299c04b03260db44958c870a664cbc6414533809604a4017813f25620f4c6474455a29a22d49a5866b0252012c09f8c910732320c22a930b153231dc460955688ab012c64881291912247c303890882530ddc9a5804b1246322a025c04b06ee4d2c094404b839600bc114804b025214f429f914d099a16b45a2404b839600bc114813f078e4ac422a8031009634bc2bc81f50e6a1c04094819306da14cc4668d2500b64a740d9879519724d6c07896168a6734b464f892d07f9115622a8129839600bc114813f03260db409483c70a66235c9588d29265e232a299c6d900962412094c6d90396012c342802f045204fc0c9836d0a7a14ec4a285331aa6235c0c685790dee2324660926b000e04a237bc19303620db2025c04b005e064c1b6870b0dee4a3445a88ca8e1714f41bb84cd11ad1bde0c9836d039600bc114813f0a761bdc95883c70a631afc29846f7809622d4694404b9206129c1c5802f039605840c9836d260e08a4018813f0a7a1b6429d8945122e54c429883c72562012c9468c8d0dee489491d9301048e34da37bc1cb005e08a4018813f0dfe1bdc38687312aaa331495b8d48809704fc693804b19721bfc38692b68097489491d8ce6805f072c025819306da14f436c853b18f224c466c8161005e32bc486870b128a245ca9886410a6a04d4115845719a2323484085ad19a6120c989470b809624c466c83bf8a7a1b64462402f809631e4017893119b20e2c0e58161027e14f448e8cd708b64adc38586f7244a0efc5414931809631e40e5819306da074429f914d1262056c4999381265e4c9c6698c9501fe4c7c66a49338cd604fc66888cd0d06334c66f837d074a555a498d14d0cd6012c63c813f195e243446686832352334c66f8cd1074a118c1be957c925f03d41f0880c925b4cb41228cf69257064c1b6853b0a7e4cf2494c407087923864708ca69197232c65348e18a7614fc1e383c92751235e1bb88d711c234ca491c3771245249e63a8925848e323a484c04b18f2320c01f89089247235c1bf8c8492230e842c985b0921b335c9858cae92034e844808d2f198e115c9858d4a92034e842378459269232e247dc13f0a7a2f14259891691b312a425e8a62915f0fdc5eb4383983a12cc53041cb83a2073c0e58c81115e0ddc9a58d1d0706235c68a48af839e24040e8853d039623649a58d1d11f622bc9838a631a36235c9a848d9839e2404640804b199e04fc0e8853d039614ec46c88af1a3a0e6468988b51a464534335890c91b300c409f81d1039e072c4888d1311b21bfc38683991a3a247468d810508b604b248ec53d0db24c1c46248d98062064c1b688d926de016c03f857f01ea42d464e4911827e15ecac38d1b260e2a6469188fd1a0924060258ccf190207440e7853d039632dc4808d1d1222133a48dc0172c2d1bf601882250df9244665b930b1a3600c409f866b0d0623348d48d231a2a344c303837d2b0524060c9836d0a7a1b642538945269e1a1247ec57711f923ee0e881cf0a7a072c36c8685120123260b088c891770a9c0a0404b923a174448e813f03a214f42c08923229a13342d6907b009603fc45d89a308762f2245dc8bb123623ec29e853b123a1604491914d099a41ec008844d0b5a0e64a8e8d731222056c2318cb8923714f429d891d0b02248c8a684cd20f6004422685ad073222ec09f8a3512362444a8e4923923a22ec09f853d0db21a144a28d531982232451a847b03fa34a248fcc911912118c641491d83260db429d8319062e14d2488cd4b197e349c644815b08f64c62486d5570c06181c2258d1a917707440e781cb260e244468d88bb057222d465b8d1d115e243245dc91103a2073c0e588b51a3a245c88288ba922322d415a8911260e351448d91051191246e09f853d0a7628d451c8441146d24464888161056a245e09f853d122728d42548a36922344149838c89117631dc486c45b0455242e2ae8648921304fc64191171921241e54c8cf491c706cc29a48d98062016411280828f1f2a64688413f827e1e3c69188d9199e0a9447148ef803e08f23c7c13f0f1e2434682478f91de0a6414e8279027e0a440e881cf03961b641698d23199e4c1c2c28d1b116a347422d878f19ca241c84a478f827e0a4487e8c81260e346c484878f1a292426148858511da241e006907a8f1f0e0c3c748f192ce12c44b648ef827e238e65b819306da)))) (q (q (ReplayFast.packedGroup 6 0x22d46564101800a012c017853f1256503409f8cbd19760f241bc840702024fbc3c0878d21064d4c6208cb11966018c3664101800a23da032c39f0999000e001892b00ca040409fc02f0082064c1b680fd12361bb2080c04b0af60014017853f197a50341e48cbb28d60de420387810f1a420c9a98c41196258446594065800a012c03285730aee33149ac8cdc80cb012c017853f281a01941bc813e80cb14fc017940d1256012c032806321c223246698cd5067e101c3c0908318821b3466540658a7e00bca06810100ca04fe8708cd28203438466440659256438402588c919aa0cfc86d935280070014025802f027e073c36c853f19264c2c6528065192a43f4a068c9d220a0ab46508cad05a6326c1bc857721a6325c15f95ed0006120c33588be80cb32ac025803f0af6064c1b6800519264c2c6528339027e14ec1ef87e70f0e090c3ea8c99269e06c49968cad07fa4e3caba4005800a4cb449580651a024e74655406580ca0014495932d0f3d019601790fd056a001449583a300ca4ebc13f8d58800b0404025846500ca14fc017940d0c6606446a18d390792101c0028d53073e305a0c8c04b03220f7c1e48d40832322d4025810108ca18cc01e813f06821e2c38881911a7a4adc68c4191827e012c01e810108ca18cc1a0878b0e2214fc017940d03224adc68a800580960404232803d0c660d043c0879d21061e342418407000a0cba0c8c04b0202119401e863306821e04841878d116a14fc017940d1a66101c9a98c4119da584467e410180ca14fc017940d0c66012c01e8339027e04041038573221a1e043c6908304fa06449838d311a76101c9a985bf074e33ac00493df1116346c9d088f2832309f4025803d0c66081c886878100ca04046a18d4b03221e3a13ec20700ca0e8c495827d275e09fe1228cac84fb24ac9968207260e33ec1228ca4840f01941038d588323040c032853f005e503469c84070c6604fc3c6875b21064d4c0028cf3032209f2103d3071a9100162a6854b0009064615e90d28203012c1ef83c9066235649838d3a80cb012c0c8806507be0f2419881010a9d064602585770c6600f423d870d06890196032846b0203012c2bb8633007a11ec1a287870faa1e2c38887810eb604fc30488fd02061ee413f95570c6a13144074065809615dc319803d08f60d143c090830a7e00bca06853d0a760644103810103ca170403282c112564c0a160c53d0a76153c62086d5080e237a032c04b0aee18cc01e847b068a1e1c3ea87810eb60194194813f0c1223f408193ad2aae18d439686df04121fe2080c191009615dc319803d08f60d143c387d50f161c443c0875b027e064c080860911fa040c3dc827f0c6a07542dc4101840e012c2bb8633007a11ec1a287850fa61e1c3ea878121061e3429f802f281a04fc221932d0a9e16fc08085db232218d42fc866b0a9616dc1cf88c1080e00161d3800506b904061038191009615dc319803d08f60d1409f819306da0b040c681b302022342160c6a508861e0c3cc819306da14ec29b85d50a7e00bca06863300960ce4039932d07fa153c02080a3213a13640788928840f012c2bb8633007a11ec1a287870faa1e2c38887810f3a01940178073027e041430390b12aea561c40d832f2aae075435488088323091c1228359040e0c8c354819105810c8e02585770c6600f423d83450f0e1f54017813f074a18d2160c53f005e503402582c1265a153c40f93f319a50b060178ccb19ea0a9c87e420783c6012c2bb8633007a11ec1a287870faa1e2c38887810eb6019409f860911fa040c9d687b9058209fc31a81d50646081c0c78e3d0ac24b7c3bc4359848a012c2bb8633007a11ec1a287850fa61e1c3ea87810eb600bc09f8359094e0e7c21787310d520644385860911fa040c9d687fb2aad064602585770c6600f423d83450f161c443c0879d0f0e01940178073027e041430390b12b0e0cbcaab881b03222022385c245048e1c2a398c5db0a9a18d2385c02f0e162a649f98ccc8e1700bc67d8d0b22c633aa217c04b08f6091c017813f0bf216dc335842f074b4fcc1d24359809615dc319803d08f60d143c387d50f161c443c0875b0a7e00bca06813f0e16230440f835921a60af49fb854f265a110e4838cfa8663012c1f083df125632aa032c0650e6218cc025803d06620d0422190b708ca222c46288b519bd222e6a993071a890cc6017853f078e2d14454839f0b5a0cc444548c980960f7c66e48a98a7e55b2445c04b07c22382032c065005e222c9f9873119be0cc445a8cd8911701943c587110e62012c01e813f118a337c983868319ae336495b8cce80cb00bc9f9806486b333a49968ce080cb1cc403288c919ba22a439883a5009615dc3c08633065200bc29e853f11960e7c59b8b3b11160d6439648cb827e18cc0258731074a555c335853d2b6a3362032c02f00ca23b2464c73119a623169f9802e9183012c2bb87870faa1e2c3888633027e34cc3858d311532341c30488fd098a555a319c04b007a00bc09f853d0a7614fc1bb8379070a230497f8d33116a345469c857708f642dc47c878b0f0e341c38887d521fe34c40828607025a18cc33588f48e63012c017813f0a7a14fca3187350f121cc41bb8379070a4bfc69988c1116a42dc69c48c18a7e14f4017837725fe) (ReplayFast.packedGroup 6 0x328e58a8a1f05d22dc2650cd7f19420914ae24ca19c02090c7104c9f9fee519c78e4c9d801a46f2334c5910cd1326e04e85c30e112cde9ad937c93030bac171898095332cdc54c4c999ade35cc5864b5d93122d744bf40a98152505a481c903142d325e3279338992b263c03b8b4099270bf414485632779324633282d6927f02dc49f435388f60d4a647c5cf0ad932361d685ce991711ac2d94c89815208f21b3d3e506ce48aa643c69f0d3621c2642c6e50cf1320e2bb857b2aa63d2a5a9c30b0d362d4a322c57d0a7e1912640c2f5045531f64f38ede98f736ac1c38f9c8fcb01243f248e191c2073a63cc6d70d0931de2bd940a929325246e24b5baa56431a4a6c5932bfd09fe0e7827f16b51fc63f8838b070a374a183c94d0c2d06ae18384ed0355214e05e8852860b172c1824c7582222402630c6a12869315e1fe8403076214d262ad09d01460c3c11b4c53a8361cb2627c98105b625524e1c01713850c161828238988f152489f455783ba155a592cb25168624fc5534c45a90a57e4543449b893610440c94c37816e2b0261ac5d51841307e0018372982f206c10c453d858214f2605c6bd039d2fe6368830105a52f66033821e97af3c8c784829d1cdd2f2e83c81f9001e4cc20bdc0c302f527ae79089eb1d6924ee83c81f9001a24ea5e3c2c1043d2ede5db8f2d08f23cc25dbc47708f63d224ecc9d920a52ea623b87b897431ee423d916096bb3c2c8a087b905323a825adc69b0ad9198e4ff86630ad9234eb2188d329623d125aac1dd2c3522e645c85030a0e27925a9c69f0ad92d2621389d4967b24dc6bc815f1bc12cde8968d5b02be359a577c7b91ae6056ca8e4ae388ca11ec72e4ad98a922b3e1d2913e957f37c46fd84631be52a668968d629527176491a4a918a72574c1fe4a8395062a36546847708f23f7a546cfdb08f63ff2541d0971d5229ee23a8eb294e311ec23c901a93cf11c4239846d2045199633286610ad923c64f388f093af43bc4eb4a278b92073a4ebc43313ad27ae14c8fba93bf173489a88130339276623d84792041270e00f815492f34d6ca3f49519e2a3c7c23b8e6e929f081c0d18928929b0c0c0c9494b8c361a8a4a4c3871fb9251e15f95ec893701b424d49439b460e1c7c54941983e2b3a49fc173104124f684c8e429277154410f493782c2056c76c49359fee3ad42368ffa9267583c8c34931832620bc29e417b843e05ec4178192925b57f411e492b8352064a2a2c03300b20204a0586fb0a8a4b023c8c791087924a60aa8192924f15340674925821a00a2491c0f90325160e2c19644923f247c4918959024e254a491c123024a25c248fc965134604844bb4907a6520a240a589068d231a44360491d90b223da260c4c10165246e0558192922f061427d44f790b213da486c29f05463d12484c11102a9241e0bb82d50b2216ba482c66f26ad240e25784b3141d225e44b8e669203110c14548c19182108c46084371781232646489011c9e09047d149018486091c71248fb8c02535247bc5c9078923d6279953891e7260c2148b3691db00d415f905a89fb216427e48e190b2064246fc027039d235e0c283b3015d234eb2182a505323f32466cf0f052a39da465c299053e3ee2464ce051e6a091477d48c59e0638341228f4691832eb42138ba4917f090c78b48b7887253ea24dc49b23b922d605583c2915320e407f488b870e3d82439c873086e260cb13964a90e72cfc4c684232c4e2d52437c8570cf5218e8ac83fc90bf484c3ee8622906715eca35483184b646fa40dc06b00ce064a197c607065d202603080870fff017c19847fb8af64e923fcd26f1ee11fce14e93f68fcf010c13e47b98f721f9c76a84751d751f9e22e845f1d851ee6a9e8ede8f6f02a40c9479f8d1a1eda3ccd43d1822176461547838f061e3e3c7816102ba39ba3c7cd8302be35aa3c1d55b1b191d8e5a9850716b1000e00188728e63000c8f1472d8006217a386c00310c5165e00185968e17000c437450b8006142a199c00306651bde00195fa8ddb000ca5546dd8006594236cc00323311b5600192d68c93000c8f346338006426a30bc0030ec5185600187fe8c1b000c69545b9800655022b0c0032bed153e00193c68a9b000c9f545498006185229fc0030c1914f6001905e8a77000c8c644d98006582a235c00327b9114e001911c8887000c30b442f8006395a1d2c00324710db6001883286b3000c8d840b5800602d2135c00304d50cc600190a08647000c3f942c18006451215cc00310610ab600190a884ff000c865427d80064242103c003211d074e00190a6839f000c36e41938006074a0c8c0030c2a114a080d37f097a12cc5ad40659e1e0afc776404b862e07e2017c41923bd001632483130c85000e29f802f0096000ca068101000a2314669881f19aa4cb445b4005820214fc017940d00961b64002930b00ca353c6a48d3719ba115c24190fd057234843428d590cde1bda09fc549074d00160028cc4820300140018101048e3312080c003048e019409f8d4f0096000c1f08101048e00e42bd83470f021e34680930b0a7e00bca0688d32c2233c2080c19306da000c123934f020104fe29f802f281a012c1bc83851a650406032930b2ab2012a032c02f0a7a0192001c00500960ce4001810119264c2c9889309194e)) (q (ReplayFast.packedGroup 6 0x182c6c64f7d9efa0b6c9294f7d963e17545914bd3ad0631e413a86c102823df434284d904de196c5ca91371d3a4f246cf85d5066a12d45e94f7d84ea050463c96830d821a1426c826f0cb644dc08082e505b2367c52585d5149d2e565ca8a2f05be2c1a7abc6850cb6040446c8e049e4f04541464e57a866500a55ad69105ce395a209ca27078213c42098192955f20f420a4aa5954a2ad4557850717753c4621d898e95e7145c28a8af29d733d1478787f31ced22964528eb905320a947c44c7d98fa279a724c2750b6d32a620183fd09d223da5c1c4c314690f9665483e491e310cc47843e587ca40841f38e4893df516cab849939706264a4edc9ef084e10ec4ed4f0b8992481a443d46d110e1282782c42714653c0e93983fc9e031784ad2455f8ab645242af4efb824e04944fd4c63a1ea318a126c0bb04993bc620b96270bda4efa771c18509fd3b564b1843b25c13b460d6929283a301040e840d381a6583c5a24ecb834e064a764c0b31bfa02cc58182e314113b16a2384ce9d830a34a69854e93df27bc2148c5a9753129c4074ba185be2fea3dccba10f7211e45d44ebf845612cc5c54ebba8d2284275cd44b1e0d37f61758dfc9d432c1c1748a0e9d3b28ec2598bce95bf23d456f4e67aa26045608a81110325397e51383c29caf0b645264b21ad220b6c5904e53801614d26d2cc791b493946a69853e944f17145134b4bab8210dc5a54e4f9872309e21b8c0c8f7b53f43de4a7dab42309c2118a7c986320f4b1349cfa1de273c2148c309c9710cc218898c9c8356fca9b4bb39766109c5dc49a1a8a210ec21389a09c4b2c2c2138b109783107c5e04e239c0a4e6a709cbbf084e2f22707c4d9178d383620c8d6e92c725ac21389629c0b0b941154dfd85c228aa6f8c43b139612cc4b0499f977210ec4cf4d9b9b3646fa01bc03f006d375e42695309b97471449e47bd8f7a073a6e4d13f05e92fd617582df17e923e623d88f8906f197441b4daf8ab6154c2b188629b4f133c8639255248534c62ad85530b65298e53084a914c531be2618d308d671acc63748eda04a392c7608f751f82057c4764da5872e589a6cdd1c5213133b601c8cec806f00dc01d8df08947128c24e814d2311361e86d933a9aff46fc1fe4d79939210ec61c46b3884e1aca6bacae5085225ea6b7d44f2b1210eca274d61907a106a6adcb4b087626126accadb084e2b4a6a9d115058134b6008914e9013005c404492f870e24ba47cc29d11f1349e1cb8d2c94e311cc538486781be219a30dc61b1a4d353e0ec90f691431b9c45040cd87ea03326a6c3972c410bce15382fd0aaa154ca85823c83870bcc0e141bf83ae06fa3a6c4670e9920dea628836986735342148c33098a29b26a6c961098a27426a5d0c7042e52d249ec3c712793526821901d07c2397a6a2c3df07923faa63ec46918f930b661684291391279e6a289e71d7d351e01e92d3068123f68288fcb11fa3b626a2d01b203e11e475e4d379efe40dc81585c31f59115e22b8ea908b63f5a44dcd37113533366668f00991f09d40098c8e98fb11bc63e4d43a03a0f8c80d445788ae11c47574cdd99ba0ff26a0cb6310422ab269fc73f057534f616d8b189a7705cc90a48d98972236269cd2cf25da4e7a375c2d3298a20ba1a2c6eb0f020d125d4c4611752406269bc3dd07c63f72699c06f227234fa424d4c510910f4e1e98fe891373fec1ef8fda90bb168442e889a9a6312e45374c8f8bce323a5d0d161174245f43dc4391a45a0e4256fc3a50db10e461c885150a2e2b7a697c323001534b65d7926f2c41198e33181ce9a5701249574d298bd656da693c3010511349640d821c9a4716a42b64d21817a030c0144d1d879a372a68dc53f239d325e2628c969a331a540e74135826604d40144d15818e03fa689c6130bcd344667982d49a1f36641118d84870b3d846dc437f870a0dfc7e94d0b8452088c6cd44cb8cce132a684d2651ee23182683c2c1043534160d389228b2f165c60f4d0390b2114a680c923107e305a67ecb430a3a2a9a67dd251155933e60e380af105d33de7b882f499eb2a2c26748b5830a22d2474c6e311d124a605a892895d3145c28a8ab487df2ba41f7451399ea2aa42898aac99eb145ca7a4cf3907e5432678c53f0c8533be28e92fc97cb2cd45f28b7c99db00f46f4430b86160c7a675c53508052bce2818af2905720ac77841e983d2161440981f8998f15442ad92db03f533166638243198933a61f990e899cf25142274ce5840e52e2670c10d055204f2317c1f920f215443174cdf8aa215743214cdd878a13ac2014cd9870e333a66bc2a1239533561ef95f12219334e237958499a311bc9ff4ccf8af60894a184ccd9dda3ccc2e18f389997248c334c82d0cd1332606280288cd320bc3344cc781fa35f2662c0fd1b291e4626293388ddf4d4c20387908b87170c04e84070dde4d4a661cd870486369a5f2c20317c933061bc8cda997f53641c5837f1b0d32f62e5823899773f7471982451f1532e669a8944996f32841938229044e20946cf46658ada199422194ce8f2f37841148f42887b101c96a8797087932d66b18d831967091c6e24cb1848e3f72657c68103da237c31985cb277932b611b89c30c2d2cee50784b3167532ae17e82ad0575329e6d182451b8932966c682471acd) (q (ReplayFast.packedGroup 6 0x183e25e93728b0708cc78044c18bc2080c2ff8767058d12be837944d0f7511b601385ad004e12bc26091d308da09dc0f980950b561694115852504be17cc3088ca11e36116ca088e6e88db07cc26091d3012a12bc01385ab0b4a09bc11585250c1e39bc22d846d08e23c6c78f8f150d7e160a307c13b061e06b4a6f8ca08a4b19f480f44c1895e07ccb418c7902823c8c0e786570cb608ac22cc45908e63c6c8a18e6e895f07cc257968318f205046c180750982073c32d84b3097a2772260c1f3095e050463c968304de13640e791370cb63b9c25984bd1d7e080c5f844b58f1a0d7c77344af83e6474c3c781f323a6150440c8f1e804f009c26084b5004e1304ab184af0a4a29a47f4860f04ea3254800460f804e16da292c027098212bc72444c1804e149426080b3201a0bac8048a688a4b12bc0138525200a4032292c027184512d658385250b6d12be01384b525721afc8d14027804e183c25784371622149613a900a895f183c01384af0a4a09d48004525886e286a257c525095e009c3078bd31fd231e4b4182db00ee13646278275086e2c7a307c525028231e4b418027095e183c5c186b10fee09d480347f7886e28ea358c07b05be1ac413a84d908722662358cd8d1a1634c43cb82470486359c3bf8daa8c1f14940a08c792d0612bc25a81f30c1e24348d08e768c1f073c26c90188a4b40446974027895e035c32e80270d09035e5ca8fa305b20b94520402781ae12bc25a86210afa009c4468b07141e0b6c0ee8b172026168468986b910d1009e31080d7028212bc25a8501202a2d0c0138013145e2e5468981dd0d0e1ae44728bb081af12bc06b968318f21a1426c865b172a3e0c59d40d7974e3d5c013c4af096a2d0c009857d0cfa188428082d905ca29044af890703be168468986870da6183c35c802710b215b45358a5114ca289c37181790d621fdc8f6842901ae1cec52f44af895e15bc0fc88750a4a3704814968311f6282403b897f04ea322a292cf1d0ade3704ab581f30b2a1494b004875895e15bc0fc8875160e23ee2b781f91e3a23ec813968314c73fe492c84d9054a110c145810d1d6121d678e856f1b8255ac0f98595145e16cc03a864b84ea2672257c4af17a6192a257c64b10ea5a0c63c81411f5a07cc25789bf8cb6073a43ad0290c973d5c32589bf110221d24dfc64b137e1a1432d8a62937f192c0a081f31b0601d40a081f318f25a0c259868509b2196c5f389bf04de44dc8878b808c97192c13a80130cfa15f447d850b20352eae17e844e94d32eacb488a6905ce28ba750d0af20de127424f859d289912d675084b52572473a811d0231e3940be6e182251ed525362a08f1e8c97474c813867d0afa535415885b30b2a164c8178cbf08d640c43258a670baa29ac34a8a6128ee2362325c78f2066164c33e857d129a1b140a692710c961b74a325033897a12cc60e5031a062091c121822502d620447a750319b06177412388111ac540be8e98f57204d40ae32d8100a053474c8138bd323a62e0c0f98faca04f15f478e88fb055a408e7fb8247048638ec4088f92a03f0ae480dc53f2599241e2be91d329aa0ac42d98cbf14ce0ab42ca85d5263629ac34b8906a033196c7c144af895e130c51b4b43a3a609d480a8b43012a09bc13a91d30afa19f4a6a82b10b6632fc0e785950b261aec18294290f3232dc07c8923017e03146b08cf3105a3e0c4605015a032405468550199b1a089c77690158afa236a5a1cb43170532fe2be85b30b2a367a5c1c4b917052d0e8e981f304ea15f42d98593197d21a64348b429a2715f41568d132cad21a6343885910d22392750c4b5202a34be33e80131d421684697857d0c96183c2294ea18afa53541588ea10559404e32e857d29aa0ac42d981cf0b2a404a80ad0110969404e98d8301120d404633e82750afa53540e782b11d431aec32544b5896a3a847248c232019403e69a821921f6086c0a895fea01b15bc0fc916f2ad53eb61c58d829c93558c7fc8ff72ac615bc0fc8f1d048e38ec72494111d620a947d6500b887225fa804ce49200f10e44ac50059c92401a750c4b518463a848029691200e256421c8a2ea00f5a441738fe914d201e44b650059d423eb425a8ea118463fa464a8a0f200310e44aa4c9585d232527f4cde305420a8c6c685d11aed3a8625a8e4897573a845a044b5896a3fa46e08ff502823c742b78c792d061b047fb900104ea004c34284d90486091c4268f931c761734649945924b22eacb008faca00315bc6454fe99fd240045d3ca2f097a2e9a800c4c3095e220451b4fe9896a3eccb4186c1028207cc7918f1f1e421aac6124fc18b2616ca7d9cbd31eaf283c25e8b3897a7130c25c8a14896b12d45e9968302821b047ab8fad0f2e3ecc11496011e8a3d043558bb09f6736346858243048e36ac6b38fb184b64b740068c549f5b25fc21c8b069eaf5a0c36084b517a60504a778f5703e60b946c68f451e821aac4b7807914d53d5eb418c7909b23d5c7d1ca0f05b62c5a7abc439189d12d663c96831eae4f2c34284d90cb62e5425a84af146d12d625a82df17353e0e17282d9148212bc5244bd3ad062f4c3608c7904ea0504b418f8309b209bc5ca91371f161e5c685833500f636327c5c43716213e0e13a814118f25a0ca7784d904de44dc7be81f30c17) (ReplayFast.packedGroup 6 0x20f418d89f3108e474c34b8a1711a60a7c14a8f0f06221afc4668a0c8d2f34d4333926f218e2d6c994869704c6073a469c9f3143a285c09d8e7706221afc1498a0d1d462336868909f1431211e18d89f3108e049c50a4847919a211c76d85d11e89211e0a08846919b0a84469483d99461754313905123a63d0c14f8293119a3b62027c1490db61ac4174883d0636013c5598b6102761afc9e1404f85d20c6c5598121009e0ba4559812111a704ec76d404f852e211c83c81f90022013c2aa947d1d45211e150813b1ced20f61748ca30baa2d545b046db8d6205242b781f90b62408c23546b182921ad22c1c583143a0b74505458385d22c82236d64101650cc68638b5b28f905762ea8b628293052401385ab0b5a16940ae846d0db621fc41e867d06620ae44238e24866316b441e8a090b5a2c4458a85d5167a21fc2d283310b061ac2198c141160641a47e582bf1efe425489b944d04b6098400b826f0662113a41ed68316221ba450481dd107a0c6c55086c10a020c442a18b050f8205cc38e94db276920f65888a09162a175459e8b0d027614540d8904c8db711b40ae80270b4a16b42d58141029220f433e86db063604ec469883514360ae421388471425234e2d28783053e0a4c6bb8ea3126e07bc35882430016171c74946db804e05240ae846d107a16b40a086db1436287c2ea8f430876109c14f829312aa284c76c8fcb11fe440a36dc67d0b5616b42d2814111a6531429285838cfa53142d585ad0b4a050436996570c2621c42f985c7089e09dc07c85830db623fc41f8e571679234e7be8f43167a0a4c8348fca919b3f2c9a188ff175520f62d681412d0631e426c883d06360c4437b813b11a520f67be94ee88db057401385ad028205246e08f1d006211b4504814108da3c743b38b110dd219acb418c791ff213642bc8b0303ea051439987d5107a1a9418d8637295e2a8241ecb11162a17547fb446d9e3a11b43b3cf1d20463fdc1568247048638ec7c986398146130612f94f688db5a0c63c8a6282bb05243b3815d004e16942d685ab029220f423686390202510426088cd106a2382466c2db097a2c6a41ec15d004e16b42d58141029220f44668a1b020210ec218842712aa28443938a12919b16b40b088cd1efa2cf46c89069052636d2466c4c1020120f6b418c790d0a136432b865b2b162134466883d1435233616d84b3163905760a4815d0ecf282425e8b0c82bb233401385a50b5a16ac0a4815d106a286c3b3863911c320f40054767804e16b40a4815d143620d4466810108761d9c137895482bb233433e80270b4a16ac0a08149097a057418d889502762ab400582b90f0604842e388dd91ba3a3a0aec0270b5a0524a2088cd097a05245b185d51b8a057475a88190a823fea46ec2431d6923360a4846c907b10ec218842712aa284450983ad0bbd11b681586848293052401381410b5616b42d2883d0c1607ac46e9095226e513400b801900ce098c12d826f120211b433e82b911c21e5c22787b1066a0cc4466446d82920504013883d0c16237484a913704c609bc12d968308da0c6c990844e88db16b4470846d12b210ec51d446d8b5a11b2470c2e505be266421d8b9c91bb05240a08027107a182c0f585a50b5a16ac32e86850b0609dc10a826304b6098470782b90a7e321c3cb844f0f623634a088f271cee556c787829506691ec611487b0907b16942d681412ad63c7441e9095226e5134033825b1f26090471d8ecb10eb09bc990483d82825a2441e82630b0609da41ed0230559182e685860a8b07197413785828ecf16942d685ab259a2954292861122521b12357cdc70c1f3dbc79145df907a1bd20a4c0270b5a052401385ab0b4a177c33e86af0c1e20a443a8a3b0ece1abc0a48141004e16943078875066a367c257891290eb0b7c25e8b988c1f1abc2ef80270982244c01385df09821abc3074869844635b2358c5a50b561492357c5df0cfa009c2d285ab0282052416c82e50d5e20a452586b10c720ae441e842714891ac652581f3149e17546cf906f226e12bc1308f3504c6292447084831e791abe0a482e50bbe19f401385a50b561abc358863910a2002c26c85f32cae0c44a3e863d0fef052c0bb46b18d5e009c2d581410d621b4cb2b861310e217cc41e85c70fee2a7413b86af28ba20ec0bb8d9f196e176441f8a729077206c8de47f782821fdc2138a808fef17546cf91bd28ba206a358c0270b561abc2d285248c7b46f400c94a08bbf0524b418c790d0a136432d85df12260b7c2598b9a8bbf136432d82d905ca29242548e0488db0b6426c82e51496050452785d508da10ec4ad446d84de44dc6cf4149804e16b40a4846d004e177c41d8a3b0d6218f451a84a9146e196c2d287678572109c4238a328d6311b42ef83350292474c01385a51b3e244c26084ae8bbf05248e9846d004e12cc25e85df0c7218f418d88dd178a04ec32d84c10f06169443882b9095e171c6cf8243224d177e25e84b30292474c23680270b4a2f1426084af1792367c2ea8bcc8b0746f4a67881b0c265172260c5ab0bbe49bc69a90c716b642bc6a593290bde321c156414988da009cb418c790b5a1a1426c864f0cb63a743588a2b146e0524260876704de0c44510858314591306374833509822884137876788762562358c6850cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa433582cd009e1a9418e83130d8254c432b865b2286041c0248ef929722cdc37a81090941041e1488ca104ce44d46cf816b048e360c7918f0908b23c6478d8ee7005a0cc40f3832d0132041c02c8688859b0b341aa802720fa438400787271f3e20f2393c2cd0db612f4261833511f60d5416690e120fa2a6436d8245224e009c00788370b4a0d546ee82cd21c2160454c86db048a449c01382b5066a12cc2b1886311c10b36941835484cf096c18683052532537c13381cf059a0c1a1aac02706aa1f4c7cf830d0e4d1f4e1aa86db0f1e090c89382471532028c2608811055a009c1aa86db0f1e091c54c8243224e204463c87d3057606742b1927d141b0974505c4d913c7045414749bfa16a23321aac4bd098a013c01383551f3e50b44f189bf18d9278e2ea8d9f061a1fb448649bf863a0c4c4868913a6b608f2488c26f21f60e8247dcc3518490d5601382b7097a12cc261968318f20d544df8c1c86ab009c02783350b4a12f41aa81ad009224421aac04f004e0cd41aa890d0552169425e84c509860a4418b8911001a4b746cf838502d6554c1f688fa92234b2409c86372a0a367c63185d528d924366508907835a23fe0248b37027203e410348fb867e091c3c38f2325523c22470c30d0d0a44d432d8719187e17546214355ad060d54469c0512bb10d5601382a9066a595c085c5a500a215fc027802720fe234c47088cd062e14d41aa92c90272042c27f48e184b644da469c05119420c5c1fb8637119b15048178f1e91971b140848886908f37742c08910907b2a6436d8245224e20de186823c904f0d2c06280548fb3096c80747d38db61e0c3938243033a449a393c6db0f06091c1218a99277a449a389c0f919c91b6e59e924a8d6308a47974637a6b604e400c8837043d18c69598f710022007c00c86eb2129151e7ff846f1fb90cd618c8026866318dc2a38630809f3ecc027843b2881013e0278331143610c45084331897a2d1c2189440809f0cc419a8a1b009e1a5e2138a12866b0cc425e804f27350cc64aa84bd1311052644f9626809f1c9c0804027866a0cc40278275004e050435887130292182c173827112b246f48e88429146505263898141066a0cc402782750292009c36d956b0d2e25647fb8247048610a471d8f931466474436647138d620cd4198804f0292009c5048697028228242c186e704ea25542d185a90026180413886651a6a158c2198a171422194438987c30fd619c415082a3052e189c73b8f0f19460434a3e471383be570c214850114260eb438983f88d2f09d436d86011fee091c71d94110d2d1ac60a083350662013c13a8149004e02cc50e896d03e61b6c3058271237a4744236c42914fd0cd60278149066a1ac4138846d05ce37f469a882688db56d42368d350b051e1613890fa8d63052419883350166287416c8a4d009e09c465c45db84e2288a19ac3350662013c0a48027028212ec2ed92170d61176e25d86b506ee1f642a08a35078e17e40f98d831e3e03d43008e011e420fd41fb8f191e2a16fc9ed85730f0a1f4c2ed86a50c4e191479147d989761ac613a8964866b05240598331143a07cc027827512da009c0a08d8301ea150421484331c023c7c53f8a7507ee0e841b089448663013c13a80130292009c2d485a3066a5a4419882e91d9225fc2148433161651a48e885e904e219948de856307760eb420a873b071e07341fe82cf26fa56ec58691cf19ed0cc60278331066a052401382752d22263c0a0842916ae17a40598b212d2209d40098b61024a1ac4422831b039e04ec3308783239e0a8476d46b1994619145ef851529cd0cd61988141009e09d40a486db0c023fdc8118243048e073c7c98e3b0c9e504434b83351f6255aa19ac275066a25fc3c8843304e214045848c55237e01341fc46979d620a944658ff90886473a19aceb1016604945b04331809e052419896912b6a11b42c182711a690cc626286b1009e05040a48275016607cc6c184bd13c5013e0a081490d2e013c3ec8027107a3b240598a3b0dca212c423860b22d215f42bf8797066a175c18d8331146222144fa8a3903b214240ba88550f821c740cc811d08963202423cec91476209cadd8f04907b013c0a4883d02921a5c3ec80b3097628d23ecc141009e0524b4887d9107b15bc8b4956a8fb3052434b87cb898a02ca34bc04f02921a5c3e5969105ce2a6a3e5c697009e07cc0a4942d0db51a5e0a0804f0d2e0b9c0a4969103e61f2c305884b22d215f43cb8f45121a175414b8e77153e3c3c18893448f97052402786972d220b9c16c8a4d0f9609bc65c47cbad220b9c21d896c8d2f050434b47c588de2a2234bc04f03e61b6c34b87c50db612ec11547c5809e07cc36d869702921f2c3e2831b140a07cca838e6e8f8b1f143e5d609153d1b6e2b781f91e39074e07c81d28d2f013c0f986db0d2e1f1618d813a8d2f131434b46db82821e3a34bc04f03e61a5c36d878f20f207dc0fc800f15320c3c2a9823d224e091492546db897a013c0a485d12c1231b234bc4bd029204ec6368aed0baa3ad2027c1490d621b6ca53804f0d2e0c6c0598aa114122c348bb817306222c1234bca09294e328c059869715420774059830f160a1a3472a8b0c8d2f17540ee86e70a3a1f2c47487c50d961f62027c1490db6160c358804f143a) (ReplayFast.packedGroup 6 0x9dc165826106b2073c4a2911309e63a82036d1690afe16041338cdb064e0584114878f0cde1f1201cc03921c20004027802700fe15f431f863b0216367c18b830d00da0b346988c250b661a8c2ea859328da1b14272886e859b02542d288590a6a21ba036c095004e18ec18b863f0afa4384156889f0be65354aa5827701f221bc94685390a6a0e8406280bf00da061421784fe80db000c1b4806d09ce221a085c67d0556165418b809f299e061c137946d021612cc25e843b13b9042e11584a90fa5027e84a8875226d01fe870968318f2241c15d8317061a136403f861501f2027c00880ca81d3438415d8c792d060c5c707806700d64c8449182ff00ff110c5054039807237741ad8026800f001c6a3403980fe07b40748001009e009c1338d9f07760b3401c82b70c7e18ec3c18689102621c42c98c251e4a042a01cc04f000203a403f802704ce367c1dd82cd0cd65a0c63c8459056234c48c5943900720bf45054459809e0004074807f004e0b340f6866b06ee169401c82a913be0ff2166c1ed004e0b341a8c63b06a20ab423585c710250d462bf81ed0b96486443890b8859b009cb418c79059a0bf489a8267062e21bc18c84d9088614d439f928709fd0b3663c857f004e099c15d805121020144013838f062e21bc16683f1082901fe074802700fe0d441adc2b320fa0ad4008802706321a1432b865b28da44fc8e68c8118c6175436d435181d201fc000804f004e32dc04a859506b60aac33e863f10260d440e78a27062e1a74a5d435b99b60c9c114816108b21e3a03fc001009e009c6ee857f064e32dc0b080950b2a16cc1bb838f06960c5c464835528da18dc02d84270876416403f86fb0f1a0d6c2548a7902922592074c4c7004e03a415a82a705663774000870d0d0a196c45985d728d91c3636d88ed277208aa263c02701d2128615a9683054e1282074c04f004e03a463c858f0afa0aac31d835103da171c2b643518b1e1b5c65b8263069b533c89b40e98002013c013834d06a234c426381ed01d218fc65f88130e1a1e641dd85931e4903a6013804f00020d341a884c71a620ac4b4182670f660aa417e948d00aa08f400f80e914151ece02780011b3e0eec3358027287200e2263ccdb064e0e240b08229281229721a8c027009e00041a683770b4a0d440f684c7055a172c40944c783da19ac01c82a913be099c6cf83bb0f06381c53985d5063229da01cc29104ce367c1dd84c71aba36146c98d8100723342263c2271ec23b946698ef28777088c11482471abd0d462d585a50cd60c9c65b8161045202541dd82ab06a10eee1938cdb06ee0a443c7846f27d255f43c386030f6615b43fc84c70552120402a83a120de01bc8c38281077600a23fcc78f19b655f4304887d0ff11e3e708887b1e0d0d461d0940920de29cc68f90c72a1a37c21a6c57f0f1e34c42d990c1069a0d442ca82bb001e4bac65b478f871e23346cd841504ce0b0c8d5816102be21a43c748cd864e058416196271197471413b486f8a8220f641e8d8f0446367241ec229044e3bba41bc03300fd1fe67088e032b0a37fa3e9c96708762a3a166d2c9119604e20b4ce1706be38d2083c46f08e23ada000c0011bba009c166810721c20ad419a831702d11d3653985d514ed05a61158ff315222a0a06acfbb1f0a09147174001820e009c00080d502d21c9e7cf8713861a4ef2359c57d0b6105a605184c1102232ac15693bd24fa0aec2b18a0c81ab009c06a884b02d2079e18c92c482d303540f381688a8f098c488827682d30b3419a942d045612ec2a385d5153d03560f3804f012a177408382cd004e1acc6cf838507121c4c2be863b0e4e227c2c785f301aa09dc078822b1a8a11c40b480591cfd1c9e1569031045611c4737471385765a0c63c830d1902136494346b383ce013c04a8107059a009c2ca86b30afa18fc15583170e262164156965704c656da389c22b0a6a280449a895104863e52359c1e700020b34013968318f20c5c3598e0f00de01ac3dd88d904551ace2d58c792d06009c08382bb0b2a0b343598713296a473411547138b9e0eb41d883a12a3e34ca359c91101a1079e000804f0afe079c8b489be83cf00042bf804f012a009c35988cd251a06cc1fb81e70a711ace000857f009e025408382cd004e16542d9838f06aa12bc359867d0c7e4a3431884f7062e28041158eb308b63fba359c2bb2d0631e42e7844310e112be18b93ec83cf31e4b41831d1bae4fb42e74001820e0b340278027052232841338d9f02d6091c6c18e6f1dce01640f383850ae611c41f6838919fe00020f3c04f02d6091c6c18095020e416416680270afe079c2db8f9f109634348c58d610d6603d4161915d2a1a258a0f3c4af0c7e18ec0f388710d13171c2e582ac895f19ac73782910576067479185710e9a3c6c3fc92868943595c8c0445988de08aa1aacf0b095d041e4838027056e4a0c08382cd009e32841338d9f02d6091c6c18f231dce15c402c8355125e0e121aacd571f3e15fc6868051128a2334437831383624d6a083c10706260cb60d680490e264272189d2831219042e2ea8a66820f4a0c0838027056e5a0c154866b059a013c1488ca104ce367c0b5931b048e360c7918f09005a18240f383770216566c1c241e79f5a299c2ea8a6a820f009c15b8c792d06)) (q (ReplayFast.packedGroup 6 0x401385ad0b4e21743008335030e377422786890b96589426c8cab05764e2430a433584ce113c8c082b52d0613620c3c27f004e09d4009885d0b4e16842d681a900020a4419a907d2506003422a8187011a0dcc32d82b50d09061e6a485ad030e1b6c35182270f66283a0c3c275002621742b185a70b4216b44318a5d030e2a6222acdc11fb20e1c22a43359a92158c13a8335089e182c4318b35085f10e44c241a984fe009c2d0863704fe16b42d3936321c209fc0138275002621742d385a10b5a000414884890c1610bc04694370fe2090c63d85630d12456434281a90f93196c1b9442f84fe009c13a90e10b5a00041488a0f130610bc4838783167a10cc12192b11f3910be870827500262174344842e8f6744b449b815b048a3a4a386c2e3163118de13a8271062e4c8410e427f84fe41f400680d5000209fc6ee90e11a92160413a80270c6e16d42c9846b011a09c466386db13720c3418c83fd080613a488a4637800209fc6ee90e11a924a0c013837708aa18dc35186db044e016415a82a70e1a1ecc3e2d01d167a23f23d9c2451f3a03d4abb470d9c8e2a646fa8e6108f649a236dcde11ace09146d546a39ea63dfc1228e1c8c6f09fc01385f384e20c349424455a0fa00ac00790e1052237047b48e3b1fee3f647588059048a44342b9892f1f261e1c15a82a724321f547fc8fb908a61f2423d8c9724e909fe000802704fe099c227827f08aa009a2ebd2b1203a090c7ce445584ea09c418b9321237909fe013800104fe11542eb43359fb2436419a45d784e257f41df844e898f03b413644899bb20cd222ac27f2bb6009c000827f052209d418b80d1078e0cd430580b10c020c3418c8455011a2c9222ad2b92642164c1b992f50b6a49bcb07857d23de042a19acdc11e3a55ac7ec8387256109fe0008027052209fc3058275066a34341c18001089e09d40138271062e0c345428237097e003c00f813915321e0c1238b3c87070c5c099c04d06ee004c14893ed2642427406883c7199a34dc09982430aea3a4c7a98dab02b61bf20d4c00d2642501c1fc81a900050cd61d085a30b520004013829104fe182c13a8271066a12242278455061a158c431838289130c5c2d1860104ea4c8426383752c1e47bc15d830d063209e467b8aad142a2cac2448b62898f09d418b932101a21804009926f061a04cc24bc35b0886042a19ac60106690e0e542898684ff370478e8f692ad600c42b783771fee091caaa8e3b0e5e1cd43c68789221a3f6468690551fc64d4c7f3418784ea09c418b91bf07fa44c2011c2df17d900061c1907d001a000401180d584e246f2011c187128a0004300838320fa00ac008800f250643842c08ddd030e09d4013848124de131c01186b51846168c1d0836104fe0bd424b8e3f01aa4b8c65489fe892f0bd45fa8c8084ff180413a80130db2125c68140d598460ddc71f8cbb1866041c1a082a708060ff43c080d51eaa1e7493c8e391fe209147c840238c0241f4007928321c216046ee82750026008c2da83a106c224f413f856d0b96218c22992e3092e473213fc2750026158c32f827f0479131e1c182b5004d12fe4aa84291425008e83e800f21c237742d1859308d6331c8e280231b9632a425f4459861a08da1c1c001030e18041c183358afa0cd4678443d814a23da1ddc8f10f250e0e1c180010c02061c013894506b6110c1dd442f862e09c447f842e877709c469a8317077510be0ce927c87cf0f9c6be8d931b16251c6c043e78446090c6ca43838002061c01386b5128a0e0c3ec926f062e09c418684550c2e08dc2b1814d12f10e0e65b8271201d0d6e48382ba8267012447f8133018200a20b5c16b1b3e091c1f38d831e323c5c07a843c830f009c1ad82b5030d0b366378a5c830f000413a8013004e0d6c320863f059a19f442e81870b5a4d8c2d082750026114c5138859062e0dfe29a83f901a1061e2d085ad0d120c9c0b0838b141e298465b88d9030e079a1adc0010d0a16b432b865b06b6377483e9283002244fc17a8c8109860e0a1adc0010b5a1a1432d835b0cae31e4b4184d90b42009c18b837f077723fc186810a86ff09c40f3830d07750b360008027059a0ad46ee86850b5a168483e92830cae196c006801106e644fc17a837f07050b36000802704ea004c42e82cd0cfa19042d684591eae168431d85e70c7e0aac2178271299d1166344838b0bb910be33e85a104ea004c0e7868910b232842178d9f2062238c4a6442f843e513410d826106d33b2c99042cd800216b4342865b06b6195c63c968309b2009c18c8c2506d20b3418b830d04e2042c1ddccad196d0da62d6835b0b4e16841b4890d1b3e45642ec88b3120e58941fe4369978e003431b81a310350d6e59d84c312050b3626c85a103cf09c410d41118baa464203fc0170316206a036c21f009f0034b0f403983d60aa40248207218e24cc0144001804e00e4000884b03cd0006000804f21c200e44258027061a0c5c03f806d02170aec69f828f0022007c0888923019501fe0278027062e23fa027c0390b6e211c013804f00723e7c000830d062e01fc4258cb70576462c08a806d051d01fe9418913196d01b693789448003009c0278001007201b401385b722d215fc2a38317004e45a42c0890705763e7c3bf857f0b6e0c641868911013e) (q (ReplayFast.packedGroup 6 0x1e3405c8168855716a413a8013055614e462b866280cb00041c9860106ee09d4009837f108a0c6418d84530c9e133c68d813b091a0194360951d142a2d84280879086ff09c400083930b52168c300837707ae09d400984cf19e249bc0328489121a0dfc42b856d0a9258b4a8e84af13110dfe6508cf104ea0dfc20a83ad0ab2034444d8317061e12821bfc563121a328400084cf04ea0dfc187831703660a2444d84a107f2289c246951d16ba12be2148b50894330ec0d4437f8ac602c40008275264212fc1bf8a270ab212542468aef0dda05bc6a0437f84ea004c647885906fd12268df8489082a0ff44c34065890209c413a85f91b3e0e14032955307be12242ee82810fb6090c3c084b51e2d12268df810b24fa315420a849506060034376445598263f721edcf171dee3b9c2e18f1887af129c0004383a5c612f425d8a7486e73f6c1eb8fd486b7371c1528d7086ab14fc96243518b063b22176c9b917ca365a155c5a30b5209d4009884510b214d2145cd452a663f72140cef71e9e08946d1407f803201fa110c2f1044207d205cc281017602e44bb428195aa02dc4e4423594ea08361708a42830f0b04692416b822a0a2a0a4c6bf0a7104ce1c783fc82170c140e740d39dfe38241228f3c813f08d4136408f860a020e0e7846b0bed019665b91bf02d500e656f8192805f106c07591bc804f041c75484731fbd00060328ddd005e061c00080270afe034c0f582670b2a020c22785b3011e12bc1c7863f0cfa4a3415582b706aa0c5c31884f7013e533c137810b00720a02085c78314023d02069c0650afe377401781870002009c069844f02165a0c645802f004e00040328ddd01a6113c085968303da08340c385a5071e04cca86814917b605dc0388b45062e0c641a582ed25920d441f884fb26550d46a2983fe85db07b415d89df033a4a1c1ff92470a6904ce13b91c51add042e0f6835081d311ac2b640d3805e034c63c968300ca37740138317061a1a1426c865701d1034e00080651bba0834026857f005e061c01382910c7e4a343b382b720aa4d8c83f8377071e0c5c1e381332bc203c408580d31a6d042e0f6810a841b182cab5410b8afe18ec344887126c503a647f810a80cb009c0328267005e000407484a1089d03a6013806504ce16540f5802f030e023c31f86410cfa204c2d98a27062e151c2e7869d12220dfa047c90701d1020e86290e1011d0196017866b030e0004013837300ca41f49418581056a0a9c01596832636020c1bb8c8a81071f1410682ed1b9e35dc6f18db3010623e2176c2ed1ee63af4aca8fbe85db0a442b980830fb61e2c3b782f105da056c74282bf1d4508361ad82271b9e35dc6f1820d1b650d6e7b98e851f023d6c106c57308f64a02032c0270002061c017866b06e60194305820d0fe23294a1b8247070e391a106c29107b501960138001030e00bc335837321c201941bb8d31070608346f082431b5620449b693bd04be0ab417e835a841b009c0c3802f000219ac1b990e100ca0e0c1bb8d310c160a4401887f1048655541c38f9d0e5e3dcc9b693bd0e72016412882fd041a0afc7df40658c160a440328d8d1bc2373c04192b080cb0a440328f2b203a3dcc2ba824300b2557c7ce92a301e2028c9be8ebc80cb182c14880650af64ac41e380831efe558437e80f1126e06b40684083878e0c6472b40659e860f7c77680590ae600cc30587db2a021e043c580f10e721c0c13b808304a21e0c10682a900c90e0e870943686e70a446e08ff71fb215cc1c18373193e52f494187db1d621e1c15a82a70faa3fe47dc847b24e90dce7b48dc121c255ac1b98f1c870715bc1bb837d0b66164c7f14373a562557c1e383e901e250547fa42819c1a09da069c5d509121e0c50f402f830e16dc4238187005e15fc8b48d0d1aae212c7cf800101a6113c8c58d61193e182c07f8d6e81a7061c017857f298645a42db8d0d06ee3e7c0008027052201341b9860b070603c4b138ce908aa0a0424483171a6e0f1c069445581f2061c0008f331e722d142038d15142623fc3c1438380020e0c013402f830e16dc1bb8001004e0a44017844f04ce115430583db87b603c426384f31bc23dfc80e857b2ac113ce12385751ace558470e44c79b1a3cac7a18e0b1dda15cc1f6943087b7113c148827704a20c5c186913507b6131c958901d048e391a263c3db1b1a3cac7058eed0a8a02dc21d8ab088ab3c74a5e8fd92ad64ac2017c1870b6e0ddc7cf8001004e0a441b9802f01e20a0422a8911091237847bf833b203912261218f532abe36aa22ac0f10b6e0ddc6c68f2b1e860f7c22a860b2aa23bb222ac9110b6d0a06137936c805f009c000818706e616dc1bb8291005e1c9c18b80d1078e175c01cc7b10f2d00be0c3802700020dcc2db8377052236347958f430ae600bc18b80d1078e1f6c3c0875b030e09dc2db8001004e0e842c985b10afa00e43058d6f041f17d4263403987420c5c990830d04ee41bc1308547057a00e475c878305020b241658359190215340e784f3031500be13b82511f3e421c8c5860b1dda363402c80a31e5600cc2db83770742392c6ad8d6f221a164c01787810b620fd439c857d1e82083c7a2854b0ce50dce7cf8713011d0cd659a827f8866260a0d4ca11169e2d1c9028b26830f06a413f82750026) (ReplayFast.packedGroup 6 0x35ca43ac38d2c79155e17485568d3b129c63e423fab7e1a72075c0eb23b505f6060817c81cb173411f409f81ca027a134c5c704d121be0f7892490d7004c13a892090c7004c13a893890bb1b7ca8d420b853a082a1b3c55506cd06fe19281be908f07ac68047f983d624c23f8c3872aed1fa657992fa8a6f130429b47c9a72610ec5a443318faa0cc2338c6710aaa450a397c7c915ee141c578436586ca1cba09bc2eb026d08d611a89f2815f071c0e680ae8c6335d421d86311ae91f666fb8e6508ce39623e9c4c1039d1f2e25a905c8f9314742848c708f8b0424252416982d243ec67a47b7a0ca3f7a127c24f05a514de29b81ce84d309a4a5147b38f9628d2330c55d0cc2533a3d8d5e3099d170e2e18dd08f2f371c6dc84631b7d1c9e08a828688db0774236436386c617c420a45f38e4e17cc5d6461b839222d420b453d8c3653e429e4673883243ec3394783a8ba06d231dd3cd0c751dbe76b904f08ce4102338d305030219c23b3c09511191d4e0d180b48e8b0044a304039891e123401c46198c321272397c0e708351c9e21b8439135113de0c284f68e2752cc67d407d806201f2386c07f04391bb64b8843b15811b6e5748cfa8d8f2dc428e8ab28c7718ec21890608ceb1b9c33a46a3834a013a34ece4108623062339c417082a03acac04671a2864c142ae84fc8cdb275c4e746599856109c60d464f930610ec59f4641887210dc4c642c18582073a073c0e710d518ee9e69063182118de08a86148c63109c4ba45f3887626720d2c1a503250b0616085f6815f02bc41645d79aa6087222ec5d708ba17ca305c549228517ce7948f308baf3d2479d8f2c8b87377c6e6845f1ba916ee5308b3900ea26f227cc18109f1160e7988dd5044a3dda2b0c1172af1117623a845d1e7d15668e2906f041d0c26184899e8a9710ec25484bd12cd0c2621894ea847f02b4184823e8a8f054c3338039248515162e490e88a6f172c18488ef0c2913de42c84fe89e72afc5718e451c99131e3738670897f029c3db44b58022503a257cb4d0e1a2842250cb930466301a0b3c7530eae1c5c0e2816702de465a24bc48d0db912261a88ca087cf35fc65042ed8cb21f22025d0e300950ae689f951c82531b8ca918408817309d400988df0a9d00ae01580010b5a0cbc176802b0c0209d400980010d02237c0e78271197a16b405c814101ae0f4c15c802b0c0209d400980010d02237c05c86f70b5a0bb406b8141039e09c465e85a70b42216434194110366069c09492bf099a1b6424087b904560f9c5ae807719310f9e6cf8e0500f60f9a15cc02b0c0209d400980010d02237c05c85a70b420ae418f40b985da00ac30082750026000434081cf0b4e168442c82b90d060c5c05c848920fa4a0c0088ceb0a6e0f9436c87b9168e2fac16f822a8917077c20444898056000405c83170c0209d4009868111be073c1388cbd0b4e168442c82b90b5a122c29b83e5196e0f4c59a42ed805600042d682ed065f49bc26642ed8056180413a801300021a0446f81cf04e232f41768141194200ac30082750026000434088df05da050413885a70b42073c42c82b90d0616b4657831f282206cc0d3889b02524afc26686d92a3a0cbc5a341298d02073c2d685a70b4209d400980c901820fe448e8a2710861524266882d025258b2176c271005609d430080010d02073c2d68317017238fc1828cbb09120bb44a48943048a0e1c6b1448984ea169c00985a10c021224000448b8b4e09d400985a109131a040e78859057233aa05cc3170c021a0413a801311be1a0c87080b88823003c83e43ef951a3aa453d8eb687d335fc22743d399b60e1c19343d19a860f741ef904c805700ac26a800086e722dc479432f890209d46cf8385050215cc2ee824311161f6c77387810f1a1e741af8f170b26124c24585bb0a9a3c6c791937d065e39ba155cb4f1552203c593424f839a33e211acab305c62a8a0d4d4691d7628c41738a7482d349bc2674129800615340c986ed019e10441fc404b80960dcc1f483d280973f747fd83d11fd500ae00083930b52168c30083d704ea004c015816903e243840fc9399099e49bc138804b06320c3415584030252459420a81c9039a0e8c2b0885b07de1222094c275130e0f5c13a81a905d604a4280920f07ca312a094c2eb04ea128413a81dd08121f043a28497049e04a20d4c1a9046a0f949c885010cda11b4ae187c1095e281cb278a5a895f1f8c3a285d9049e49b44fc4489891212bc25a81dd2b862acc6a78b70896b287c6a789f2891312d417582df158e2fec2448d4e896b12d4170912f14b22814514921f152d12d652789f712b62f8c05b8820895f1efc25787b516d62eec59944af8f7e1f043da871d154a2f0c59695ef1315128662e842913e1125e573842912f912263e0871d0f7e1ed48fb8c0921ca57bc4f4446d83be07644a9437f8fd219c211ac46d12d906a64b0842914d905a601580010b52180413a84cf24de09c41a8831706320c340b48cf10a7202e41f28235168e53040d44235846a32dc1758a8502510d461a88ab51d9105a62d48601062e0c641868cf101720aac20140b991fe125a032cb2d104100ae00084cf0902019483e802b21c238fc94185a903f20e4c300837704ea012c9cc83190be60aac54184030d8e32ec2bb83430f02)))) (q (q (ReplayFast.packedGroup 6 0x394435f88b30d8a2a4418b92cc811f19f4344808e868304040f6c113004a21e413a8e5103da0ab40cf868910e2507cb24419f827203f40cf41ed827203f413a95bd0b8e067e9f9844e820319f409c8113004a21e407d80fd0836544444f84a321fa46fc459844e804b04e4089927301f603f41f28e431a92067c2be826f175e07b433e84a30682106c778858f0bda02d48df8024816b531416886130ad9009607d80b50bda163c93980fd12521b54012881321fa04021a0c67d04ea0ef4041ca27010507b62be82751096355c2d894c31ac216441de81ce833f09bc939813901fa35241f2811303da32e40cf835083db03f493983e50272044c63c962704ea2d1416182e511f6067e18b83190a7104e6089927301fa09d40cf839f0b6e41aca0f8d310d061a049f9830b03da04e4a0483e51c864e448fc83c1277e4f9c0e791c506da56e44be89d707c20f7c2798e1f0446335a0f6c39f03d90c2e90c87d283db4fcc13a8d31283e03f4137823b194104e613a839f1a62044c09c927327e6507c07e826f047609d44eb8a5d16fa1e646088b35182a178437082e50bfe2e8c18b87d7061a2b343b8925b17f904e613a839f0b6e1a04341941f022649cc07d80fd0272471420d951127760c64ad88e5f09c6133492189de8273044c1cf8275047d044e0898275073e16dca0f81ed24e603f4654863304de2432089d27301fa0ff40f6830b265603f49f9811319ce4fcc0f6830b093e122440c834104ea16ac2d28139076a213472985ab093904e60f6830b0912021c24f8089265604e493980fb01fa4f541e288f700520ab430683a5022a0bd4869855f07d20f9c3fd86f0822707b4185848910320d0408983b2893f159c01083c4822716ac3dd86c50226462432d8275093b14d43f38c0a891309d433d43b383da0c2c13a884b1f3e0f1400f845103da0c2c13a8f9f1aae481c9958819068203f424e88570b0214d418c84888617206418588330766138c362849f10fe1272419d27301fa0ff2185d27301fa0ff49f98833103214a41a0813903da03ec13a83b3076213ac05a819304de46fcade81cf110621fc26c890905760c2a43fc2750b6e212c6ab887e91070ab41aa487f811219a2419c81924e603f427483fc903349cc07e8402868349cc07e84030a5e09bc5d793f301fa0c3c0f6927304ea0c5c1a08937103249bc4408488903309bc07e813924e60c3c1a08baf27e6113c0808ca08ff709d471147e798f2530a1a0d13507f904e61a0804301f6081c18b81388de30f1c1fe891d237e0dec4648cdb067e1e043c3879d0faa1bc411782230fce4e9c7bd82471c351f9e70a8f5d048a3d32378c78f120a034a33dd41f1a620f121a0d27301f603f43f381b108050cbe40c840283db49cc07d80fd04ea10148e2841b2a2254bc9f18baf0dae163c2f6832f06ee0e7c0448087109227a42be94c3068207b43f392712c62253a1a0c621102654c404a8835113a229ca13889483db1b5c424884120f60d0401481ed012a20d4441887f05b6100c4ea84a32b150d0636b83c7004a0e9433d8341237e0fa4080c10119b61bc40af847104551bc624186f11cf6091473546f18446091c74444839bd637e41218de888af00dc676434188ae27c43788483068200d401e8e3289073b9c7b18f6709063d62378ce9b1cde3abc7558ea9274e1bc4419434186823c547e98fd71f6a120e241829917890d061a087810f1a1e7499d8fb71fc23c5c3fd84b324f127c671d8fd91d623da47f180351b0e0d024f4d1c5175e03ec20d86d7011221240438841073e163c13a8da51aae56a433d8029040e0aec4a2835125490cbe07d841b04ea53542be85b70dae47145d78685065e27a402180fb083609d4a6a857d2b620ac44f882bb061a47ca4f8c0fb083609d407e92732b6254448e289dfa37e277a4f4c0fd24e603ec20d840304ea53542be95b1056247149f1809100c202d435193711a7e13044efcca101ae275e66088c893ab3c7471d82411f250f2e18689e286430c8406c83ca939f024c00049bf853a4fe24cfc25b04ce43324ced06f182e071c3dd498b818e23fa4bece43237e336a4bcc2750862299a4bac43715b5258e21684371771254605191de8fa30c143e881ce929b405ca1f474d84ea2a4c13a874c928f1aacaba4943891e2b3a49ec88511ee1b0249cc6831096473a49bce51259924d642886c09267107c628445788ae3fb21e6c5c3045211721e1c3cd169502ae05583c32a7121ee43d89ee92633dc415d4925aa3a3a0c11189ee9243511c863480d901a115248ecc832201244e1cc95da92233e5478f82431ff522d69f688b4921b540ca6a490b8d0616da1e1c4f50785240e2a8890a894b215c25248fd95a210c45664837a4f60232379c03324ce20da1bdc8c9089e0dec66d42398472156c249426da19209b410795088aef15dc37948978482090c44b48fb976610c45e048f99f162c1a1e6c42d2b81046e1e68c4081cf073408d80e691e7090c71641c1838203da478c3df1ad123be68e8dd291db0d8455748e3976e39c2470c68d11d110ae5e4842b177d23664ed86250f91198e37586d11dc5186642b86190cc5233625889ca815f02bc3dd48b78bd6560245ac38d082d223632e824e8d5b1b7c35647c5883e10cc4ea439b827a0e6c3e24887885212c4617487b8452) (ReplayFast.packedGroup 6 0x2147cd80311dfa09d42ca858111b616c41bb866b25063a440668291056a0a9c7d494011f0d033601881411df902160188ddd1df900c60428f9b004a36a4018839906763e92018c0311ea202147cd827506d502160188f5104ea0ce42bd80851c4e058498e878b0e6e00946d486731f1e08a49cb80cd168a3a441978fa882c30e1c1b44085842236a41c3857b00623d4407880f91f1e19cc114808502c2056c7d28e91040e0bbc3ca805700b644e47d042ef85224372042c38704ea03c450d80850842284a108c03126d23d42018c025006101f62be92ac806336a4018805901e2089410084f301021bec39c82751f1e01f47d4857d05de16c42c48211057a0d44148955d1f4d0bbe100807d1f5215f47c7803100b203c411284f301021bfc3b582750cd61a0c7d28161106a286c1778f87084e184c2ef8a1289e709d41bb838707160e047cd8fa51f4215fc2c985af0d0601f47d44369804a36a219dc07307ad07d62db916f005501f67c7822901e2033439a87011ea2016403e81611f4a0a8495d8e9123520cec7cd40cd8af200c4150822903e9017602e80cd01e21ae47e183690aa23f121b4c56f1e2613cc6db803106d23d7c11280cd01e2016402e86b91f8646a47e6838b01021bec3c6857f0c7e4d4c1af88cf1f8e12047e4810f228641542b588a8819b03343088fc48d7315bc78983691ebe13cc6db85971c620e1c2bd8059044a017419d940b05220f1c1ee92d11f9d18fe2798db700ba0da47af856f1e2601240288e311f86165e1f080f519b103361b48f5f09e636dc02c856f1e2608940188381019a3f0c2bf863f01021bec3c693531f8e41542cb463f80ba03347e191a91f9a15fc2798db7070215bc789803106d23d7c07a8e311f7a489437d878d26a641547e340cd89e636dc1c083691ebe15bc789822500ba033431f8cce8c230da47af84f31b6e01642b78f13044a01743088fc30af60e1c066940b0c7f4ac407a8291268e38c22a8c57f071e5892279c4f306d23d7c2b78f130aa2088c7de455180ba0094066856f1e2615449f787810e721e3402183691ebe1a247e2935325ee3f1c12891bf0c7e3e22344c025072e57222a8c04306ee0de42a840cd87ba0f241f08fcf1f8e0334718405d80ba1a246db86b91f8618461c7857f0c224d8c71846d5872e024a35cc3691ebe01642b78f131d4e15ec1c392a31f791a2602e856f1e2600941cb95c90082165e2cb8e308cf7101497a405d9d4e3f447de856f1e2615d41b48f5f1f8a017401d8223272e1cd43c4867b1b6e49cc7e18379221919ee1c092a28c7f090c7e8436986d2096c7c48fd10ade090c789461b83a61f2a1b4c56f1e2618447188fd1237a01ac2ca821b1a3e0da47cf877f04863e221b4c6111c6246f4033806b04ea0da2308c56f1e26165e1238fd08adf05042b78ddd1f8515be2c0856f21c238c49f98db71fa23ef42b9859726ba3a9a2cbc15b125d15be9f98db721c238c47e880591ebe09141338f888acf0094851455f80b21fc2003c0070de51546ae48fc489e749cc7e144df804a024a24fc041283614ea24ec57d0d0603a496244919cbe007c36c4489a4de43ec545440f8d7218fc1fdc46b0b6103a635c853f01d10fa66b989ef044a3a0a1f3c43913910efe13a916f077b024c01543b59f1a22fc7f243b380ee2612146c783257e0a321cac4910b2d0dae2bf88da86834ef405481b485b3250c0c9418b861a062a0f6c0fd0e5906be0a384de833f05d48b84139a70e0002089c1af19c9041e13a809282031b9c99940fb87560fec8fd836306922162048c6e9285d023e0d788fe810f0a1c144801f25e5009601283971a9a09d42db865b283e49cc07e808f010e0f9472191f9081e073a043c0fb011e0094043906f072e50346a6836b0122010c13a95990afa01142db865b0562164c939826f0d0a124c1ca93c5294a34fc1e1896305ca0b6452140fb811e00941cb940d1a9a0dac048804304ea56642be80450b2649cc07e8e3f015e03ec2b783952a3a393a07dc10718de3032047c025072e353413a85b72b3215f40478880815f040478a408f84ea00941cb85b70b26124c93980fd07fa103c201940d1a9a0dac048863303564f12043c02504de349a012c113011e009445980250226023c43c8139010e03ec13a819f0afa0ecc6b0823f010e196c089808f10f221c434480ae833f021c09c8880804b4fcc012813901fa327a080ccb11c65023e012927301fa38fa043c02524e603f471f8086811338647ba4087804a04e413a80870aa24a940898382810f044c1c182750b621644a6193f3027203f4137810b089d009609c811301fa09d401280871f3e06a413793f3077e0e0c2274087810e044c01281390112220445940898272021c63c96272d060094089927301f609d413780890cb619740cf9099060e32b40e3806129ba0c3c18886d5074a2c4c3dc958e811304e4342808784de15f4089802504ea021c0d485b10632337a043cbaf0afa044c0128879027203ec13a867d0202023c20d95111ac21b4c2c785ed29aa184405a8089010e1b1430d89171252007c72f408f83da04e42be8113004a21e407d82750766358404783408767184436288b28683044c012867d10f209d472888b3047e02be09c80fd011221c451380ae820304e4012811324e603f413a81010682)) (q (ReplayFast.packedGroup 6 0x534c2a44701854200b2215c42b13451bfe87d95812c4d08fe11f827510391bf60ea8f0c8173180405c46fb831a1bec5378efb14611bee090812317691b3e2378471005909a68e291bf04d100be2f491c5005d1aa61bb84de8b6701cc000430788ea00b2182c57f0b260e3c2d941d784b60c1418381868383075c0b6871f0e421c5c38281c102c91a9e02880490805190605b8ab08c6b1c941d592ee8b7b1904ac74575845627cc0938a0887db15d437e437d8ca619d21a6c59506990d160f585e70bd61984694406380c60cae0129166858f0e6448e420b937201e403d8960838b09d450d418f8652016c1be8344825f12c4ae1409788f600f4194860902060fb419587f506a604bc35486a70f021e1c0ea818f0eb61f543f989bf24ea051471e86530eea1de43b98761038a1b3c16380970b7a082a040c0810f9a11e423090448aef279c538869d08ee413a045c025011509ce2bb8272865715c431a918f0fe9072e19581ca8c9f1d3c3af880a8b8f229444b878f1046091444c456f817a068441789228647199c19140218042193a1b3c56306cd0c1e0e483068a1f171c2b7419f8a1e067a1b2c01b06c91be62bf88748de7592440144bd8a2a12f236ac0670e8d115e19c84568cf7009468a45ef804a219a04fc5ef013d104e36b841282f707ac0bd45258afa149231ec63d226d093ea62824e892f125c62346598d060d52327c01711ad0d9e2b5836686cb00341b244db8d16141c26d464b974a2304214864a897b077425e8408847712fc11d4641886224ca20fc431083e2b921e4c3df07ba0f2481d411393de044c22e463f8fb218fc01684611cb918fe22f84791be5157eac8855f1cfa118479f455f88be11e473a433b8dc20cea0c5c31703150e561ca8658884709d421b9376872b108c21b8c5a86f3257c21d8a66865f090c7cc42bf8c82193a065c18107560fe427e83ff2c6e47a2040c7cd0edd00fe6ee82ba805b00fc0008ee1005a3b0c380855f221a1e043c683951d9a032c0408e7d048e090c6fd8e99057e0e4c7639353065e3a2c0789086857f00b476187011dc200fc6bd80811cfa0afc1238dfb04863a6405184c1102218cc1ef92b10196355475b837927790206770802d1d861c042af910d0f02420c1ca8ecd21c2020483e8dfb1d8e003496a83930cf5157e0168ec300661bfa1cac0cb0abe0e4c2c983952b5e3adc770802d1d860f7c3808e7d2562090c36a455f9d8e157c73e80819dc200b476183df0ae61c0401f8d7b0fb61e2c381805b0066160487081f91bf603d412280811d32425c133863e8abf3b840168ec307be1c041218e990de620c4745432f9dc200b476183df0e0200fc6bd805b21c239f41978eb6872b00fc6bd80cb057e16cc2c08e7c87170df497b86f90fb50afe1148eb6805b00fc01680e587320002016c03f1af615fc065802d1db60e2c0298e7d0abe16cc8d9859301ca260c07a839481cb03c4439402d8afe032c39a8681005a3f04763402d9d6e0afc94483c7007e35ec2bf805b07020394766802d072b4d8c6fd42bf807e35ec2bf80cb044e0e52072c03f1af64a241f98dfb01ea3b841c0805b0196488c12286fb1d321e3439c80e506d63a2a072d33b2a524bdc20282bf04a2017407280828e6b032c2db455f807e35ec2bf80cb044a0e5646d8e8a805b026401680f5027e50921bcc29305fa0172065c0cb1d321d746fd839521c239f2065c0cb1d860de4770803f1af60e5473e90e1133e37ec74580f50abd0e5601f80cb1d863b841238dfb0e6a1cda065cee1019637ec6ee82471cf9032e13a877b1d320134a0383f701460de41f98ecd24321b0406591af28363b7c2608453072a3b1c13484070ec50e56235838f1a1a572c1ca88808ef73b846ee877a86f33b8401f8d7b1d6e08a473e90e1044e3a2c1bc899f1d311dee1218e7c8ebb09147704737867200aa39ac243019a3a62380c3870dff00fc6bd46f18c66000236ac2931d324bc402e46cd81fa024a1bcc2451bf500fe01f93f31cf900fe9398ec3004a00fc1e383e1079237ec3668ecc807f009436a86f1080a49cc761857b007e3b1c8e28379175e0d0c6c38e8a8de349cc76186f11dc249cc761940d1d8e0de43798e8b00c64b7474c824526d237ea379ceb7007e15ec1a187810e72088c9589529048e090c1488293057a37ec74c8c9300b91bc61ef8ee08d9b0104b0c46b98526017231fc2271d150dbe21c952c86bb07240da413fa1061e3402d8407027e0d72169c1cd05a62f62136d0c9041e0dbc1364611905a1292303d1bd0055175e13885d68bbf40846f2837d20590b468c382d08b5f4dec015414f829e0b3a231c4630f6e3ff2231c5af1fde118c7ed45afa0ca117c7eb42e185c2287c59182e316e10b861708ba1153d0b8617582e1149d0d1e087927e825f00f40978de7068d09a620a8269082d1626a2483fc8adf097cade4307838e0c1a2a8c291271914860f581150592246c01444f389e6527455044f38242536a210c6e10baa1a3429043698ef636b219dc5e10baa480a198c1d529a10a0e1418660865f08a463b42ef938612fa15ac68d0dc6141caf989aa8423181c9bc416180e65432066c25b0d9a019c0358306810b42dc15183310f0d00c61b480851ea200c477e80f1019a0ad415382b31f1e3ea47c38e91057e4aec3ae87f2810b) (q (ReplayFast.packedGroup 6 0x44d20ffd3f31d6a07c61238e6e819b237406681d71cfe08940ff81f11d690d0e17e829883ff0e1c75441f183e23aa41238def07be0dd2066c073019a00ac75a824303ae3a3a066c57d00e63aa400086831096530c7cf8d5722d2127473f85971d6637bc03980011d5207fc737857b006615f434181f506ee0e4c1ee83431d561e0439c88dd00e6033473f802b044a3e7c9fe92f686eb39bc75492b104863a3c14c829105fa4ef4051856304ba3c9a1b6c62d00590d6e2c9862885a319f4513875e841b0834325835a841b360c9eb8d6a80fb0e4c03e414fa18e0dd42cd82d0809b0c5c02640e784ea16a42bf83bc809b01341a8830f04e2039c3c28baf151603be267800081cf01340a08271061e0d4418d86010c8a09d4009926f01ce053c9058661059e071c077848f0ace4d9c1069273088a0db46e4844f0b8e1eca247c001073200aa077c27509a5039e18782750886153c793801f003234b40778001082a134a026c6010b42118413a801311be169c0e78859062e123c34385ad0126273c0a0868304e2086c01591a90922533c06b84c501ce3a7c2e3804d0df1039e4e78093002612ac1b78cb7009b3b2c0d381b3009a1eec07344ab95f22824587897f160a2c0c0ed8145095513164e78093039a124c74f841b06dd12ae0bc83208923180413a801311be1bdc3fb80b8891f073c1388cbc88c309d42d680930c021b4437843e9828e51e21d0c51514dd095e0b9823304ad04e68ec8728820327ec09c83a115ae0fa413a897302022aa21f4c3a115ae04e42478adb07d204e41d08ad70ca232143f787af0dca27ec92b81dd0f2242942308ad4891f12ac56a43e98e0a04e21d0c3a1159a0fa44b9827512e90fa63e983a187d20e844b98139155227ec03a875d0bd20d84af19661156e123c56286672486073c2778490891f0bac3299647028a080ca2f43e995b60e8421d897287432aa413a841f2bc62adc07191c306c204e44fd84c503ba00941f495c30a02038c8e18361248a009488193ed0ffa02941d095a70827123c20943e981c609d456d81390f7e193c56281532486440c0c987fd0312158209cc9fb02722b140a281dd0fae2b6c3748add07d209bc5548ab705be178421b8203159a009400084a709922b5c32a925d2a6a1d9411987c71592150c188839087d325cc3eb843b15b504e656e865d2a860fa4b44800102720094222913b0616113a1f4caa915ba1f5c56d843b083e25d447e897301c61324012826f0c1a2b5407f88b529ca52e437f931b0d063dc445d83e88faf2b742d6827512e61f4e21c8acc8fa304c4319470593f60bac554458da7e6000224dcf7124de42f2181c67309d213ac0c3426d883209b4056830b226a0c0c24d42138b1a084a351c05f00c21a8a332c705161118f63258e7905463d222bacacf05e913ce27985748437086c31e866486e317a41b84763a1761d8c3ff920c8f9b39dc23d8f448f97073c42c8e5e8c33158c30c411984ea004c08c94b50bca1c023ddd3890e03125c62386d909fa123447a445f88be1184016464b853e1c0227dc85909f6111c42d436f86de192a3dbc00d0afe31323cac25f0a9e007c12e81148f13028c90e470588622c422efc5df0e09107e20f8d588f070004012827684bb097411b477b8596167410f80190c29179e13a80130bcd1dd607e800084bf097ca6f4773804a000235dc6bb039d1da643786ea8897113493b844a8ec70184906469d9036087a2bbc69d13ce15dc1838ed687cf10b41f344d389a6273a3afc57d0a7e15b22dac10f00924b2476881a11a4220e40a8819288d711ac2da474d89ce0b621c1c5ad07050836222823681131d7c044402380460bac1064023804629d22ecc02500021d342ec826f226e543418b835102821a043e88cb68e9b176413a826f000203fc881950d17b6037c41d8177251e3e7c3b483170782390c0d445d98ec6030c063827520fa0c5c18d8d9f0bb20b943a645d9977a2ee42ec8bdc8edf0c5c1a84763817a030c06380f9012a5074765882f04de305a1e7c57d0d0616c204cc099079e04fa3b0c6d323f21cea36ec2510cb50b5e32d899708722dfc16b865b132e10ec2d68b8e85af196c4cb82d703b6289216bc2d7144910561c98399005e0e7c01542d785ae2e2c5c8865b132e1b9c9998afc85af196c4cb84150f861c5c16b807515f910565c886dd0ec21314373865b132e10a4ae18433170e2e142f48361082a0eac5c688550a0e2ae418d8b9285af1d843b186dd1722196c4cb84c5247e591c214814316f22e1cadd86670bd20d84b1d9661092e046401782d68ec728945c882eb15f91d8632d82768dbb2dfc32d8439132d1b1601288268cb70094115865b04de2dcc57e86c503e60b9413a8b8f06362e4c2ea81411e411b1636280b104de09d45c79103084e2e1a362c65b04de2dcc1158ab9024204ec57e82e503e637bc0fb8e6e8cb709d41378319062e2e3c5c98ab9061a2dec2ea8025175200022fac65b0bea442c1b0908d029a1b7436240818ec20204ace802c8537120c12282471cd50a665eb829b005a0a6402e429b853622223b0c0810ede00b422f8ece8ebf0f841ef8e1e8a8f151c267475d92e610a456947478d2a11aa39bd09500551cd63f485090a2e14746334705a0424ac47a347039ef24a8a23bc29500b90c1e23b83068a93) (ReplayFast.packedGroup 6 0x9d44c7842916ae10e45a081bf04d20d841c98d4d000106fe0be8b6d01f62dc407b8ab304ea263c05b842916ae10cc5a68439168209c458085e90dc61b1c4518c6116d205d49d99249037e1c6c3da825324421a6c4ff848516c904ce0be8b6d04ea263c2148b5708662d3421c8b4104e217a44518443038604cc129c5e908ae1a7c6464133a37e04cc13441c381ee05f45b6827501f62dc4559898f016e10a45ab85e92c1e48742198b4d04e21b8c0e18b6907ae49220e1c2750bd2583c90e83ab0c5223aa0bec0fb16e203dc55986e30d8e07642ea84311e2210dc2138b4d16822d5c2f7826f004a038c8818951160202c4062833b157a2cc45b4872507563184075884081f70c4407d809101ee2acc0ec8b3102e62d8428b8a1d0d6a048c8ba40fb84ea263c07d8433169903ee13a898f01f610a45ab40fb84ea263c07d8439168103ee451884509c22da41388b0104ea263c07b8ab3016e0c4490f8b3081ef03dc5a68433059a263a07bc8a3059a263c78881df087210a45b68b4116ae17a418d8271061e0c5c5b88b0116622a14059868d04660e8407b80fb056903de0be823301b20c5c13880b126fa070c25582f70ef21ddc383875501ee094c0398201091d12ae149922887432dc429582b596d22f7c15a42cd84ea2db4213843116ae16cc5a642798956580c583419584f229cc0ca843b12c1065650882cd020217640ca8a7704f229cc2ea82c304de038c511802501fe2544187954d14a50b36508819514ee09e453985d50dc2063428e82c304de038c511802501fe1784901801b14a61bfc18681f71b3d06ee080813b0e09065618c8a3114220c4418d8a530202065405880b712c209bc5118233028206ec124c2370c2e003c00b808b2a1906ee08081f30df639ac01290d5237a32da0cac31b02020c440ca826f01a205040808a31142207cc37d813b1bd106565298173146228440f98a23046609243a587430e461d3c3b882572a7e1e8c0dd8a6d032a2a1414a8ef703ee388213cc27512c21cb4518827906220c6c5298101016e09c45118a1101b208cc0f982570e86092213cc2cd14ee1d741878a53074209e2146d345051909e6346827512c2077c3968a3111ca189c53a85db04f209ec52182712ca9176e13a896103be1b8c2a187bf0ee2524c11985da8ebb29dc919827512c2077c3968a31087229742d68a75035244ca396c27512c20b3418c8317061a29dc080893f14a50b361c182cc8e5303949444715864e32840ad829a8e1f232c33647058df6026237ccd3d16111b4646689d08d7342e490c46b3873e123a238c14b08e20262354c2a3054239ea343ce6304823eba330c2971bfd195618c813a88af168c6914027804e052a01bc6010ebd00d622b803524e6416201ac0371c0600d473842578e9e1dc412b4653804a440a327cdb907be3712322c02b1b7209d46e286450c9e329c6b1464f9b8a09d46dc802b0c8a43842ee464590621e6c96e8dbd1b764c8440f8d628c530fdc990860687f716041fd460d8cba21222ffc7c5185917462f585e92915171e34192c4891309c418784888b6700949db45878f3213342c3459b8aba155410e8c908b2f43ecadb841a8af70eb455745618d46022a29bc68307321352249c5930925006e006801b0032539445445258de23e7a287c971135a266ca4c879e88571ba42a191210bfd0ae64bc8a5c84b7191ca4c802c8297163464f85b303fe3702031c06b01aa018c2c6806b038e4b7400080250e5a3282031c5670b2a124c03581cd00c6160483e90e11bba45a48de800f01fe47141318633195219b2031c5950926018c12d806b02961a0c15c91c5043e0b2415d826f13410ae603591bc82971654035821d0b6e0e642ca849300c6096c035821f0d66212c0a9814b05920ae415d91c504de10aa031c06b237a165410f8063000246a4941850f09264b7408481eb238a3284024808f005202941fc866d0ade23fa287c06b0b2a087c0a980630002133c2d684cc89270e4c24944c5a59e3c6a12dc59500d6087c16491bd0522098c262825b02820a62262c59503d6149468d425b8b2a01ac10f814b0522437403591bd04b60a442e88ca088bb118c1ba845c8767068c0c9403d807a00eca0c420b9372082c1d98a10897f041438744b78c6611aa241c6810f950a6e14d84831cf6090474b44abac02581224ec4bf0a6d120638a899288f302f44178eca822f045ca56445f839e0c042a743e188be412c23c8ed2873b2d64594833b15f50e1e682892684ff10b413f437585421ae21afce951cf2090c76e40e5873a03920f8c07f043d033625b882a8133026475480cd1bde046e93980f592260002066ceb503e202646ee8ea881333ad41ef811b1ae20e1c2b987db0f021e3407a85f906720334737907d21c216042c6800d001e37bc1ad82451d563a3c04c92dd04d2143c7568e7f1b360d7c65484810de2133a066cd710672033208dc0f507be17e401286a927e609dc73793ef0f021e3484183751bde01043448eab238a0f847569353080e39fc08d825b1d1d0f862fc80a5243a0c6c2ea89da86eb4fcc0f840f581ea37bc19c90e11cde03346b881ff808203f462940f581ea3a3c1228eb481eb07fc6b8833901ea033473740f583fe35c407a838707c20ce42c0899f000207e473f802b06b63aac3778ead061a))))) (q (q (q (ReplayFast.packedGroup 6 0x60e54381dd0522060c06e8c650d16141c04885571c0a31a410182498276311404c4203804a4edc62880dd18ca2a1c32d8001061e13246028c5f02f2051c4564183984205540c18aeb018e0a4432d8251150e024418785d900f607cc602824904663bdc87e8da283072a1ca6681679c0a02420aaca870986308206ec203150e196c431946d01220374295852915d631ac6a787bf0ee2496c602815518a213ec5e48e05299905560c485ef004a1c941d580e3278a13040c180eb19e6055206ec091150e0774101946d0bde317c0a3865b04a2009443186f31a12301406e8c510c6a0eac0719103074a03ac66440dd8cb60c9454380dd2a7e1d5c1988aeb018e17640b3420389ca0bec62882030a5614a45758c6b054213ee27d865a85ef0c3460242a198d62bac54380251792549c63484c90001080e43182f715d61364628865b04a2142c09d8c450542129ca1680911a6a2fcc4ce82031d0d142e32d831918d613ee186887718090a865758a87179204ec6228ed7099231a43739527054231ac1888c0489cb0094431850105ee2bac28e8c6b110a129618c893900010bde33d80c70e56422c2f781cd01c2100c17b813510ca0d241c684a489b30d841d591e8827f027409f878088c34c84a8c43e7886e33f2022c04504ea0f0a12dc6a504b50e0e4cc82df12b10cbe4fa82df15750b5651d82df1739091e2af82470c7d0abe00984610a150a0e12e800084ff04ec48f809881b301e460680d904ea0f9a06ccc39184e01e603c8b471c0a07cc0ca80d9139201d41488d7904e20e0c1df814b0ace360a06cc2750b7a01e45a38e0501b207cc32d826f0522038c32981f712a20c3c60082331ded036614881ba80f32ed418c8bb500f230e406c843b1391036661c8c3d0cb60c5c1c8833b061a300203ccb4704e20b5c13a89c901b2065403a8c3d176a0c5c08083910706193483b848a80ef16ec03b807b00f2259203bc98900ee285210cd16f226e0a0c2f384d8839308640338596838b24ac90e41c189ca114a0dec32f1ffd05b607e878882cb1614157931482c3072439840f7804a18ec1cb870e81e737741fe40db84fe1bda048ca1b012203cc5888b5f097a1f0438e80f7131a141406d8b2f061e2ac2079c09114362d7c07b898d062e2ac425e90ed01b7148c05b949081232dbc18d8ab116be145ca208a1b024603dc4c681db06220c645978641162205cc15080db0382201c36180910e3603cc58f865d23d903de2898ab109f62dbc28e851b01ee1c743e081c50a262ac40ea84fb16de1024253877281ef144c18691eb162209bc0e28ab103aa13ec5b792150a2205b40de816f16ce02c43509527030e03dca208d4f299a1f0c16d8717163e059432e816105a9146e1378aff09f62dbc2898ab1038a2cbc0b9925b0ef21c8c3ef8b5e8a270c3c27d8b2f062e2c445b781c516be1416316920489f707140ee831916222d7ca20831b1562145c1888b2f22220a840b9871b0d861dc46d6826f15fd13e632b861e881f003400b821510910a1e2be8939081e111a13fc28704fe1c9a279d0fb005d138621c843712d513168a8800089634acc49844ad8086022c3a990d489571e3c12388f28933010c04588090d9912166b5847b1b25117e2138b5885ef0d2c17b915c888f1a0c66f83ce885f25140a5442d821a489a171c8f11ac90a860ee854321da34ea14cc52b17a106fe17186fc82670a6409982a1037d007e00f800f004a22a2136c26d23890fa64b5896f12ba0cec4ab43d79bba00ac64e907c87a313cc14d43bf83fa43f4317802a87730ee418d906685d30ba407b43b9878e144a17dc3ab05f50ede0cf86c903c50e86323805c87030e4c26a412f896248f48b6812e86eb19c427c40fb86ea03ec3c7829710f90d9e46286870486091c715436583fe00021a7c5811bba07d20f1c4ad07d1072e0f181ca8157289c055433581fa44ea010c00f00410bde32f836684bb16b426f40a7814e097203ec59300f90b362c09168856b00641b2427f84ea1742065c52b0195095e1df85b684a710cc443417b817a05ea09fc381027d021623d808481d315f4074403980722b620e1c9010596117a0dfc297054639b20a8c4c51e1104ce016805d052a0a62084c6a32279011619a827f085d000e0df8275026608fc2a0850104a6060418d80452c4e1bd41dc81c3000655a448c89150a3e243a001c0030a020d3c9e280e304ea095c2668acf07a20544008810910da03f441b858718190546690815084af4f14071814d10a605420e1c55d0aaa15ac27d8c1e808b14042a08133037e094c18d8181069e08fc9e280e30da617c49ec91af09320e941dc80450ad6111c26683d102a203f480181c282a31c2c8814045847e038c9e2849912862b3c0a8823f04d21dd48818045089d094e0df827504a6146c21688fc84a706fc13a81012a8e145c61341bf826608fc28080130c7617a40df869523f60edc360853f0afa1d1c2b641bf837e10e421981c3982a145460641bf837e146421689c4837f274c28a89c882fb4a44864802a826705f413a8133085a10dc458417d826610b421c89cd0a062722099c133181e140c6064133886610c428289c104ea30a207dc88f06ea198470840f781f603dc559817d16da09d44c780b70d8e09c458080d902662cc48da82570e3504ce099817d16da) (ReplayFast.packedGroup 6 0x3a6092836c81ab1a1432b8881004a05842ba8014816b0bd400a408bab26183a02fcf6b1ff60fb478f4037826235ba00bc017001e022a011c28b014a38fa00ec023003a355c01b802300fa000407b8025088a00742be85b10b2616442db80e51f3e530c6ab80e901aa0fe2011c07d0c02059c0118275016a000422281a9009a487429f801308ae017c1d89325080506a603e858d04ea004c300853f016a115c0b380010046018602f85cd03fe328202fc275088a0fe41fe936700c2017c0e2402383a2059c0fa8e430c0214fc13a80130afa02d403e8001072e2abc00e81a903b6008c257422d856e12b20edc14b04ea30ca0d4c07d03a2059c0fa8e43016a00041cb801d240e076c0d48793029506a613a8445035209c422c41db80fa16340e88275003a076a0fac07d0b1a09d400986010a7e02d422b85cd144e074400e857d03ea32841a883190c8507d633381db8776113a0e8c07d000209d40e8416781ca02d613a807d139d007603e8283003a02d20aac19501cf1be417282df172d02d603e8782803b01f40a480e70cfa103c05a801d00fa03dc00040b580fa4d9c000401d81ca16941fe8251003a19f42be82d1144e098c05a40e78afa039cacc91c501ee49cc03e87731a5a111433e81ff1952100c1fe82ad144e128c1328cdd1251052626f800081cf01f4000408d8ac60eb447640378afa337c96380370b6101f629b9633072601f404686830afa052414383cf088e16441fc8403014a039a0a4d6330d0618041aa807d0026168c01b869302920c8c26741498ace00ac1388d0682633b5417589ec81cf004c06a884508a50356a618f9f04ee471468c83c480fb09d403e808d0d0615f406a8399050e0f3ca618f9f08060fe42c89627017e0f1468c8cde81ab09d4485408dac66023407380d50a61039e0a4808c81ab023414385a30262004c341852d02a9023604684470b46023409880130d060552046c13101aa004c1cc808d07ca168c068831d01ce00da098c275011a0e7c1c983990d0615f48b494c31f3e0a1cb1383e521d204c41e490d71ec22d12046c1670d0602340c1c319035102360b386830afa060c13a808c8307059c1cf839906360354015827107ae03440eb8ca082cf1a0c22385f90b4621ac0aad2c7006d0516121828081cf1a0c8ea40058002039c0a281550a6e00120aac00101ce180435f8658828b09d434184a70afa188439481f50056105410089870a6608b43a0867681cf0004341884b094a171a06ac6830afa02361e7859129861aea002c403000a0fe400082870c0219142978658800b43842be80010bba1a0c418913503ea123c425800480170ddc0738595011a09d4009800b236e17940aa408d81ce165413a837701aa1b54046944d09a2273a06ac275055d0236073827502ce023499080d4811b039c1bb916f0afe1804afe859504ea060c20183fd110a20c460581450b3e0f1400b90bb043e132c046414589e600bc0a28558836b09c48de84f3002e32a20c1c1930622039c1bb916f0afe18042c095fd1912060c279802f0832156486486670155060e1bb859f13ad059e073859504ea0ddc15795fd22de1b5418a87ed02b23b2c2bf858104ea0ddc04983d282b3013403140e784ea004c1bb80e70c021f4426a41319bb623ba073c00101ce0ddc13a849e81cf09d4009860101ce04c412e86f081cf039c1bb846b0d7a0564201927300020ddc26a415986ee095c1bb928882ab09d400981310559051e13a92890779002e00591b6828b199c8644015828a050c0a3846d12ee05644f28167002a27740aa81530f9210dcb1a89bc802b147411584b31a9e1f043f180150baa1b2c2154167828e25dc0ac89e50a3a08ac0a185d50f9210dc4de830d136a203c19d84b305ae578c4ee4159828e0c644d1827f1c0a26220aac9a3045626bc16d827e828f05144c48145062e268c0a18e050636279418b81412c11051621d8143828605540a2816713c210e461087c90dc6060c06c814315d609dc05b95e3238e51b49248c64828b0c64635414383b61b8c0b389e10872308421980d90f920c3c5438143028e0b5c8e395e308323194a3683a30a0e05120a3cc050d1a059c4f081df10c60c840b7817918ca14ac26c83ab06ea05640da414582ce27840ef85430f7e1ed41878bbb1809050e5438143028a051c5f98c5f218e56ec1b096351d8a080e29584d883b70c6c6354159840606cc128927d180a059c4f0886302b2319447383ab06c621641a483f882b31a3411981db0a0e05e474a8f9502b20c82101c0d90307059c21989e082cf059c0c185d90121060e0c18c69285a059c18d8a8703ba037406c8c6b129a1464a7188e10f8230143f1830d0d6e2f220c1c16701ba196c12883170306197418d830f0e7a2534aa68c04830702440b383171792196c5f9818318d6080c1878c04840709ec3a841838636059e1018aeb01ba036432d816717920c64635894d0305080e57580dd01b21dcc253865b040630141868248840708ccb27947502e61b0c427418385ee08cc92d8425049905560488bc90276055206ec0dd0122060c70283191791060e06e831b063209220aacc451c0a026206ecc6b0cb6060c5e480dd02aa0c5c575830d1a9e265460240dd98d60374632868b004a060c5e4865b062e000457584a7061a353c0ba83691809)) (q (ReplayFast.packedGroup 6 0xb2c15e82ed182600ce019815085db3fc469c8fba82a314042318c13221a1e043c3879d0faa05441218f99128e3e420c4d0c30312332a0fac0c7004a00041c980f92a5e1cd20c1c50101ca08ec8708101017a0fe40638095004a00041c980f900fa0b8c0c1952f2c4e4eec0fa418384ea3e7c05f8501004a000403e83c5127a09bc063827505da06240c182ef05ee0bac28e89fc85ef2e24601842118b10bbe62e82eb1501060e13a8427030631cc1758a9c8307109c13a81830a3a0bac50142ed812a43840128923107620fc0458d9f0d560b82171c50101ca0fe40128001072601f413a86810b4a16ac3488a270ada1cd434c952f04de020a0c1c2750a3a109c57a4181804a00041c9952f238a589c38686d705fe1baa080c501004a0f8c1ee889b0d62374a05ec095047603948708501004a000403e82750306040405e818105c6312426486810b4a16ac06c87bd01da19c41f742e384ea19ac7cf80c301f24384012800100fa09d413795bd1a0a11e418b81ad18ea0b8a0c0c18d004a00041c980e521c201f43fe8269238a135c0c085dd107606b43078f611b3e02643558526820302540c18195047603e408082d701b10b8e09988fa83071404012800100fa17641c88935030508ee1718089003f009404a8bdb2a1a09d4137801f107632dc11d964909821492171c0250a02000413a8091086e0bb413a82e30ca62d12176c27507861d9cad188c3059d0b8e072840285b709d434b809085af048c672809885ab10c444841879a3e2fe417f8186859f09d4158835b18610ade78a82a51fbd076e0ed84628227009407881131ae63a0c325956084af33942dc951c84130094104954f00b60ed20edc08f2a39009e01383ef2a3a0e940ed4237804a3442104c02501e2304c3f885dc82c300944a480ba811700740458dc704ae364a045cf6f011504c64f5813102c105c630e9154813708240b8809b027108262df83a9074e05d4205813882071d6c08187f30c12082497c4169803a002e18c831b0c0209c418882750026002c3e8823702d244da11bc27500261f4435984d480170504300800b03ca1a9413a800124e6005c69682370a9e3284125844f19b619bc8d2824b053604cc8c8424b8f1e12ac44941e584e209d41259321056e4dd40f280d107ee181a15bc1e504ea092c068852907ee12d499085a90b5a0cd415b83930e6e133c13a80132486054c1918ec50db222dc64842b784960cd4000424b836607960f28275063603420f2c24b003a1b043668001110a244c01581e50f0a00ba125c2750026211400e86c083eb2804175872e83cb0fe421e840283c307840f2824a83bb077453381f504920adc18c8c2a856f077453381f515a2515c0a141dd94ce077461582cf06322eb20eeca6702860adc56881230a2e077425e87c10e3a45fc5ff82d5061a2eb216aca67059f0b9404842b794ce07d60a1831b18560c5c1878bad0a0a2ffa0aac38d2389037e37491ac8113438401280ff01be022418c831b03fa07e416a85530892390c0aa81ba81bf0224012826f063207dc0fc90790c5e54342aa80112cb90226870802500024a0c0a082a7062e0c3404440bb85ae3f72044c0251bba03fc06f910304de02ec04440e184ea0244213839c817732a413a82b707f5022601280ff01c2440ca86826f04ea2d14161841f237a0b3c0fa82df05b602ec044822705c50b6e5f78be117d221dc5bb41f5804a09d488182c3013238fc0fa42d7804a03c46e294311ed90b560128319273241e40fb81f9001e440c1fe88852bad0b462b7861a856f1a0413a83fd1952020a07ec0fd08c1036e18780da855f04cc19992a083ff013418b90fd04ea09c4187844503fe08dc6504023878e09d401194051c7d0ab617e8794854300ac24795da853b595489b429380861582143c57f07321ae48408633001e24b2141c4e106f10a06267842e84ff30dc4d441c9857604cc58341c1a38a07220b9d31b0bc5059e8cd809881ab024c0158275124a03541118167073e1d140e0817311c5070618381c102e63d220e0d5f502e7180462386d9091a07020b3c1670f9a3caa06ac093005603541cf8e8081ab041c0154093924a0a040b980d501260a0c26f827f050e088c6cc847b1ad90a1e2428d8484ff0a0c13f8582850708a41138ee884ff121412bc2231b41024e492828102e6035404c827b0126095a06ac0d5013209fc23d829282e749bc7b8931a81ab249414182870d9e0c1c14085a50b56249415d813301aa0e7c34084c910520b54374843b070608cc2ec832f1b3e45acac687c12c9a1c740b7817329222d4c5164287850224947b080d5073e343a06acc7900022204623801101a90a0e092849a850324942db884b05060a1c1408293804e0e7c1c24287924a0a0c140809908f609fa141d26f1ee2482c89f4281824a0d4213fc0270c1e0e7c6e3427b8132009412bc38508f61aba126c625224908e62ea8142842308443d0963e84670bbc18541f5824603620edc74d08a103b61e68462819b20ac066882480d303b40ed806901c644e2076d3e101da1e148d4802a81db076c034827701da44e20edc493076507462ce86d4835306a46864097853a025a0e2c437154d06a61c787b705da1a120b3c6cf1ce211cc79841638472185a0b0c1631e4104c614f82931d49049615d830d250d) (q (ReplayFast.packedGroup 6 0x1ea018c02504ea43a42a294e90a49009e0128d9f000e03941c283df000201f40518d2b04f601e2004c0f9000e0ddc0018025078e3454062800900b6009c13e808f0522099c02f8dc2804f002407c800701ca0094000807d04ea00c442580270455016e012800100fa001c072891d07260ddc07885dd076a016c406403180120b6c01280f91a2a001c072800100fa09d434084c90456009c0ed809307de095c40b854900c6139c1354009817e009407c8d15000201f400380e5123a000c13a80090cd61a042648ce5013200c416b8121023e384c18c82bb06163dc448880830a6a135c1088ff121563c6a018c02501f23454003800119ca039403e82750062158c01387e101b900c601280f91a2a001c0008ce5013219ac06283c7072603941bb807d0136027477c808300f607ac438860300620a94aab84548063059c20e8ae08013031401280f91a2a0f1c000807d000e039448e839306ee09d47cf884b01363be404780950132009c04e85dd076a002478a8f191dee04fc19f4009804a00040038393076a03941bb80091fba3fac64d8f9680130094000807d01060a940038393076a03941bb8c132b5a090c468803100121c2203dc0250002001c1c980e506ee01ec1ed81450411027613a93bd068606745238ac08137001c0728377000600940788dc31e3e24447ed8ccf0efe3daa04ac02501f2345416b827510963e7c6ab80bf018a0f1c0588001000e0e4c03e8ef9011e0264090803d012a14a42678e13124220b469f8922807b047c0908025000e039401e81d50162000403e891d07260ddc00184a701e2018c3bf89230bba020c1da816f02ae066c38f87210fd61d2404e8c130136335420684071a2e04e204ecfdd1fd607847cb809d031d026e2ea85fd182609cc8c886050cf102560908025000e039401e807b0136175404a842718b9026e03d8025000e039401e81d5000201f448e839306ee000c13a80f101220e1466a833f083a10d43c0822502ae420c671809b1ec9025600380e506ee000c01285d508be022c1c282730c0a1e4203dc025000201f400380e5123a367c0b040718302070200dc5ef0d8a00a2003c0890036009400082750b6e1a041ab800301e2001c1b5857f060a46cc8d482cf10e600cc53e826f107a056c08588af064d001e00d8025000209d42db86811a6201ec53e8101047e0b942ec8007118216541378319061a1b5407f834d00e2211c16084ed129501ee05d801b0186176403d867301c609d42db8653012a0294a7287612afe383a05dc07b04ea02ec2db40c384ea16dc03d83c3017700949db867301c609bc88183f500e101ee071801b004a000413a85b70d020ac41ab807d000e02441e193b7046e0714329807b086e07241e580d680f7009405893b704ea02440018001094e0124964808f03a618d41868b2d01bd001e00d8025000209d42db868100061764003883d26b6023c1858cb6800f006c012800100fa09d40498007006700cc11382291cd100ce4348d6a800f00946cf808b003609d42db866b000e343c1ef82390109001e012808b054603c40ad888b1ec225e4003401b84ea16dc3358003004a000403e808904de01ec2c791b3121a1014071910312a224442ee8083011e06cc04c80c30036011410e888b017623f401982b88187009400082750b6e09bc03d890d2206038c4a8808900062444047809900fa020c2ee858f1c6e10148d9866b056203141fa86732a22183424993c50e7e34fc09988f90177009401e80f1070a367c445811119a901ee13a85b7004a09bc04480010d02000c085807b0dea589c8818493278a02ac1fa891080f7009400082750b6e1a04137810b01120ac4001807d14fa040465089110bba22bc07c808f00f6009cab74033852204849a38098800708ec07c8003017600cc13a8b45018e0c6436d403384ea02445a280c715560b6c01990e1004a000403e8e25268e04cc09081ef01320b8c17440bb804a000403e90e101f200cc072891d07260ddc1dc82750122140425396272a2247149dd81170db634540618d0505aa0654a19847929e2039c05d411787720c5c1868713075650cc15540ed804a46f438683ab003500ceaed82750b6e0f0c06382b106ae0244280803301da0c641f3410184ea108cad140ed886e2c1a019c02500021a0406390e100fa0a4430d813304de05ac0388236800708ec01990e1004a140404a808b1b3e1aac07c80ed000209d403e80030202576c1fc8117128210dc06e411784ea22141d5839482030f8c06c4003804a3454001409581f203b413a809481db009400082750b6e0ac4870807d2bb6133407685b505b200e41f780d5022e098c0384095817a0dac04a40bd8b2a03e4012817b1a2a030c0358386812b09d42db86dd00e1020e0de8f2280e30094000868104ea0a7441d91bd21f60bfc00d807f07f254bc27a8082806708ec87080e5020203e404a80bd018e0b8c0c1850101ca08ec8708101017a0fe405f802500020e4c03e80332776589c49e403384de09d47cf850101ca0fe405f884b03ea0f1426b80c5018e0254012800100fa438448e837701f24db4ade85dd03120c7c1488071010613d42778923107620fc6cf83850c6e00ca038c02521c209d47cf936d0bba135c425800100fa039448e839306ee14043348923030a13c40388463226e) (ReplayFast.packedGroup 6 0x8c1cc839f00560e4c2d485a303ce2484333810e804716a42d6800b01ca00042c68145072e07fc300801d240e08d4135802306a209bca40402380021634011814b00c204e2005c5a9082a04642d685e9056a002c0b48cf1000203949b3857704fa0562005c0e50bd20ad42d684150b5200041cb9661003a4d9c0ff81450232059c4a28c471a920bd4005858b00f1059eb1882351ea905662018078823317a402782b506560002087c10b08a5013e08785ad0ace46a4138802b237a133c027929e821f159c8d4802b09aa1a0408788ff009216540d081590d3a153440d8768821f13542d386810ace46a40158595021e0ff451380ed023206d431941199a5217ac1a282c9291e4a7c10e410f821e1354b0e85a70d02159c8d4802b0b2a0d1416982270a7205640d2410fa35209fc26a85a70ace00ac2ca807d080603640b385c3021e04641a28224809f165415490c7212a51345ec83b3009d09fe03e800b04fb0f941e38e3f009a14e213dcef5048a37fa13cc60311a9000e0018282811b000c13f40138026023205ac003016900de001803684ef000c13c40158006005213ac00309c109ce00183e884df000c262426b8026115a133c0030da1095e009857a8487004c2cd423b8006522a11cc013090508de001850e846b004c30c422b80061d8a113c0130fa1089600987008437004c10d422380060dba108c00309a501de0018076826b004c09a420b800653fa065c01301950826009861083eb000c14641ef800623620f5c0030bfd078600188bc83b7004c33141d5802622320e9c0030dd9072600185f2838f000c45c41c5800618ea0dec01309ed067600183088337000c76a418f8006152a0c4c003057d061e00184b4830b000c236418380060faa0c0c00306e505ee001848082df000c299416b8006261a0b3c00304150586001932082bb000c4ed4157800619b20a8c003134105360018630828b000c696413f80061f2209cc0031865048600984fc823f000c4c041178006247a089c01311bd044600988708217004c42c41018026061207fc003257d03e6009885081e3000c29d40ed8026210a073c0032835038e00193d281c3000c4dd40df800627b206ec013105d033e00180ce81a3000c06840d7800609da06ac00312c9031e001896a818b000c4d140c38006266a05fc003135902f600189988177000c4d2409d80062562014c0130051026e00189b6812b000c4ae409380062642047c00313650226001896e810b000c4e2407b8006260a038c003138d019600189a880c7000c4aa405f8006272a02dc00312cd015e001895a807b000c4b64031800625ea013c00312a5009600189b0803f000c4d3401b800625a2009c0030025002639a853506cd001e1d184da800702240128001000e0e4c072800300fa0024b13951104d217b4329801f1222023c1fa9295013255ec13a801b01b1007e0128001000e0e4c00496270da6194ca8880e301ca000c03e8275003e0f1c063952f07ea1b04013883d012200c42648ce50b7218f43dc815d0bbd00c601380250002001c1c996270da601f4a88865307ea1b04071952f018e02c436b84a704ea355c11b835105c208d41868064804f001c01280010726194c06280c72a220294b13858f238a038c03887f8803f0094000801f099e09d400f884b000e009400083930012194cb139511014a34ac3fe86d700fa104ca929243029a52041a8401f800e009400083930012194cb139511014a34ac2c785ed238a038c001807d04ea13242d5801f27ce0e94a5a84b10c7a0a7441e8664803f0094000800709920e4c00486532c4e54440528d2b0ffa163c36991c504d201f4072891d06ee000c13a801f06be1b0468487b927b225340768de50e063d1a00fc007004a00041c980090ca654440528d2b0ffa4714071807d01ca24741bb82750606044c03c801b8862050a004c009004a000403e800701ca24741c9837704ea03c400d8b45078e0ff413791bf1192336ca0983268037007c004c009004e262c01e803103d60024013802501f234540588001000e0e4c03e827500ae0aec08a801b103605bc137913700b63e7cade854680b70094000807d000e039400184a704ea1324258887b02861ba421391ad15c1015e01e80310012009c012800100fa09d41378847038e016c425969100ae5174099405b84de46f400c913704ea0a740c38ec080af09d47828a3a807b00c40f58009004e031401280f91a2a0f1c000807d000e039448e837704ea03c40488aab04de016c8de913700ae00f41688e250c960834a058e7080630024013802501f234541e3827500620244555805b131600940008007072603941bb807d04ea03c4016803d1c4a192c10686a91ce23baca80403d84de000c01e405b84de0b6c00182750242389401ec319061a0382018c009004e02fc06283c7004a0004003839301ca0ddc001807d04ea20f40458d9f07ea023c06a8033054600c47cf826f26da08ac01280f105d6056c6878cc51986021411185d50dde3622018c2750c1a0374709822b0baa0c6416f8bf6804f000c012827505862d1417285d904de23eca728319237a14e441e400984ea00245a28031004e075c0048275168a00c4013806312461f9404c82c301f2000c48880bd283a107ca7281ab05ae55fc2e7803c804f001c072828b004e)))) (q (q (ReplayFast.packedGroup 6 0x78c25e833d01761f0c05e83610f4a515492140eb81d60e8c058843b00c2007c06281570cd6040494b8647017e52642ea868b0a064094356846510021df426d410181d602c421d80c500c2007c28181570cd60fd418d8647017e17544ec40eb81360422058c43b018a018400f850302ae1b943358169114205d40ec87bf0f821ed438e80cb07460ff40588117032d032e0ba85030212058c8ad84dd017610fc1b0924300ea0d44a6580bc80c310ec06284bb0212055c33583ab01960ff41fc852b0a5202fc11b8b75068e0182065c1630212055c1d580eb06c612ec335833906960d2408080cb024206f440a81690a0210fc05f88a129321f0c3d2847c8297471c00c40ed8bf6217206dc26301d901ce10780188083010400c8397238a040a020c07300820e7c0a580db08de11a40e482931ff90726039839f045a036a0a2c14509590716650829f0535068618c83170342040a0d6d1c5003106a604481a58baa031a042c0850baa067203ac09d087601d2042c19d087602120d0c1070a46051a04dc41900310016002809a8273001409c419d800a0772001c00500050236002808c816b001405a4037800a00da00ac0050029050e002814281ef001407b419b800a0922048c00501210626002894c8303001413a417d800a09ca0bdc005188905de00282cc82df0014ad7416d800a0daa0b5c00503dd05a600281d282c700140e4415d800a07120abc00503390546002819a829b00140c44147800a057209fc0050561044e0028d30821f00140ab4109800a0542083c0050299040e002813e81eb0014a3640e3800a038a070c00501c1037e00280de81db00142fb40c7800a031a06bc005158102e60028b9e815f001452b40a3800a2a6a032c00500c900c6002803080eb001451d4071800a2a3a02fc0051495013e0028a02804b0014012404d800a2f72022c00515c900fe0028a94805f00145dc402b800a2a72011c00517a9006600280d68017001407b839f021208ac2014005800a002c13885ad015e039401183fd237e133c4a2858d089d004632586a91e95002e0a4800b020e000403e8271003200ac6ee91a900220c3415d802f0c02000401580af050e106c65b8180805f0c3400281cd02ee180430a8443047606840764011820e000400c802b23523774340807d001605a400280af0c02044c18f84910022598420d83f106b90066083827100021a0414e91bd003202e413891bd0b4e168418b830d0432042c03f400b84ba1e1401583711bba00ac00e85a7005e05a40d484930d0258940bb8113063e0aec221800b051d00be057830f09be0c5c1388001046a058c0268ca0802300fc099822280170044aec4005805e02bc022800501ca390a002c045001605ac002804f02de0bac0ca4005808a16b40518045001609c40bd816b02de03d412380050402065403a86e700e2017c12c87592bcd03d6022800b02de028c1cf814b04a6099a051c0230089013e2d68045805e051c339823e805f00bc208802f008a37741e0855b0aa607ec2d7800d04e20872022c00b09be17a40178ddd000200ac0778226805f03d40578001009e00bc05690991b3644d48df800b2516164c015805502fa043c14290c6805f0004027807d015e0c9c650824b05361c5415180a30016011465b8229005e4a2c19b83d319b62474ac380d281470004057804f00fa08fc07280a281eb02bc26f800b213209741cf801d089e092c650866f02dd03be2ca907d0b02003c11c40db88e20102057c0af03fe0cd2057c0af03ca00042d685a70b4201f402786810c0212dc08990e102160a8436a80db02360aec4a585c90e7608fc2c481610349036e08985a704e2086a057c0f521c207941388317061e06b493e8103000a03bc24480db0c8e04cc13b80b3015e020c005862503c1040e18b80010ede122426740f582c209c48de82a0815f28fc05f80751629028e0b381ea812f053c83740418146025c0028455003a02bc24c804102da026434481ff056e09a418b815081474fcc0024097a4e600160028db90146025c00280f51b71028e6ee8d82812f32cc6b140059b8a001404b90e1065a177204bc005250632d2002c33904d6001404c8db918fe028c6b1826f0462025c6d882a705e607e2051d0e1000b17740eb8cb50bba360c40886390146000432780991b7215cc194802b1b2e00143198dc7041a09f485b822f0f02040c7cf92eb1b6109f66dc8dc70f2e11ec23a80992596370a137cd63048a368a135c0051b8d095e0a081328423084493782570389084610884cd003a5a220a4c4d50291095e13884f3047d078e36f865103c61ea41bf42478e5200aa121c01d287502de18c80b702d207220b3c16719b506be12383e11dba411c2339052816f0c6426484a7003a0c6c0b48311002a06740e98885035e02dc28080f8835f045c05d80c3003e54ec347844115861eaa05bc1d3016e10ec1218a3b179e05d40d7924881f3007407c86c08487007c21d8bd4825f1b9c0974235877e035a113c4df069d06862a981a0844b1b5c3bd421b8b2a086a04bc571012d079e2a881328383158c12141b5899217d20d2c1690bad06862b1825682cf0a6c23d824a828b051418b922e81372b2c05b809a82b3098c0e141398ab2038208cc45d01b1043e83781c080f3192cb2982a31ce1018608b825a8047) (ReplayFast.packedGroup 6 0x6413185950daa03dc0008317061a00bc0a482110c661a7427a81f0805f0e4c20d810e804f20c4650824b05360a8c00982bb0b2a006436a830d04c6045430a822501560d62011c3170026070c099401180fa07dc0d981a70636004c4898907003e04cc87387b90046004401391c90205009e483801303ee06cc489801f0266439c3dc80230c7a050c18d843b038d00460c480108047244c0d98907003e004c0fb813321ce1ee40d3802301fe07d406c90b30ac6012a011c0c10192007c18d81f70026241c09981b31226439c3dc80990046037476580270057098400c40278026241c0fb8133003e0c6c0d9891321ce1ee404c8023002a49bc14040238286004c14480870e4e020c15284431dee3c8413285d50941007e00f830f11fd007e00f830d03ed007e00f830f004e01f40114027873e03f2011c01f12260c340098019061e0c440f3818702660564107891d04a203441e38161041a008c0138d9f1ec2022c0f990b722720a8c77b8ee70f023c5c2e08739039609e41094027923a009c22a8083054a3b9c1c591390769009e0ad864b00f20a8c779805907160f5479b837725e9008e10680990c9601e40198e69071644e4739401f803e05fc05093f50001007e0f680008037009c015801f009e050c00d819502a2000c00c91c72bc600fc8bd8070803f009c0158023062e004c00f868d061e02ba00fc143004e00ac316800703be007c47280f50972067400c81b502a1008e0a180a300460c5c009401f804e007c01540278036065400381df02860074030803f06360c4418c804f015e004c09d819b02f60be414b802c803710cc003c007004e00bc00d8509018e1ba40ec8175007a06a406a805710aa1f0438e805b033100f6003802703b200f4044802f0036031c37480d500ae21543e0871d0a1205d49da805b8632045a02bc00302a2031c0c7804dabc6006201ec007004e00bc00d8509018e1ba40ba868b10be23a4102845b01a900be01e8319005d00f6003802701aa145c01780c7086205440ca91c7061a05f2017c02f01121a540038027018e045c09d8243032a0344a11402f800e009c00981d9018e17542188151000606541d580d5022e04ec316825b19de024c0c74007805e001c18d8089062e004c06381a900c607cc06a862d0a2a00f42958431032900f68298f47293622ac0f44007807a069400d80d502a2141c345802f0006031c3748317002618b4af588010efa001c02d818f088204a40db8622805f0c5c0178012807b0c6c044402f807a0354011c62b0cd6008c026802f00ae10fc7b8805f0136017402d405f85220a5418d83a080bb194425d86750fde1ebc243831b037249040444057805e12ec373805700ba077c02f843b0a8641c4281803e80bb013402d80c700ae00bc33584cf0046047425d86e70c560a4402e923d0fde1ebc430801b0636191c04490510102174c295819480bb0b9c0314057805e19ac02684cf097618ac14887c30f7e1fac02b843b00b6194418d8647011241446a880ec80af01343158071011a4ec2026c06500ad00be017804c80af00bc03a80570876013a02bc29100ae017418790e680bb18ac25d807500be1f0c3f5866b0522191c011805d052a19da03ac08900ea1f043f1809502a2000c017802704061adc0ca4095818e093400d4075811214540178027018e015c21f84bb081206dc0a8800308620654101801b0c461f7412640578cd600bc25d862b00ea015c16e837d0fde1f1c02f8089012a009a02fc1df08761594015405780ae10ec02f4075a4860e048574023852218ac33580650c8e12ec01180c7011201d426785d520a101d6032802301120a44315866b0c8e00b409d807500ae0256162830f012901d6063829102a6199c94f813b02a2000c21895e306c254940ca839b10ca032435383fd22aa05c40e040238c5612ec03a81df100a1f0c3f580230876017c03287a508fe10fc148866b0c8e00b409d809b215e01a4921409b8876077c03a862b00e204bc046c2e7012101d60328515011210ec0154065805e0c6c026c04f0876009a017c62b05220634093813b003a00b2011c2dd06f9004e00981090046000403a8018804700bc0c6808d094e055c0a5802302ea4e54410804d016e02ca017c10900260194219802f0032471c00c801300ca035c18d804d061e02e408480230a0e05e404d84a709161efc3da91bb1479026e00c8109000201d68ca816280c30074442401f8a2a050a009c43b018a004c059816300c202fc00e80b701f2055c442852f0dd2007c0b48075110202ea03ac4a922d61f0c3df87ad0f6a0edc04e406180c2007c0b180130166055c08483ab00ea024eb1a81cd238501d60ab8061003e04248e380930bc2145405d84a900ea030c14c816903b21754215407580c2007c0ab8109238e145419d809280c30424286868b02c6004c0598075097a1efc3da80070176067c8b98169061e030a003c4c92c6a51cc1b081cd087e001c20b40138876058c0ab86e50cd6031425d8061003e140c058833906960d2404d80bf2932004c05d8651088211f43d387ef098d004e084816302ae0d8400993e3041210fc03a847d04aa12f204dc31b021219ac062816911421efc3da80cb0746026a058c43b016202f418d80be817b03ac21d80c500c2007c28184bb0212058c335949900ea)) (q (ReplayFast.packedGroup 6 0x318429a873523a60d9a006c13b0026095c09d80131ee20bfc180800d0f7207f40d7400d8a7214d427f83ab028e03a40a84005800e0024002801d001a005405b831901f200441cc8319027600540078f7102662f2c225801700c2138c38c81ba801f0c640074011827602dc48980d1030e0184226800faa3a192c0a089ee800b001c00484a7099e061400a8019001e051ca3d85150f821c743f18011003600140188429008900462b484270876023a002d491024645fc002400d899e001e0048007009a041a003c00703b2132425380190042004400681230a2e20143e18717037e009421d811f0f9d009604881370049004600880188043000c9374011abc6037a004c00b062e0c3c0048bcb04be1e54009831b0042172c157800900060064010809f0616154c2ad8317061e2f2c053825f0f2a44d400980110362068c1d98207244e0f641ff8121092a0644455811880430c3c18b8009179608f446387950026000c09983412232132433f931b0465002618b81410032002c1cf8251003a0c5c0098011000632dc65080cd0012092c19382a305360b1c03481b1085a23241b38cdb07720e2a00bc017005a0a5c6f68e8d048a3a92007c0032ba10036af18102800f006c21d80068017003c9418021001e241c0a4800d004e336c00e800b1102113c1bd83891a9a0c9a005c0270042003c483800d00160f4a013c021001e241c0a4802700021a0418580ad062610040ae402781ee010c6d780a901e10086469800f8042014c0108149004e003c01182fd014e097c31b82872d11003e01384df00420524000867f1c52003c185402789be0084006811b0e2a0602010c01d0292000c010830d004e41f445d80190226003c98d823d0271009e0a48003004e49bc2669688804f008c010830d0052073401340298292008409280b50d02008c24e81390031009e09f89e2804305040098133055a000c006807301c5005e1518476801b005c26f831b062e0504042819d001a10ec03d4017802e0c640a080170632007400c80030caa008c156820f01c1005e042801901c205348e284df001a164c0b7400d8006367a004c0fb1941000e0138003005203cc0eb8029004e000c6508009001a005c227866f0041005e1cf804707f9003601480270006000401a83fc8013002400c826304c2003401c8000801b04ac013802900060ff2004c02b0066009c0eb8009053632840068291005e00ec01e82f10eda1dac88f8733007e005c82b403f825a041401f403b804e075c004829b001a0a4401483c70092034c08280170002007401a871504960d4c66d4035873205b2017c033004e075c004803b0092034c01a802e8093075c0138ca10052000c1148f03064d00be01381d700120a6c00682910052000c08280490f161c44017812c80930064131802703ae002414d800d061a00a41e38049042e0074011824b022a08941ac90b7039e062c66d857f0215012600c8263001200341868637003a008a01dc033004e075c004829b19420034148803b007a0bc43b6876b0e6612fc01fc0d32aaa3eac1208e5a807b009c0148003005f00bc1fe403b8012009c01a4033804e075c010802703ae002414d8ca1001a0a44310846702ce034c01d8579005e08841149273064d00be00481d7004e04ac38a400d802600240eb8027005e24ec650829b052a0a8c006824b0a7a0984733402f8282004c00481d7004e328414d829505460034125861305925174015819280430074125400d838a09ec09840098012075c0138003001a00840178ce103aa4252017c029004e000c01e4021801200a4013800303ae008401e8ce1049e0744324400d801a019c3244021801224ec0108bd9043e003432440218012075c2cc8903005d002615482b303ae00a4013800306320c5c01990c70032098c13082150c16002401081db007b01441fe4033862e16540364029800619cc0874027803a4384001801903ae241c00f826304c2008c11281cf022a18541648359034e153401380d104160fe2013c1ab01cd008e15d81330025000e00190e100060504001831700463774201830d004e206c275807e804f000c18c82a7062e4fcc00080231bba100c00c82630a6a162c2748097178e383c6d3400380064da4014801904c2098c00180a5004e20c4019818702c2007484a820d00260aec1ac82cb031613d40e7403380220002014c0010032098c001802307ea0fcc013801d0022061c014810300ee00543d84029892e1ee2008c3170021000e418802700521c5400c8003238a0542001c831004e00a438a80330032000c02a826100de41bc290814f218e0e4c136400382a205540014033800200a64188ca1004e0a6c00c8567089e057c26f919502a1009e0138023075e00ac01483b300d600ca014c023004e0ebc483802b040e0eac09d830d063201fc01480510b1500ce0d88207026a1a9c09e402781c2009c00e803d004620c44838403006600be4838ca1002600bc08680fa807b17142cc80da806720c448381b10496008c15483192ba614d40b584e90762037c27c8110804f0074011883106960fc41f983671942338407d81a10025008e00e80230032098c2c680ef02ed008e01380a5019e01240c180d101fe55fc011402f80663282013c027106232842ca80190daa098c103802f0067004c0e180fa805f) (q (ReplayFast.packedGroup 2 0x140038036800b00140054007872e06b2002c00300020e7c07b8005000e0d941fe4007828a00741cf93f3000a008c00a857724aa0bd2002c0e50015000e00384cf000a007c003800900060e7c00a8311061a04ec006800f05fa059465b83d0801f0014188830d0012001c00f8015001a19fc00181730466) (ReplayFast.packedGroup 0 0x2c00180010082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34081 : (runProg 6 (evenMask 217) (s34081,get4 s34081 0) p34081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34081 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7735,(R u1 Z5 1)⟩,⟨Z917,(R Z4916 u76 76),Z917,Z917⟩,⟨(R Z1975 u118 118),(R Z5673 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6905 u92 92),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z164,(R Z4200 u84 84),Z164,Z164⟩,⟨Z1264,(R Z5035 u76 76),Z1264,Z1264⟩,⟨Z2189,(R Z5984 u92 92),Z2189,Z2189⟩,⟨(R u116 Z3105 116),Z7058,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z406,Z4480,Z406,Z406⟩,⟨(R u94 Z1480 94),(R Z5220 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2348,(R Z6344 u118 118),Z2348,Z2348⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),(R Z4771 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1825 40),Z5467,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6751,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3632,Z7391,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4016,(R Z7764 u118 118),(R u65 Z29 65)⟩,⟨Z969,(R Z4952 u76 76),Z969,Z969⟩,⟨(R u40 Z2033 40),(R Z5771 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2965,(R Z6934 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R Z4244 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1303,(R Z5059 u84 84),Z1303,Z1303⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z7101,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4610,Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2366,(R (R Z6488 u92 92) u118 118),Z2366,Z2366⟩,⟨Z3455,(R (R Z7236 u92 92) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z702,Z4818,Z702,Z702⟩,⟨(R Z1866 u104 104),Z5530,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2678 116),Z6778,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3704,Z7453,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4072 u76 76),Z7833,(R u65 Z62 65)⟩,⟨(R u22 Z1082 22),(R Z4981 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2084,Z5805,Z2084,Z2084⟩,⟨Z3006,(R Z6981 u92 92),Z3006,Z3006⟩⟩,⟨⟨Z282,Z4346,Z282,Z282⟩,⟨Z1355,Z5112,Z1355,Z1355⟩,⟨(R u48 Z2259 48),Z6152,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7135 u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4676,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1734,(R Z5275 u84 84),Z1734,Z1734⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6624 u118 118),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3515,Z7283,Z3515,Z3515⟩⟩,⟨⟨(R u15 Z735 15),Z4863,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z5563,Z1920,Z1920⟩,⟨(R u49 Z2707 49),(R Z6824 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3759,(R Z7595 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4124 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2143,(R Z5841 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z7030,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4400,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,(R Z5165 u106 106),Z1403,Z1403⟩,⟨(R Z2319 u47 47),Z6236,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),(R Z7172 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z585,(R Z4742 u76 76),Z585,Z585⟩,⟨Z1796,(R (R Z5296 u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2533 113),Z6716,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,(R Z7333 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1937 40),Z5589,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2815 63),(R Z6876 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3842,(R Z7654 u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,Z7742,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4923 u76 76) u84 84),Z926,Z926⟩,⟨(R u40 Z1980 40),Z5700,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2921 49),Z6911,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z180,(R Z4208 u84 84),Z180,Z180⟩,⟨Z1283,(R (R Z5040 u76 76) u106 106),Z1283,Z1283⟩,⟨(R Z2214 u47 47),Z6008,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3125 63),(R Z7066 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z5226 u84 84),Z1491,Z1491⟩,⟨(R u48 Z2352 48),Z6420,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R Z7215 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4777 u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1833,Z5486,Z1833,Z1833⟩,⟨Z2594,Z6756,Z2594,Z2594⟩,⟨Z3639,Z7422,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4028,Z7786,(R u65 Z34 65)⟩,⟨Z984,(R Z4964 u76 76),Z984,Z984⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5780,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2979,Z6941,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z237 65),(R Z4252 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1320 94),(R Z5064 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2243 48),Z6088,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3188,(R Z7108 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z480,Z4628,Z480,Z480⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z6552,Z2382,Z2382⟩,⟨Z3462,Z7251,Z3462,Z3462⟩⟩,⟨⟨Z706,Z4823,Z706,Z706⟩,⟨Z1896,Z5545,Z1896,Z1896⟩,⟨(R u116 Z2685 116),Z6785,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3716,Z7467,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4086 u76 76),Z7839,(R u65 Z66 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z4985 u76 76),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2125,Z5814,Z2125,Z2125⟩,⟨(R Z3015 u106 106),Z6997,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z291,Z4358,Z291,Z291⟩,⟨Z1381,Z5129,Z1381,Z1381⟩,⟨Z2276,Z6172,Z2276,Z2276⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4700,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1750,(R Z5280 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2514 49),(R Z6668 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3531,Z7289,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z748 79),(R Z4869 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1925 40),(R Z5569 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2743 113),Z6839,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3763,Z7622,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z5019 u76 76),Z1171,Z1171⟩,⟨Z2147,(R Z5850 u106 106),Z2147,Z2147⟩,⟨Z3068,Z7037,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4415,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1410,(R Z5173 u106 106),Z1410,Z1410⟩,⟨Z2329,Z6264,Z2329,Z2329⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7178,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z589,(R Z4746 u76 76),Z589,Z589⟩,⟨Z1800,(R Z5305 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2537 113),(R Z6729 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3582,(R Z7338 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4896,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1941,Z5617,Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z6884,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3858,(R Z7663 u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,Z7747,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4928 u76 76) u84 84),Z941,Z941⟩,⟨Z2016,Z5758,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6916,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4218 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1288,(R Z5045 u76 76),Z1288,Z1288⟩,⟨Z2223,Z6028,Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z7074,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5232 u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨Z3420,(R Z7225 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z682,Z4799,Z682,Z682⟩,⟨Z1848,(R Z5492 u106 106),Z1848,Z1848⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6762 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3645,(R Z7428 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,Z7803,(R u1 Z38 1)⟩,⟨Z1023,(R Z4970 u76 76),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5793,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2988,Z6970,Z2988,Z2988⟩⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1324,(R Z5070 u84 84),Z1324,Z1324⟩,⟨(R u48 Z2248 48),Z6108,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3200 u30 30),(R Z7113 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z485,Z4644,Z485,Z485⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6580,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3489,Z7256,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z716 94),Z4835,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1905,Z5550,Z1905,Z1905⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6806 u92 92),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3724,Z7485,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4096 u76 76) u106 106),(R Z7848 u118 118),(R u65 Z70 65)⟩,⟨Z1129,(R Z4992 u76 76),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z5820 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z7010,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4368,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5154,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6196,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),Z7159,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4732,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1761,(R (R Z5285 u84 84) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2525 113),Z6685,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3538,Z7299,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z755 79),Z4874,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,Z5575,Z1929,Z1929⟩,⟨(R u22 Z2762 22),Z6844,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3773,(R Z7632 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R Z4164 u106 106),Z139,Z139⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5023 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2151,Z5868,Z2151,Z2151⟩,⟨(R Z3092 u52 52),Z7043,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z353,Z4424,Z353,Z353⟩,⟨(R Z1420 u32 32),Z5185,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2339,(R Z6288 u118 118),Z2339,Z2339⟩,⟨Z3323,(R Z7186 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z620 15),Z4754,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1814,(R Z5312 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2546 49),(R Z6736 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,Z7356,Z3589,Z3589⟩⟩,⟨⟨Z864,Z4903,Z864,Z864⟩,⟨Z1955,(R Z5632 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2849 127),Z6891,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3864,(R (R Z7676 u92 92) u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,Z7758,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R (R Z4932 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2027 u104 104),Z5765,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6922,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4230 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,(R Z5050 u76 76),Z1296,Z1296⟩,⟨Z2230,Z6044,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z7081,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4586,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5238 u84 84),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u48 Z2362 48),(R Z6464 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7230 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z694 u30 30),Z4813,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u116 Z1858 116),(R Z5514 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2633 113),Z6769,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3690,(R Z7433 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u76 76),Z7811,(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R Z4974 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5799 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2992,(R Z6976 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u22 Z263 22),Z4338,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1334,(R Z5095 u106 106),Z1334,Z1334⟩,⟨(R u48 Z2253 48),Z6132,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3209,Z7128,Z3209,Z3209⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4662 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1712,(R (R Z5270 u84 84) u106 106),Z1712,Z1712⟩,⟨(R (R Z2400 u106 106) u112 112),Z6600,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),Z4859,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z5556,Z1912,Z1912⟩,⟨(R u116 (R Z2699 u84 84) 116),(R Z6819 u92 92),(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3739,(R Z7573 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4114 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z5000 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,Z5835,Z2139,Z2139⟩,⟨(R u127 Z3049 127),Z7023,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4388,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨Z2300,Z6216,Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R Z7165 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z568,(R Z4737 u76 76),Z568,Z568⟩,⟨Z1782,(R Z5291 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2529 113),(R Z6712 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,(R Z7320 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4881,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1933,Z5580,Z1933,Z1933⟩,⟨(R u22 Z2773 22),Z6858,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3829,(R Z7647 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z160,Z4188,Z160,Z160⟩,⟨Z1235,(R (R Z5029 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2155,Z5964,Z2155,Z2155⟩,⟨(R Z3096 u52 52),Z7049,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u88 Z382 88),Z4458,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1470 u30 30),(R Z5208 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2343,Z6320,Z2343,Z2343⟩,⟨Z3328,Z7192,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z4763,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1819 40),(R Z5436 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2550 49),(R Z6746 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R Z7368 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4909 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5640,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2859,(R Z6899 u118 118),Z2859,Z2859⟩,⟨Z3874,(R Z7681 u92 92),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7736,(R u1 Z6 1)⟩,⟨Z922,(R Z4918 u76 76),Z922,Z922⟩,⟨(R (R Z1976 u104 104) u118 118),Z5685,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2912,Z6907,Z2912,Z2912⟩⟩,⟨⟨Z165,(R Z4202 u84 84),Z165,Z165⟩,⟨Z1265,(R (R Z5036 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2191,Z5992,Z2191,Z2191⟩,⟨(R u116 Z3111 116),Z7062,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4484,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1481 94),(R Z5222 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 Z2349 48),Z6348,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R Z4774 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1827,Z5473,Z1827,Z1827⟩,⟨(R u113 Z2575 113),(R Z6752 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3633,Z7394,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4018,Z7765,(R u65 Z30 65)⟩,⟨Z972,(R Z4957 u76 76),Z972,Z972⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2971,Z6936,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z226 65),(R Z4246 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R Z5060 u84 84),Z1304,Z1304⟩,⟨Z2240,Z6072,Z2240,Z2240⟩,⟨Z3175,Z7102,Z3175,Z3175⟩⟩,⟨⟨Z472,Z4612,Z472,Z472⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,(R Z6492 u92 92),Z2367,Z2367⟩,⟨Z3456,(R Z7237 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u94 Z703 94),(R Z4819 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,Z5542,Z1871,Z1871⟩,⟨(R u116 Z2679 116),(R Z6781 u92 92),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3708,(R Z7459 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4074 u76 76),(R Z7835 u118 118),(R u65 Z63 65)⟩,⟨(R u22 Z1083 22),(R Z4982 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2107,Z5806,Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z6993,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z284,Z4348,Z284,Z284⟩,⟨Z1363,Z5113,Z1363,Z1363⟩,⟨(R u48 Z2260 48),Z6156,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3232 63),Z7136,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4684,Z512,Z512⟩,⟨Z1735,(R Z5276 u84 84),Z1735,Z1735⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6628,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3527,(R Z7285 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z738 15),Z4865,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1922,Z5564,Z1922,Z1922⟩,⟨(R u49 Z2719 49),(R Z6825 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3760,Z7596,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z5015 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,(R Z5842 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z7032 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4404,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,Z5167,Z1404,Z1404⟩,⟨Z2326,(R Z6245 u92 92),Z2326,Z2326⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7173,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z586,(R Z4743 u76 76),Z586,Z586⟩,⟨Z1797,(R (R Z5297 u84 84) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2534 113),(R Z6719 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3577,(R Z7334 u92 92),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1938 40),Z5593,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2826 63),Z6877,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3847,(R Z7655 u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7743,(R u1 Z18 1)⟩,⟨Z937,(R (R Z4924 u76 76) u84 84),Z937,Z937⟩,⟨(R u40 Z1981 40),Z5753,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2932 49),Z6912,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4213 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1285,(R (R Z5041 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2217,Z6012,Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),(R Z5227 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2353,Z6428,Z2353,Z2353⟩,⟨Z3413,Z7217,Z3413,Z3413⟩⟩,⟨⟨Z669,(R Z4779 u84 84),Z669,Z669⟩,⟨(R u40 Z1836 40),(R Z5488 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2607 49),Z6758,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3641,(R Z7424 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z4032,(R Z7789 u118 118),Z35⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4966 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u40 Z2040 40),Z5787,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2981,Z6942,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),Z4314,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1321 94),(R Z5065 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2245,(R Z6096 u118 118),Z2245,Z2245⟩,⟨Z3194,(R Z7109 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z482,Z4632,Z482,Z482⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2383,Z6556,Z2383,Z2383⟩,⟨Z3465,Z7252,Z3465,Z3465⟩⟩,⟨⟨(R u94 Z707 94),Z4824,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1899,Z5546,Z1899,Z1899⟩,⟨(R u116 Z2687 116),Z6788,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3718,(R Z7477 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u76 76),(R Z7842 u118 118),(R u65 Z67 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4988 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R Z2130 u106 106),Z5816,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3016 u106 106),(R Z6999 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4360,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1382,Z5135,Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u112 112),Z6176,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z7148,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4708,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1751,(R Z5282 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2515 49),Z6672,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3533,(R Z7292 u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z750 79),Z4870,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1926 40),(R Z5570 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2744 113),Z6840,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3764,(R Z7625 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z5020 u76 76),Z1174,Z1174⟩,⟨Z2148,(R Z5851 u106 106),Z2148,Z2148⟩,⟨Z3071,Z7038,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4416,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R Z5175 u106 106),Z1414,Z1414⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨Z590,(R Z4748 u76 76),Z590,Z590⟩,⟨Z1809,(R Z5306 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z6731,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3585,(R Z7339 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4897,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z5618 u106 106),Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z6886,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3860,(R (R Z7665 u92 92) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u84 84),Z7754,(R u65 Z22 65)⟩,⟨Z943,(R (R Z4929 u76 76) u84 84),Z943,Z943⟩,⟨Z2019,Z5759,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6917,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4224 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1290,(R Z5046 u76 76),Z1290,Z1290⟩,⟨Z2224,Z6032,Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z7077,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4560,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1533 94),(R Z5233 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 Z2359 48),(R Z6456 u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3432,Z7226,Z3432,Z3432⟩⟩,⟨⟨Z689,Z4804,Z689,Z689⟩,⟨(R u116 Z1852 116),(R Z5493 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6763,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3647,(R Z7429 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,Z7804,(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),(R Z4971 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5794,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2989,(R Z6972 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u22 Z250 22),Z4322,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u94 Z1331 94),(R Z5071 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 Z2249 48),Z6112,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3201 u30 30),(R Z7114 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z491,Z4648,Z491,Z491⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6584,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3493,Z7260,Z3493,Z3493⟩⟩,⟨⟨(R u94 Z717 94),Z4841,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1906,Z5551,Z1906,Z1906⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6813,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3729,(R Z7488 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4098 u76 76),(R Z7851 u118 118),(R u65 Z71 65)⟩,⟨(R Z1150 u24 24),(R Z4993 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,(R Z5822 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z7011,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4370,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5157,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6200,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7161 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4733 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),(R Z5287 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),Z6688,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3539,Z7302,Z3539,Z3539⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4875,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1930,Z5576,Z1930,Z1930⟩,⟨Z2767,(R Z6846 u118 118),Z2767,Z2767⟩,⟨Z3813,(R Z7643 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R u88 Z1218 88),(R Z5026 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2152,Z5872,Z2152,Z2152⟩,⟨(R Z3093 u52 52),Z7044,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u40 Z360 40),Z4432,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2340,Z6292,Z2340,Z2340⟩,⟨Z3324,Z7187,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4759,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z5424 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2547 49),Z6738,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3591,Z7357,Z3591,Z3591⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4904 u76 76) u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1957,(R Z5635 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2850 127),Z6895,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3866,(R Z7677 u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,Z7759,(R u65 Z26 65)⟩,⟨(R Z965 u84 84),(R (R Z4934 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2028 u104 104),Z5767,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6926,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4232 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1297,(R Z5054 u76 76),Z1297,Z1297⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7095 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5240 u84 84) u106 106),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u48 Z2363 48),(R Z6472 u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,(R Z7232 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z695 u30 30),Z4814,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1859,Z5515,Z1859,Z1859⟩,⟨(R u113 Z2634 113),Z6774,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3691,Z7445,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4066 u76 76),(R Z7813 u118 118),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R Z4976 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5800 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2995,(R Z6977 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u22 Z267 22),Z4340,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1338 u92 92),Z5102,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2254 48),Z6136,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u94 Z3210 94),Z7131,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4664 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1729,(R Z5271 u84 84),Z1729,Z1729⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,Z7279,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),Z4860,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1913,Z5557,Z1913,Z1913⟩,⟨Z2700,(R Z6820 u92 92),Z2700,Z2700⟩,⟨Z3745,(R (R Z7576 u92 92) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4116 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R Z5001 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2140,Z5836,Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z7025 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4392,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1397,Z5162,Z1397,Z1397⟩,⟨(R Z2316 u47 47),Z6220,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3260 127),Z7166,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R Z4738 u76 76),Z579,Z579⟩,⟨Z1787,(R (R Z5292 u84 84) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2530 113),Z6713,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z7327,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,Z5584,Z1934,Z1934⟩,⟨Z2774,(R Z6861 u118 118),Z2774,Z2774⟩,⟨Z3830,(R Z7648 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,(R Z4194 u84 84),Z161,Z161⟩,⟨Z1236,(R Z5030 u76 76),Z1236,Z1236⟩,⟨Z2156,Z5968,Z2156,Z2156⟩,⟨(R Z3097 u52 52),(R Z7051 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u88 Z385 88),Z4460,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1471 u30 30),(R Z5214 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨Z3351,Z7193,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),Z4765,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1820,(R Z5447 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2551 49),Z6747,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,(R Z7386 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4912 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1972 u104 104),Z5652,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2862 40),Z6900,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3875,(R (R Z7683 u92 92) u118 118),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,Z7737,(R u1 Z8 1)⟩,⟨Z923,(R Z4919 u76 76),Z923,Z923⟩,⟨Z1977,(R Z5690 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z6908,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z167,(R Z4204 u84 84),Z167,Z167⟩,⟨Z1273,(R (R Z5037 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2193,Z5996,Z2193,Z2193⟩,⟨(R (R Z3120 u92 92) u128 128),Z7063,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4488 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),(R Z5223 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2350 48),(R Z6404 u92 92),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R Z7200 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z4775 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1829 40),(R Z5474 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2576 113),Z6754,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3635,(R Z7411 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4020,(R Z7768 u118 118),(R u65 Z31 65)⟩,⟨Z973,(R (R Z4959 u76 76) u106 106),Z973,Z973⟩,⟨(R u40 Z2037 40),(R Z5773 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2977,Z6937,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z227 65),(R Z4248 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,(R Z5061 u84 84),Z1308,Z1308⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z3177,(R Z7105 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z475,Z4620,Z475,Z475⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5248 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,Z6536,Z2368,Z2368⟩,⟨Z3458,Z7248,Z3458,Z3458⟩⟩,⟨⟨Z704,Z4820,Z704,Z704⟩,⟨Z1885,Z5543,Z1885,Z1885⟩,⟨(R u116 Z2681 116),Z6783,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3710,Z7463,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4076 u76 76),Z7836,(R u65 Z64 65)⟩,⟨(R u22 Z1086 22),(R Z4983 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,Z5808,Z2108,Z2108⟩,⟨Z3013,Z6995,Z3013,Z3013⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨Z1364,Z5118,Z1364,Z1364⟩,⟨(R u48 Z2261 48),(R Z6164 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3233 63),Z7139,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4686,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1736,(R Z5277 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2509 49),Z6656,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3528,Z7286,Z3528,Z3528⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4867,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1923,(R Z5566 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R (R Z6827 u92 92) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3761,Z7604,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1165 88),(R Z5016 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2145,(R Z5844 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z7033,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4413,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1408,Z5169,Z1408,Z1408⟩,⟨Z2327,(R Z6248 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3269 63),Z7175,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z587,(R (R Z4744 u76 76) u106 106),Z587,Z587⟩,⟨Z1798,(R Z5301 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2535 113),Z6721,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,(R Z7335 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1939 40),Z5608,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2834 127),(R Z6879 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3848,(R (R Z7658 u92 92) u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7744,(R u65 Z19 65)⟩,⟨Z938,(R (R Z4925 u76 76) u84 84),Z938,Z938⟩,⟨(R u40 Z1984 40),(R Z5754 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2940 113),Z6913,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4214 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1286,(R Z5042 u76 76),Z1286,Z1286⟩,⟨Z2218,Z6016,Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z7069,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4512,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5228 u84 84) u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2354,Z6436,Z2354,Z2354⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4781 u84 84),Z671,Z671⟩,⟨Z1846,(R Z5489 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2610 49),Z6759,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7425 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4038,(R Z7792 u118 118),(R u1 Z36 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4967 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5789 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2984,Z6945,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),Z4316,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R (R Z5066 u84 84) u106 106),Z1322,Z1322⟩,⟨Z2246,Z6100,Z2246,Z2246⟩,⟨Z3198,(R Z7110 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z483,Z4638,Z483,Z483⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5253 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,(R Z6564 u118 118),Z2384,Z2384⟩,⟨Z3467,Z7253,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z714 94),Z4825,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1900,Z5548,Z1900,Z1900⟩,⟨(R u116 Z2690 116),Z6789,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3719,(R Z7481 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u76 76),(R Z7844 u118 118),(R u65 Z68 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4989 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2131 u106 106),(R Z5817 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3017 u106 106),Z7000,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z295,Z4362,Z295,Z295⟩,⟨Z1387,Z5148,Z1387,Z1387⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6184,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),Z7151,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4724,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1759 u106 106),(R Z5283 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2518 49),Z6676,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z751 79),Z4871,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1927 40),(R Z5571 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2745 113),Z6842,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3765,Z7626,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1181 u95 95),(R Z5021 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2149,(R Z5852 u106 106),Z2149,Z2149⟩,⟨Z3084,Z7040,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z346 79),Z4420,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1416 u32 32),(R Z5176 u106 106),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2331,Z6276,Z2331,Z2331⟩,⟨Z3318,Z7183,Z3318,Z3318⟩⟩,⟨⟨Z591,(R Z4749 u76 76),Z591,Z591⟩,⟨Z1812,(R Z5310 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2540 113),Z6732,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3586,(R (R Z7341 u92 92) u118 118),Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4901,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,Z5623,Z1943,Z1943⟩,⟨(R u127 Z2846 127),Z6888,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3861,(R Z7673 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u84 84),Z7755,(R u65 Z23 65)⟩,⟨Z960,(R (R (R Z4930 u76 76) u84 84) u106 106),Z960,Z960⟩,⟨(R Z2024 u104 104),Z5760,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6919,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4226 u84 84) u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1291,(R Z5048 u76 76),Z1291,Z1291⟩,⟨Z2225,Z6036,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z7078,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4562 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),(R Z5234 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 Z2360 48),(R Z6460 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R Z7228 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u30 30),Z4805,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1853,Z5511,Z1853,Z1853⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6764,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3661,(R Z7430 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4054 u76 76) u84 84),Z7807,(R u1 Z40 1)⟩,⟨Z1065,(R (R Z4972 u76 76) u106 106),Z1065,Z1065⟩,⟨(R u40 Z2046 40),(R Z5796 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2990,(R Z6973 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u22 Z259 22),Z4332,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u94 Z1332 94),(R Z5072 u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2251,Z6120,Z2251,Z2251⟩,⟨(R Z3202 u30 30),(R (R Z7116 u92 92) u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z502,(R Z4652 u106 106),Z502,Z502⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5268 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6588,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3495,(R Z7263 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),(R Z4842 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1907,(R Z5552 u106 106),Z1907,Z1907⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z6816 u118 118),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3733,(R Z7568 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R Z4100 u76 76),Z87,Z87⟩,⟨(R Z1151 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2137,Z5826,Z2137,Z2137⟩,⟨(R u63 Z3037 63),Z7012,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4372,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5158 u106 106),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6204,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7162,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4734 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1763 u106 106),(R Z5289 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),(R Z6696 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,Z7303,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),(R Z4876 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,Z5578,Z1931,Z1931⟩,⟨(R u22 Z2768 22),Z6847,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3823,(R Z7644 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,Z4172,Z158,Z158⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5027 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2153,Z5956,Z2153,Z2153⟩,⟨Z3094,Z7047,Z3094,Z3094⟩⟩,⟨⟨(R u40 Z366 40),Z4440,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1468 u30 30),Z5190,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2341,Z6300,Z2341,Z2341⟩,⟨Z3325,Z7189,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4760,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z5429,Z1817,Z1817⟩,⟨(R u49 Z2548 49),Z6742,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3593,(R Z7360 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z888,(R Z4907 u76 76),Z888,Z888⟩,⟨Z1959,(R Z5636 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2852 127),Z6896,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3868,(R Z7678 u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R Z7761 u118 118),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z4935 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R Z5768 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6927,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4234 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z5055 u76 76),Z1298,Z1298⟩,⟨Z2236,(R Z6056 u92 92),Z2236,Z2236⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R Z4596 u106 106),Z459,Z459⟩,⟨(R u94 Z1545 94),(R Z5241 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u48 Z2364 48),(R Z6476 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,(R Z7233 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z696 u30 30),Z4816,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u116 Z1860 116),Z5518,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2635 113),Z6775,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,Z7448,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4068 u76 76),Z7814,(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z4977 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2053 40),(R Z5801 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3002,(R Z6978 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z275,(R Z4342 u106 106),Z275,Z275⟩,⟨Z1341,Z5107,Z1341,Z1341⟩,⟨(R u48 Z2255 48),Z6140,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u94 Z3213 94),Z7132,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4668 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1730,(R Z5272 u84 84),Z1730,Z1730⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6612,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3508,(R Z7281 u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z731 15),(R Z4861 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,Z5558,Z1918,Z1918⟩,⟨(R u49 Z2701 49),(R Z6821 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3756,(R Z7577 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4120 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R Z5012 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,Z5837,Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z7026,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4394 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,Z5163,Z1398,Z1398⟩,⟨(R Z2317 u47 47),(R Z6228 u118 118),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7168 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z580,(R Z4739 u76 76),Z580,Z580⟩,⟨Z1788,(R (R Z5293 u84 84) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2531 113),Z6714,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3560,(R Z7330 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4883 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1935 40),Z5585,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2806,Z6870,Z2806,Z2806⟩,⟨Z3831,(R (R Z7650 u92 92) u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z162,(R Z4196 u84 84),Z162,Z162⟩,⟨Z1259,(R Z5033 u76 76),Z1259,Z1259⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨(R u116 Z3099 116),Z7052,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u88 Z391 88),Z4466,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1478 94),(R (R Z5215 u84 84) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2345,Z6332,Z2345,Z2345⟩,⟨Z3352,Z7194,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6748,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩,⟨⟨(R Z914 u84 84),(R Z4913 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5663,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u40 Z2873 40),Z6901,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3876,(R Z7684 u92 92),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7740,(R u1 Z9 1)⟩,⟨Z925,(R Z4920 u76 76),Z925,Z925⟩,⟨(R u40 Z1978 40),(R Z5692 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2920 49),Z6909,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z174,(R Z4206 u84 84),Z174,Z174⟩,⟨Z1282,(R (R Z5039 u76 76) u106 106),Z1282,Z1282⟩,⟨(R Z2212 u47 47),Z6000,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3124,Z7064,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),Z4492,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1483 94),(R Z5225 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2351 48),Z6416,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,Z7201,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R Z4776 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1831 40),(R Z5481 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2577 113),Z6755,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3637,Z7415,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u106 106),Z7770,(R u65 Z32 65)⟩,⟨Z978,(R Z4960 u76 76),Z978,Z978⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5777,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2978,Z6938,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),(R Z4250 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1319 94),(R Z5063 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨Z3182,Z7106,Z3182,Z3182⟩⟩,⟨⟨Z478,(R Z4624 u106 106),Z478,Z478⟩,⟨Z1659,(R Z5249 u84 84),Z1659,Z1659⟩,⟨Z2373,Z6548,Z2373,Z2373⟩,⟨Z3460,Z7249,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z705 94),Z4821,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1894,(R Z5544 u106 106),Z1894,Z1894⟩,⟨(R u116 Z2684 116),Z6784,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3713,(R Z7466 u118 118),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u76 76),(R Z7838 u118 118),(R u65 Z65 65)⟩,⟨(R u22 Z1095 22),(R (R Z4984 u76 76) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2121,Z5810,Z2121,Z2121⟩,⟨(R Z3014 u106 106),Z6996,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z288,Z4352,Z288,Z288⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨Z2266,Z6168,Z2266,Z2266⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1737,(R (R Z5278 u84 84) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2511 49),Z6660,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3530,(R Z7288 u118 118),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z747 79),Z4868,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,(R Z5567 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2739 113),(R Z6828 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3762,Z7611,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5018 u76 76),Z1167,Z1167⟩,⟨Z2146,(R Z5846 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z7036 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4414,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1409,Z5170,Z1409,Z1409⟩,⟨Z2328,Z6256,Z2328,Z2328⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7176 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z588,(R Z4745 u76 76),Z588,Z588⟩,⟨Z1799,(R Z5304 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2536 113),Z6726,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,(R Z7337 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4892,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1940 40),Z5611,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2837 127),Z6880,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,(R Z7662 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R Z7746 u118 118),(R u65 Z20 65)⟩,⟨Z940,(R (R Z4927 u76 76) u84 84),Z940,Z940⟩,⟨Z2015,Z5756,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6915 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4216 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1287,(R Z5044 u76 76),Z1287,Z1287⟩,⟨Z2219,(R Z6024 u118 118),Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R Z7070 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4554,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5230 u84 84),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2355,(R Z6444 u118 118),Z2355,Z2355⟩,⟨Z3418,Z7222,Z3418,Z3418⟩⟩,⟨⟨Z676,(R Z4782 u84 84),Z676,Z676⟩,⟨(R u116 Z1847 116),(R Z5491 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6760,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3644,(R Z7426 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,Z7793,(R u1 Z37 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4969 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u40 Z2042 40),Z5790,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2986,(R Z6959 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨Z1323,(R Z5068 u84 84),Z1323,Z1323⟩,⟨(R u48 Z2247 48),Z6104,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3199 u30 30),(R Z7112 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z484,Z4640,Z484,Z484⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2394,Z6568,Z2394,Z2394⟩,⟨Z3488,(R Z7255 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z715,(R Z4831 u106 106),Z715,Z715⟩,⟨Z1901,Z5549,Z1901,Z1901⟩,⟨(R u116 Z2694 116),(R Z6791 u118 118),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3722,(R Z7484 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4094 u76 76) u106 106),Z7845,(R u65 Z69 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4990 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z2133 u106 106),(R Z5818 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R Z7007 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),Z4366,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5150 u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6188 u92 92),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7158,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4728,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1760 u106 106),(R Z5284 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),(R Z6684 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7295 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),Z4873,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1928 40),Z5574,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2750 u118 118),Z6843,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3771,Z7629,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5022 u76 76) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2150,Z5860,Z2150,Z2150⟩,⟨Z3087,(R Z7041 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z349,Z4422,Z349,Z349⟩,⟨Z1418,(R Z5177 u106 106),Z1418,Z1418⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨Z3320,Z7184,Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4750 u76 76),Z618,Z618⟩,⟨Z1813,(R Z5311 u84 84),Z1813,Z1813⟩,⟨Z2541,Z6735,Z2541,Z2541⟩,⟨Z3587,(R Z7342 u92 92),Z3587,Z3587⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4902,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z5624,Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R Z6889 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3863,(R Z7674 u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R Z7757 u118 118),(R u65 Z24 65)⟩,⟨Z961,(R (R Z4931 u76 76) u84 84),Z961,Z961⟩,⟨(R Z2025 u104 104),(R Z5761 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6920 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4228 u84 84) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,(R Z5049 u76 76),Z1292,Z1292⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z7080 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4580,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5237 u84 84),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u48 Z2361 48),(R Z6461 u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7229 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z693,(R Z4806 u106 106),Z693,Z693⟩,⟨(R u116 Z1854 116),Z5512,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2632 113),(R Z6767 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3663,(R (R Z7432 u92 92) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4056 u76 76) u84 84),(R Z7810 u118 118),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R Z4973 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5797 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2991,(R Z6974 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u22 Z261 22),Z4336,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u94 Z1333 94),Z5093,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2252,(R Z6124 u92 92),Z2252,Z2252⟩,⟨(R Z3203 u30 30),(R Z7117 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4656 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2398 u112 112),(R Z6596 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3496,Z7264,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),Z4846,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z5554,Z1911,Z1911⟩,⟨(R u116 (R Z2698 u84 84) 116),Z6817,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3735,(R Z7569 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4112 u76 76),Z88,Z88⟩,⟨(R Z1153 u24 24),(R Z4999 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2138,Z5831,Z2138,Z2138⟩,⟨(R u127 Z3045 127),(R Z7014 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R Z1393 u95 95),Z5159,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z7163,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4736 u76 76),Z567,Z567⟩,⟨Z1765,(R Z5290 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z6700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7305 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,Z5579,Z1932,Z1932⟩,⟨(R u22 Z2769 22),Z6851,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3826,(R Z7646 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z159,Z4180,Z159,Z159⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5028 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2154,Z5960,Z2154,Z2154⟩,⟨(R Z3095 u52 52),Z7048,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4444 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1469 u30 30),Z5192,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨Z3326,(R Z7190 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z4761 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨(R u49 Z2549 49),Z6743,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3594,Z7361,Z3594,Z3594⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4908 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1968,(R Z5637 u106 106),Z1968,Z1968⟩,⟨Z2855,Z6897,Z2855,Z2855⟩,⟨Z3873,(R (R Z7680 u92 92) u118 118),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,Z7762,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z4936 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5769 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2961,(R Z6930 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1302,(R Z5056 u76 76),Z1302,Z1302⟩,⟨Z2237,Z6064,Z2237,Z2237⟩,⟨(R u127 Z3165 127),Z7098,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,Z4604,Z460,Z460⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5244 u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2365,(R Z6480 u92 92),Z2365,Z2365⟩,⟨Z3454,(R Z7234 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R Z697 u30 30),Z4817,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u116 Z1864 116),Z5529,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2636 113),(R Z6777 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3703,(R Z7451 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4070 u76 76),(R Z7817 u118 118),(R u1 Z45 1)⟩,⟨Z1075,(R Z4978 u76 76),Z1075,Z1075⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨Z3004,(R (R Z6980 u92 92) u118 118),Z3004,Z3004⟩⟩,⟨⟨Z277,(R Z4344 u106 106),Z277,Z277⟩,⟨Z1343,(R Z5108 u106 106),Z1343,Z1343⟩,⟨Z2258,Z6148,Z2258,Z2258⟩,⟨(R u94 Z3222 94),Z7133,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4672 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1733,(R Z5274 u84 84),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6616,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3510,Z7282,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),Z4862,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,(R Z5559 u106 106),Z1919,Z1919⟩,⟨(R u49 Z2706 49),(R Z6823 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3758,Z7592,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4122 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),(R Z5013 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2142,(R Z5840 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z7029 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4396 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1402,Z5164,Z1402,Z1402⟩,⟨(R Z2318 u47 47),Z6232,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3265 63),Z7169,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z581,(R Z4741 u76 76),Z581,Z581⟩,⟨Z1789,(R (R Z5295 u84 84) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2532 113),Z6715,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,Z7331,Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4884 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1936 40),Z5586,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2814 63),Z6873,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3832,(R Z7651 u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z163,(R Z4198 u84 84),Z163,Z163⟩,⟨Z1260,(R Z5034 u76 76),Z1260,Z1260⟩,⟨Z2159,(R Z5981 u92 92),Z2159,Z2159⟩,⟨Z3100,(R Z7056 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4468,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u94 Z1479 94),(R Z5219 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3355,Z7196,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z647 79),(R Z4770 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1823 40),(R Z5466 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6749,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3620,(R Z7390 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4914 u76 76) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5669,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6904,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3877,(R (R Z7687 u92 92) u118 118),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34081 ok34081)
