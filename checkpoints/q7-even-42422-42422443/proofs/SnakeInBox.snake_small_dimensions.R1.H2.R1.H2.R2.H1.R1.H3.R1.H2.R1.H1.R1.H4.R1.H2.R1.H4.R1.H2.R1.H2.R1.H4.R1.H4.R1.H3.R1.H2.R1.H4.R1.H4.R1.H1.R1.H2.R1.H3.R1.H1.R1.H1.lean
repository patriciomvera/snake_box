import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 891820484734795844) (lf 57349)) (node (lf 4362346521) (lf 13691805760) (lf 93462515236884) (lf 4362346521)) (node (lf 130305886822541) (lf 8264961085922410414108) (lf 1044949476316086346) (lf 130305886822541)) (node (lf 111830139851395719213236274) (lf 9150566955237920948296) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9740205143286557491204) (lf 3506545) (lf 127557308317791) (lf 9740205143286557491204)) (node (lf 63225878437907) (lf 83567178874896) (lf 7305676356389798494246) (lf 63225878437907)) (node (lf 16711950551) (lf 102258876825646) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 1004403881100640264) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1812111379) (lf 107212584632344) (lf 765686707470549000) (lf 1812111379)) (node (lf 67624059232283) (lf 138552156323856) (lf 1062947375842558002) (lf 67624059232283)) (node (lf 1892581) (lf 12080513088) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 122607492284436) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 119857706909742) (lf 9003056017858387312648) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 900803493190172696) (lf 1098986069003108412) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 900822184887844922) (lf 16712016101) (lf 16712016101)) (node (lf 3490077) (lf 105014769713194) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3162451) (lf 1044957722250641476) (lf 1204363)) (node (lf 19596607492) (lf 927851487487967304) (lf 1062950674377408532) (lf 19596607492)) (node (lf 131405532717255) (lf 1134992876326354972) (lf 129756331606108) (lf 131405532717255)) (node (lf 1675407239156768868) (lf 1117012568046501978) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5033517067) (lf 3219847) (lf 1062972121699680338) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 1008892084880637968) (lf 7748515307749944885286) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 138546787123246) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 122604674056200) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243006692703223812) (lf 1008895936929988632) (lf 7305739390291907379208) (lf 1243006692703223812)) (node (lf 68723839311931) (lf 6862891440528599253016) (lf 9003056040948131495986) (lf 68723839311931)) (node (lf 7315726437) (lf 136353133527160) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 13960208404) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069837) (lf 109963242963011) (lf 828739301277106188) (lf 51129237069837)) (node (lf 57729259970569) (lf 1008918476918358040) (lf 1062964968028782652) (lf 57729259970569)) (node (lf 15772246187) (lf 9298276008120105762874) (lf 15772246187) (lf 15772246187)) (node (lf 3309863) (lf 1004418177570586674) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 108864469696582) (lf 9463472261)) (node (lf 15637733513) (lf 963883583041880142) (lf 1062957271447273492) (lf 15637733513)) (node (lf 1728595) (lf 8265069172313467502620) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 9298140915524447191126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1206980094371930122) (lf 13691543619) (lf 1099005865245966440) (lf 1206980094371930122)) (node (lf 65424633159703) (lf 109963242962960) (lf 8560118005998136262698) (lf 65424633159703)) (node (lf 68725987057693) (lf 1135020364117164078) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 1004400582834143244) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159251) (lf 107212853215260) (lf 7305793433487435923464) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 963853888912736280) (lf 8707746009480191049784) (lf 96718788228421268288241696)) (node (lf 1099008067021611204) (lf 138550545711216) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 134153237331988) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 138550545711171) (lf 1098955282677465100) (lf 87971467575436)) (node (lf 13490495625) (lf 9150593950447406153752) (lf 8707773037675025088580) (lf 13490495625)) (node (lf 15906676941) (lf 113257214492736) (lf 15906676941) (lf 15906676941)) (node (lf 3309875) (lf 1004411580903374904) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 111063492952138) (lf 13355786375)) (node (lf 1941675) (lf 1135026965952036954) (lf 13959397396) (lf 1941675)) (node (lf 16376283332) (lf 12080119854) (lf 16376283332) (lf 16376283332)) (node (lf 16577781975) (lf 108864469721158) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 109964249595920) (lf 801715503818244104) (lf 3154239495)) (node (lf 1405158271937331224) (lf 109955995140112) (lf 9002902914162754109482) (lf 1405158271937331224)) (node (lf 1585337444088922204) (lf 100067638640694) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105000128748) (lf 1004418175020449804) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 8560199052099731406856) (lf 10268893321)) (node (lf 11953940559313576148996) (lf 1116991673835913240) (lf 1098992670636671032) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 900819988549009462) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 945847187588923430) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 900827140340645946) (lf 1098992667683880972) (lf 1826977)) (node (lf 120410282221707) (lf 1134992876326207516) (lf 8560199086184591867974) (lf 120410282221707)) (node (lf 70926084186217) (lf 963882483865796680) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375425) (lf 107764957872188) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 1004413780731969604) (lf 155655)) (node (lf 6510092321) (lf 119857706909760) (lf 828760191729549332) (lf 6510092321)) (node (lf 1062962225558880396) (lf 918836589034422300) (lf 8707809069770579001418) (lf 1062962225558880396)) (node (lf 16443662515) (lf 9298167929425630068808) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004101) (lf 3178869) (lf 129757339058284) (lf 13490004101)) (node (lf 100617462112403) (lf 1008889885857349648) (lf 7231952430489609371686) (lf 100617462112403)) (node (lf 16711868569) (lf 1008908577555300398) (lf 16711868569) (lf 16711868569)) (node (lf 16712114409) (lf 891817738707189768) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422773267) (lf 837759151089598488) (lf 765686709618032648) (lf 3422773267)) (node (lf 67623924883483) (lf 1117010363385823248) (lf 882803389674061874) (lf 67623924883483)) (node (lf 1876131) (lf 927851486481334344) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 6375833620) (lf 2023647) (lf 2023647))) (node (node (lf 12550643867) (lf 10939662382) (lf 882782497342128140) (lf 12550643867)) (node (lf 127008023109831) (lf 981868287690801176) (lf 1044943972181000252) (lf 127008023109831)) (node (lf 8255283307) (lf 102262098100282) (lf 8255283307) (lf 8255283307)) (node (lf 3473695) (lf 1062954526829281322) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 1062972120760156228) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 1008916280780783688) (lf 111055640952852) (lf 56628003266567)) (node (lf 8781650092566125265038) (lf 8265042150715703230492) (lf 1099008065410072684) (lf 8781650092566125265038)) (node (lf 16980549875) (lf 1135030265090900064) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624254603) (lf 3506557) (lf 127556167467100) (lf 13624254603)) (node (lf 134152768102578) (lf 12079972368) (lf 7748524314949199642662) (lf 134152768102578)) (node (lf 67626072694811) (lf 981894675969933358) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 1062954524547579912) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 1116982327987077144) (lf 8560117987306438590472) (lf 1677910035)) (node (lf 1423205656265465914) (lf 8043483061248158040088) (lf 114361557811256) (lf 1423205656265465914)) (node (lf 7852630117) (lf 1117005969366122574) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 115455096930324) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129505521685) (lf 117660831875158) (lf 7748461250260765179916) (lf 51129505521685)) (node (lf 13490512069) (lf 7896134288639582126104) (lf 134148203970620) (lf 13490512069)) (node (lf 68727060930661) (lf 981894675969933376) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 1044957721042681906) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3293533) (lf 1044943972181205062) (lf 1105927)) (node (lf 127555698213000) (lf 1135020368882270286) (lf 945864778902454292) (lf 127555698213000)) (node (lf 12470404365078690807826) (lf 8043744272225569259548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 9150593986731289870426) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093899) (lf 107212584452112) (lf 1099008059235991647) (lf 112710479093899)) (node (lf 100617327796375) (lf 12080513040) (lf 1044928579018129450) (lf 100617327796375)) (node (lf 12839492374438441861148) (lf 1008926169741606958) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 882810539720867852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 112163273539612) (lf 882780299929878536) (lf 14429905047)) (node (lf 565315) (lf 1116976278525034520) (lf 8560181064089500958776) (lf 565315)) (node (lf 7047274567) (lf 7896044233139708969014) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 860285396503117862) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 107214598045750) (lf 882782498953134092) (lf 270359)) (node (lf 128107132035209) (lf 9298275989428408090648) (lf 1062963874422947908) (lf 128107132035209)) (node (lf 7584211051) (lf 117655261069376) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 122609506648120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1062960575552520266) (lf 13355901063)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 115454895603732) (lf 25841409253391)) (node (lf 65426781003799) (lf 117659824472110) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 127558314950719) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 117660831105040) (lf 891787497707831304) (lf 13892706443)) (node (lf 101717107974297) (lf 123151745286160) (lf 1098992669697146922) (lf 101717107974297)) (node (lf 17248821457) (lf 112162669756474) (lf 17248821457) (lf 17248821457)) (node (lf 1056879) (lf 122604942491660) (lf 1056879) (lf 1056879))) (node (node (lf 12416458905) (lf 107214597963822) (lf 114358336847880) (lf 12416458905)) (node (lf 13490495621) (lf 918834389742698520) (lf 1062950674377703480) (lf 13490495621)) (node (lf 62129454243913) (lf 981896881167351862) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 1044957720237375526) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 981891933633462330) (lf 9002956940865608237068) (lf 1826971)) (node (lf 8634004080183119200394) (lf 112162266906652) (lf 1062963874557165638) (lf 8634004080183119200394)) (node (lf 1657395039200723048) (lf 1117004871196672072) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506497) (lf 111057050353724) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 945863686705791044) (lf 1138821)) (node (lf 123156108116120) (lf 10939662400) (lf 101159096746004) (lf 123156108116120)) (node (lf 43435743043599) (lf 900805692213428252) (lf 1098989367538188362) (lf 43435743043599)) (node (lf 16846315699) (lf 963883583645859918) (lf 16846315699) (lf 16846315699))) (node (node (lf 1006739467) (lf 3252619) (lf 115461539463250) (lf 1006739467)) (node (lf 133602810945683) (lf 85764994203664) (lf 828753597075750950) (lf 133602810945683)) (node (lf 2040009) (lf 109955995140142) (lf 2040009) (lf 2040009)) (node (lf 9445854497302812360888) (lf 114362028195848) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 107212584779800) (lf 801715504489578504) (lf 14161207443)) (node (lf 138001260109995) (lf 1117015860944044048) (lf 936857586090164274) (lf 138001260109995)) (node (lf 1892515) (lf 109963243290696) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 107758515421204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 138549404860462) (lf 76971988123660) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 1134990677303099416) (lf 1044946171204288572) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 9298059835337991585850) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 97862910705714) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73733) (lf 3424599) (lf 909835989198389318) (lf 73733)) (node (lf 15503646887) (lf 1117002671837872200) (lf 127550328635412) (lf 15503646887)) (node (lf 123709085573321) (lf 927853683893977116) (lf 8707908153360427843666) (lf 123709085573321)) (node (lf 139104933028021) (lf 8265105228598277226574) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624369291) (lf 3408255) (lf 129749620613212) (lf 13624369291)) (node (lf 31339772796967) (lf 13690585104) (lf 8707809049979369701414) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 1135017065582231598) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250171) (lf 1099000913752653832) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 107212853067804) (lf 891787497708158984) (lf 3691175955)) (node (lf 532543) (lf 9297861658262689251352) (lf 1062950674377441336) (lf 532543)) (node (lf 958565) (lf 1008926175378800730) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 14966030356) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 123158390014048) (lf 9002839847275296391180) (lf 51131384569877)) (node (lf 128107132035271) (lf 8043744270026546003992) (lf 7453376426261984362564) (lf 128107132035271)) (node (lf 1639378441600868458) (lf 1135017065582231616) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408175) (lf 1098983324385181746) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 1098987173548294214) (lf 4764803079)) (node (lf 1342130966965370923) (lf 117658683834454) (lf 1098987168514752532) (lf 1342130966965370923)) (node (lf 14430134419) (lf 9150566931048665137180) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1135030259722092640) (lf 7986798679) (lf 7986798679))) (node (node (lf 13758472325) (lf 12080930832) (lf 7231754255613330292744) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 900819985864507408) (lf 936856486041649194) (lf 9076653869361651925142)) (node (lf 778331) (lf 1135030259721961518) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 891789698409218060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759301641) (lf 981874339434151964) (lf 936857583271591944) (lf 31337759301641)) (node (lf 1614019) (lf 98966247571480) (lf 909828285973217336) (lf 1614019)) (node (lf 16040927463) (lf 963870381587300406) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 91265840939046) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 981891933365026870) (lf 936857583540027404) (lf 778267)) (node (lf 12175328519692063694914) (lf 85766202310684) (lf 8707809066472044118084) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 1135026961187029056) (lf 7449960527) (lf 7449960527)) (node (lf 3277113) (lf 105015709237304) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 115462681124946) (lf 13745036271623)) (node (lf 11142112669538808283150) (lf 138549404860528) (lf 127550328897556) (lf 11142112669538808283150)) (node (lf 16577650887) (lf 136351522422830) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 105012487421960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143082815497) (lf 10939662352) (lf 74772964868104) (lf 18143082815497)) (node (lf 12416622745) (lf 1008916274136809488) (lf 828760191998033970) (lf 12416622745)) (node (lf 843877) (lf 1116994974249844794) (lf 843877) (lf 843877)) (node (lf 909407) (lf 1062954524816015372) (lf 909407) (lf 909407))) (node (node (lf 1946378259) (lf 13086752814) (lf 945830694713180168) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 8264961083723387158552) (lf 9003074058645175894072) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 963870383332311094) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 1099000915765919782) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 107214866874426) (lf 8707908114877520871436) (lf 1564815)) (node (lf 130306155323595) (lf 1008905283047260188) (lf 8707809067571555745862) (lf 130306155323595)) (node (lf 8255348851) (lf 8265069196502723313736) (lf 8255348851) (lf 8255348851)) (node (lf 3195205) (lf 122609640030268) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 107758515617860) (lf 1138823)) (node (lf 2392068) (lf 136352529055808) (lf 114361557778452) (lf 2392068)) (node (lf 131405666967755) (lf 981870486714056732) (lf 1044950576230367314) (lf 131405666967755)) (node (lf 13724936103172250681444) (lf 1008923977966157910) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885804043) (lf 3473785) (lf 1044950569250971730) (lf 2885804043)) (node (lf 6863008549520194945170) (lf 900805692213133328) (lf 114360349851686) (lf 6863008549520194945170)) (node (lf 15101141145) (lf 119852807749678) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 1004418174752014344) (lf 8389615707) (lf 8389615707))) (node (node (lf 945853788618670227) (lf 927848735823216664) (lf 8560090965708674318344) (lf 945853788618670227)) (node (lf 1126004372998078618) (lf 1135043453861691408) (lf 1044949474705473586) (lf 1126004372998078618)) (node (lf 1990851) (lf 117661435854934) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 122608834625556) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 107214867431482) (lf 6789149493632830849036) (lf 1286173)) (node (lf 1646665) (lf 9150485864056349065240) (lf 127557308317756) (lf 1646665)) (node (lf 16040943819) (lf 1135019268766662714) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 1004411580500721714) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 122609506762822) (lf 4630618117)) (node (lf 1368201) (lf 119860459233370) (lf 909834881834975252) (lf 1368201)) (node (lf 114912791199944) (lf 112160655933468) (lf 1099005860212703324) (lf 114912791199944)) (node (lf 16980549861) (lf 9298167932724164952142) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944059559947) (lf 3539327) (lf 134155384815708) (lf 15944059559947)) (node (lf 65424767508503) (lf 138546786975760) (lf 9002812842170206535722) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 136353133035566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1004393985764278284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 819744752848519196) (lf 74772965195784) (lf 10268893331)) (node (lf 1564859) (lf 83567179055128) (lf 936856486981173304) (lf 1564859)) (node (lf 15638241477) (lf 123157382824032) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 129755190755348) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 136351522775160) (lf 945832893065166860) (lf 85837127663781805736280076)) (node (lf 14027399365) (lf 9298122867041077215256) (lf 8707755023276515573828) (lf 14027399365)) (node (lf 16980484331) (lf 13691125824) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 882810542673657912) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 122609506795594) (lf 79187223900077411688054791)) (node (lf 15772115115) (lf 1008926176385433690) (lf 1044946171204288532) (lf 15772115115)) (node (lf 1728709) (lf 1116978477548830748) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 105014769737770) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 102265520603152) (lf 630578720796672008) (lf 3154255887)) (node (lf 35737953558553) (lf 1116992771199516688) (lf 9002893906963499352106) (lf 35737953558553)) (node (lf 1827035) (lf 100067638247478) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 114358605307916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 89620667564060) (lf 9002902895471056437256) (lf 10330320810210796666888)) (node (lf 1613893) (lf 963869286505037848) (lf 945870283305795640) (lf 1613893)) (node (lf 16040911047) (lf 1116992771199598646) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 1004411579695415334) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 1116999922186387510) (lf 9002920912068589207564) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 981870486713909276) (lf 9003056050843736145988) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 136347495825472) (lf 16040943823) (lf 16040943823)) (node (lf 3178813) (lf 1062972119954849848) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 13960208476) (lf 40133852209157)) (node (lf 91277957943849737030778894) (lf 83565970915344) (lf 1099005860212703252) (lf 91277957943849737030778894)) (node (lf 1761481) (lf 1008906378532012078) (lf 1761481) (lf 1761481)) (node (lf 13872528070710259515448) (lf 860280996443275272) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971784712) (lf 138549404860432) (lf 7231871349203642138632) (lf 1224996691971784712)) (node (lf 1531963) (lf 117661435084816) (lf 882803388063383602) (lf 1531963)) (node (lf 942183) (lf 113261777895488) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 105014500835348) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 113260637044782) (lf 1044909887320719368) (lf 3959644179)) (node (lf 47834057990151) (lf 837753097870065688) (lf 945863679390810172) (lf 47834057990151)) (node (lf 13282196226605860044872) (lf 9150593966940080570422) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522841) (lf 1004410480452206634) (lf 3522841) (lf 3522841))) (node (node (lf 2214830097) (lf 109955995164736) (lf 91263491948564) (lf 2214830097)) (node (lf 130305886871693) (lf 819740898383806492) (lf 8707908146763358076998) (lf 130305886871693)) (node (lf 7986896947) (lf 9150548940839411433544) (lf 7986896947) (lf 7986896947)) (node (lf 3342661) (lf 127556167467068) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1004411581708681284) (lf 90117)) (node (lf 6509830169) (lf 113262784528448) (lf 882798990016725012) (lf 6509830169)) (node (lf 1062963875027697860) (lf 819740901605031964) (lf 1098992671844630602) (lf 1062963875027697860)) (node (lf 16577896691) (lf 9298140907827865796680) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268778631) (lf 3539313) (lf 127558315802728) (lf 10268778631)) (node (lf 1378164161762451474) (lf 112160386777104) (lf 801731997163995174) (lf 1378164161762451474)) (node (lf 15101255833) (lf 900822184887795758) (lf 15101255833) (lf 15101255833)) (node (lf 16712130805) (lf 882810539452432392) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 98966986489880) (lf 7231889363602151653384) (lf 3422724115)) (node (lf 32439015923739) (lf 1117005965339246608) (lf 1098976173398392882) (lf 32439015923739)) (node (lf 1925349) (lf 136351522422848) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 105015708942356) (lf 2056415) (lf 2056415))) (node (node (lf 85232590957988797898440714) (lf 123156241842222) (lf 9003074032256896827400) (lf 85232590957988797898440714)) (node (lf 98531217821732469624815622) (lf 112160387104792) (lf 909835981346619452) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 112162668806202) (lf 16712016073) (lf 16712016073)) (node (lf 3522845) (lf 93464864456746) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3195219) (lf 1062957271447273535) (lf 1335435)) (node (lf 1368103) (lf 963880284506996808) (lf 1098979471933243412) (lf 1368103)) (node (lf 8781650092566125297862) (lf 918844285615931420) (lf 134154378182748) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 1135026966556016730) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722763) (lf 3391869) (lf 1098993770618060882) (lf 9597722763)) (node (lf 134702591025331) (lf 85769423388688) (lf 8707745999584586399782) (lf 134702591025331)) (node (lf 67626206978123) (lf 112163608395822) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 1044940126038065160) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891726479364) (lf 1008913529116033048) (lf 7453313342881852227592) (lf 1243008891726479364)) (node (lf 68723570860061) (lf 702645109048705048) (lf 9003074055346641010738) (lf 68723570860061)) (node (lf 7852597349) (lf 138552156782716) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 13959421972) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569883) (lf 109964250480712) (lf 7231952416195958210572) (lf 51131384569883)) (node (lf 1477220814650114056) (lf 112160387498008) (lf 1098993765584617532) (lf 1477220814650114056)) (node (lf 9224444023324234301610) (lf 112163608395840) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326247) (lf 105015306584114) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 108858027245638) (lf 13221568645)) (node (lf 1515657) (lf 1008919579315667022) (lf 1098986069003108372) (lf 1515657)) (node (lf 63228026216531) (lf 927827292662120476) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 9150593984532266614870) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094170578948) (lf 10939662403) (lf 1099005860212703327) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 13691682832) (lf 882798990016872490) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 1008923970718318638) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889492573) (lf 860288693293219852) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 900827138327379996) (lf 7453367386077380771848) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 981868287690653720) (lf 9002893914660080746552) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1135043457619820664) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 134148203995156) (lf 3326211) (lf 3326211))) (node (node (lf 10537353356) (lf 837769597188259894) (lf 7305793435686459179020) (lf 10537353356)) (node (lf 128106595131529) (lf 9298167903037351002136) (lf 945870284111102020) (lf 128106595131529)) (node (lf 16980484301) (lf 1117005965339246656) (lf 16980484301) (lf 16980484301)) (node (lf 3359031) (lf 909832140437930040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 111057050501194) (lf 11208351879)) (node (lf 15906201741) (lf 123156241973344) (lf 127557308317716) (lf 15906201741)) (node (lf 1761367) (lf 109963242962990) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 111063492976714) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 13691543568) (lf 828737101985120264) (lf 5301723143)) (node (lf 1405189058262908952) (lf 13690732560) (lf 936859784576581674) (lf 1405189058262908952)) (node (lf 12987084341976450695200) (lf 1116992775226589238) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468897004) (lf 76971988475916) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 12416393367) (lf 12080930862) (lf 8707773004689676255240) (lf 12416393367)) (node (lf 1459221259480481796) (lf 1135006072345427992) (lf 945857082992246840) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 9150485880549023481910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 1004418176765280294) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 112162669617210) (lf 945832893736435724) (lf 1269911)) (node (lf 129207314800843) (lf 837768497206870044) (lf 945870284245319750) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 981896882375311432) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 107758515421244) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 114362364190788) (lf 155659)) (node (lf 10805813401) (lf 119859854393408) (lf 97860561813524) (lf 10805813401)) (node (lf 1062963875027648652) (lf 8264979100320919928860) (lf 9002956974950468698186) (lf 1062963875027648652)) (node (lf 16577880275) (lf 1117002666804641864) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490135177) (lf 3277173) (lf 134154378797172) (lf 13490135177)) (node (lf 133602945179827) (lf 83570400100368) (lf 7453313359374526644262) (lf 133602945179827)) (node (lf 1843401) (lf 102262098051118) (lf 1843401) (lf 1843401)) (node (lf 16712114361) (lf 1004411577682149384) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570256915) (lf 878304192119652376) (lf 8560054936911655288840) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 1135024762163740688) (lf 8560172053591711318066) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 963880283500363848) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 14965768212) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 13087146030) (lf 909804095509004300) (lf 14698127515)) (node (lf 118211393151111) (lf 1008889885857677336) (lf 1062958370958917692) (lf 118211393151111)) (node (lf 7315742795) (lf 1116994970222854202) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 1098983323848310826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3342675) (lf 1098986074036666436) (lf 1089541)) (node (lf 1324114368627269638) (lf 109962102440008) (lf 13959135252) (lf 1324114368627269638)) (node (lf 8781650092016033906830) (lf 900805694897848348) (lf 1044950569250947154) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 136353133035632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476787339) (lf 3539325) (lf 127550328922204) (lf 11476787339)) (node (lf 16376045746) (lf 102258474074128) (lf 9002902911963730853926) (lf 16376045746)) (node (lf 104576584825608357357961242) (lf 1008916274136809518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1062972116733624328) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 1116999920173121560) (lf 8707691939896383438856) (lf 1677910023)) (node (lf 1423205656064114716) (lf 8264843990133075312664) (lf 945857082320977976) (lf 1423205656064114716)) (node (lf 7315693637) (lf 1135020367875637326) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 122609640030228) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129505521677) (lf 119859855130714) (lf 828739303424589836) (lf 51129505521677)) (node (lf 128106595147973) (lf 927825093638864920) (lf 1062977062656868412) (lf 128106595147973)) (node (lf 13429788193594314408036) (lf 1008916274136809536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 1062954527366152242) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1044957722384859206) (lf 1006706695)) (node (lf 1400875) (lf 981902379597906006) (lf 108857825738772) (lf 1400875)) (node (lf 12470512451469747699730) (lf 8265105201110486532124) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 1135026961187209306) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472331) (lf 89620666875920) (lf 630578715964833800) (lf 13758472331)) (node (lf 135801968418983) (lf 136351522422800) (lf 1098971775351881770) (lf 135801968418983)) (node (lf 1567320846287716380) (lf 1117012562409111598) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329235005) (lf 882782499154460684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7896026202252887867526) (lf 927831143905607708) (lf 8707745983091911983112) (lf 7896026202252887867526)) (node (lf 581699) (lf 1134990677302951960) (lf 8707755016679445807160) (lf 581699)) (node (lf 7047274535) (lf 900819985864589366) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1004400584578973734) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 900827140072210486) (lf 8560172032700990390284) (lf 270351)) (node (lf 15638012041) (lf 98966515859484) (lf 1098992671441977412) (lf 15638012041)) (node (lf 7584211047) (lf 1117010363385823296) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 945860937456959544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1098989372571549770) (lf 13356032135)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 1044950569250865172) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 119858847760430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 860264503768612872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 119859854393360) (lf 909801896485748744) (lf 13892706439)) (node (lf 136901614297269) (lf 7516717072) (lf 945849386410852394) (lf 136901614297269)) (node (lf 15101206689) (lf 963872586918969402) (lf 15101206689) (lf 15101206689)) (node (lf 1007735) (lf 1044940126306500620) (lf 1007735) (lf 1007735))) (node (node (lf 12416393353) (lf 102265520603182) (lf 1044949471886901256) (lf 12416393353)) (node (lf 15369609413) (lf 7600878297068635340824) (lf 1098979471933538360) (lf 15369609413)) (node (lf 66527500755017) (lf 1117004869988712502) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 1062972118746890278) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 1008908582051905594) (lf 1044912086343974924) (lf 1237135)) (node (lf 8634058123378647646346) (lf 927840489754443804) (lf 1098992671576195142) (lf 8634058123378647646346)) (node (lf 1657395039200706664) (lf 1135019269706186824) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522881) (lf 13960208444) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 945863680263340100) (lf 1204357)) (node (lf 1368227) (lf 7516741696) (lf 882806686598234132) (lf 1368227)) (node (lf 12322920488879339945998) (lf 112160655540252) (lf 9003056054142271029322) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 981897982155374670) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812045835) (lf 3375481) (lf 115455097012306) (lf 1812045835)) (node (lf 102816619585683) (lf 98966515712016) (lf 882796790993616934) (lf 102816619585683)) (node (lf 1646745) (lf 13690732590) (lf 1646745) (lf 1646745)) (node (lf 2056315) (lf 122609506254856) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 7231925392399170682888) (lf 12013756563)) (node (lf 138001260109979) (lf 1135030259721961488) (lf 8560181060790966075442) (lf 138001260109979)) (node (lf 1990891) (lf 1117002670831239240) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 122608700391444) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 138551552344110) (lf 1044912086343385100) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 918844285347495960) (lf 1098989367538040892) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1008918479200059450) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 882810542271004722) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 909835982755938374) (lf 4630585349)) (node (lf 15503515783) (lf 1135017065582231619) (lf 129749620326420) (lf 15503515783)) (node (lf 123709085556937) (lf 963882480913006620) (lf 9003056058540317540434) (lf 123709085556937)) (node (lf 16712114405) (lf 8265123242996786741326) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 3441023) (lf 134148203970623) (lf 13624500363)) (node (lf 31339772796951) (lf 117653515911184) (lf 1062940778773053478) (lf 31339772796951)) (node (lf 999919527894007962) (lf 117661435084846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 105012755857420) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 98966986522652) (lf 909801896486076424) (lf 5838659603)) (node (lf 516155) (lf 98966247424024) (lf 1098979471933276216) (lf 516155)) (node (lf 827461) (lf 119858847940698) (lf 827461) (lf 827461)) (node (lf 3187075) (lf 127556167467028) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 12080930928) (lf 882782497342455820) (lf 51131384569869)) (node (lf 114912455614601) (lf 8265105198911463276568) (lf 936857587298123844) (lf 114912455614601)) (node (lf 1639378441399517284) (lf 117661435084864) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440943) (lf 1098976173398679602) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 1098987168514957382) (lf 2617368583)) (node (lf 1342130966160039946) (lf 117660831318102) (lf 114362765885460) (lf 1342130966160039946)) (node (lf 16309248211) (lf 1008892085954936860) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 9298276029010826690656) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758603405) (lf 13087703056) (lf 7305541231908302716936) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 927841584031383568) (lf 882798991627550762) (lf 9076653869361651826838)) (node (lf 778327) (lf 136347495825454) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 909832137485139980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 981891931620196380) (lf 7748524298456525225992) (lf 18143619751945)) (node (lf 1630403) (lf 900818891721736216) (lf 8560199078488010473528) (lf 1630403)) (node (lf 16577798375) (lf 981884780365217846) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 882810541465698342) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 1008913531129298998) (lf 8560181039900245147660) (lf 188431)) (node (lf 12175256455500754599946) (lf 900805692213280796) (lf 1044942872669552708) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 123152819290176) (lf 7449960495) (lf 7449960495)) (node (lf 3359035) (lf 1044940129259290680) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338247) (lf 3260781) (lf 115462680338514) (lf 40133315338247)) (node (lf 11142328850567594852390) (lf 138551552344176) (lf 129749620588564) (lf 11142328850567594852390)) (node (lf 14430036119) (lf 138550545711150) (lf 14430036119) (lf 14430036119)) (node (lf 70926621024313) (lf 74773166194696) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10035172900632860393480) (lf 13087146000) (lf 1044909887320129544) (lf 10035172900632860393480)) (node (lf 16711622837) (lf 109958679560208) (lf 7231952437086679138354) (lf 16711622837)) (node (lf 876645) (lf 1135009372759359546) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 1098983321835044876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 109964249595950) (lf 8560235080896750436360) (lf 1946378251)) (node (lf 1630279) (lf 819738702581776408) (lf 891820483057057852) (lf 1630279)) (node (lf 13282196226605860044900) (lf 8265123229802647207990) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 93464864194602) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 1116994973108994106) (lf 9003056020057410568204) (lf 8191210140627507527822)) (node (lf 114912724082829) (lf 98966516400156) (lf 1044943972181180486) (lf 114912724082829)) (node (lf 7852679251) (lf 9150512912042392404040) (lf 7852679251) (lf 7852679251)) (node (lf 3227973) (lf 6174531644) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 122608700588100) (lf 1204359)) (node (lf 2392164) (lf 138549404860480) (lf 945857082320945172) (lf 2392164)) (node (lf 114912858300559) (lf 1008892084880932892) (lf 1062964974739882066) (lf 114912858300559)) (node (lf 1675407239156768882) (lf 1117010369023246422) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5033287691) (lf 3506553) (lf 1044957723190165586) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 112160655245328) (lf 91265639612454) (lf 8929061901273753084066)) (node (lf 16711950489) (lf 123151745286190) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 74772965220360) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 963859940656201752) (lf 9002812823478508863496) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 702645107840745496) (lf 1098992670234017842) (lf 1126004372998013082)) (node (lf 1990819) (lf 119860459110490) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 111063492804628) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 12080930880) (lf 747674507984289804) (lf 15944730714125)) (node (lf 57729259987013) (lf 9298059816646293913624) (lf 129756331606076) (lf 57729259987013)) (node (lf 16040943787) (lf 9298167921729048674362) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 909832140035276850) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3391835) (lf 945864786217418822) (lf 172037)) (node (lf 1908903) (lf 123158993854560) (lf 114362363183124) (lf 1908903)) (node (lf 123159329751244) (lf 1117004868243882012) (lf 1099008059235991644) (lf 123159329751244)) (node (lf 139104664461493) (lf 1117005965339525198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944059559941) (lf 10939293712) (lf 1062977068226936936) (lf 15944059559941)) (node (lf 30239992635415) (lf 100067638165520) (lf 828755793951522858) (lf 30239992635415)) (node (lf 68725987057755) (lf 963883575726948398) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 860280996711710732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 1044909887320457224) (lf 10268893319)) (node (lf 1564855) (lf 900803493190025240) (lf 7748515317645549535288) (lf 1564855)) (node (lf 16443613413) (lf 1117015864970772576) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 129749620613140) (lf 3260675) (lf 3260675))) (node (node (lf 87971467575436) (lf 136351522422851) (lf 76971988451340) (lf 87971467575436)) (node (lf 128107132035269) (lf 8265123213309972791320) (lf 9002902928456405270596) (lf 128107132035269)) (node (lf 15906726093) (lf 136353133035584) (lf 15906726093) (lf 15906726093)) (node (lf 3162419) (lf 882806688410271800) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 945866977925742655) (lf 9597689991)) (node (lf 15771984011) (lf 119857707090010) (lf 1062960569982205972) (lf 15771984011)) (node (lf 2007251) (lf 1134992876326748188) (lf 2007251) (lf 2007251)) (node (lf 16712130743) (lf 105015306608690) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 107214866432016) (lf 8559919828922833928200) (lf 5301739535)) (node (lf 66524816023607) (lf 102258876825616) (lf 936857585553293354) (lf 66524816023607)) (node (lf 1827031) (lf 900819993112412214) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 122609506287628) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345598996) (lf 107212853608476) (lf 936859782294880264) (lf 10330428900450345598996)) (node (lf 1459221259681833026) (lf 981883685014552600) (lf 114361558073400) (lf 1459221259681833026)) (node (lf 16040911015) (lf 1135007169977516086) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 1004413778718703654) (lf 3162383) (lf 3162383))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 945870280353005580) (lf 1319063)) (node (lf 120410416455883) (lf 1008892084880785436) (lf 9003074065242245660740) (lf 120410416455883)) (node (lf 16040911055) (lf 138546787516480) (lf 16040911055) (lf 16040911055)) (node (lf 3244349) (lf 1098983324787834936) (lf 3244349) (lf 3244349)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 13959422044) (lf 40133852274697)) (node (lf 1466419) (lf 98966247243792) (lf 1099008059235991572) (lf 1466419)) (node (lf 2040023) (lf 100063074762798) (lf 2040023) (lf 2040023)) (node (lf 13872496543863466164280) (lf 1004396184519131144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971768328) (lf 138551552344080) (lf 7748380183268449107976) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 119860458373136) (lf 909824986230259762) (lf 33539064487979)) (node (lf 942187) (lf 117659824472128) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 91265840758804) (lf 2105567) (lf 2105567))) (node (node (lf 6107127827) (lf 113262784528430) (lf 1062924286098636808) (lf 6107127827)) (node (lf 56630687883271) (lf 918836588765986840) (lf 107758314094652) (lf 56630687883271)) (node (lf 13282196226605860028488) (lf 1116992771199991862) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244315) (lf 909832139498405930) (lf 3244315) (lf 3244315))) (node (node (lf 4362346525) (lf 109964249595968) (lf 882796790993436692) (lf 4362346525)) (node (lf 130306155323589) (lf 7379517370382741323804) (lf 9003056051943247773766) (lf 130306155323589)) (node (lf 8255332435) (lf 9298122893429356281928) (lf 8255332435) (lf 8255332435)) (node (lf 3162439) (lf 127558314950716) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 909834889686761540) (lf 155653)) (node (lf 4362346513) (lf 117658683621440) (lf 1044928579017981972) (lf 4362346513)) (node (lf 936861435992506508) (lf 9150404801462079504412) (lf 945866978596896842) (lf 936861435992506508)) (node (lf 16846332147) (lf 1008916275210747976) (lf 16846332147) (lf 16846332147))) (node (node (lf 13490004103) (lf 3424627) (lf 129756332286060) (lf 13490004103)) (node (lf 1378164162030886930) (lf 927825091356721168) (lf 9002812839971183280166) (lf 1378164162030886930)) (node (lf 16711868617) (lf 112162668757038) (lf 16711868617) (lf 16711868617)) (node (lf 141303956283625) (lf 882780300131205128) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 107214464548888) (lf 7305676339897124077576) (lf 5570207763)) (node (lf 67623924949035) (lf 1135020364117164048) (lf 7305793456577180106802) (lf 67623924949035)) (node (lf 1990885) (lf 138550545711168) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 122607894986772) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 123151745310766) (lf 828739301008375820) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 927825091357048856) (lf 114362497417276) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 927843783054721082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 1044940128319766570) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3227987) (lf 1062957277017636932) (lf 1597579)) (node (lf 30239724199943) (lf 981894683016511560) (lf 107756703416340) (lf 30239724199943)) (node (lf 8191291231262545068174) (lf 7600959364060951412764) (lf 1062977069367787624) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 123158993436768) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403029131) (lf 3416479) (lf 1098993765584724050) (lf 10403029131)) (node (lf 12349513906) (lf 1116978477548142608) (lf 9002893904764476096550) (lf 12349513906)) (node (lf 51133398212635) (lf 927851479636181038) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 1044909887320743944) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891927830532) (lf 89620399128600) (lf 936849886690082824) (lf 1243008891927830532)) (node (lf 68723839311901) (lf 7379400274593406222360) (lf 882806686598266936) (lf 68723839311901)) (node (lf 7047258181) (lf 981897980544761934) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 14966980628) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 113262785364046) (lf 7305739392490930634764) (lf 18143888187405)) (node (lf 1477237857281687560) (lf 1117004867975446552) (lf 127550328897596) (lf 1477237857281687560)) (node (lf 1941613) (lf 927851479636181056) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 122607492628530) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 122608834805830) (lf 13221601413)) (node (lf 1908921) (lf 113262784806990) (lf 909835981346619412) (lf 1908921)) (node (lf 63227757748243) (lf 9150512887853136592924) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147507) (lf 1117010363386036310) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206980094371930116) (lf 89620398407696) (lf 1099005867393450088) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 119858847760400) (lf 909820588183748650) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 117655261069358) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889361469) (lf 1004403881369075724) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12282159239) (lf 112161126055964) (lf 936856483759947784) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 1008889885857529880) (lf 936857586492817464) (lf 11806492703664705568800)) (node (lf 7449944167) (lf 837769590544482358) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 134155384815636) (lf 3350935) (lf 3350935))) (node (node (lf 10738704524) (lf 878304194132918326) (lf 7453367388276404027404) (lf 10738704524)) (node (lf 15638077641) (lf 1116976278525575192) (lf 114362363379780) (lf 15638077641)) (node (lf 1135037413930598604) (lf 1135020364117164096) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424567) (lf 1004413779926663224) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 1044946177043005514) (lf 13355835527)) (node (lf 1941645) (lf 123158389456992) (lf 129756331606036) (lf 1941645)) (node (lf 65426781003847) (lf 13691682862) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 13960208479) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 113262784528400) (lf 74770817384456) (lf 5301985295)) (node (lf 1405189058732695576) (lf 113254932676624) (lf 114360618549290) (lf 1405189058732695576)) (node (lf 12987084341976450695200) (lf 102266661503034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 105012756447244) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349897) (lf 13087703086) (lf 9002920909869565952008) (lf 101715631349897)) (node (lf 13758963909) (lf 819738699360550936) (lf 8707809059874974351416) (lf 13758963909)) (node (lf 1908841) (lf 9298059833138968330294) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 105014501277734) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 927843788759089210) (lf 8560235083095773691916) (lf 1269903)) (node (lf 8634058124478226456770) (lf 98966516006940) (lf 114362497597510) (lf 8634058124478226456770)) (node (lf 1657386792662171752) (lf 1008918480139583560) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440961) (lf 122608700391484) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195211) (lf 114362363404356) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 123156241842240) (lf 882803388063301652) (lf 15100813469)) (node (lf 1695823) (lf 837755300114546716) (lf 1044946171204436042) (lf 1695823)) (node (lf 16577880243) (lf 1135017065582559304) (lf 16577880243) (lf 16577880243))) (node (node (lf 900803497552822404) (lf 3309941) (lf 134154378182751) (lf 900803497552822404)) (node (lf 102816485367955) (lf 1116976278524854288) (lf 936849888703348774) (lf 102816485367955)) (node (lf 2040033) (lf 1116994970222805038) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 909832137216704520) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570453523) (lf 89620398735384) (lf 8707628889501600137224) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 1008926169741606928) (lf 8707746006181656166450) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 981894682009878600) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 107756703440916) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 136350381572142) (lf 114358604693516) (lf 12550627475)) (node (lf 127007486173319) (lf 83570400428056) (lf 114362765885500) (lf 127007486173319)) (node (lf 7315742763) (lf 918844287629197370) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 1098971775352168490) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3359063) (lf 1098986069003329604) (lf 872488965)) (node (lf 1324114369164140550) (lf 109958679560259) (lf 115454224334868) (lf 1324114369164140550)) (node (lf 114912858317001) (lf 9150485866255372320796) (lf 1062964968028864594) (lf 114912858317001)) (node (lf 16443662517) (lf 138552156323952) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624270987) (lf 3359103) (lf 127558314950748) (lf 13624270987)) (node (lf 16376070325) (lf 4295344144) (lf 114360350113830) (lf 16376070325)) (node (lf 104576584825608357357895706) (lf 109958679560238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1098983321566609416) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 1135014318682636312) (lf 9002839845076273135624) (lf 3691192343)) (node (lf 1423205656265465884) (lf 702645112269930520) (lf 101161244262456) (lf 1423205656265465884)) (node (lf 893029) (lf 117659824685142) (lf 893029) (lf 893029)) (node (lf 17249018081) (lf 12818546708) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 123157383241824) (lf 8560117989505461846028) (lf 33537050976269)) (node (lf 110514274869385) (lf 9150512885654113337368) (lf 1099005860212703292) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 109958679560256) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 1062972119552196658) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1062958376529264710) (lf 1543577607)) (node (lf 32438747488267) (lf 1008923975214694486) (lf 1044943972181000212) (lf 32438747488267)) (node (lf 12470512453668770955282) (lf 963856089681149980) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896983) (lf 9298276025712291807322) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246853) (lf 107212852920336) (lf 6789032397843495747592) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 138550545711120) (lf 7305793452179133595690) (lf 7010591510958326464662)) (node (lf 1826911) (lf 123152819290158) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 1004410478438940684) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 927848736091652124) (lf 9002893888271801679880) (lf 1253401)) (node (lf 614467) (lf 819754098428919832) (lf 9002902921859335503928) (lf 614467)) (node (lf 7986798631) (lf 112162400370742) (lf 7986798631) (lf 7986798631)) (node (lf 3227913) (lf 1004403883113906214) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 112162401181750) (lf 8707745985290935238668) (lf 221207)) (node (lf 8560226109437932765320) (lf 819740897712652316) (lf 945863680062013508) (lf 8560226109437932765320)) (node (lf 7584211023) (lf 1008926169741606976) (lf 7584211023) (lf 7584211023)) (node (lf 3178809) (lf 945857083193573432) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 1098989367538212938) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 136350381572208) (lf 1062964968028782612) (lf 61026049810447)) (node (lf 12618104422856248573974) (lf 123157382692910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440295481) (lf 630578720997998600) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113259295359110) (lf 123156241842192) (lf 114358336258056) (lf 113259295359110)) (node (lf 12416639129) (lf 136347495432208) (lf 1062942977796309034) (lf 12416639129)) (node (lf 17248821409) (lf 1008908583192756282) (lf 17248821409) (lf 17248821409)) (node (lf 1007727) (lf 1044912086343999500) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278472) (lf 107214866432046) (lf 1062963870396416008) (lf 828750302635278472)) (node (lf 13758931077) (lf 7896026202248525037592) (lf 8707908139066776682552) (lf 13758931077)) (node (lf 66528037642341) (lf 8265069186607118663734) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 1098983323579875366) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 1008913531397734458) (lf 1062926485121892364) (lf 1564823)) (node (lf 8634058124478159274122) (lf 963869286773473308) (lf 945864779573641286) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7896134315027861192776) (lf 1990771) (lf 1990771)) (node (lf 3547567) (lf 13959422012) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1004418178778546244) (lf 1335429)) (node (lf 1400995) (lf 13087146048) (lf 891813885987192852) (lf 1400995)) (node (lf 12322920488879339913230) (lf 927827290380304412) (lf 9003074068540780544074) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1135020369486250062) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 3424633) (lf 122609640112210) (lf 2885787659)) (node (lf 133603213631667) (lf 837755296490422288) (lf 891803990382575654) (lf 133603213631667)) (node (lf 2039961) (lf 113254932676654) (lf 2039961) (lf 2039961)) (node (lf 8389615731) (lf 945860934235734024) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 112161126023192) (lf 7305712368694143107080) (lf 14161240211)) (node (lf 855786745484361882) (lf 136347495825424) (lf 9002902918560800620594) (lf 855786745484361882)) (node (lf 1925315) (lf 1135017069340753992) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 108864469516308) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 100067639058486) (lf 1062926485121302540) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 7600959361861928157208) (lf 115462680231996) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 112162669199418) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 1004410480989077554) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 114362498408518) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1135017070347386952) (lf 134148203708436) (lf 1035927981061849222)) (node (lf 1008921229322191048) (lf 981896879422521372) (lf 9003074072938827055186) (lf 1008921229322191048)) (node (lf 136905641205941) (lf 9298140911126400680014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 134153237332060) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 123151745138704) (lf 1098969576328888358) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 119860458373166) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 76972189450252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659591) (lf 98966516031516) (lf 114358336585736) (lf 5838659591)) (node (lf 516151) (lf 819738698689396760) (lf 7305793459875714990136) (lf 516151)) (node (lf 15906709733) (lf 1117012566435889242) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 127550328922132) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 12080513091) (lf 891789696731414540) (lf 85835946946058649289785356)) (node (lf 15638012103) (lf 963853890657894424) (lf 7748524331441874059332) (lf 15638012103)) (node (lf 1639378441600868452) (lf 119860458373184) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457327) (lf 1099000916571226162) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 1099000917913403462) (lf 4764852231)) (node (lf 1342130966965346314) (lf 1117010368419266646) (lf 945866977925742612) (lf 1342130966965346314)) (node (lf 14698569875) (lf 9150593952646429409308) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1135043453861691504) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095354028164) (lf 100066497314832) (lf 936825697433911304) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 1008906378532012048) (lf 8560172049193664806954) (lf 9076653868811560468630)) (node (lf 778319) (lf 138546787516462) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 909804096918732812) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 1008895937198424092) (lf 891787499184635912) (lf 31337759285257)) (node (lf 1663171) (lf 112162266873880) (lf 8707773031077955321912) (lf 1663171)) (node (lf 15638257863) (lf 1008906378532094006) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 882796792805621798) (lf 3260685) (lf 3260685))) (node (node (lf 778255) (lf 100066497790006) (lf 7748542315054057996300) (lf 778255)) (node (lf 12175328513094792527882) (lf 112160655392796) (lf 1062957271447470148) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 1117015860944044096) (lf 7449927727) (lf 7449927727)) (node (lf 3391803) (lf 1044957721445335096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 122609641062482) (lf 40133852209159)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 134148203970580) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 100059853537326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 122604673466376) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224988445433233416) (lf 136350381572112) (lf 1062924286098046984) (lf 1224988445433233416)) (node (lf 16711622809) (lf 1117002666804314128) (lf 936849889508655154) (lf 16711622809)) (node (lf 942181) (lf 109963242963008) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 1098955282677751820) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 13691543598) (lf 8707809033486695284744) (lf 3959660571)) (node (lf 47834058006599) (lf 9150404799263056248856) (lf 909834881834975292) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 9150566945342316298294) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473689) (lf 882810541734133802) (lf 3473689) (lf 3473689))) (node (node (lf 1318945) (lf 1116999922454822970) (lf 9003074034455920082956) (lf 1318945)) (node (lf 130305886871749) (lf 1116991674104348700) (lf 1062958370959097926) (lf 130305886871749)) (node (lf 7852679219) (lf 8265105225299742343240) (lf 7852679219) (lf 7852679219)) (node (lf 3260741) (lf 12818546748) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1044942878508122180) (lf 1335431)) (node (lf 19596607492) (lf 138551552344128) (lf 101161244229652) (lf 19596607492)) (node (lf 131405666967751) (lf 85769423683612) (lf 1098993771758911570) (lf 131405666967751)) (node (lf 1675405039932162148) (lf 1135024767532761174) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885902347) (lf 3539321) (lf 1062964973599031378) (lf 2885902347)) (node (lf 8929043885775664726162) (lf 963856087935844368) (lf 1062940778772791334) (lf 8929043885775664726162)) (node (lf 1117015867253129368) (lf 7516717102) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255332411) (lf 105012488011784) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 963877532842246168) (lf 828737102253850632) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 810733705034432536) (lf 9002956961756329164850) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 123158993993824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 111057050353684) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025429) (lf 12080144448) (lf 801717703512834060) (lf 33537051025429)) (node (lf 40136939708425) (lf 963882480644571160) (lf 134154378182716) (lf 40136939708425)) (node (lf 16846250187) (lf 1116994970223247418) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 114362028539954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 945864779774967878) (lf 4630683653)) (node (lf 12416508041) (lf 13691543664) (lf 107758314094612) (lf 12416508041)) (node (lf 123159329751240) (lf 1135019266753396764) (lf 9003074085033454960744) (lf 123159329751240)) (node (lf 16980549813) (lf 1135020364117442638) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 1062977062656868447) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 102266661453840) (lf 7231952432688632627242) (lf 65424633258023)) (node (lf 53332555816989) (lf 1008919572671741998) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 765688908842614796) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 1062924286098374664) (lf 12282175639)) (node (lf 11806208975238779568160) (lf 112160386957336) (lf 882806688208945208) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 1135030263480287328) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 129757338238996) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 136352529547384) (lf 1044912086343712780) (lf 87971467575436)) (node (lf 114912455598217) (lf 9298140881439586730008) (lf 936859786321412164) (lf 114912455598217)) (node (lf 139104127590605) (lf 138552156323904) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195187) (lf 1004410481391730744) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 945866985240674378) (lf 10134560903)) (node (lf 1053944578863022218) (lf 119859854573658) (lf 1098989367538040852) (lf 1053944578863022218)) (node (lf 16443400389) (lf 9298275991627431346204) (lf 16443400389) (lf 16443400389)) (node (lf 16577880279) (lf 107764958093380) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 10939269136) (lf 9002641686692668473352) (lf 3154239499)) (node (lf 66524279136281) (lf 112162668757008) (lf 7748524317148222898218) (lf 66524279136281)) (node (lf 1827023) (lf 112162401321014) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 945860934504169484) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10330428900450345598984) (lf 1116982328255512604) (lf 7748542312855034740744) (lf 10330428900450345598984)) (node (lf 1459205866317692932) (lf 1008905282778824728) (lf 1044949475108126776) (lf 1459205866317692932)) (node (lf 16577781959) (lf 918844287360761910) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 122609506500646) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 102265520652346) (lf 114358605283340) (lf 1319055)) (node (lf 129206509478091) (lf 85769423536156) (lf 936859786455629894) (lf 129206509478091)) (node (lf 131407344877774) (lf 1135043453861691456) (lf 131407344877774) (lf 131407344877774)) (node (lf 3277117) (lf 1099000916973879352) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 14966980700) (lf 9739988966106397196292)) (node (lf 32439284424723) (lf 819738698689216528) (lf 765703200144965670) (lf 32439284424723)) (node (lf 1761433) (lf 1116992771199516718) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259417144) (lf 860285394489851912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 878287699444989976) (lf 9002758780282980319240) (lf 1204243)) (node (lf 33539064422427) (lf 123158993305616) (lf 114361155158066) (lf 33539064422427)) (node (lf 942147) (lf 119858847760448) (lf 942147) (lf 942147)) (node (lf 2105535) (lf 122606686879764) (lf 2105535) (lf 2105535))) (node (node (lf 3959644171) (lf 117658683621422) (lf 1098953083654471688) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 837753101091291160) (lf 1044942872669356092) (lf 98531217821735768226848834)) (node (lf 16712016103) (lf 1135007169977909302) (lf 16712016103) (lf 16712016103)) (node (lf 3391773) (lf 114362028474410) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 13691543616) (lf 1098969576328445972) (lf 6509830173)) (node (lf 114912724033677) (lf 918834390011133980) (lf 945870284513755210) (lf 114912724033677)) (node (lf 8255332403) (lf 8265123239698251857992) (lf 8255332403) (lf 8255332403)) (node (lf 3211591) (lf 134148203995196) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 909834883244310596) (lf 90119)) (node (lf 6509830161) (lf 117660831105088) (lf 1098971775351734292) (lf 6509830161)) (node (lf 1062963875027697804) (lf 7379535384781250838556) (lf 8560235117180634153034) (lf 1062963875027697804)) (node (lf 16443662547) (lf 9150593976835685220424) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268778629) (lf 3506547) (lf 129756331606111) (lf 10268778629)) (node (lf 102816619602099) (lf 981868287690473488) (lf 828753594928267302) (lf 102816619602099)) (node (lf 14430052505) (lf 927843783054671918) (lf 14430052505) (lf 14430052505)) (node (lf 17249018101) (lf 1004410478170505224) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570224147) (lf 878301993096364056) (lf 936842190108573704) (lf 5570224147)) (node (lf 67623924949019) (lf 117655261069328) (lf 936856486578520114) (lf 67623924949019)) (node (lf 1876163) (lf 112163609280584) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 4228349972) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 123158389325870) (lf 76969840640012) (lf 10537361547)) (node (lf 127007486189767) (lf 963853888912883736) (lf 108857825738812) (lf 127007486189767)) (node (lf 1925227) (lf 1008908577555349562) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 1044957720505810986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3277139) (lf 1062957271447494724) (lf 1597587)) (node (lf 56628540203047) (lf 1008916278633300040) (lf 108856349261844) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 8043681221830785957916) (lf 1099005866386817128) (lf 8781650092566125297806)) (node (lf 136905641320629) (lf 1117015866581385312) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476770955) (lf 3441021) (lf 1099000918718709842) (lf 11476770955)) (node (lf 134152768102578) (lf 1134992876326060048) (lf 936857585284857894) (lf 134152768102578)) (node (lf 50033349713947) (lf 963880277192015918) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 1044957718224109576) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 107212585173016) (lf 828737104401334280) (lf 1237015)) (node (lf 1423172670715281436) (lf 918820096091324440) (lf 891813885987225656) (lf 1423172670715281436)) (node (lf 860261) (lf 113261778174030) (lf 860261) (lf 860261)) (node (lf 8657838145) (lf 115461539381268) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477269) (lf 117659825102934) (lf 936849886958518284) (lf 33537319477269)) (node (lf 114912455614661) (lf 1135019266484961304) (lf 129749620588604) (lf 114912455614661)) (node (lf 68727060930667) (lf 963880277192015936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195179) (lf 1044940128856637490) (lf 3195179) (lf 3195179)))) (node (node (node (lf 107761535877253) (lf 3277149) (lf 1044943978019749958) (lf 107761535877253)) (node (lf 1908873) (lf 1117005970372755534) (lf 114362497417236) (lf 1908873)) (node (lf 12470512453668972421186) (lf 9298086840443081441308) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147495) (lf 1008926170815397978) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246859) (lf 83567380201488) (lf 1099008064269221996) (lf 10537246859)) (node (lf 135802102669491) (lf 123157382692880) (lf 114360618287146) (lf 135802102669491)) (node (lf 12839492374438441861148) (lf 1117010363385823278) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 76972189777932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 112160655564828) (lf 7748515291257270468616) (lf 14429642887)) (node (lf 1597507) (lf 83570400280600) (lf 891813887463702584) (lf 1597507)) (node (lf 7986815079) (lf 918836590779252790) (lf 7986815079) (lf 7986815079)) (node (lf 3457287) (lf 1004396186532397094) (lf 3457287) (lf 3457287))) (node (node (lf 270363) (lf 100066497396790) (lf 936856484028383244) (lf 270363)) (node (lf 14027399305) (lf 1134990677303492632) (lf 1044949475913433156) (lf 14027399305)) (node (lf 1957999) (lf 1008923970718318656) (lf 1957999) (lf 1957999)) (node (lf 3473719) (lf 114362028589112) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 1044957722653294666) (lf 11208417415)) (node (lf 15839084684) (lf 1117015863829921888) (lf 134154378182676) (lf 15839084684)) (node (lf 47834326425623) (lf 113261777895470) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 115461539487826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81605370723237347941498886) (lf 117658683621392) (lf 882780298318872584) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 117653516058640) (lf 1044949474168602666) (lf 12416639157)) (node (lf 1585337444088922144) (lf 900822192135667770) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056887) (lf 76972190040076) (lf 1056887) (lf 1056887))) (node (node (lf 10805780617) (lf 100066497314862) (lf 945870280084570120) (lf 10805780617)) (node (lf 15369576645) (lf 7379517368183718068248) (lf 1044936275599786040) (lf 15369576645)) (node (lf 66528037642343) (lf 963882482657837110) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 122606687322150) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 981886984287633466) (lf 8707809035685718540300) (lf 1564827)) (node (lf 8043708269824413548682) (lf 900818891990171676) (lf 1044949476047650886) (lf 8043708269824413548682)) (node (lf 1657395039200723052) (lf 112163608723528) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 111063492804668) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 122609506746436) (lf 1106053)) (node (lf 15100813465) (lf 123158389325888) (lf 1098976173398310932) (lf 15100813465)) (node (lf 61028197556295) (lf 9150422815860589019164) (lf 1062960569982353482) (lf 61028197556295)) (node (lf 16846315731) (lf 9298276015816687157320) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 3342709) (lf 134155385569396) (lf 1138699)) (node (lf 133603213615283) (lf 1134990677302771728) (lf 7748461264554416341030) (lf 133603213615283)) (node (lf 1843353) (lf 1135009369000722478) (lf 1843353) (lf 1843353)) (node (lf 17249018041) (lf 1004413776705437704) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 83567380529176) (lf 9002776794681489833992) (lf 12013723795)) (node (lf 102816351084699) (lf 1135026961187029008) (lf 9002893911361545863218) (lf 102816351084699)) (node (lf 1892547) (lf 1008916279774150728) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 107764957872148) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 136352529055790) (lf 945832893064839180) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 1116976278525181976) (lf 111056849027132) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 900822187572265018) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 1004403883919212594) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1099000917779185732) (lf 1409359877)) (node (lf 12282290311) (lf 109964249923656) (lf 6174507028) (lf 12282290311)) (node (lf 123709085573325) (lf 9298059818845317169180) (lf 1098993765584699474) (lf 123709085573325)) (node (lf 16980582645) (lf 1135043459230433400) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 3383707) (lf 129755190755420) (lf 11476885643)) (node (lf 1499191) (lf 109955994992656) (lf 1044949473900167206) (lf 1499191)) (node (lf 138003407790235) (lf 1117002666804314158) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 1098953083654496264) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 89620667023388) (lf 882780298319200264) (lf 5838675991)) (node (lf 1564735) (lf 9150287705672744402968) (lf 1044936275599523896) (lf 1564735)) (node (lf 7852564549) (lf 1135024765922148438) (lf 7852564549) (lf 7852564549)) (node (lf 141304157634784) (lf 6376095764) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 51129237020685) (lf 123157382692931) (lf 8707691942095406694412) (lf 51129237020685)) (node (lf 14027399367) (lf 9298086838244058185752) (lf 1099008059235991612) (lf 14027399367)) (node (lf 1639371844329750628) (lf 1117002666804314176) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359023) (lf 1098976173398417458) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 1062958370959122502) (lf 2617319431)) (node (lf 58827831894059) (lf 1008923977362178134) (lf 1062958370958917652) (lf 58827831894059)) (node (lf 14698602707) (lf 981870488190664732) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 1117015860944175200) (lf 7986896951) (lf 7986896951))) (node (node (lf 112710479093893) (lf 13086605328) (lf 630578718649188360) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 100059853537296) (lf 7453367404769078444074) (lf 9076653869361651925158)) (node (lf 794719) (lf 1117015860944044078) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 891817738975625228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 7453376393276635529224) (lf 13745439023113)) (node (lf 680003) (lf 837768496938434584) (lf 936859785516105784) (lf 680003)) (node (lf 6912794663) (lf 927841584031465526) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 105014501015590) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 963877534855512118) (lf 9002893890470824935436) (lf 221199)) (node (lf 1663051) (lf 837755296490569756) (lf 8560235113882099269700) (lf 1663051)) (node (lf 7584210991) (lf 1117012562409111616) (lf 7584210991) (lf 7584210991)) (node (lf 3211577) (lf 1004418177973239864) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122313) (lf 3178861) (lf 115462680231999) (lf 1122313)) (node (lf 61026049777679) (lf 136352529055856) (lf 1098993765584617492) (lf 61026049777679)) (node (lf 14430134471) (lf 12080513070) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 74771018711048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9346855575561) (lf 123158389325840) (lf 945830694041583624) (lf 9346855575561)) (node (lf 16711622839) (lf 138546787123216) (lf 9003074050948594499626) (lf 16711622839)) (node (lf 1153045214564843680) (lf 102266661896250) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 974959) (lf 1044957718492545036) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 10939269166) (lf 1098992667415445512) (lf 1269787)) (node (lf 15369543813) (lf 8043600154838469885976) (lf 9003056044246666379320) (lf 15369543813)) (node (lf 62129454227529) (lf 9150512902146787754038) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326229) (lf 1098969576328912934) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 102265521045562) (lf 1098955282677727244) (lf 1826967)) (node (lf 114912724082885) (lf 981883685282988060) (lf 8560235114981610897478) (lf 114912724082885)) (node (lf 7986913395) (lf 8043708267617806041160) (lf 7986913395) (lf 7986913395)) (node (lf 3178821) (lf 14966980668) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 107764958068804) (lf 1597573)) (node (lf 1466531) (lf 136350381572160) (lf 909828284765110292) (lf 1466531)) (node (lf 114912858300615) (lf 963856087936139292) (lf 115462680313938) (lf 114912858300615)) (node (lf 68727597867123) (lf 981902380201885782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 3449251) (lf 1044950575089516626) (lf 5033271307)) (node (lf 133602945163411) (lf 85766202163216) (lf 909818389160493094) (lf 133602945163411)) (node (lf 16711950537) (lf 117653516058670) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 945830694914506760) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161436819) (lf 112163273506840) (lf 801715506637062152) (lf 14161436819)) (node (lf 1126004372998078634) (lf 138546787516432) (lf 9002920932959310135346) (lf 1126004372998078634)) (node (lf 1925283) (lf 113263389343822) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 108858027065364) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 102266662314042) (lf 1098955282677137420) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 900803495874592792) (lf 13959397436) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1117004870257147962) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 891817741525762098) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3539287) (lf 114362497622086) (lf 106501)) (node (lf 1515687) (lf 117661435977814) (lf 891820483057057812) (lf 1515687)) (node (lf 1008921229322191048) (lf 1008918477186793500) (lf 1062977062656868444) (lf 1008921229322191048)) (node (lf 16712114357) (lf 9150593980134220103758) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155085) (lf 3506559) (lf 134148203995228) (lf 1155085)) (node (lf 65424767508519) (lf 136347495284752) (lf 801734196187250730) (lf 65424767508519)) (node (lf 1126021967331803290) (lf 123158993305646) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 122604941901836) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 107214464581660) (lf 945830694041911304) (lf 5838921751)) (node (lf 516143) (lf 837753097467314200) (lf 7453367412465659838520) (lf 516143)) (node (lf 16443580645) (lf 1135026964945403994) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 127558314950676) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 13087703152) (lf 114358605021196) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 9150548914451132366872) (lf 891820484533469252) (lf 13490512009)) (node (lf 139104127639757) (lf 123158993305664) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 101161445589048) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 114362766843978) (lf 4765048839)) (node (lf 12550758539) (lf 1135024766928781398) (lf 111056849027092) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 9298167905236374257692) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 122606687084582) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 107214597963792) (lf 7748263089678137262088) (lf 1171471)) (node (lf 1515577) (lf 100063074762768) (lf 8707746001783609655338) (lf 1515577)) (node (lf 1843423) (lf 1135043453861691438) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 114362028228620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338296188937) (lf 1008913529384468508) (lf 8707754990291166740488) (lf 31338296188937)) (node (lf 1728707) (lf 927840489486008344) (lf 9002920936257845018680) (lf 1728707)) (node (lf 15638257831) (lf 100063074844726) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 1004410480183771174) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 107214598438966) (lf 909804096717406220) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 927827290380156956) (lf 8707908145663846449220) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1135030259721961536) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 1062954527768805432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13959397439) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 702645106632753168) (lf 1062977062656868372) (lf 11142328850567594819598)) (node (lf 1843415) (lf 900819985864507438) (lf 1843415) (lf 1843415)) (node (lf 113643749955258445950943288) (lf 1004393985495842824) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784716) (lf 136352529055760) (lf 1098953083653881864) (lf 1224996691971784716)) (node (lf 1116994424628740248) (lf 1135017065582231568) (lf 9002839868166017318962) (lf 1116994424628740248)) (node (lf 876647) (lf 13691682880) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 1099000914021089292) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 13691805742) (lf 9002956938666584981512) (lf 6107144219)) (node (lf 56630687899719) (lf 9297978751853001097240) (lf 114362363183164) (lf 56630687899719)) (node (lf 13282196222757368004680) (lf 1008906379606097974) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 882798991828877354) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 109962102112320) (lf 828753594659684372) (lf 2214830105)) (node (lf 112713566560397) (lf 1135006072613863452) (lf 1098987168514932806) (lf 112713566560397)) (node (lf 7986896979) (lf 963880278936961096) (lf 7986896979) (lf 7986896979)) (node (lf 3293509) (lf 14966030396) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1044942872669577284) (lf 1597575)) (node (lf 19596607492) (lf 112163609403464) (lf 1044936275599491092) (lf 19596607492)) (node (lf 114912858267791) (lf 1116978477548437532) (lf 127557308317788) (lf 114912858267791)) (node (lf 1675407238955417700) (lf 1008926176989413466) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5033385995) (lf 3187075) (lf 1062964968028889170) (lf 5033385995)) (node (lf 8929061900174174208146) (lf 981870486713761808) (lf 936856485773213734) (lf 8929061900174174208146)) (node (lf 1794139) (lf 136347495432238) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 74773166784520) (lf 8255266875) (lf 8255266875))) (node (node (lf 1243008891927830546) (lf 981891931351760920) (lf 7231952413996934955016) (lf 1243008891927830546)) (node (lf 35738222026781) (lf 6715317487938654404632) (lf 1098976173398655026) (lf 35738222026781)) (node (lf 1876069) (lf 13691682928) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 122609103093780) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069845) (lf 13087703104) (lf 9002812825677532119052) (lf 51129237069845)) (node (lf 57729259986953) (lf 981896879154085912) (lf 115454895603772) (lf 57729259986953)) (node (lf 16846250155) (lf 1135009369001164858) (lf 16846250155) (lf 16846250155)) (node (lf 3227943) (lf 945860937054306354) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3490139) (lf 1004418178912763974) (lf 565253)) (node (lf 15637880999) (lf 136353133650040) (lf 1044942872669356052) (lf 15637880999)) (node (lf 123159329734856) (lf 8043708243428550230044) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 8265123247394833252438) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206973497100812292) (lf 10939293760) (lf 1062977070374420584) (lf 1206973497100812292)) (node (lf 65424633258007) (lf 12080119824) (lf 936849888971784234) (lf 65424633258007)) (node (lf 68725718605853) (lf 1117005965339246638) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 860285394758287372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429659287) (lf 89620667170844) (lf 1098953083654209544) (lf 14429659287)) (node (lf 11806492703664705601592) (lf 927825091356901400) (lf 8560172056890246201400) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 136351522422896) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 134148203733012) (lf 3293443) (lf 3293443))) (node (node (lf 10738704538) (lf 138550546030716) (lf 1062926485121630220) (lf 10738704538)) (node (lf 15638012101) (lf 1008889886931681304) (lf 909834883042984004) (lf 15638012101)) (node (lf 16980484325) (lf 1008919572671742016) (lf 16980484325) (lf 16980484325)) (node (lf 3227955) (lf 891817741928415288) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 945866978798223434) (lf 11208302727)) (node (lf 1400973) (lf 1117012567442522202) (lf 115462680231956) (lf 1400973)) (node (lf 2007237) (lf 100067638165550) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 122608834625599) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 13086752784) (lf 765686706262409224) (lf 5301723147)) (node (lf 66524816023577) (lf 1135009369000722448) (lf 8560181056392919564330) (lf 66524816023577)) (node (lf 1843297) (lf 1008906384169500726) (lf 1843297) (lf 1843297)) (node (lf 140754468946156) (lf 945832893937762316) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 101715094462601) (lf 1116999920441557020) (lf 909801897694150664) (lf 101715094462601)) (node (lf 11953940559313576148996) (lf 98966247964696) (lf 1062963873617641528) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 8265042165009354391606) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 945860936248999974) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 107214866481210) (lf 1044949472155336716) (lf 1564833)) (node (lf 113813212455051) (lf 1116978477548290076) (lf 909835982554611782) (lf 113813212455051)) (node (lf 62129856946281) (lf 927853686846767176) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 107756703440956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 127557309030504) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 837753097467133968) (lf 7231889380094826070054) (lf 63225878470707)) (node (lf 15101255881) (lf 1135007169977434158) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710125199416) (lf 1004400582565707784) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1543675923) (lf 89620398587928) (lf 6789167505832317108232) (lf 1543675923)) (node (lf 67624059232299) (lf 136353133035536) (lf 1044932977064640562) (lf 67624059232299)) (node (lf 13060808272824844976194) (lf 123157382692928) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 122606955347988) (lf 2056439) (lf 2056439))) (node (node (lf 6107127819) (lf 117660831105070) (lf 8707908112678497615880) (lf 6107127819)) (node (lf 98530627489893313900199942) (lf 9297996766251510611992) (lf 1062957271447273532) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 9298276005921082507318) (lf 15638257865) (lf 15638257865)) (node (lf 3440925) (lf 114360618573866) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 13690757184) (lf 828755793682972692) (lf 2214797329)) (node (lf 130306155323533) (lf 7896026204447548293148) (lf 114362766032970) (lf 130306155323533)) (node (lf 7718199347) (lf 981894677446475848) (lf 7718199347) (lf 7718199347)) (node (lf 3227975) (lf 891820491177246788) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p35758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1663a38058801b1d0c006473f8e7e003239dc73b00191ce639c800c8e6b1cd400647318e620032aa8c52904410c2e199830a861b0ccc18644ab89a212aa235c4d308d511b6269846c882b135420a43d3869a0f4a1ebc34d07ad0f461a683d0889b0d3c22644e3899e138a270c4cf09c154fe26c953eaa770824a9d5537867254da2dac4d90b69547619c951caa9f081c27254c58e4e5312a85c58f2a15537e1aa94dea9c30d54a7054e98c2653a2a65c3552995523e1a4948eaa9b14b4a5354c38666530aa68c35529a152061a89480a9931364a645469808a51a2a3ac33928e910ae26e842a86e30d441b844b189b212c21f6c35507d90f9e1aa83e687cb0d541f2442589ba1092211c4dd084510a626e8428859f0cec16742d386760b4a16ac33b05a90c7619c831c862f0ce418b431586720c5211ac21304690a6610b8298853b085c14e445786ae115a1cac353072911d626d8474859b0cec16642d186760b42150c21705410a6e10b829a853f085c14f425d842a09721c9c35307250e3e1a9838e87230d4c1c843e986aa0fa21f5c35507d512e626c84b8896b136425a44b389b212ca25bc4d9096d51261aa944889df135c277439786a60e5a0e2c2170389526619d9498a8b70114a2d554b8a6e1902aa4c8530ee7225c3b95547aa060d82aa2c50d0c8120d642c88348f8b225c3e255438c3a0d843fb888caa831db4446553f832616d21cbc06b0ac20e5aa9ec2170d521a8c150436186920d82a9dc4cf0e4e138a3c1c7ed0f0554e61049524aa6f1aa418b44e7899e139aa9ac33b027a0b32a99c6752a63214c44ac897112954b6a96952faa5e06c40d990caaa5f43c40d690d8aa5b439486781af227154ae37b86ff0db154a61a4803d0242540c1b05527830e031c0dd5525899e1c9c27194c706850c6619c8318aa4707640f1816c8f5b1f7c3d65521aa3e082c0f181be8abf157c2ad8710aa3f082c0b6551d8d520c62a8dcdbb18760c7c6cb474f909a1d3aa37c5e90f5f51bc3d7551981b209daa8bc54d0bf20af427f822d0e8a219a18dc3390635545619c86a90635544e0c481c0aa2314942bb4ce3812a09525b0c3a10a4a0d825a6cb4d16c2336416f8ce296c30b6416e8d02969b2d845a682db16a1518e1a6858f28c6542aa87c03906c5543619c86050c120c5aa85c0a104a90d8e29583628fef21343fb5509820a00eca459507a90604823b6c84d0ed9087e3ca821eaa0b0d240d7948f297e540e3fc876f8fbe1dbaa80c50b0a1a1ad23d4c5030a0a1ad23b0c2070e46133c2e7833701b20be44278855115e21fc3c287af115a1d8443e94ff04ee03dc07c85e70bd2092c2a5804f012a00b42c6852104aa1eac3d4884d11221cfc430879f001a13fc11681310c9e075c379816f0d260c6aa7fc5cf066e036413a54fd8e360d02272c4cf0e4613921afc3490a560d7aa7dc52929f300c411054ad8a5252b2a7bc52d0b1a0254a53825329eb1e943c754f3a9a61ca438854f186a6137426d8396a9df028412947bb913e1eeaa76c5310a5a4f6aa75c51d0c461712a74c11708ad0b0e19a82c2a9cf1d2c3f854c586625312a72c03306bd538e0149451052e0b42a70c0a907cd537e0c5818707cd53763f094db915e1ebaa6cc8510efb22943be54d78bd25356a378816a9a71a94351851ca9a302a41f454cf8d4e1b7aa66c5cf0bd1532e05483eaa9931aac22984b4a98f1fa442bc85910ad53161048344a9871a840c0830aa98318bc36e41c58c26045c14e41c3838607640e254ab89fe52ac2d954bf8206048aa5ec527043d52ee10e94b980fe52de3c8874b91421d2aa5ac04101a952ce3f78360a96321c43c954af8e661fba1adc34906b552b636485b2a95721bc44f885ca9531b1c30f54a7806e0882a52c58b0b5d528e1a48362a94316342d7549f8f3621ba438c89110e15276364861e8e831fdc3a0949b8f2e087239ec73d1116187aa4cc66502920b42405c80b113e1fbaa4bc40d087152560d780c2a927202c44f878ea92300e4299821ca91f14bc01e8362a91b0414091548b8a620882a44c1fd03ae138c3c288af109d521e1a785f3020a1132a42c12329071e543b5c8770ed51a0634086850e2152060228370a8ff04bc324815d28fb19f4a3dc77710b2226aa3bc335025a192c162867d0f8622bc44945b58d4e12d22d8c35528ed13ce2da84f30b6151e62c585b2a8ef168405983e8a8d30d441fe9468a8eb1ac418b46e38a3a177430287108dc31b8437a86e28f4704f4174816c884f137421347458e8a1e8aa39c7a11007213440154718de617a4456946f915e21e23fdc89f10151cce39987fa8f4b227c3d2546d8d8e16caa35c6cd0b6551a61dc8370a8cb1634a3254678b1a162c96748278e7a209a435c54907011cde39b886aa8b714e4a2d47fd8e6e1ff2a32c86f0b65518e1ea88130f5551862d9945f9016227c437545d8e2e17a23cec8a10f39516e1a883bb07fa0dc2409c7411025516638e86788f37227c3cd47cd8f36227c3e647bf8f7e515e44887a8a8ab2154a29c87f0ec1050e0a18147005151460a281410051513e09d81390051513606c80f886870cc41a1544b83b6078c0e05449830e062c1f554478df61be41a98355085551160ee81e50381510e109850d052a08d21aec34906b95106018803b006e432aa1fc2090681) (ReplayFast.packedGroup 6 0x580e20a84130a92577c1eb560182f20c2aaeac0bf0eb21fe2ad7c255009e1cfc3d555858e6e1fc2ab7d5af0689527e3588d4384b20c6a69fc7730fca0d1269ac6a72b0934860c581c09a071cac2774c719062214a4dcc9b918e2034c6904cf190762142638c1c3137326e469f4bf5868606e4565c7810fd126e6aea956f04be26e24dec0db01ed26e66818725016e350c1988acb17ea07e44de89b918e2036468994bf0b9e56843ae94530ec60c7ca6d87e7110233c4a7f88a1068a17a4a8a858d04460b5c2b285210a9605bc0ca818d0322092469a804109a200a43a18049056a16cca4f822caadf3484aea8d430b8626ecab786e0abab340c5fa95d5016e5802aeacacb03f256443f487632ba9580619289bb2bff46dc9cb81af245556e6adc8360abfb1cacac755d182ea5742afdc185030e00a2ae8c3232ba157e6096815c937726ec69055f7a8a61deaa6ad4d5082556eeadd80f8937726ecafac0d3038557ce0c281beabe3092c13355ef8dee1bfc36f55ed8eb221d2af5c25d04cd57a632e8710abcf175c209460d8c1a1c42af2c5d704e9578e2bb95e18e6e1e42aefc8130f095776030808cabb7167c12e55d98d620c6aaebc78f044152fe06c85cf297d56461929590937726ec69055d581ee0364638477d86461df2689c0d901ed26ee5fa8acb1376340c69f81f90e4a344cabc831f064a33c46a195c38b8634ee354872b0dbd26ee5658d3b1a0607e44dd8d3f2b4e350cae1831f2baa33c2ad3c3252b4d575663880d90ec2553c0d984bd01ee34d43ae819529b6545412594feab872b2c69f8d3b0e4e07e4ae155d382ea574634d830cab9f1c6c1a186d32b9b22143f155cb90c25726418846cab8f01ec07c4d138fce21f43f4881d0ec6344aae2c6a703165612ab3d5670bcd570eadf9578aac31694204554989ce55240ae40cf819e06f2689cd132ac157061e78412ab7f1fa442b84e6ab7b07942da55bb8ee61d7aadcc7990ff156de03d80fb2b6b515427355b3a9b61d72ad8c1eb02d90d061a095afaaca0572ad6d45105a556ae0728414ab531e3c10d55a783f61304a9255a58d6612e2a26c655026e11b23bec69b02ea0ccc260871903fa133c42788510fa61df4442830d061606dc0dc86d30da2513404a858d0bea040c2d7886f0f4a1eec3c482530506194c2ea885eaae704f41684d298b9a55ca689c433085e344c69485cd2b47036c20a839f0bd1568606c959f868655dc07b559d8b9e55ecacdd5690bcd1e0e3c188aaab3304f41695597870e1472acac3db0965564e097815cab231c6c1a1558f841a13baac6c5cd0825562e2b08394ab1305dc25f95878d3212b2ac2c3db096d560e296954d2b0352c42d954d983fa5362abfc20b037955f61ed85eb832a1acc25b45e58bd61ba42f2557b83f655e63928342aaef1d8c3f455758e4e0d0a2dec5bd0c721b62a6cd54f29b206e2ab9c0db082555c6a2980f8aadf117c205556d90fa17a2ab5c5cd06ea1052ab4c7eb1105559eaae84e6aacb1ddc3f4556386ea0e92ab0c0f901b634a42178d20aabf138caaec8571101556ea5d80f8aab311dc1ca55578bae09daaaac6990955554e091800b018554664428850aa0b553ca7ed45501f153be44286d28f5b1eb43c354eb8e86213aa72c05b00ba07caa71c73f0f0953060eb8862a97f03dc2f394bb8eca220a064c0c9005152ce06d80f8a9531c64a44c4c109c551de09788b6a8c7045c309829ea89b1b4429486d28ec30ce43b0543f8a5e52ca5b0c33b29c522e629d94ea916f133ca4448b5806252ea459c2dd28ed22c629494a8915f14c4a4e48ad8a5251b2452c03316c1228e050946291430cdca8c489f866253f21b1c34906c5225e1a494e4912300f4a82488b8b1e53ba435c34b10d5221e01d948a90ff00f4a5f48598e5253021a2c331068909d619b827487b30d341ec484d840a51321bec34b06f90e0e1a58382858b0cd41624277866e09da138c33704e10f561a683d484f30cdc13c4273866e09ca41fc331287d0d061988340867f0cc419f433d86620cf23f6c03d06b9112e1a7844a86ff0d2c1bf438186960e021c2c34b0709111e1a7844688930d3c22444ad89a212b2209c4d508251d6e3f6875a8fd71fb43f547d78fda1f5a3e5c7ed0f951ee63f687b88ef31fb43bc47658fda1d920ebc85903ad1e0642c8780903b216440e47df90b220fa3b1c8590ec51dde42c8776801b1f7c00647998fbe1e623acc7df0eb11cfe426873e909321344244757909a1d5a414c84d1051016643f805890fb21fc43e481b90fe206a3dac87f0f69180644b86009063225c4184809912e2022442c8a5114520ee452883a8fab22943ea485f915e217a3a1c8af0e8520e64578838905b22bc4164817915e205a3e9c8af0fa51f0e45787c290ef21dc445484790ee211a3eec8770fb91f4643b87d0830722440c1484591222112407c891101d1f6e44887da8ea722443a947cf91421f3a3c4c89f0f11039e44f80e68e63227c3984821913e2082379c8b50de5219e45c86f290cb22c43794863916e1bca430c8b30de5217e45686f28c032214300485d910e180227fc86309fd1e3643084fe8f17217c27f478990ba13fa3c3c86709fd1e1643284fe83af1e2c0eb477b8f12075a3adc78d03ad1d1e3c381d68e871e140eb41838ef6060a073c75b01cd)) (q (ReplayFast.packedGroup 6 0x6412e850500360a84ad4804911663e04828904d2dba00c482083eb0d8e58d481848b3a1823e9c22c909711663cca7c0c33904ba5b8c7c58f8900623e7c7c094bd2cf622c2b71c39f0a920d2c01896e31f62431c22c858d214608742ff9642adc715241a58f9f297a1e3c399878910d6163c2c6840d07d241a27cfc5f50be611647cf55a99d5a3aa47448ea31cf239f42c6834b0a9217d43c495a8ada716343c4503b84763be22decef9067616f42ab83bf046a2e7600783708b7b2e7481d8493173a40ec5ce8ef92db20f041dc81f10e1e10a422c96dd0922122cb6985bd1d1940eea4083710056010c22c8ea31ce239ac74a8e9d297a04140d794849f87163c1ea4d69974a359e6b38d6a973b3be4b6c870f03e22e741dc84291ad25b74b694fbf8a160fa26b4cb9d07720efc77c845909265b74248848b1f8616f619d8fbf1b6a2e7c70f8e210b7a35a27e1cf1b20ca3f0c82e45bd84061c7c16d963b0f8616f27dfd079094241c26efd079035e3c825cecb9d00de3be4b6c83390e1e07c419781df03ce0ceca408371001e0044009802b08b25b7411a81bd0a1614342ab825d07d60a84b71842b2dca40ec7df8da31b1a328c6ae8de31846377c09b818103f6175c07296f10f6e09da81dc1df03ce06f4820903b1fa65bae2508c349f7f0dd41cf8e13212e12848544b9d9df25b640ef81e7173a124ca4096dd08fa123c0de8e171bc2386411d8c331fa612f4b754d6785b20b746dd4b9d9df25b640f6833b0e16116422f84751b66359c5ce82d9047608dc7df4fd39d9e5bbc78a4fbf9fa63f2c7818fbf1fb60e7c2a4810500a217ccb7b56fb846a143415056f9820a17cc22556f78706112cb7ac8271001578e29395e329795bce01894bcade3135407281d694fb29f416d8a80a907040ca4156ef835e4102b76c1af1d395bae1cf90a8add314c486056e790521e5ab72cf1b20623dec7468f9b0696025402881032dbe598ab71ceeb1d663b3c75f8ed31cd63aec1a5810300a20284b70d4bd2dbf1cfc3cb56dd8e0a079cb6dc45909693f0e08282372daa3f0ab6cc33b2daf15840358234adab00ec0aa9482ada70cec1f283e70a16006411a56d18b2a532ab67c6b70c3d58d62968221296251e27a4c0972c6a030a77ccf491df15b3604696cb80320352b64c5332d152b2e56581b6ad8f025cb43c7970eae030a7b6c54906f93d9603083949ea702842c783d69e9f025c0614f499eca3d4c7b688871e9200ec3cb876d1e9d3d4e01d845f1ea614cca4d853300765a1a7a7cf4f02455b1619d96c398ea0b7459c4f5f8ed61e54b314f4f83623d3a7a4c10502063d7cb608f48916717d401d82210f1e1eec08182830f2a21dca84861f0c3a1c5445956c186720cecb5fc1170c260a82b5ec5950b890f0e1e196bb80860dc2b5cc539077e5202b5bc73d0f295ad643885acad6710041b856b18006001412a87bf050937666ec82dd1aad5abe2e782730f72219ab56c32f02a2055cb5782dd193e5ab457656af865e0cec63a8acf2d5b0364a7f87b50ef55aae09095410c395aa6304829a99e70c7c67956a7812a030ab52c2fb2d47163467156a18d160bda5f1cbe517c60c845fb569f835e048aa41c121290652f2b4ec66905ed5a6e1cf85492d3301441c15697807659e2b4ac6fd0e165a4e22f8690ad230e6c2a49510ad1f14ccb46c03f2d170884b44c7972d0f1fdca515685807e0d72b41c55507295a0666d8b5305b233d2b3fc8770c3959f630e967b90ee1e52b3cc121043f1dac10f56778c3a59d644796738f320882b38d4552c8d59be2e785e6acdb0ccc34d885eac2b07740f29614acd733d41908ce6ab3f1c94685c2052b3d26ee4dd8d091a2a33d46738d0b0e3a13542e68331040a1a6c19086492af259a63f58866accf00fcb32c74106b51836308860cacc700ec10c56618a7e5202b2fc6490ce9579e07295e6ac33081c06d961909cd597601885312cb70204b2cd4b70441595e101815b0ee6214c2735655832a1acc25a55198e325462b29d577068959460ba869b0615593e33182d4ac9b1c6425d84e2ac971c9cb2349bd840e26f2b24c36508c1591e10384e6ac8b04bc324846aac871e643c3564184f61854155563f90a6215444a887d0cfa1bbc2f147cb8f96216a144d45100520a24168563d851a0c62b1dc2dd025a192c1625639829211d2b1bc4bb1661045632486788223045408881f2886b10ac21a55498e3e080caa45635897e0f5ab19c339031207cab18c189063557e603d95f8ac1f04dcb07562f861a0d0cb16c7d50fc555d610495748dd31ba41a1562b83125472acbc20529fe1c94a6d85bd8fc20d122dbc3650d4e0f6c69a85bd0962100c0f284530b6e565c2125629a8aa03da3e4c1370caa075c3e482c2ac4f209c22655f7abee03daadac2072b6a03e2a75c4cf025e53ac273561bac36063c14c56258a761902b11c04f0459588603d815cac370714b0d829aac3f1a64369561d9c4e130461d561b8c2212d2b0cc4132c2f206c42a551381a6544ab0ac0d30375584e44085e6aa33138ca8c86d0ac23036c06c8cbe82730d5c1aa84b2819f06240df40c983c604ec09c957f019e0322b07c655058558261ed9608ab93572440c560d8eb6207ab05c06f01f1582637a86f9096e079421347838f0606e2b03c04f0a96538ab02c1e5096d) (ReplayFast.packedGroup 6 0x8dc10e878f0f2e1e44399874f0e6e3b3c1a585491cca3a447e3839f00a2020445985770aea0e0c0a682df05ba19a432486732d8a5ab46a283072d5d3b3e77c81f113775b6481a41f1a09a04243a082530a4e165c77c96d907de08740f8878f0f2e1e4c767903120821fec3ab887113753d261eb80c3097e51e20f8cef9047241343a082530a4e08740f88f491cd507c63a082530a4e08743cb874f073e01440f8807e9e931e4c43887970eae1e3c3fd859702120fbc3a082530a4e3a7474689bba8f2162c7a441f19df208dc3a082530a4e08743c887370f1e1ccc2a49047073e01442bb8575070619a4231870f1df25b640f8859702120fbc215827b0e0a0ce437e83b908be1b6415489baa09b411c084874104a6149c77c96d9067641342a482391d520e7c0289097043a1ccc3cb879107021d3c39b807f0aee15d438e85cd210a5c441dc823718ee324416d8fd6a08f04242cb83fb04c23df43a082530a4e08743cb8757203b3b5c6ef96a6821340743a082530a4e3be4b6c832f208e01bc10e878f0f2e1e44399874f0fee1cdc7c28e5d1ffe3b24b9a973306961524adc970d070601fc2bb81ff025e1cc40778109021a1d6c41b9644a08f1d047dcc2530a4e08743a082530a4e3be4b6c87970fee3ee4b848ef8a03b1d0477c901d2e1240ee1298ef92db23ffc2a48e5d016e149c2cb832f073e014410e878f0f2e1ccc3fd874f07060e04adc807f03fe04bc06d900b07fe0fcc8129005202e57dc2c584a5013e0f5a80ec74104a6149c10e82530a4e3be4b6c87970fee3ee6b8583608e831d0477c4e83806e00fc2cb8e831d920ffc8054e83806e165c20083fb1dad1d0611c8031006e00fc2cb8e832e7239aa129cef9047240ec75182531f72411c80e87411f09411e81d82530b2e0ff483f4fb9a076165c7dc852d080242ea129d03b04a642ec832903b0b2e411c7dc5065a076094c85d8ea30062087481d85970f2e1fdc7c2901d208f0fec83f4f858062411a129d03b1dd63a8c018852d2e76094c83280971f0a1e3c3cb87930ff61d5c43883d7018616cc25f90a8a08f411c1b04f858a5a53e2129d03b2e763bac2968ea300623e7c7c2821d012a1e3c3cb87930f4a1d5c4388253017e16bc2d985cf0e2e51bc450573b8b1a162c7c28f9f20c95ac617d96b0ae730ff474857378a9215d2b9ace8300a23ffab99ce83073e3ffab98c7ab0eae5a9a823d03b1df25b641d0839d208d5cbea5b9662ae5b00ec0188e70ae571b1cb1a57298d9a58d22cbcef90476165ab93cd4b05ba36bab92c51304b95c8e3448584ae43041419c833b2d820a8430490a2ae3f12742f986690c395c3604a80971eea3e7c80254e780660d84a73807eadfb200c3c247ad8e7a20022dec58f0f5a542a2cbc5bd0b2e3ee629385332039165e2de8ef90b2e5bf27d3c7c50e8d3a2628585c4914b0e84a8845979df216f47dc85971f4e0d2401f82210f2e1fdc4528e88a057206c4194e899f721854815803f04421e5c3fb96d91d125c0e1cd83609f4f3be42de8fa72e3e08827d3c7910e6e3be4b6c85bd1ffe152430a8fa70aee0e7c741902b847a0ab27d3d7031df1165e77c85bd2db25c3477c85bd1f723e9cb3385bd205614ec31e8ef92db216f47ff85490b4a0cec10d878f0f2e1e443d2874f0e6e15dc2ba871d0b8a142c2ca8597046a40147ba804900be222c74185cf00625c4403f571f80625c22b8ec12f022a51eea3d815aae2359bc3d788a0ae03040c09056f7807e5bdc11055b980a20202ad4c67113713ee6b6c8fb92b7200ecb6c83492e22411cad496d92e015c46b87839b073a5c42b87c03b2cc95b9601d81552cb556e6b8795b92e3a5b94799571d807e5b64823971b87425992adcd6d92e2256e4b80571184723a8aadcd5b92e1f5b647dccfff203a5c242a4833b00620e7c02882210f2e1e443a78737010215dc0a68669169a0bdc7dc56a98a261902b4ec14d2d393e9e7d396d92d523ffc80e854904723a0c1cf803104421e4439b85772e0719c411b8fb8adef1e4439b9690ad535bdcb5490baadef5b64adc904d2d5300fc11087970fee0d8aadcc03f2e053e9eb7b8fa72e1e5aa4b8896d92b7240ac7ff8f0f0546086c01d8fb90f2e1d3c11c8e832e3301440aa8080ab7300fcadc94bcae235b647c997191f2d5aa6b6c97112d525c54b8cc03f043a5bfcb8bc2391cf95c5619c833b05360a642869713803608d2b54c339067640acb548f92ae230ce419d8f972d524142b87d6d92e1b5c347ff839f2e115c36b6c970b87360e84b804fa786720cec80e90c121763e9c1a4803f0c120a8400980fd00423ccc11087970eda1fdc091950f0332035477556f7adee5bf680e82391d465b64823839d007e5bf410e5705812a02fab7bd6f72e0a5c2611c8e82ae0f08e47465705807e5b6411c8e892e070e6cb32570184723a22b7bd6d92dee3ffc1d09666adff0e7cb7ec7970fee225ab7bc39f06965b6438781f1065e00c4b728e5d204a22cc7ba8f9f0856402c21d96ef891610e23a0c0310e815b9601896e3869656a63a088a4a12f00c43c794bc9f3f0ce47c0c5a101660972459c54900a2163410e878f0f2e1e4439987890e9e1cdc43583830bfe17f42fc80810aea15dc2e696450e3a20d443145bd9df25b642de851f0a7214fc29e833b0a0208d402f83390a06))) (q (q (ReplayFast.packedGroup 6 0x1e2401585291376016428585f306d2010c007834f1042112c231839504521cc41bd914f2df64552114c097226504d63c7888680b304d413d802b008616842ca85870be60d3c298805904420414085878f0f2a39cc73790f521be1e943c48877115e53dc671861f0c3a175434d87150c8e21943ea830a826b010c02c810d020a438202cc531001e00ac02183690be616542d082210f2a21dc30e861f0e2a1e4c4388587069e1e3c3c488210a16113422584d108c61a641ca910d115a4424328809529ee1cc419b85d5026a0384114837b00b21bca886d10d22ae02541bd8730ae1b010c01590f7020a5c348c1971529095c36021970d22ca43dc082836d005600442ca83eb093e5c5c410844d09ea5abc89f5717808643dc082802b0ece048cb8ac1af22f95c3602190f7005645f4b85c097020a06bc25081230ece1fec41083d72e1313ec22657078a5a0872a4dc75729355c0e2aa8392adff1dac3aa5485a90a5532b7dc5f3020a06bc25096f5a91a1134b78c8210ecd21ce456887310ee17cc45856e3872a43a23e0c8290f815b46b7a8446ad9b06b4a4656c58d4e12c2b57c1ad2d5b521411056738b2a0fa2b1cc5a107d5584ea4b9064aa0f025c05f549d869e042c0498730a8df05a40b181f2a8c31b1c2615065812e4192838c549073e01441c050658b160f524ddc9bb035a22343b6948ca09b152cb1147458e8a1e1a823c549073e15da820c82b20771dbc0905035aa0e553231dc6ff0dee18ec36d50318cca58e2812c5030a02105c1c9901d80320fa280bc0970b1651841ea47db84420cac3ed8792a02300dc01890d0a017095c0c88314a00b0434142900504413f863ca82189f271e743c84f0f8a663b2601f82209d775a3c7648f0f2cc63f847c98f0f020600ec75d50058f761e3a5fac1fb17e93ffe08685ff08993f4eb7888629f73042419c8227044a1e1c3988587011e09727d5c00b05093e8e3f5889c9f3f21dc4394f9b8e4219e444e87eb06893e5e390834481330264029800c9a8f2ff46a6831f1a8d3e26250844c9f0b1cc43b34f7b90e252b2769c1551da53dd63cd822a9da70e84a944ec99d9214cc2988fe11e1e00ec76996631d771e5c3b68ebb02453b26b468ec89e931e644434ef98a1a14142c24ee580825b32769c0fd2e413b3e29a85849d933c3c7f0803b2d82404411087970eda523475dc1b1202d2cd62c685b30646542a4ddc5f329391d0616d82df166919ce1d088968b5f19c430e45978026006c046425387f25b42099c5f3115d042612985270ce600c43a08109297a1e5c3fb8f8520763b22084c7410ce6042412985271df25b640998f971f265bfca4841338b5e165c0998ebb07e23e7c3a08673006201bc12985271df25b64b6094bd0f1e1e5c39987f71f0a3ffcb9a97332e1a40948088f75069615241c1873f0b1a26ea75dc7410ce600c412985272e36401273ec7f91cbb1e64a5e41338e8219cc018810904a6149c77c96d9012e04cc72e8f972dc63e4a72ec34d0e8219cc018806f04a6149c77c96d92d8252f43c787970e661fdc7c28fff2e6a5ccc81290110a920e0c398858b137711143c44133812e0d343a08673006201bc08482530a4e3be4b6c832f0b4a52f43c787970f221ccc3a787f70e6e3e147c98fff1cba5cd4b9996c10a920e0c1c095b90e6201fc2ba8577202204cc2e6841103fe042c38e81d72c251d0633980310b5e042412985270b2e0fec1fe83ef0e823eac75f8f9b1f46162c04b821d0f1e1e5c3c987fb0eae21c47a447418b2e16bc1f783fd07f619cc01882531df25b6419c833b2d8252f43c787970ff61d5c4dd82a101fa008400d82350a1609743a08e7d069a025c39f80c300a23f4a73ec5970b5e0fec1fe83ef2d8219cc01882531df252f43c787fb06720cec4dd82a10042006c11a850b04ba1d043cb87571ef641847418f1a937719cc01882531df252f43c988710f1e1fecb6085970b5e0fbc1fe83fb06720cec28685ed0a26182411a801904ba1d0473e89bb1ef641848358e958b1a22b273ed09d20d242bc7c480970b1e3b3a4ddc79310e21e5c3ab878f0ff619cc01882530a4e3be4b6c834d0b16025c1eb85b30f12030c25f854920811d067788edd1da63b9475d858b01423b3a339c7411df239f4b6085af04a6165ca5e878f0ff63ee41fe83ef0ce626ec11c8e951cd63a3474e8f7d812e3b3e25083d69377162cb8346738b2e16bc7dc83fd07f6094ca5e87970eae26ec3398f391de242bc741c1af2d4d39f608497171df116be2d782530a4e165c77c96d91cfa40d4842821b0f2e1d5c3fb8e831d9e5c0c8054ecf8802407273ec5af210a09847be49bb82123be419c833b0a16144c11a801b00be0a8473e467382123be419c833b1f563e24754825d00be0084b7d45af8ce63e7c77c96d9206a3df42c685ae8ce73be4b6c8673206921b643688b38f32086a339d0570b1616be77c81091f3a5c54b60907104a615241a5852704361e3c3cb87890e9e17cc8458f21054608e401d8fc71d2205540f8c39f2b71042612985270b2e1d0408481f107fa0fdc2d7834b0a9208743c7879310e219cc82b90790b1651e43c486c70bfe422c22e90708ce704242cb81f107fa100484245af8212165c0f883fd13763be2183c5af2ce621d20f8d04d0e82094c2938ef906720cbc19d823903e2) (ReplayFast.packedGroup 6 0x3f540aa8ea70c6e51ac26c84dd00c2412c1ba8d2486bb21cc856845b2136420c85f90670942420c85f9067218a40844398f37007a0d743f788210ff61044a35812f08b6426c08283491cd2135c26684d9089a13ec2fb963b01be0f5c04f8379209611b41d788371bfa080c3ad50bf89b213741f994e086f321cc22d909b218a408479b803d215a0d743f78821020a11341a487f928d658ec1bc800d0bf613d427d84111cd21334050809f1f0e312413190be98931fcc43887f5108e312426284c303ee1b0c0714c4984063124071563b90e6116c84d90c520423cdc01e835d0fde2084082844d09f6420c3fd84d909ba384c1e883f320cd51ae26c84dd28d6589eba39066aba719d444a8860a8d7431481088731e6e42b422d909b020a136c26c84a10892385c3aa90bf07fe420a862c45f10e538feba2906698931c8c38c85aa987f015c2a78380978717cc5e1948c90e738fc8108873210630c61fe84d709ba0ee421b48739c7e40848628c312e86412c77784db03c207a426c84dd07821164856909b1e6e06f40d7887320ce128461f8c4906ea309a439c3c108b2426c85684d909ba21cc1f285032d7521ceba283f51f0e42fc2c68872986338fc810946b20ce42b477781e103d23cdc0de81af2106136c26e83ef077230c4619973d18460dd4825546b9dde3a9c0168e3f2042431420881e103d213641a68097210642b41dc845921363cdc0de85f3094204140d78c27089a01d439dc8270e753ea626b84dd086d38fe01f8fa890830f3424e483d84061c7c27187d7aa6219f204cc5f50ede14bc1a4887f0206187c30e81f702ee0dec1428283097e12ac191812d107a21043e287d70eb658ec04c95d29c67135c26d84cd09b2137471f8e33026e591406f88310e8d3ea67d490c49ff719a424e47558b162094413880f0fea0f5c00183628823589c81090ad0822419c3aa852b0b1600fc1b187f310e251ac7fd562788be431422c909b0be61044833974b215a3cdc40884a1020a589aba5c4592136117c862841120ce1d542c585a50e061bec26c90ad0db212847be86c71dde388c1fe9082ae93162c25083d0ae87136c26e97488eab1d54ba18eee97671cf43fa4bb19a3a2fa425e8d1a8eab1d545d8845b21352ec622f90ad0822419c2508bb3016e07a4abf90210072025c1a68bb109b6136426e8f37035e04142498c3f023a309c3b383750e62412c0248390ae9301841d683908eab1d54856568b877a5aea3aad0c50822419c04b87551e6e06bc06187570f2e221a7d4c52f2d151d5601a8f3688233cdcba48eef006a5d147c3809509b613641aa8411213653a47d48103215a06bc06187550ed60472ba4c4db09b20d54208909b29d23ea408184dd04a6538485f83f7204214ac01e94a3207740ec3fc441189ba13642088eef2e8f53841f99082ae8b136426e9503816616841f6441188223cda233c7992a991196304829e8823104485f8e6f07e2420a208c40f0822408422f90c50b4a02dc38186fb03c207a485681bd0db21b1c61e83ef2105104601a8105069e540ca87440f835e42b2071c46708ca104420794c081bf037c0718730ae87099485f55cdab9a1b3aba0c103007614c410fc21f02355cfe26d84d921bd5cf626d84d909ba0e3c1c8850b00320fb2b9cc52d2d19550638186fb0c7a1b725e1d5410c3d2ece38186fb17661b745e1573585a20b4c1459733846214725e1d0ad09ae1364b998134976742b426b84d917665ccc31e8135826a2f0c5dd84c117792f0e25e84bf17855cce0f081e9037d2ece85684d703c207a426c8b5d16b612f40df8b1c9763135c26d84d92e662ec45d990ad09762ee4b9a863d16b15cd638186fb0db9579607295e4ae67124c26b84dd087a420ab90d0df08c15c6e1db88a8ae2f07f4b8ad56d09c55c3626d84d9097613046245503aa060472b7dc1050be6538ab71c7250b9a0814b1bd10d0689562e391954f2adb55742f454f7817e1d4c39c51638e4a0cfa886d56d0fcd4386ae686d09d83136c26c80fd020a040c7708ec10c26115a86fc35729d13a6e29296649cdf136426e89bb8b2a0f92454c0610721229e324812f0e420b7c1a287e50ee620c444a815d10cb11b41cf867c8da71acc0ca831a8bab0c941918b7886f717f434d8284845301acac54135965258dc595405985da0b4a02ac0592e1a04d411480550be60db41b4804300560044aa694850f1e06bc3fd8821089a127c1f5915f2c2645a202ac02b026a5c3429882292d5e17cc021834f110e54243c787970f2a20843b68877089a112ca46861f0c3a134409781a5033606bc38a86990c921b4c45388a910621f7c23684ad012e1cfc02a8e9b03ad08a6008804300b204d4b8685310be60db4015821d0f1e2084226849f07d643ac25090f0826b0164b868105008617cc298802b04421e5443b861f0d6e0db41b781350b8a43d209ac6c721e10166b8680430056161c02c8135020a43aca45878f0ff63df48784135ae1a01642f98369008600ac007813521d614c404b95d70a16161c1a788210f121cc4225846306f65b8a09ad70d1e9214c4021813500b2161c2f9836900560d3c415888f0f0e112c30e8669045215241bd88870a161e3c398809722c63b3c8b0422986d2003c2858463072a0164021802b229e5c2c8aa41358a52161c2f9834f026a)) (q (ReplayFast.packedGroup 6 0x12dc38084269e8f0364b14954e9e6f036c2e684149d731734ac540df81b6037c3a880be9d4f0b6c16c8bc09d371c7c08a4bc380762f0a141c5f505053a2e26b84d91bfa309c2608e029cbf04147c44e579042112a719c10502063e82709c4db09b2181c22b4c49820a5a5a361c6090c8106a601d96ac81c7038c22f852729e200ec10e87970eda00ec22d9015020a3f9409181b12035038e01f8e5f07363a6a04fc82d112502662b28e6f1ece397c7458f57073600fc29283610ff21d643f788210ff602647b18e331cae136426e81a9013e3d6c1f394e1011e525475c409f89ae133426c84dd0942112470f844d1c26378c27d85fb092612441eb8b9f1c42027c101871f01c506a672f8e8b1eae0e6c01f852506c21fcc43887f90eb21dbc3f788210ff602647b18e331cae13347538f371eb61284224844d09f617ec1eb83d1013e3d741ff8f6b189204740d480e30bc21b0c2d54f3781323d8c7458f57007e397c1cd852506c21fbc3fd88210ff21d6475390bf1eb93a9e7198eb9035e3b4c7538f5a9da71284b848f7c9d4f5d14b538f469d1702647b1856b08be3dc47b385230be63d7461883b91d723ea41f783fb1eb63dac2c58f868133026422c8f5681333a2c1cc8e5f0696149401f83610fea21dc3fc876f0fde1eec26d84d906ae53a47a584411c66395c266845b1ece3dc42fa80989d17397c22c8f570a4a00fc1cd84591eae136c26c835729d23d2c71984d708b63dc42fa95292a8605347fd4e3389b6136408281031ec6437c7a5488b910e53d4445480390061e5a0cfc02f2e31026643f95432a52187c141819f035202642608e329cbf15947378e5f2b963a2cb6a8ea7046e3d3272fc10502063cdcba186131cbd3a9e7ac83532b963a2c018852704421e4439b879510ee1e5c3fb84d709b65b54b3c8f4d029a5a241cc849d0cd21a2c7538ed30c395a262b584d709b60d842bb8f570cd20ea424e56658a4e5b5400496e4ab973ffcb9e509b80765aba79bc4db09b203f408284572e853b4e26d84d90be617d4ba194e91cbd39de01d82209cbf136c26e8ed28ad715242a585430aca39dc2b58f3721363d6411e8e8b1cde15242a596891d4e15ac79b8e5f0a8e151427884f9099a00bc110878f0f2e1e54410876d10ee572c22c9742ab9704142258121089a187430f812f0cde1a64ae5509b89b613741d4838ea07306c43658bc28ad753c401e84f11cee15242a5856b1d4e1a2cb3285490a9639dc1d0903921363a2a2b5d4f1007a15aa72fc4db09ba397c1cb8e568ad713c4b3284f109f215acb3b50678e961da27ccc03b02413b4e7cc83971e9539de2a585491e9a39dcb9f90671d1653c40179743020a3b4aba1c4db09ba3d8c1cb903ea9e3159473750678a9615247a684f109f21bec26b84db0e121594833803b29e25a2475386910ce212741cc83c12a863cdab44d067007613c422f8f372d1200ec2788220a9e339dcb9f85491ffe40fc833803b020a152c7a684f1029a04843b5876d0fea2234a788ea708be528c79b54f189e213e42d74e77a0ce00ec73b4ed382aa15242a584f109f23b4c0908f370eda117c44685af1d4d39de833854b0a923d34278854309b6137411087970e9e5d0c1cb8fff1cee0554a7857438a9615247a690671f32040cba196d51d155d0e2a585492e7b08e47ac54f189b613741c794f1073201240404e8b89b6137474583971ced3d3626d84dd1f820e5c7a64eff80623bfab59c4db09ba22a277fc04f2cb53ade29e80452d6539be7348eb71cde099479e4e6f9cd23adc7378f1f217e3c92737c35d1cd23adc77f8e6f1e2630c47924eff9dfe5d0c7a2973d06ba419c293834d0f0a1fdc792974706b63c4aba3ce6918623adaba1c35d2e8e5d0a77fc58b0b1a3c7cba28efeae8f39bcba3574386ba5d0cba3c45f1e255d0e01f8e9aae7b136c26c85f30bea3cac86f8f00ada7162c3c455858a425b4a725ce4b18b55446ac295108c331b1c30c571b8be616bab1dc5f30c39589e02788b4a1070fbc7924e6fa1060e6c78c4e699cd239bcba290c5816e099a725ce4b097a3942737ce691cde0fc401b835d0a4e58ec3fc90c52c4d58ee01b8e5d06b9589e26c8e6909ba16541f6808f1cde0fd401b835d0a4e406ca4d8037018606cc7f2560d821a0a12208c4112945577e3fd9064ab6b152c027822aa8d713e430e50c586c240e61d0839b20723ffc74950ad84121c9c1a294c72a75426e26b84db078e05ac24e508389b613741cc83a10722018473a506789b613742a585491dfa0e5c78c4e27987612f4713504b985a12f47035021ac1a104a7ffc4db09ba5c6a7eac0db2b693e1e1a695df1ef93cde26d84dd0a9615247ab839720053bbe1a68873021a1cea252c4a509465302753c4db09ba3dc41cb90549d0755742f34e6986ba3c7c7988097006e38fc3cb8757018606cc7854e3f8a4e529a439c4a11ffd103e17d950a86f306cc061435d9e6e103c86290210a660d74777803929460d748568f37218a408477780390ff21d641bc80c31f0e025c71f440f86ba103c77744118ff21d64061437986ba3bbc862902100723a0a1aec87309b2137422d909b215a0d741bc84a12c4d0d764398f370822135c26d814d06ba0e6424e868b1faa05547538d25808202321bcc8731e6e104426b84db029a0d741cc849d0d16) (q (ReplayFast.packedGroup 6 0x60a67d1867ab04f015c11654898e2a5222403c07b0ae21924097880695b7134c32494c0952b2a5454b832315b5609631582aab02b1c84c0a4a9586420c9454a5823840207dc54b58218b22171260cc4bb1831607e10484e684f3092c13c581d8b7e1472b69d6d30f1d606e4dc8abf05be29ea62fc2db18bd5f5655f89b905b62aeabbdc7010e0e2b3e14397d506312a3602b977a94fb2a3453e82df05ba2b3a546caed151a0b6456c55438e32550ac0ccacd064a2a4ac0bc1d909dd0e2e1c5806cad97003cb65560d8bea583258fcb2305b62c7a483d7cb05b6241ac0ac7151bad276650c82d913b1604e315828b054d604638086f90dbd08f6168823d05a9603e05797fab01b306c6c383231bad36d625e8db498130c84604561dac3a38ba603c321180d602e3cd904cb0135f9468058078e3e1c846e95805897a373abcdcb7305b62e326ecd79b1bb1600e6d68e0b05be2e5a6b8c6490c9635c2c00c20903fa080c5914289a17e0a22bffcd151a1e12ec68657c589a65f12bfecd01064a3502bfdc59b04b95fe62ac838eafef007400c800f045e514403657f59bb630741918d88afe71c0437c86290db5374661084bd1ba12d8685f8b60933f267c4dc82df12095fc65c581f718355fbe16f8b52afdb1c843928e0aafd714d4bde57e99a820c945f957e797960c9463957e597e60c7c67757e38ae245e49f9d3f3073a4f4abf0c0a5014607cabc4c64906ea5e2423657df888211aabeec20b05e254840df8087010606140c380292fb7085c15257d9a83e0e6c9f257d7850e5474beac1e305a15d8e10a821714125d8c4ee434185be0d02be9c17703ad5f4625d8d1a916f12f40bb88b6af9f20d43f457cd85ae0b3abe5c91105ba2722be4c81d0fd15d0e2ac9742af8f0dd427396172b55219628685130bb90d06097864904021c84192889f06821f94418889510c951ee096864b28f55daebb58746af8b1924b3657c388a60f6c25857c183120a1c18c57bf8426085c16757bd8aa21612a5cc03129725bca7a6c5db1e995eee14783188c2705243099030af73114ca7a57b78c2a0452309c61305a94f8610b83570c261472373c28b05a119fe06d95c88cf719fc373867aa29f453c9f083a127615ed60fe8a96aeaf1c7cbab57b381ca572609b95c8af6304bc1a055c986ea1954ae457a9af521272bd7d35d2f5b4d141cd9338af5704140d457a9889e40c2bd2c2e72f4951eea3d8678af4f1c7c27340ed8042006c07657a5850e5262bd1d2e707424b42bd0c14905a95e7e09b846a8bc715c42f1579da1aa477c1d091c6ab93572420a579b85be0b646bd483f89820c9441f579985ce0ab2bcbc3c72bf94b6e96d839b25a15e560979790af27078c16a474b825a568a39ac74b0e695e461ba978f8c9211b2bc6c72309cd138639184e0ae9b15c4ba6578b872e0f32bc4c1d308295e1e2a495e2af0b00fca51574d8e465d3427357838c7e1502bc0c36b0a815dfe36686c926d55df635c885eaef7153c1c2577980625bcc1cf805129715dde0a482d29eeb3dd43c75775a2da50941cf93e8a7f30e7496f517fa2fe4f5c1ce93f8ad6b5ad43c95773a67244941ce9344aee307ecbb7c325113d1f8e41d87e2a93700dca4d9704ac3f00dca4d80c0a49f493c1cf92768f0705dc3c1961eaedb524c1eb576b8f8a568abb4cb931b460b7c6f457678d221272bb2cdad1ac20b645cb434184020d02062c71f01895d8e0ca831ca8fb192ca3e95f8aec345648c0839b2299060e0c18738aebf01a42398394aebb192c09694c0aeb71c7cbacc20309cd5d0e20e806b0725558e0089742900f0dd4ab1846d105a201a2f1c71d0bc55d5e0fe80c4aeab0dd423653b9873e0e849dc483faa76531c41f5753891a124421e47d7809e539a088c11108ad03163eb84e68183031400180c0aea304143985531aa62139a2f1c64b0bc619f4ba7c89510f55d3642a887d0bc55d2e3e19708ae8f3e14091574380320232b9ec06107255c662fa810305095c460818282ae13224c33c543f830a04621a4c349287d3e1e0188f86a00b17fc8025485806e521281ac037206916f61a685bc8f93134c3e454eb840653aaadbc1ff2b6d2d8628c8b608b5f148c2d74fa19f424f1ab7bc09506f118662948618a90700eca4156cd8b9e5c42b57c5252ded57e60ff95f88193076c064559d8e4a5672ad0c2052b4145462a891509f133e847c4491d83fa24727a3c2071e8d5ab601a96ccaca300e4a514d13840a344aa92c2072a4942fe0a290be80b304f402c5011807e4042ac8c3232ca1543e0fd95909a43083469054a983fa52a27b4c3492a1d20fe393883e9e9710bc7a5409981323da2b44c5490a964a9a339c5250ce559e61ef80e9084959662a885530e210f0e29c83c2ab9714e4a4055a38c960b0aaa1c4e32c2e1052a7ac18b096953a628785070b0953860348390a92b16641f651518b2214d428e406580ca07ca85fc22f05a53ea67d490bf1f420e7c9e350bf9f1245127d4cfa91f1245027d4cfa1276508ae2a5822a9f430e841ce93e69f1345ac1cd91509f0f596403e4f6b8c1a0a7a0adc20102b5247625e84e29237246c48e851c9ecf07ec102820114ed3d8e42288249ebb0c7c5f84f5b863e2fb27acc5cd01b61fa43f38763103a21f4ad180f89e9b176428e4f4b87b6582427781d903ba) (ReplayFast.packedGroup 6 0x60fac99c18b326308340df592f81b257da41dc83b105d18ce31986250a3964b62aa838eb23b064cc8e58f5808263d2c95cfa30d9d354e3559911096d2e26c73901296df2e2416f82db16dd2e265c482dd1aa564a6c8d8428b24f134c2678e18b24b14ec2e259238d5614741f184b6b2430f6c20146078c0a181ca7a591f832a1acc18c4fa391561fac1a146779f4619dac88c3550a766442c8ec18f005151f616e947c9c2f134c2688e16b23707ac23a44b983ca12e2b02c423084a1c04b0255a5832a5692355c6ab0d5e1472c8cc5310d96615ac8bc52f2ca16456bde85850aaa10a232ec5530cba1472c89c5930b2a12c2c88c5950a39643e4438f2eb21b1a9cc85c72b0db920a6414888cb21300dca45590789aa1344050858f07b1210ec78884328c1641622c8e96b207011406a59018b1a56021a4cf6d0e660d22c7fc7991e1d63f626a84d3099e37b42458e30b1d7135426898eaade35bc4a4658dd80826372c7dc5f309a2134c2234f6389a2134c2f994611ec6111aa30c4d1099e5182c7cd8e731ef3d2441558f5815200a2c79c5f309a2134caa6878f1042111ac78c4d509a2162c1e84f6d89aa134c7b658ef8f3263b62938e76b1d7025c1e958e98a66528ac73c4d109a6041422448438ff6210ac72c2651de9638e399969ab1c301441bf58df848e430ac6ec0a901a9636e13290c8b1b31e9404e825502f21cc2c6bc53d07f60dc2c6ac58b07ad634e40298d18f325bca638d78d18e211b22d6c6c90a5216b2bb5c10101fe040cbb55639816658e2c66c06b31994fe61d093f8b19f4b3496a839f220563362b08392b197183414d56778a6259da305c60f0c161c42c64c6050c061c42be1c6ab2f85555e07295568fab1c9c3ea58c78fd2215cb2358c58ae2630e75386ef0cf9195e32c86570a396306392884d29765332c5fc34503a61f94c5ec7732c4162ee10282d91a7e57e2c5cc5cf114160762dc981cb16f17342f35653840a594ac5ad74f1d4d62ce324867caca7594c07c578f825e5e3ab10c1ff2c415596ab2983eb1631c8cb2358af8e521b62c56c71d2c8e214c42a889510fa19d4c55c6ef0bd162a616f94c4b14f16541f657f9871e5fe4c52c55d0e21628eb2c8584b14317342e78ca4b13f173c753589d840a0d0ac44c5710b9e6224b2f589b840a1c947ac83428f5f173c13b87af1d4d62662e785e70f5e09da753c71d1d4d5e262e6871d0ae217a443d888110625e22c4bc8950ebd6256b2980f6b12704f40b65247a48e498a10fc03b043d6246123824502d95e2640e9788b11f173c42f588d8ae219f2c45c60905416226ba785e88cff173433f58878b861b82c15c7e50fc21f143e9982b0585610e38e9842b10b18f4370562f8c621b82adfc7210fab0824adf47b18e4a173c3d882750396073cb1747b18f62536c3ea87e1061a071cabc5883abca579cacdc81d0f6d038e071835c867f1c94acd833e824b14cc624411f824a001408f5881809e5b7eb6f8218ae2f1c8cb8b563d8a7a0fec2e25247a4760e6c9234e2786a6389a6e2c0b31f0258f40144d85982a36141918dc4b01b0c8462d4c0b98166032c3fc7230e32376a6e6cc1b1bae12fc6e6587d9c8e394425f8c52b0f738246d5832518512f0e2988bc2b0df095cc3758158e3e6052c11c1ff3045601e38e98068e970b743a546138cca184aad5c5d72b555ee635597b8aeef1994bbb44a589a2129206fc09101bd408626a90208b6f10b42db5849b0925e32713c5590a3938867138e209b2b36e46ca831f187161e631e82aa832f02bc1878113032d61de2a885dcb0eb086cc39d67b0c4161c60ae9565067961be0c8831ab0db06bc091800b01794f8ea0c93e3073e459a741c71d2e3913863918e8309c1364e18f8d92aabf1c8caaf85e6b0d718f41565863b0c660fac34c2872a6d619e2ac841d0bb9436ec319578a1a7434c1cd90daa7f70e841ce93fa914f0804453586588f60e3ac31d56930753f0e0508fc2b0c344bc89896af227554fea9f9672a9c7015ca7154b7a96e0862c2fc52728796176293852d0a664f5ac2dc54b2bc561662fa861eb0af17cc30f57158e465c52bd1d339224a0e849ae5107af46441ac2ad13527320e849bb585385b62daac28c04f0a5a22d2c27c0a11ddd613601d90e6b09700ecb1a57f1a27a4eac9bf8e7d806639f43394b2b96565fc2c24c7232ad94436392910d2af5611e1e28248b0670284b6f4d4f85ba353aa3dc2dd28f52c7e58f9832b08b080416f983eafe36004bf858298e4260a41a24b1f85be2c7ac21d78d0ae255b2753c5710bd13686104820112412dc67538da105be2dc24ecc20103f62c92483c90713b1610629881af178560fe3928344b07b14ccb3357cb85b60b7c5b44907920e0b7cbe5583b8e4a179aaaed55d0bc956feadf94c4a3a70e748e958398e46559a3bfc8310efd60de10498358e4e139cb9ad4c72ae95cce37c87071b3718c43484c57aad255e2373c2e72f7e5cd20a4c2e72f7e0524bbb86e72e652caec00820103f62caa605cc5706420c946054c579b360c7c62b5833980a0b64597583185420aaa6d0cea71af127664ec892a981f36841908325181d368662e831f1b4160be5e482d91afd60b629d86c2b01f1c7ca988e9a95df2a54577470d8e1e1c342cd825d301e02ac0f9582b839a0c2aabfc18b2afd))))) (q (q (q (ReplayFast.packedGroup 6 0x261a50ec0370a6261cca454a19959662720dbc1fb02ee06da368c6990e361b4250ac0970b1e0952507c03732b1282e0f48710940f12344d84a038cb60b3a3dfc79b1221043608682fb050a1efca85480b90164192500c18906290f6619a833105c10036006881507b127ee296858b2c8608824efc7510ff63df24edd96b19e5272600f8017011925de19281c8860f14b418349719f26086218cc287059e0b3437f8318912f14ac44b49418b9e25da48bc72331621734ab649118a9e609a46fc9db2062295a252c4c1097666220e4c1c9122e283c4e48a15003e0d441a9848f091a122c6928a1929d25f8c4fd41c98392287448b8a0f330a282c4e48971142a173c46f80d9066e007c1aa848d0916123c23b8a1929d227ec4888d25140e65fc38e857100f607fc09784a522c1245e0e48a1d330a282c4e480b7142a25c446f8027003e009400b8f47097a245c0698940939366540e48a1d0b86280241cc0d908d3081c07b41c9907211a450781c9128212eccbd48b7816e03da41cc8390b4a11a4507871912e2665405b88b711bd20e641c8a14916f0364451c2072c52138a41cc469141e07244a09973141612ec4b885cf11be081caaf4469839225044b8835106aa11a4500848f28ee244450a871710721694069840511be59bc44084330ec6571c4fd48398392250450080d3332911a6247891103fe237a0e4c1c903f2237a0e4c971066e11a450c997f0e2a29845008839116e283c4518867039205d44e448a389a213545058f4b1405072645b8a0f32ee07dc48881c90906281a0e4d9770392228c2348a190e2a20e44b8833714c265fc1ab835513be569450584d110c220c445b8a0f2f22122c4fd597794c20d5c1aa89df2b4a282c0bb846914321c54cbf8971066e20e42688867116e283c4e4d4770eb62724503812f091e24424e4c35306ae40c424189c9025a2442451c35706aa277cad28a0b097e05dc530846914321c54cbf8971066e20e426888630fbe561c37987b5142a237c45194fe94c30d541ab869b32ed22de41c846914321c54cbf8971066e0d541ab84cf03fa1304271884f10ae218cb369976907366044b84469a8ee1234507871909822984505869902ee11ec50381fd099e25c419b84e3116e213c41c84ab08d2217ccc0c5cf142951de4b880d911bd298623d8a07091a283c260871912e20cdc1a9835506ae56944ef84b1027205d438081e50856280c072849528ee24424b0d98114c22582ccac35106aa10245005993923e5694485599186a60d5c096812f331f274ccc6d031149d662e46b903111d16626466997311d529865308a6a822b1c7408a5987927640c44a74a61897a2982cc2c35506ae5b12cc1c5cd30716606cc084bf09822962cc0c9570976254acbfc35306ae192c32489c92062281acbec287054d65eecb98a0ab2f312848b9597793be1a64ad28a0ab2eb078c0ed81beb2e7062c09c5971873e4edacb7c2a1054d65b6380842aac5b0a1cb3354c3ac5a530a3e5c20329121f2c3a5596b864a2f8a679ccf317c565a6b479338b2cf1a1c3975965882e59cac06c55d0cca3d92812c3ef20495fd62c885930e21367e2e085bb0a393036bfa980d181a0c946cf580d863e6032b54c5032d51658e6708b5f05b23402cb0c19d0202048a7d5c2fb1f560952cafc0db2ad66576b0b98b0af4f081cbd35547aa8e047abd0c6652f4154461d095110ce55cc6b9896a2ada35b44b4d595b8ac208dca4c8234a04b409420b8371001e00447df8392b2b317ccb3b5957877610facaac40d20e15f4e06d81fb06621354c1f96e30fd25f4c3f3887d0fd220743b18725040a62dc2e680db0a42104c07b858b017216cca2fd45f31a9654eabb80f4b11b1924c464fa7825a3e9c3a5557b863e55eaca8c2d930c51e0e25f8782b29f1c1437e86dc916722cc4474379812e0de2c80c5350b895a96c80821ca0fb41f4b5255c18fd220742e680db2b82036c3f487e70ec621f407b98b7016e169420355e989b657a2ca6c5050b895aae2f981052d55063e0c784550965652e6ec8bc4adeb14ccb2840fb820a426c27a96f481eb03d40e580fab1571c743f287e7112a21f4c55867cb2930cd4096875a8633078c18c4bf58e3605dc25f8bf499e3036cacf44ad89c633c425657bb8d5a5eeaaaed55d2a9d651e0c594cf328b09940e059438b9e6506391956d3161245e50089fd0051245648b8915005164fe4dc82df16a934fe1008d3eb27b149c10d593b8b2a0faaae4c5cd2b9164e62be85810a39631e10a8266b0af1014c53840aaf6714cc293933e8a2f145c28485c4adff14041ca56c98a16140c2c256678cb60b4285cd5fb037541f63d2878f2a99411601a81ad0185406e1918d828aeb152c2ba4ff7840208145444fa58e3e631a798c5d72f653ba62c685b29d4302543984c31adfe04821b0d07d06c2406c6188ee886c30d84b338ea086c314cc01f8f3106ba08743cb87f706c20e641cd96b320893cc626b84dd20fa0f2421e4ee9ad92406c774853108be42e2774cee91e623e9484d8ff6ad933ba4b3ac0372d915756aea8896accf14ccb33839909b613741d0839d06ba64b482250958a6259d4c2b4fa5820a040c7d2973f212964de2f9844cb20714f4b5e55e187ee640a823c5272de657848234f759eea0872c9ac4c103fa5462a63d8b1298e) (ReplayFast.packedGroup 6 0x1d0c4a095a3030209ecb1589ec8eeb04e43ba848f129224c44d849498272252449888d292931c7cb238853112a04e449889490e3e0d441ab84610c2a597c2b889b6929304e44a48a1f0b861b8431e89a29293124c3ba494192ae51dc4778177122a1d0a3d6c333066e25b23bbc5230f5a21aa3bac139126224144cf812f027224c44a089b10916268c3ba962111a51dd64d187750eee21f444d89b70e3a63124a0c35106ae080c466980e92630d441ab863d08c124b62e7890091ef09940e148df8e3a6222442c9cb0ae2275a253c5cf136d04e609c85190a0e190446f4413840e53f209cc413091e04e2252d0e12a1d04e620984a7110a07241788139094a23dc856953905b60c8446b892b11b504e6178892d0e32133cb23884f10aa216ca2987eb1a262134a8780b700de548c09c81c3126124b64c788cf0e32591c42d95bf0fd60b6cc4e8969064225b4495c287054923f62e79842910b129c53a871f0826124c23e8a5706a20d5c44288fb2c8e214c44a965f119b18542304885946a15c453948518bae5f1a3c1c2db2b7d129e253895714d625dc209849314d2129c514878312ae07245328a6122191e0e2b88a64894f29ac534871508260d441ab997314b2134434c8461092618545148a65094e51dc53085712ba5129e1a983570c92192ccc7441390a2104c3c18957094e29945308a6b14d21c54a3b892306a20d5ccb9846108f2296430a8a4f13d21a643248861112a254c33c44a794ca29845358a690e2a51dc1a8835306ae28a42b8997308c2127452c86152062134434c95d30c96274a209c48b0f06007c1a8801706a653a404684771256104c47e8943119a253c4968fa9129a10bc4a444139256007c00b808d08ee2214a74898b06a20d5ccb989d913d2104c23089f113ea18542538941040207224a0c35106a6244c49389191f5215c421789412ba524ae23b88850f06262c1a883571256257c47b81ff094e11824c5c7170e2a29ba253d97308260d4c1aa993103ca129c2e3842b148a173c4bd44a7b2e627644f889e90c2a129c51889f52ba6262c479857111c1262e06c898b0ae225ca518c8f701b2263a253d97313b264c40b789f113d2129c0e180b713ea24ac5188a5511ee04bc03d874301e71d7407949f5803e005c04694e90a32141c28a850f06aa192448d88e914a6288c5238a3e93e30cc40e449e989a6134452549d98d261a6c34c89e92f8228e451288eb14ba297c4e8891f8ae251f2253c20d10be1f8443c81bf031207241a1832113c227d475389f08827007c00b808d29d2135448f8913146228bc51188e1144a04bc38a86490b9a036c0ff869913b2218ca608835103a5914253841293b30cdc4b9491f86a20d4c1ab89d9148e0dd448f8adb27de01ec479914f11ed4fbe1a8835306ae24ac493914f8ae25f8c25093ee95b70d4c1ab91550942454a48fc8eb14ba247c4038a5e948f1464283851506a2143c1a98357123629544748a53149601ec2b899792fc5276628c85070a2a143c1aa89d906ea246c52a88e914a628fe03d857122c127661a8835306aa453a496c07b01b607fc09797912ae220ca442c35106ae29d42308615091611dc51a8a5714e6192438e85710cea226443e94cd13251e0e428878314d624b40fb8a75125a29cc47d888503920b7cc1f848b0fca62f451a478390a21e0c4918a6911de24544ec8a6114c9288616f977093b31c540fb999128ee0d4c1aa835713b2296409c84b102de078c37f869308ea2b6c52749d98e2a07dccc8947706a60d5c268869902ee075cbae886313a61924cc6491581b2261a3c1c35106aa122c23b8783122a1014204842f0b4a07240fd832513b2288486d8a6f124e0d045294a21a1b628ba48ac027003e009400b8a3f122a287c51b834103911e0e0cc8025002e035405b8477091653a43c1842f03920c944ec8a21148e54641a08a2f19e22382a8cc92719e22322523c8f719e229ba510c8e919e2294a4ecc919148228841a08a468f07007c00b808d03320d441a9835508063ea40e485a513b228bc470871b064a1e0c6788a252c0a288251cc35506ae664a4b0c35306ae662a4adc9cb00f6235a428c85111bf0d441ab8460910b0d4c1ab812f025a237a428c61510a224b453a975b10a62254442895385be0722442c71f06a60d5c33c8e9b0c96237a428ca390e32185426f835506ae5464258896103926004a9d885310a2216c44a88850fd6254c4af8a5f064a1b424a9c95311fa609c16f867892a70c94bb786d105be247a498c95f1262254c4ad9827066e1a64c4755198c2a137c349962902722584a8c987312ee23f2c39c6150d26546438c84cf0406138c42789770d26257c4988337304e217c2e7895ab04f0d4c1ab86490c96661ab14c7010d261bfc38c84cf06a60d541ab816f03c6079423a842b2c52130447e895f1262253c4a68203066e04bc3248fd2ac530d4c37f835703c611d434986152a320724a9d832510a623f44af894f112a0b7c74d4fd38bae3f4a51cca39004e007c01280170386034c48a87190406138c42d87eb10aa514c0e180b72c52072447b8d13131d58a6c5481c8947365ccafa84bb14715466c9a9519040623f2ab6d83d2679436e2e690da97eb0c945fa410d8bfe04324f4c69b0d3227a2a3bc337130d33ce1ba95aa95971c942f44a618b9e)) (q (ReplayFast.packedGroup 6 0x103424681c9004a232410289271202173c392817f027219a41a3835106a60d544919835303e650cc1c88550ad215bc3b094531216213468983212a220e7c80b93b086ef036c09c848102fe009428c85070a2a143c40e956b0936246a1abc42b087905fe01282791226125409c402582721244012417b8b9e254a03cc7291b3500960bd835306ae1eb40bf903100f200944f088e112e6288c32881ff01b2134c09787430eba03e2012c07906a60d5c0bf82af004a05ec28a825d003e005c0a6808d02720d1c1a8835506ee1a2411d86e921f2451c8a091432206453402b854f045a17cc2c785310e891ba61a986e922b243f439689108dd304e4334835306ae14bc374861d09f217cc87d915300ae08b4396cf931e1d1ba644787991d910dde0a68079027205fc32d802502f6145412e82d70a32009c1bb9667053e18dc1a98351003e005c0468fa902720d54bb086910a621cb421e840d04365a3c3c79143220611163fd8fc286ef0d4c1a8801f002e05340468fa9027205fc32d82d703d60ddc222869086ef0ddc03c813902fe05ec3d686370dd1206e42695b311411ba6093835306ae40c40bd82d702721464013829f1406088c0e4820111a626644d480d9109a134c3ae945329b61d0c3f3827104ee0bf437447cf8f9e1e421bbc07902fe05ec16b896d12ca233c09c865b003e005c0a6808d03920ddc40d86910e521cb44c9898706425cd4b25481b827219a41a883530c62264c1909860888b04e4396944708790dde09c8689055901e603c88cf00f625ca03cc37702fe007c00b814d011a206c03d802502f6145412e88f30b9e0abc4b084d311b601d403c815102ae1eb416b834706a20d4c1ab88e5049e093411d81c90e4a234c10c878f31b21cc447d85e930760e7c1d085692b0a11149da48fb82720d4c1aa88811106075c3f580d712be55e421583212e6623ea475c7010db9239611d835106a64fe4c6748d787424b7a40dc377044605440ab835306ae05fc818817b0f5a27844708a2309a628bc06c85cf04ee1edc0eb8651830205d4512997312850dde09c801f002e053404682d706ee01ec4b982490aca28bcca1848d14510dde0bd813905ae05fc0a88157055e009428a825d0f5a007c00b814d011a0d1c1a8835711b6258447088cf00f201d412481c90aca1a2447986511036093c46b839d06ee4a8495282190be614c4b2148d7827219a41a9835725526564955465189a60d1c46b824d04d223944b896230ca211b441b87eb0eb60bf4abc48e58b9e24443d08acb0e7e22040bc81d691af0d4446b8911073a1e6c96c878f2915235e09c866906a60d5c96e995925c1206e1a8835324fe0e74940417f839205ec3d682d9138a256c46b89691292213410081390eba514c42a964b13a612044e784d3025e1d0c0c0817513a265cc49d417b83920b640bd88d712d205fc4e9872704f2256cb2384a7a8aa213213cc491027105ee0bd88d302f604e41aa82d706a658b40f582792ef610ac472427982720b5c0e4894f02f612341ab83552b4a23ac09c82871406088cb1681e30cb65f5c47d88cf11de12ec2eb953b109e536c13c831482f7129c4a781c905ae24ac0bd417f891a04e20bdc965126e04e41ab83552b4a0d4c81889e9135204bc4d5897702f605fc40d95e50f6e215c4ab481b85f204e440d885512ad206e2eb834728a6206c4bd89b12c32542c42687ab00e201dc39f497b8272125c4d1956b136d25de100833102721d0c4278957ac8e281a4a9c22304ed129e4a781c905ae0d5c1aa95a506a640c44f482010662254c4b289a9134a04bc49b84a702de07943a18425109e1d744ab44a7926e0d4c1ab9031135204bc1aa95a513d204e44bb81eb1282088c25349378e4a26da253c35706aa56944d5820106620d4c25387b710ae1d8c0eb8177126e255c21186f9136e62c4ac789b0894f129c13b497786a60d5421585c70e0225dc3db827504960c6a4bbc9b70e4a0d541a9842510ae1d8c4abd81f109a26c403d84311345254e09c835306aa58b40f58957040204e432d97d714921c6c4bd82871406088cb1681e312a6139c42794db04e2092c18a494f83920b6416b8949129e035c1a9835501b2036c4b2895712f5257e46780e511c9255ebbd842a92a71234521494f92920b5c09c865b01ae0d4c1aa88cf11a60394472996d159d25264b480d911ad250632d82d292631a5c34a878a920f1bfc36e48e983fe51ea39ac7350101233638e891e910b0804c1f477585b653123b8d14922aa0e6c8bc41398ee204e449889b88ee3221423e877502721dc4176986b13511dc63ba89410ee2221423e89cf0f060722442c1c912920d4c1ab88e9206225043b8890706a60d5c818871f06a2607c4298895119a19e433d864b1109252623c88e992821dc43ba85190a0e14541a8850f06a6246c5298949093a253c1e6856512fe650c474494f94a6080c38f975b10aa514c43e8a3706a20d5421688e91482036c07b98b7016e55824a4c941129225361e3849c92931dd409c8a3706a20d542e18402928314542878775091e141c28c84771236122c5118a530ae2272409c848f091611dc51194e9330a0d544748a4700f645823b8c7750272293c23e892306a60d5c81889d305ba04b4cc28a5911de07fc4a087712bf211e4514494191de245426894770f86) (q (ReplayFast.packedGroup 6 0x4adcaba87e129b61f4c18686ed0d3e1a7413a80d901c2037445d81cd2576238c15885c311aa57bc167454d842e08540bc9537063a24f44f589dd03fa236406c89ef0b9e53fc3db88fb10ae1d8caba954f036603da162c63d054d073610a8217256e084c93e824504864b24880854b0a4e00c43c2878b0e7e1e7413e9622838f0d94c904179863a071c16b8179143629c447c85cf0e4a08142a64179838e23240bc82050402231417888d082f3232438d81c705ae085c10a834502f21a4c376869b062e27bc47d88d882f3232438d81c705ae0d140bc82f1058a073446842c5863a173c4d941cd91f626ca0bcc8c90e36071c16b83450fc20c740bc81cd058a173c16b854d91f60d12162c54d13a9073618e8217042623c446a85cf2f42242c46788e711b25f1447a417991921c6c0e382d7068a05e43f287e9039a074446288d105e6146447a41d1868a23ec18e80d9068a1fa419b8925025a075c26784d314c62944b29847f00f628aa0e6c31d066e1bc42e788f1124a036409681d682f31f943e288c9038e090c16b831d042e08540e6816f062a074437785cf13de230c190817902fa15344ea82c504d6248c880454d85ce26ca0e8c217042a05bc18a81d1039e1f84a6d88c90e36071c1228243063a0cdc13b827510be153447f891f0caa19243a2892f06064444b118f93124d24be4e188cf13e51d16190874505ce270a493c0310431247e47388fb14a123fe3f094db039e0c7413a809d04ee085c10a816f062a23fc45d88d9064205e41818923222123fe10b82132f421f84a6d81cf063a09dc19b871b03a2217c2a6821502de0c5447d89d513de249432582bd0642444497f803100f6578a47dc7e710fa1fa43b1831d042a60ec4828d129193071c18e8217042a28442e7871711f623240b7831513ba05d40c0893f1412249c1338d210b4a559c50648c9838e23ec5088717063a173c46e80d911920cdc10b821311fe271cbd088cf05da281450b890d09a6192409794c091ff071c47d8a110e2e0c742e788dd01b2232419b899b05e20bcc4868a172eba133c2698a0d140a11fc48f89f691f723740ff890d05e2266a0e3d7db038e266a464c6930d321a6cbb141c79192071cbed831d042e084c10a871b0e8a23444d389b3040a627426985cf0fd21f84a6d88ff02de250c18a82cf11f6265a47fc31d11a2036419b8217042624bc47f81d691935f6c4df41c7afb626fc10b97db04265e8449b893b1192071c38d874506861f844a1d4db042e08540b78315063a0cdc46889951366265ca7f85cf0d360c0c42f88a1056e4bc249dc217042626fc3a28f911ea23edc158899491935f6c4df8937042e084cbd097db0e8a23240fd950f0fd21f84a6d892f863a0cdc10b88d1132a26cc06c85cf03ae09dc15d82b525e12326bed89370e8a1c6c10b82132f420c744688995136624ccc4e85cf11921f84497966d132d24debed899a925f1f84a6d87e9066e036410288a10582075a496d68f2649249e06989fc92030c2c480830c924700c4c4047458e8a2324192893292370bc415248cf842e084c46749199b422834101890c922b082c0df49138bfe5ac4802490b842e084c10a8317062a1bfcbc949058b4a4312480c24f2a2d23fe09382cc86030c0442f48fb8c8659b2479c365081123be19a82170426085497e92c725320c0c472c30505760af4a6048e190aa01bcab848db81b6594a469c955063e27aa455c8dd11b20c7c4654351840a1c941a847ad840a60fa3a2c99b137e0c844cb46cf840a436a252c32131390c764b1831d042e0aaa18ec96f0f5a264418e8325064224bc464896a863b26243d68963132218544b78725063a24bc464896b0e8a1a6c36788ab0fd6458c10b82d705490c763d689910c2a25bc18e898111c2234a18ec96f13121eb44b189910c2a1c9418e896b0d36236c25248e191561faca8748db863a25ac34d896f03f61c9419884c1130625d47a5863712f2263426a85cd11b6259c32582db10be1f84bb748db92de0cc410b82132f4225f4324885f0fc25dc451082d72a6a23fa469c4bf0da1233e1778a029193085c10a8a00905b170c06998c68f5b18f44b14745842a169413380d312e90c760ca831c8e5b085c10a95368dd31c84b294651841a06f22b7c1fd291110561ba8817105a10543779754894f129cb2545198c961f1444a874b2c8219e204fd8b3013e5e3a28ace09185212fc6fe450f8a9e538a283c3231a090dde0fe81fb03f22ba218ec217042a1acc18e40fb835a03ea1aac7252c6d0d4e1a9912f073e4df21a9c39d073644ea1a8cf59307d09e603d965282730804ab2815a804f081ca5f40178272123409c802704f2125449199911452005c477891500f607fcadd962083931c94c5d4027804e07221a3c39f266905fe1218fa8804f005c3ea4025a2420e6c894401f873a0e849a44017827212540bf8399003e005c04681c9004a249c39283470aca24044649943299a009c491888106ee24621a3c17f06a20d4c1a38fa8804f00944808927125a0724392817f05ae04e428c802706a20d4c1aa85e910f2536c46498c1114253fc111824b068e3e8421184250d121c040f281eb06362504cb78904868f072401289270e4a05fc1cc82d7120223242e78347087a24641bb87b71102555c240c5e90446159412443478272) (ReplayFast.packedGroup 6 0x231415fc2df0fa90ace18e85cf0426036447d94c505ae092447098b0839f09f40e68217042a05e4a9b8a0d13ba23744868a17117607440e789c684fb05e410b863105e60a9a0e8d75b05ba146442941cf941a0c7406c84cf0b9e0cdc10b82132f42233c50298b1142e53ac3248301109d073610b891a822b04540e681371265073608a88cb039a0c744ac85cf127e081416041cd822a24cc10b821502f254dc08a893d119624fc4ac81cf1272073412197da839b1c9418e85cf040a084c12482d705e2565c17e81d0822b045410b987902f1045608a88d0826f0914bed4115863a04540e681f901b205e409b8217042a54dc19b821304fa5e8418289ef14a205d426982bf0e861f8415942bf842e084cbd08a51025e123c49242b3b13a0cf439082d7140629b213ec31d022a07340fc80d9042e08540bc9537066e084c15982bf09a205dc18289ef13aa29b4350872105b6192cc4e87e93056075c09682bb04f90c160fc8226858323ecabc42bf856604540e681f9026e0afc113c2272af10afe0bc872b13aa29b452d872105b6192c353989d0dba1f9430a88950cf10ace246813684db1caca674227863a173c47d411583f20c7406c8179026e1cac10b82152a6e1ce4508822704ca1b8436f95ef0c2a1a4c3538a0909a204544e3826d0c5e285a136ca0909a20c742e783370e3a5d74247890c822b085c10997a1061a233c1678a051136285c16b8114844f05e410a82c104cd07360e6831f0369073e0bc8217044d073610b821502f254dc0e681cf1386089e17382c4839f085c10a81792a6e27740e7890905b227bc18e81f9044b173c47d983e839f123c09b41cd932e0c7c4cd4137826e06d60bc899b0582621209bc137042e08540bc9537036a099c2e18945063e278a0dac217042a05e4a9b813711a606d418e81cd063e27bc4cb85cf1156099447d87752c5e27ca0e6c137042e08540bc953712660c744ac85cf11a606d4455826511f61dd4b17895c836b07340da8a0c839b06d450881b5026e085c10a81792a6e271c4cd88ab042e084cbd08a05042a05e4a9b87390e460c7419b80d929d60b9ca9a890c836b04dc0e68217042a05e4a9b831d066e084c46984cf11861c9c0da893d1272256417f85cf2f1a213c42d885f0fd6190cbe694c4836b085c10a81792a6e04dc18f81b50b86278a0dac217042a05e4a9b8137063e62144cb41378a9a1e1409b89c70e4e05e418e8215139a170c13380b72b42235209bc7851186073410b821502f254dc09b893d044e277418e81b504d21c9c10b821502f254dc4f185c304ce02dc68588d8836b085c10a81792a6e0c74aba82250fd2278c0e780d901c203743c081b4844f085c10a81792a6e0c742e789ee826f1e1446184cf039a0c7419b8217042604dc9418303044e173c1368a112aea1fa40eb812d056609f694389b305e22492113c217042604dc94181cd060a0c0c18e824f0f0a230c2678337044e09f413b88bb0f6e1ed40eb82bf0de509f60bc827d0583170c4fe427d84260c740e680e502f21adc011821504ce4a7429685b310de21d43fd87991f863c3c94b95e12525089e10b8213026e4a0c13e827f039a0c14181831d049a093c3c284cf066e1c9caba82250fd21f8406c80e10f02217c3298227253a14b43c288c3039a05e435b94ab117a06d44604227842605e42e18265233600dc46094f6844b55d4a6e8276826f073418e824d049e1e1446184cf02f21adc19b821704d609a411388c9026e1c9caba87e1044a1d140ba83090b8622f442f93010c9e14b4a554225aaea1fa410b831d044a230c2678179066e075c0968131056a4bc416085c304ca46741228243006e4bfc88896f30f1e230439842c1842e4c04296821504ce02dc39382432222342c7c34137842e0c7411388c3099e08540bc95370d6e0cdc45f893f0e722374508872311de27f42e18267260202dc1f983fd0a5a5364afb80f725f64be437094ab097a04dc09882c10ec61d5430a869d08922172464c31d04d209ac2678337060622ec47248c3841207f449f48bb8e4e1c8c50847858f0a0c7450688ed14c60364acf478582f2085405b82670b8628ea2a6c54d141a255451d821704265e8452684d303f608540bc953713d605d418e85c311da036418687e9313a0cf439082d71406299a186c179063a0cdc10b821303ae049c186454d842e08540bc95370a9a05bc39c87450b86099c05b95750fd21d8c3c2893d119606044de89511a6a252a3c2c16f042e08540bc953702ea05dc46c89e7137a34d44f24745842e08540bc953713c605d44a2473993ba05d449f454d863a153406c88dd063a153406c88cb063a07342a695750fd21e0413480dd01c203640e581b5063a036447141b58426085c94181790d6e08542e18267253a02dc2c6852d036a22ec2d98103007621c439c454d82f215342e185a513fa251418e959d1479153646784cf042e084cbd08179063a0cdcaf786e105aa0b3c02c8615024e0b5c48c87430fc2224caba8a051d36285a186d5ef05a907362a681cd141a255418e88ed14c653fca6e957a839b153418e8215039a237449f8a1101b207e439194ff0f6e536c3b1887901ee2414b3741cd863a085410481cd1196256406c85cf29fe1edca6d876310f203dc482983a839b05e418e82170426085418f817524fa)))) (q (q (ReplayFast.packedGroup 6 0x3ef44b782411eae153c02b82b105061ef43ce822c92f700ec789497992f200f40198e7492f33c4c0178e86833f5a3c789845b202a041404c8fbd0d1225bc26b84db033e12740a68f5f1f31067e1cc83cb1d0e05540cf49399f32047c082893892df25a4b479002833f3e64833819e8fdb40ec3f649138f7e1fba43fceb10d8e3aaa1adc2fb1225026611b809883030d6c3fa88770ff21dbc2fa887f0c3e066435b896e81330264122835c8133060422f809892e706bc59449598942416204cc959307a135c04c84db03021a2c24e814d08b653c42938c4920292566a7881810132135c26d870909ba1a2c24e814d02d625644b98e87054618241cf90030722006c02c829c92ef412c70040998132060415182451cde0d7422d893b06ca38cc293968d035206c47f24099848a02641ae893b06ca0e64121983d0ad63a1c4bac52711e3013c4784973a9063e524b7c4d709b2145474584bd097630ba4b6c0372ced25aec6a800b326d25a626d84dd076a64b24b1c53130b12586018909492bf0e64c1e4181848a24ec1ae80990a4e0604737803b12be25841b283fd12d2258c7f790390d9624dc4b249699276259e1fe908e92cb136c26c8fad21be42824b1c03b04421e5443b84d709b6520c2fa814d1ff618724b0c4612e7e5a34110902f20523e543ca86c70bea1cf24afc09904ca06024aed68d205d24de10d87950f2621dc43884cd8c3e13eca56418186ba149c49b81811dee39a40d784592f56429a0c0c2d7030239bc115c93b06ca00ec76082212d2e1e540a6887708b2135c26d971f1dc106061ae856b09ae136c0f081e9099a39a40d78037037a06a41108009020604043c787970f2a1e6c3b6875710ee08ac116811f03020cdc06c81ff026e5dac625970d0c4124de1ae852712b63b3473481af08c206a4b9f893692b70d744acc5272d19255e5538a9f09762a82494c929185d2556292803d2945254ea47803d2075254686f8fce929f013439a49438076578a49dc94303c207a40df893a928707840f49541037e250a4a5cdb518252526c9f8cf6928b2c0425d8afa9287135c26c893f927a38a470f84bf186d24f649e8c3d097630d249ec4bd0982388a48dc91b1a4524ee26b84d9176124e60d88ff0926f040c7ca4933923234f2497d73f1f2903ce0ff80f29253301c60845d58baa2c841908b22924f1954bcf49258b1e277c1bc492382aa5aaa490c52f0d8e2ecc1b1491f8da60a8248dd7d11a3924665f884bf1a6124363c797069217085c10982ed2a6924263a896a691e35bcc018878f0f2e1e443cd874f0e6e413415788f0920b02dcad041c7885a071a481c571315923fe06c83aa8cbb12fc32e48fb8bd2148447ccf530ff6519247ac7e910ae62c2478c5772d3a0202477c4332b8123b62e7835480cb01a4032425384a60fac2ce86de8377082ca9181ba91cf03ac01445b7ac1216da471c8c904b218ec28e48e18316245232ec1772aaa1f8cbb844ad82ee07f425643ab840e54121c9c3f50b2a14f42aa83ab06e2003c0088393072a0fac210865d0d561c442c28729044922ce29888b30b5d0006000800902412376b7e838091b3041422648d58a22155c2aa806d0051234e6308cf519f233647988cfa91a32f445fc8c151e62305a467c7070df21a42079c0db025e01ec20a80f28af707fc03d8579aab63a9a278c57b09e215e22acc5593149005e00b8dc49197005c6cf48c9802e6072462c017327118ce00b86329187005c6a948c1802e63d245fc01732451aae00b86aa8cbb005c32e48bd802e647245dc017217122e600b95fa8caf005c32b48b7802e56b2373c0170dcd052600b81489157005cbfb4289802e0a2242ec0172fb920b600b8f4c8f93005c8a840c9802e03222dbc0170b6d1e1600b94f28eeb005c45c4755802e534a371c0170dc51d1600b94508e73005ca274143802e050a014c0170051147600b851c8dd315c4b2f46a1802e1a042cf86328ca71b1c279454d9d2a3e7c30c451b840261c2252c1e714150cf61028344863b1c6c252430d8b9e2b2a182c06b32b50c0638e988c858b1a9c36c42c18412531a0bcc51b02f10ace393981e84fb08247fb422781525782112c3f53205073e393987e839b0e9c81241b5866a5d720c0c03530d905e632f8b60826f0cd43e4411584860b3200ec11511c604540da8a3d040a00741134115822a20b40bc401d826e060400e831d042e084c46889b3040a173c47d983f05ae07344ca88cf2a6a26e4c228902839b0b6416d8903093626e209bc01d135a234409b89b2804f1c8c0134181803a266a09bc207063a173c06c8215316260e442a85a528a622dc133401d822a085c10a81792a6e0c7419b801d0426005409b822513ba237450880d90b9e073413e81cf121a285c106872b03fe1c74ca38a0909a20604350975d138e0b9c1804225842e05e418e8225039a09f449488f514da07fc2e788fb307e0b5c1624225826e1c8410b8213039a0b0411288c504020b7cc1f87e5112a146446a97a105ce239cbdb82a6844b0b040e68115042a05e410282250566531c51d80d30b86099a159c1cd044a081416f82b31241089608a8179003a084c00a822505ae0c06124979701190896102822506390b060e68721063a084c478892501b2081416f83450fca146437489d500de0b9c12442b38566) (ReplayFast.packedGroup 6 0x26ce0a581f29363152c94a49ada7120e8489849ab8742433a4d4c53d07f65aea4d3d385226a0e749bb454d8cae15324d2c3ff08710596239839082bf05940af81f293470ff4a40499f82c2059c0f9499b8ce247024ccc8b903e5265e293852d23e10506232829b028225ca4cac7550db1264e5688af505b62b824c8c2db1371263e0d7898d93021e5a4c5c1e703be06f24c4c2590b45261e35584b0930706c43668bf6930300d43b687572aa51efe15787be8ecf395c3b3497f821e052a4bed687043125ee6ec979b329525e66e182d91add25ce4a082d30aa616124b7c6cd0d9650a24b5d363035e46a2329d4b10ca525a6296853124f5259e363909492cb1fec41098d5001611224aed6551f01256e6d582db1abd25662f9967c92ab331c6e598c11c89254e2c5976c92a3182c14e45bd8be616f249dc6cd09e524e608281af006a098c3b381228f1b518c2f590de89ff14a42c5834d094217cc3c684ff101e209c4b5492f806a30c4a8343e1917a0f8405a492187c212ca48cc4c10976309a489c19111230634014488d85b20b7c6b546af83ba56c225cc0e908790f8e1f186af097210aa43fc5332f09019e20b839680c7019c03181f290530794a6f94490bb210a23f6c051073e1fb23f8c035035e52323f6c155005e02023ded6d705de52623c2c0af03e50a26173828887cf0fa41f3859d09690266296821a80cb02640324559813215621c9c09907251a8604c86a08efb0264c65471181325fd2384c09928dd1c0e04c8f6a8df70264c5146e381325f82340c0993191193604c97f88c1b0264b2c460b813218322b7c0992c6515ae04c94e48abf02642af454d81321e1226ec0990d01136e04c86e289b3026438841f3813207ca088c0990c16044226bc5a101660fbc1f443618202066c091409981320d82221c4430c9a11aa222c4450f1d0d763c887372e6d07be01895e283c30f1424e41818be6561208ec77d0add038e018804f0101026608e814d01c60784b9f81810e12026437d869103de0d741548527137219c422c895c81c704740c08e6f03de05341ae856b09ae136c26e845f01c60b7426c803b2bc60e6424e9753201d13660c0895a845733f467f84bb1a09038e22f81ef03020d74071811d1cde0554115895531de1fe2115ce870a4e39dc7ff878f0f7e400a0f7c11d029a135c26d81811cde0d7404c822b1f7a25543f8873703de257c24e41ef8cd2124404c822b1f7a06041ae856b114a3a04b4881ee845704740a68181013224ec37d84d709b61c241b2854c823b06047378181023a0d742938e772d2e1e5c07e876d1c2624e208ec18106ba149c08e822b29061184b46892e84570604737411d83020264737822b1fba1364762811d0ed61e5444344d9813224ec1fe8fc884570604737893b06ca0d7429398ed29065a5c3cb8795020a1db443b811f035e136411586711d6e188436389648a9b117cbb344d99276259c77b411d8132136c26c81af006a0474b80810512a23e3a0f7d6b31f8107a6111824883c3060404c893b0df6135c26d87090d22592424e4181813224ec0f781e103d213640c0824702da22442a6840107ea0fec0de87bd0fda1c0c82c8edb094225ca3f6c181127615341fd82471d251ef62a685a50f791c0e0c0893b0a9a0fec04c81551f91153612380990e0615344468eaa8a9b224404c818108be091c38187ed10fe24ec414854d1226420c78f454d912217cc26b893b03020d9426d81e103de0264123816d093a19a474797450a9a39ea489c099127605547e283ef1f911fb67ee87ed1e8921fe38182470302117c04c887f111a1b1c7ee81551e89223679e81551fb11c0e0c0845f0df61c0c36c81e103de0264123816d1276135c0f484d9026a06f41fe8913111a1b1c8444913830224ec0f481e109ae07bc04c824702da136409a81bd07ee0ff44488959177922460f081ef03020264123816d08b2117c49d836512d21c0c37d84db09ba40fc7958fcf1d32055444889130db22ebc5dc83751735244e0c0845912760fec83a48918302116479580991f9e091c74c815508be429c0f081ef02da24ec26b81e909b21adc3638135214210040de48298302117c37d87030b4a1b6449d836512d2136c26c84dd094238d47018e4106ea415478c85f31cbe20a4458488d830224ec1fe845f211d1ef60c0893b1e7a0fec79242638ff62084769419f9232130425d8bee830325bc04c893b033e1184b9f826303021ef401e888d1fba3e3c2fa889112423b147ec83ff1f9122363de803d2e7e09044468fb51ee20ac448998e8911b14bcb4647bd81325cfc1208f051e8a3c0477e852f0562244cbc2418184c607bc04c819f08c25cfc4b781e102da25e40c08f451e0214bc2fa94a30fea21dc30f86cb1e150a0e16e95b883035cfc04c82831d023f747c7839d0a5e06041e28fc885075cfc26b84db09b20a0c07e810308ae39fc7da85ed073a0554297948f2a8e1fd40cc88772d9e04d2141c7bd05061d9c3f78121291e1fb60aa8eb08f7b39fc7da815512a50a0e3dd87bd0bea0a0cb8847bd9d620e740aa87ec850714bca4789530fea0b74b3f42638132067c230973f12de0d2c26c84dd1f7a3c4c8178f95020617d44bd82831d0e01440aa81210ece1db4398888d011e22c481498a72012025c0508ecd04c63de2141c1030132)) (q (ReplayFast.packedGroup 6 0x78c0f2806c981f18a431c851c9723033406388b696ff1b8c06a4a478e3e54ccbd346538a5a194c10e45d58baa291c5c8831f16fd1f3e6078d8a85cb0b943e782208b3f167c35a4ed3b19a3b4a77ed83d26493bde2aa842a8d4308543504eef89b218342ee4ee1b07a4cfa76dc9ef05a53b4ebbb838f29c215741694ecd89b215643334ec993de0b3a762c5250a564db2760c1ad023d166e2cd859f09b9188657d82a08c37188427a861a961b12fc5864eb18b9e60e2755d1270d8e44aa74dcafb053d3a6636994ca9d2720b421149cdb24a364423c862d13993716725937b1b8a3a3e0d791b29c8360fc1a298071c9d33b667683211a79362e7208d8b06463772745c09725c53a26988930707364c62743cdeb1b460c946114e81ad1e4f4a6cccd991b7a0c7c61e4e7f9b6236ac25d8da89cf759ac68a4e75835e2602737d83d278939a6298943c9caf173c2e68bd69a6333dc5f483251a4519765f88d3119fe197469e4e4b9c6a47240d891889c83303c60f4e35836606b491e4e3385166092714c6d70daa286a712d9251c471cbc3884e13870e0f7428e4e038076259a6ecc5c33109375635584b48b471c1c2d14dcb8a0255126e3c29f10ca1c0a57dc10f15f53716c1e92249b87343c3ea8cf4977b2ef4bad4dbfa96652ecc5b4d279a4e5a122cec8650d0116662cc859c9b6b5b6c1f54da1b07a4a7a6cfc633119d1c3616f89b8884b109421181dd03d61c326cdc33b0cb61c426c8c5011d11355601f8d549b0f1ca43484d6b882e3efcb9e4d698e521b7250dc33b1435359e9cb91dd035a49826afc30f1ab75c941504d55806e00ec8c44d539b5a1f547024d0b9a163e026a6d639323e3e0269ac1ad1301349ea578c3e9a17647ca81445388a6261a672c0951ddd331e1928d8098fb18b4c888404989f20b42144c4b8dfe1c042b14c458a7a0fd4b5d483f987236e4712883f1c5930563908c14986b27bc45b4c319c5e36ec1928c3a983330e471683251b71305e289994c90e7137c43944ad897a12b260ac2df2f612ece1008bb286c300d41b04ae18c12247a374c71d0dd10526332814892431ab457043e38bb20f8a0c9c19312410c4e308831293530ef44d44c07803a00a22afc2230abd00361a6800c943307e450c4bef806657525dec71d2c7d2ee619a8fa69767173cca84baf866a5daa07dc03b01f5250e2a58942973b1b4c86f4b779a7a33fc1928bf094d3375c6ea871516562e2c6e38c9b1baa361c6df8c1b1bae1924097833714d12dc6c1e933896db0b34169821713dd22debdf88b696cf17cc4594b619c1e2e6c16f8db0966333e4af38c6096530b7c16d8b7693c32dc44f04b2199fe2c065ae82d919bd11462a98555093a050c23a845111a92bee08981f295c30a3c18b4adb99fe3d746764ad5851a0c52534c69b14d1227e38d95cd113d2b2e5ef95ab188928ae51582aa8a0f141c6724abb863e364254fc0af04b929d66c18c13064636f2539cbe719ea0c9468a4a71a2d205549304a0b941613620e8c71f03a129be0d881a894db1b248b74a6b83f60d12534c1751fa5299e097956e94cb60f489749fbad6a08822afc1090abd24661a689fa8a2b145448c8c2f097a380a531c4631ff5298645e84b294bf078c05a874486270c4c08982a094bb27940f9451b825a146a174c28705d11986330856294b714f4b5d4a598c5e62ba52bc3f729a1295622f83cc94a74fa49e4839b284929462038370924700bc4914a4f87ee572a3ebc5330fad143e1a5850e949b343ca9c8cf4949714fc1b8416580ca05940f94a49871e0e442808b9c948f17545984a4580da22e2521c2af0ccd29065208b9916ce0b6c5c04a41ae4e0b6416f8d62947f368c3ea8de4911b35a444697cb170522364468d66947b27bcab9467d8e3a19f251dcc6f19c2349c7988d2c9473055409248739c96130425d8c4e8b471bfc2d147c1a6b24bd49a7936126b658343e08872946f4d04895839d269528d64cf9562946348649ac91a7269e24e49ad4a2f898230622d1c5a313dd28aeb5f846094531a04b1249e580322792512c365079924f649e987c944701941ca4a21ae260a7250fc49109260bda50dc9ef09b1284650890d30742474a09dc13b00d90ba61749572942f60f48e34a11a386472c1cf90d0941b164c356851c941757a4330851c941313045f44a0795aa0b6c5744a05957e29ec16c8aba9397272c6ee49e19aaa27846ea49fd84062a024fbc6b10a3927d68c990cb07424622446c88d05ba35324f9d7d9278927c64f8923f21e60e7492649f193e20e841cd90e893e3439c1cf923693df198c32f851c93db192c5b649eb88f2199a2cec59d09b127a638e871f1c09279e8e891c70736477a4f2c0210295278e30886b4935746f44d591b293c30b745c549dfa23a4c941ce932693bb43348d1839d2349276663e82d9169126b64d691b693af4ddc9cc839b2709275696d92e693a745fc9dc914b0736455a46bd8cf13a6235c88249d387360e7488549d1a26a27449cc49ada72e4e34915893927291a4632b869086a70d4c4d6937293a30e7c9c249c78ac61d5203cc9c70dfe01e24e7c34b069a4e0a4e6c6670e21272e6ad82dd1721266e4cd91bc9393088c084860b05961c4428e49c78c6262ba4e2c47b0451270e0f289bf83ba06fa4dec6ff0dea1a424dbc28d0051) (q (ReplayFast.packedGroup 6 0x90c6d08405003a23c431682a3038617042498399032209842d282d7165609141e68fb51776384c6058e6f142e06cc7cf44e18b9e13826e2d83d247536867d388f09777101400e89210da6402c709985694d339441a24a1f8b9e218a478c01d0486227c24982f71bae17042dd89ef048a0f340c8872f0676099420288f11b9628a421084da91e3227c1218245046e0e646d08a45307a4f1c8a2854b11e128763659094913f0e640c88243003a098413285a505ae08dc1228dd707e210b42498479075e63f450f82e703862cac0238f930c2a116c31688cb1b8a28746258b2b003a12c46c58c0b14d2227c34c8bba9b8b3e7cc1e8dc4943f375c21681910e5e287c19d8ff10b3a58927f8c26504c2007412182371bae0fc423c8a1f0b7617044f796491fcb1e340238a5f05a93e7e3ea8c1d1cae60e2728c5190fc9375e0c882650b4a0b5c24981c3107f2cac807883f1bae1f542e78cb69baf2cac8078e45107d28766eb8cd10b9e3942473cd1d0faa33da21ad8150e321c8c72a40e981d2239a0ecc71130ce13620c8c191091a09142e181d9087e064431786690d6e090c13282d7147e5e7450e8a1483b312440c8c1d90322169421a863d1fc910d600e81910dae10d412182451f523aec7cf4fe585ae3fc20ecc1910dae18f421a8243003a124c17b833b048a3e7c1e64191886a170c121826104ca08dc12281912bfa122c681848f120e07640ed95151ff60b9c7f29855205e365474085712a3540be8178fc89fcb3ed46d18fe51f913fee17b82d528c611820c8cffb03220bc412284352097090c132849d0386412c7d4846f08c1412e7858fb5142e06cc7374ffb83223e9e173826108f23e4a0c8c245046e10d4121826104ca0b5c7d389070b861adc2d28a3f30aa5e748088a45043a1e3c3cb87950f4a1fdc43b8191142a412c30f85ed1ff60a6cb2893069ff701640e19054942b509c9e583a122dd064688385c305f21b4ca8a8191142a64ec7fd93bc9f4f10d4130826505ae0e6424985c30b4a3ed40e190550da63e9a82cc21d307a1e3c9be9293301644ba82acb2b15b53e9e5d88e6e886b16e42e185bf003a10d431e86291f4e123c17b8e29105a5bba7d3c6290c7a10fc21d8fa7143d23ae37c88eaa097404429882212cf6258a80ed00f0faa364a21ac5c30486099412284350732407427584e908ee1b7438087050d4e1a8c21c8461207f044422b841f01fa0d4c50889f1148a426a81dc477202d40bea8d8d95205306cc2b89025ad1e472a80ec4350732170c21f4435886a169416b901d09163fc280ec4350b8609942d282d70386370c2498b2b1fde403e6dc8c931d6236da7f7c7d51a723ef46364e33b07a46ca56dd80915b61f54c1c85cf18c110d671985c304c21b4ca8a86a930de0794c9d86dd202e118437c84e908f211bc21a4e339fde38cc5154fef8b8609942d2900f0916070c7f79014a02f5c8415550159bce368c611959d19453fbe7f78da2a01f007446485c3087e241c12283af046e271c37c8562920f1bdc4834e459ece618a6bdcd711af6195472249bbaa7e26ea804c42f0b3919861c48660a00b157c4644ff198c634445608ff119e93a0e0ff8e82a00748e48c48a1524053ffe7da983d1f292f265c78bc9064a2cba7fdd4010742456a7fbc54b1ee93fc61028fbc9fdf308c7f2c31f1b193f7600e85bf1fb31d5436e4e4799fe337c6368b5d176634e24e3c01d0b7e271a086c10d1d020e847234fd38b9e324a3a2c74505a9271e36e8701138d37760d691ea9bb762ac4424d7d862e0c5437a9816948b14cc298852727b107265228ddd179239546bf81c9163129162b88d7d1bb62f1c5228b169f9f30342b887ce9f6b60f49bb4dd79f6a375cc1c8dda9f6b1f547da4fc9984630ec5938c39153623345fe49f5836206cc4fa4fc5a2724dec1d093a49f835f3cbc74fbfb07a4dea086d171222e44e4884810d22bd391e98492d3279a04349df4abb957636c2432c865307d35ce5a78b6306422d425ddcd731c8e2eec5d98cc89f7b173cc314fb7831612ca7dad8631ca10d5e1f88356936b1c8cb66411d9a722fcc4da8d41023a33ba7d6c337325d2196ab485e48efb0a6c432877c9f4f20b47144fa1a8e624427cfc6290daa15644644f95a5a24c1c9de810d27853e4e1558461173a28aa7c8d6a70186025c9624f8fb07a392a505c6ff0e0e1c2c50540b381660c4412e4f79850e0ba437f83169b2736dc6c98c369ee326e45ab82df19f13dae19098369ebf5d849fd93bb073e4f624adc95b1c0d3d765fd82db18593d5e4dc8cff05b6337a01ec71f2a621c7c33a4033807a00cc8724f5180ca07cc05580289abb35746d182db1bd13d3639c806c9e8b27bcacc4f3d83ca2352795c7392a3d1e16055878499b726e466d82db19e93c969159377024a4e521a3c6710a46248a012c38f0722142c80e401f868e007c0124a458e4262ea0e0c1c1288a2912580d83716013c7e03d820729fa5d624d8c54913613c66bbf93710d964da22cfc71b32550e2e188859e828f051c1c543078b1a0c1a789ccf52fde26e21c5c0eb07152fe6c0c8abe963f2c7c5fc8b2305ba307a1a3d33f068e447a785cb25182230a415f8c2c9e0b0cf4abb8d1294bf07ac52f4f01937233fc16f8b5c9c9312fc72449b7b0de26dc18b4d8bb0de0c5c146831b0052) (ReplayFast.packedGroup 6 0x149c2de4cc181d220b42134c2f8c261f3c60685712832498ca0f91df12725002307c60f185d321e71185c498b7149c626c1af2f55311e01d80372319310e6108c3182461dac7f04c21a4ce425492f4c198e563f62602d423212a505a56cc89f2bfd2a8656c8aa081f74e5ca0b926101f64772601d3ff25ca508c4459260980333ac7ad8cfa97c7316472b8e45183d2c5e5518aeb064a2c5a5dec1b32dd52eee274872e965f2f746018c4d1e62310a584d68f26f52b6e0748428952f2a7454b8a77114e2a9256ccc53119a300214cc33905312b2e1db849d085e22a255dd68f26ed2996293909a948b1f3c60685d5181615c45de4a29956e2b645818f31161127d62108404938f0e6c88a460f8c1e2a9a3c6c46108ee1e324dfc5b90b7e27bc71489c6935748ec93183a121d91dbe3b7811e92eb07742774903863e321a086c295021910967c08424913f06c40d9918c8e8b1b5436b86fa8d8b10a441489be8d173d34014465d9c92394a315c5cf18d9180e68e8d1f1d6231922f1c20d2a25138616b82f1038661ec595860288af3ac4680433f818e0726066802883231b5436b862b200904466738cf5063e2f9a086d00b0e89027e13281110cba123c246826104860644122833f0d16227c17384e10386123c23b848d0b4a0b5c1f8842f1f261854151809f08b627c40868a1103622634b31409f87320dcc1c783910a1a006c04f86d308ae04344fa88d11ece178c0e486c511a23d9c1a287e9103a2b2c2b88d711f35178e2f18b2f18b22f7c5d98c048bc71c84c1483450d9662ac62d409f8f9e30342ea85710e3a136c2f18e45013e354244fd85513565a3c7e283f126fa4b0c9ba901104321e3c3cb87fb0eae0b9c7a98f91097e0722345c265022219740e1848f091a09841218191048a0cfc00e8d91182e0b9c345890308b60a8cc88889e92070984088865d05ce11dc7c9489f821a0e647e48c19205230c2345cc1708ee12346c8866730aa3aec2748711324a3e4a32ec8f70cb919f62b885e52e9e19f232ec111091a123c17b847704c2090c0c88245067e00741328237113e17042dd89ef120626e4478868b0cba4092478cbe511e22fb2494d50d2c49240e19d8477091a0074c2a835309d20fc4c338fe51452118244fc48d137234c444f48f1914e2c7244fc9ab2cea4df42b88d1e8d1706cc740865d8ae25ff2307cc5b18420d44623433f84ca070c307811108ee122c19f819104c2184c539865d054635f232ec6d3202d183e13281c30222123c245833f0322098413285a505ae184c53986050cba0a8ca3a9925085e3e3c3078c108cbb0cfc088848b032229cc13086130da640ea309c9291576331c17c8323125118166d68e0d064a30aa26dc5cd0b9e361472b832519810cfe19f8fb4888b123c24682f6867f09141218ebb0222064413082650b4a123424584e91f7e0cfc22d81c3046e38cc26d96250546111226dd009182d0cfe1218111091e11dc246826104ca08dc19f82af1f260bda222d01507e22994b47802d25264b0c97c937526f2013c672433fa022291482c4111848609841328111048a0cfc2229855220e40443458a45043a1e5c3ab87f710fe136a222c11109220bcc0c88265088a070c53944459f6a0cfe08882ef05e609140c8824304c2099419f8399087e10f41f8840d088a1a2c23d8605038a1182302d5f508c2058c3698317062a1ab40c68456888b26ac345967525864dd48088a45088a087219fc11105e6091411b819104860b5c24897531aa610fc19f95f514e50cfe00e85a505ae3efc30285430b96232c19f97c31cfd183e72b8e448c0b60f49be929312ea44ba301cd530faa3ac46484507a73244d4823938482c7276c2838be2823b11e41cb41118486098413282d7113e0444122811d03860bc40b1985509c3441c808968f04321e5c3ab84dbaf3a1106b7b93c482c716947da8b2b1e16285c0d98168823b227c08e85bb0b8204440c8824304c209942d281632c4a180ca868dcb2bea091416b872f088261545bb8bf9040e2b6a220c01d1d76110426d4163823a227c12295f502220644121826104ca0b5c0b19855220e2ddc8088a45043a1e5cbce87570fee5bdca5189b9215a4f1c2b88d00888310141ed8bba82c729cc7da411d823a06446c88245182e0444121801d04c209940b182a33222116ca208fff04326154bce87971f2a07663fb96f482c7058c1228111113e412a0b4c169192236b42708daa82d342b47028fbd1955058e178811d84ca070c0c882450222227c12182d7147e34c4c2a4111823a227c21e811111e2170400e8261046e09141788163119620b4330849c82c718b44908a2a823b0b9c088c1910e5e23c42dd85c1113e007421e811105ee27bc11b8245023a176c2b183890939047600e88cb093a0cecbd08613083a182a088c89f087a064439788f10486098413285a505ae57d408e82450a1a372c2ed8dc302222ddc5fc820708fa05a456d846106721b4c81f41118bb600741a98ebb02c611f40b4838d083e011c23081f3117a044208ec8f12bea098400e889f05da10f40c8872f0486091446597c31776047430a86050c0654340ec8b7730121f3c4818bf883b30d4c75d81d8823b0b5c5dd84610882071430783171372197408e95bf0ae208ac7404bbb94e614547df48f1887e227e1328dd7113e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf34709840482df00744ec8191051623dc13283990916124c23c804702de09241da857f070e18a446443878a760984b5496250e5e24a4c80810d821a2d3477e416f8a760994130822304762f8c5058109079a05bcc1696a92c4a1cbc34089ef05a2108452f428b8a7609942c184850d0e2ef412483cd02de282c0f683871b3623c43ba89f50d01064647b89d904ca16941cc801d15be088c2488bc703222eec245849316560a9413d89cd085a0a2c3e5956d142e3e7c53a49cd8446042471282cb13992f1e4ec849115be088c084801d17c65aa4b128bbb178e64925f1c6290daa1b5c80249299252058a5e3c42d0b392ef62c184850d0e1a0c12483cd02de282c1c382d11b361dd430488ca93b312445b549c9875227224bcc9d912f1238e36488e28323084c0c840af815e357a330c3b31ad516862ed866081671684059443589be10d25d9c3f132c91146288845092031bac48048e5866623920a0c6090281146616e851891bb0d2c46e4017842a005a4e4c55530c924de10b89c891c714a449b42538152094a396c72d11c5230e29d88c28a370b6428d4b6b892603ea2e4c5c90b961e225b2c5350afe147253acc1b18a629d4620465d8cba315462e84bb18a127ae4f789ea962f297c76d49d985be353a211c9d9193d0a2e211828b1195285e55381b3036246123e5cb2b16ca1f2c58b493d942e3ed45b88e6f03662c7a42cc1b312f903ee07d8365127a027c15647cbb00e2cac58f8b6513c2216459c8ca10f9631d25b2c9e11d6225ea58bccd3156e2d2465f8ccf03fe660a577c0951d1525f601b897c9337266c8d04adf878e611a32ec65d098212f47264ad995b2359a553d211265a06bc8d0493d81f60d94245809f01f6170c1cc85a5137260545538b71078a24f2553c9b91e02606c16a81cf040e3ac2068c0d1008d2a865a68456821b0cec61a89ef021a0084b3c8dc7059d2a5e99491a7269e4d6c5de935894eb17347224a4582aa44d214dc29d0536044ca8a4a0f80de07a2506d83d2345282e11c823b2f1527ae52f86e685ab0b544dc49bf9a4633dc1908ce8927b0f1c124822308ae09f46308d012d9a2afa22bcfef18c2115c67f49258dee282a07dc8f701f5247e1038abe920f508c8ee8a0f282d23c64f7851d105a15fc11883870ac5180e10397b481f7122c07d85a509262cac30148eb941a0c6a07dc48b01f60ab2473c3c516e1227e4f786e68c1f183c3e7485994fa25ecb6687408c1f175416f8a7489b708c416944238afe08c412442d598c20b7c599429597ca0b7c58e41cf9a020b7c5af416f879a5b5c124413791ee03ec24680fb091e073c12281370b76027c1fd83f501f60984132801d0a7a0db423b845902de0bdc11b89ef14be0b544d685c3003a058c53982f9052a232c2a184db1372227c478416f813e14f41328261039e04dc1fa83fb08b20db4121824505ae26b415594410b86007421182f9124205bc465854309b6227c30786cb280650748f0892525d1108e30987cf0baa30340b4807b0ae245aa0b7c921051a33020b4caef152a2b7c18f8aa6826f073c07d826104ca027c29e85a52d760dc4007824508ee1164246848f10b20894c1085c51b22305c2c98395026e0bdc19d85a505ae34c44d68bbb0e22190c4dc8d070cfa347a09bc42305ce0aac13d82d702d257640b78439135a3a1c473813700f6435402a916691cf2a5c58b8a2915b215c4a0f485981f6073c04f853d091e123423b824506e2004c00e85a505ae1cac36e8c1911d61c1435186a910b20bdc38182372c9e341c4df812713720dcc5f6864908da19f441b8ac916be1de4b10485985ce05a22decb5519ba33dc6328bb31a3d13865e38b2d064a2e32211c42b05ce07946a18168839f122c07d4169802660c209bc1371ece07e45914137839e05a45c28b87026e2d920e7cb73175604dc5da4169b07e618c3f285cd0f8a2dacb078ba8826f036c09b40fb84ca070c07d809f08463394130826505ae05a41128459135a058c5fc8b770da6081c0e787d509ce2674680822b0ec2300a0b4c5c301f60b5c47340fb85e6027c07d8225084633941328459135a091415584e105ce05a2270c28d185d05a604f82610846339407d816906da08941328459135a091400e853d0b4a0b5c27082f11656291417c89210da6232c660854309b62b6409a8be31f3e2a8226dd41f28464ffc97285bd282d05a63978459048a0aac29e85a505ae17146c88c172d760dc4c898c6900260a8419c8c870c86199c23e8471165605a4b0e893d0cfa14520b4d169283e05a4175c39f27c903ee155809f08463394132853d0b860dc4009845901f6136c175953d10b103ee04f84230a7a170c1b88013002216e435b8ce504c209941f5849f01f62b6462382ab05ce3084621891f020a17b48ed941d321214c4b5b44db8d6e26b462382f105ce308460281b11f91108e248809f06ca0b5c47389070e5e027c29e85c5055631a41328c171b22608411285a507720ea421184db067227ac38844db8772070cb5f8493135a2cac6068c0b09b660e2634c33b058e1c42483c5c305ae239c04f83b90b8616e429e801d048a241c47582370752158c28e8265038609842d282d705e20aac4908b2b27c20a441b48adb137640744d64bed99f631a46968c012b3a2fb2672c3fb087d331e4e180d48b7b) (ReplayFast.packedGroup 6 0x1e3c39980310a4e0d2c2a480512ef2411c18b90712d3603c4077871d0b9a1924097846b1102218cc5b85890f121a54ac1446b906a075ca4e846a83e308dc11d9321233e0994991931b04be4ae42c696f30f1e1ccc0188fb31f5e4bdc0f8931506960144bbc831720e263640ff80db02a257da0f8c305075e08a20e7c1f104764c8411b92f70472446cb79835d0f224c5439b830504520e6427882a7039d0d7629396f3073e0d7237fc52706ba39da18bc527073e014462941f1829a08ec99082370472446c01896f30f2e1d3c0f893152dae0c14114813d2ae6022437f932300ce467c12f9303054e54ac18b951f02c5019e1828397081a4c6c114839900ce0e9c98b930f1016225a5f7d4e7000e2fba607c459263904560d7811e810b017402f8115241e021412192f6810b0b5c01d80852606017c9428061262a153c0249681169a28143348247264226f4293839b297a4c6c987878f0f2226a462e879b0e6e4c8cc57822d0ae61b342f08d0531762d8a5c8c3f729011d4e04a94570ea621c4b5180c306463ba251fc0b114692656c69907091ab235447b8623013e26549a0936d181e070a4cac1c3013e23543118995267e1adc5c88a3f0a424ce412f83c7257a447c77494b12de526560e18995181f2e44c1e4a3f81a623541298a3e9723033406988d50c46027c1298399087e0e64bd195dd2f5926560e180d311aa027c47b8ec504a6487cb878399087e4d72492c3eb26a1239eca987ac91ab235447b86e10c5e070c069894891ab23dcc42462391ee160e22f86e0830b2a245c58b452b2e2efa04fc09f030a1b822c0c01d0e5215f42c08994830b070c1228184853703dc23489b6830b027caf7823b17220a6c31181850b060a945a68399077e239a14dc23b013e57bc304825f048a2e4431e829a8daf00a411782a08c47124c0c2427d84fa0d120c2c62f0386094c06380cd0a6e1614123862332ea06140df462383ba082c228409f803a16fc2dc809f0dae1b5404486231d9e5fac37d8553094a077cca246238c46231204fc09f019a070a2decb4d1f8d027e04f85bf038315f4492409f8112170c60c809f055a09942e180891832027c76785550aae16e42df85a5003a512c76d82470382082c2de46c58d8a53420c2c1e5030a23524fdc52d13f5094e12981c2871b2b8c6498dbb1b7212a45c14253abfa35c400e842f11ee13ac3958d9b299e604406681bf0dbe094c0f288b90d4a10ac1c68c0e9b3723dc3704d71891657f4afa84389ad700dcb6394a69acf5a9caf68ee89abf03a46af88b69acb17342e78cbe9abf1c1cc06842a9aa70714b2a961a83030d3c0c04d4f93de1eb26a1c85503a655c2679c2010c920b7c7cd44a981b2173c2bd4183a05633ca0aec2df02171c7432485cf01b207fc19b812f09a66114acb87e50fd21f843b9883103ae217c0ae9645013a12a4085830900e201dc0c14ceb85be376a672c1ff00f61c8416f98bf2ca5105606d94b3082a1d7266ecfa5315133062e794cd01ca5352643c5991ddd31f62c6825498eb315c1864c69ad1e4cf2486c79b121927f6b4189fc98bb117c98f454d8a6a15347674c538062596a034c47300d1314631e8136988f0cd41988d4a8a3701ec28d4055a2e2015486c4c43984a03945e94c35ab56566caf24c2f8d924252610ce5706a9031637780c4983314e41b84c05adfe0dc2510c5010a0a2882601d2932c4e44ba5f6d16f284e0e7c9f5414b9b5a30ac6ff8bf51c1901a6034814a949311dc524460b8a9213fa1c5c60b071613625f1c54b04592f1e12d82668db71aa439586da977b10ac53ac0b114ea12925b9d41f22d25de49f24b659c1e36c416d8d64965714cca764afda082521a475c01d11d52b7e6d68a9fb06e381254bc0b107d129d625783ea924b00743aa8d6888eb249423a4a5f8c120a6a52ec24904523ea2504cd23141234724c8c99119c128be9b3921f035e46b2505c47d115127f6114824893eb4d9c893839f268d0d6e2c6835a93df15c4c5549ed84425c1c73449d9820652124e6d805183d26ee2ef977c919309f446449b784fa26dc0ff8ae8924f2dcc4938bb4936f09f44648b8a92a328bc6e849458c9227b249ec1ff1f591da63fe8768923f03f409148f18a321f92464c20713f90a6614c895087cf0f9c2594891957e42b4563486d9ece2c8a41fd85317091f2e26784d309aa38c21e6c3cd1e89183e48f8cfe8aff5afc11893e08aef0c548058890890b097454f80ab14b910864a28afc852b0a544dc43cd926e28f21dbc3f109650e1e0568c4e81130224145c09f0323117c09b416f8e9e0024040410d8a4e21b42bb408993b2117c4ec810d0c7a1244086816f078e022404583cb076e021411c88f713b214ec13285a507320074245862d08b606442dd88cb127a122c5958399003a0c644f785630b8e3ed460698391815064629d826504c2169400e99252d7a164c4d6883f136e183a086c16f078e022404583b7047223dc4ec853b04ca09842d28399003a1244245845b021a18a42e185b903220a6c58b88f11375064600e95371d922d3482a8efc821b14ec13096a92c4a24a4397810d324905be47b89d904ca098400e8191051605bc31e848b092611e4316845b054a011c1c38249076a15fc5b28c7d3222644c2c98d8b152e183c4d643878e5e14ec11d8a0b139a)) (q (ReplayFast.packedGroup 6 0x59c4234415782ae5a3c92143d7874214945f7415782ae0efc1c1926707de497493a83fb24f6055ca2d919712d20d721c1d26708d60e0c21f92668707055c29c8f41070649ec93384e9091a1bec7678d91013e1aa440592348707055c29c8371001e0e0c92885552ab10e0e29681570a720dc40098011001e572c8cb8f4124ce11dc27484eb091a49d437d85852d92155caa6835d23fa1e3c92e879b07d612bc1f4891108360abc4d941579e8249e40ab90f70086149c1c1919707ae3adc93d926707fa268c00e843f0872140c22c848f09d649d493785972ac63494772856b01d201742b79449246a097492e86cd240e128e25088f888d7123c21f43d782ae0f0487b4383a4ce055c87b92790a4e010c4d483bd24f655343c7879b0ff60e0c1eb925d24a20fbcb5d85010a06141421c8419087e3d0423b848d09d2123c275808d047215ac8fe8a75148624421c1c15721ee26a493d954d0f1e1fec93c852707050d7604b954d12a6162c6b584bf2b050a0e72e881482af49e4b7987970eae0a0c8cb815724f600b4474926685270e7c49e4157a4f214841419197005a01bc7a18f3f12ca488cb79878f0f2e1ccc3fd884924ce0ee41eb92510d4201441cf835d2ef2411c435969b02ae05442ef85e101de19b4206843908d610f41f7927510c6137c92e86bb0946130a141d27924ce51a4b79878f0f4a0a0c4b2850524ce0ff491a825f240e099493d8045055a35bc06a86e10426361c510822f00520a4c4df4d87940226fa6b7c08f004231f417c82fb053e019a4b2c237050524f6028803118a6087445a904706ba07fc3c7871d2e3a638a49bc08914b522962338814850747f4027854b0062149c93394bd1eea1e3c3cd87fb045a0a0c45291971cfa490c1d381cd1d6e497493d834d0b1624dc22c927524de5d242508f3112c924de8cb854b009e00c4a5e878f0f3608b43cb874f0a4e3dd47a1807f1dfe04b449e825f31b2481a452d1fd050600c4a5e878f0ff6499c29388a524f60f5c73e924287af073492e83838b16025c6b5958307ae12fc93a42838a96013c01894bd0f1e1e6c11687970e9e1ccc03792510d420e7c823835d07065de41418e82914b00c48fe94bd0f2e1d5c93388a5248623a61dc927531ae004429e83fb246a0de492e96bd3276643421f48a58a96013c01894bd0f1e1e6c11687910e6e1e5c3a785270742229403f85751dfe1c7447447bd95fe2a0c57188a715f1146e6b7851b17591586a4c89372eed01ae29d806b0ac20e5423896d904261a1c388851d0c121ef20a1c14308e921ce439987c961b130458647c1a57e1f0417d92f4859b5ef477b8584828b05141664d83878a10e26b8c6fd03be13ba6a3d73b217533a678c9333265a1b1c998469d8e2e1c9419442818d3a0a04b004c858a3a31461188f44882300e420847458a761d12350d0f7062e49422cdc59b0d421074c3b4c0993c22c7c25e8b6e95bb507c8b48e7d278929a699493990ce24e724f2c9511b9923364f287848c7730242c088cd0c760c7c5c182f11ae1202e604880b1b3218f46048c51055918ee4668b7b0c761254a8d463b8c763634466849316f518ee6c188cd16f63654604880b1b3229a431d8d4694d336544668b7b0ae2360c2c0864b05b65d5c2478d928c770bc41cc866915ba18ec6428a0f8ae20364c608a0f0f5d18ee09e801d2d92227c29a863b04760162466cd7105ae23342c081f718120bcca8d8ce905ce29a46a348cd9ae2302417388cd1b293146604880b18a236621c6c38d1b4535c64058d9930d63022674c71d1b2916062c08a9a98bb1c9419882db0c9659a43d64581982636544058d9918121604a8d8c5d19d230da2dcc48b1845160631882f30383160431882f3003a16fc2dc81c11b0d16062c0807899d3122c6118ce5091e2c9a62ed51b15363174611857132862f5262ecc5d09262c9a62ec2df181f0b0454d4c0999ee2fa418f8ce8919b351c4668cf7101662146cc48cd9812546c5718089119a368a604ccf7101636643188d691016366435186a519ee18c400e82f3118323144de4897816e57c2405c80b1812304a405c3252035193e17c8f808c031554278c5372e4511560d8811e875b14c4a7c4305805e4252033c067263507c603083ad011907662cb8ada81c752dc071406783e21e5c3fb806710fe4c3a033c067262a073498b81f10f1e0c148cf83fd04be4ae41d381cf8ff6021621c840d1f85019e9078067250a07c43c7879b12220c148cf945b26421e5c3a780852236411c18b835d0fda1c74325974b0e950216033928503e21e3c3cd891106960c148cf945b2642152c1fe81d9264614b43c988710ff63ecc7d783bd263e021498b858b28f252943c486bb0e2e177c3278861087218042069748810b0ff4b458503077a00740228fb1044e073ca24856b04160aac042430583e21e5c9078e75263d07660f8878f03b226a488d83fb04c24ae43fd8265233e0c1421c840d241e115498a81cd1f864c5a22ac067250a013c018834b1d42041460743059f663ebc1d383bb262a4c84278835c83b30764132919e83b34c3c0f881d90f2d07c60f8919f006e08620f8d93d2642516c787930e839f02a446094cb1a4a637422a8739287d019e03382392235019e0e7823b26423ecc7d781f109e24c5418282290112019c99144f1ade6) (q (ReplayFast.packedGroup 6 0x1c2c181839f0212013c2de85710cde056c08a96f31f0e1e3c3cd904d05ae54240b982f11a0256fc19e8d390fca120c418944d1a5905ce19d8b8d2b7e0cf45df87e5106211dc49341158e160c0c1cf8ebb1d663c547908137039a045479c415b8cde1c2c1818571006204242de82d700f608843c7879b209a04b40b98aeb1a7e056a0b9c109006208843c7879b2b6a41343dd87990cde013c2a5815302e617d4081971902fa284c1a287e10fa606d4134826b049906d6110878f0f765c64081879510ee258cae881a882fb1e243988fb90ba6093c34f817d01ba39640da417382a6042401882210f1e1e6c826812d2b6a1e5443b866b0cde013c2a5832f0e961f1c3e187c50f6a1f841a28a130aea075428786f104de2ebc3a3873102e606a20eac32f0f12174c13a81d510c21a5c30f457582120ce4135850f0f12093c6c4450f865e17c42f988611cce5b0472d43038062042402785bd0676088445a985b1dfe1e3c3c88669029a1e6c39b82f7209a56d42ba813706061d2c3e387b52be253fa181c27b0555093675d8109049a093c1818d8d0a1e399473081cd1cc51c2e2de807f1d763adc084854b107a1c3c8578e9d20c25bcc1a6858b0f1e1c2c3c485f321211c3e41e972d00fe3aec75b870f1d525cac746470f907a01fc75d8eb70e161c3c84e8f3920d217ccb7996e71cbd20f603f8ebb0e0a079c0548b9107ee140c6da470f8d8e1c2cb95905d060a3c6a385c4591d7516f600485272dd1146675d86fd03be0fbc27744458dfa1c1436c83391bb6058c1ae8fe685330a2c14c8ebb008a004c008833906760aac6ad826685330a6419d844485333aec1b6829900fe10fc75d80451bbe3b5a14cc5bd0a320bcc14c8ebb00fe0db421f429986761c3c37e801305323aec02182d7001201fc7488dc31e423e7483f8527020623a403d821e8b7b3aec009870f0dfa0cec0a682f105320db403f843f21163c84ba08f9c8a333aec02282d703be079c19d82f706da5b740de85191c4231548568c1e8a3301fc19d851917f62c940e88c288a3330dcadf8b23183a252c2b8883c83db14c40b74009848a002208acf2d06ba3c6a004cebb08b23aec22f81df03da091c0b68115001255343cb876d0a5a14642de870a907f123421f45bd80fe0cec2de89810cd206bc53e8a411d3a424485a807b2a111c2e7e887f11f9516f64c081af1d3a424449190b48a3339c47968f2702ae0f563638960801304540048ec31d66091c0048e6b0a5a0554b4b8103020a3afcb608edc822b091c004807f1d7604547488ed7210a00c47f58703044a086482b87970eae0de483c4115848a0f5475d845f215e091c7eb8ea900123bc486383ad0f2e1db479c815502290f5603f8ebb07f60a6e21f87032c7a1234b6440099d76516c03f8eb7210a293c82b858b0a5a091c7488f211cca35c405b81ed065e077c12298911f8e23240aa8e772d2e00243c7800b01fe04043fd95f701b60f52045c979107e2eb203fcebb077e38947188e911c5a0e640848a250a96022c718972d1bba0434c0382190a4e1e5c3a7878f0f360bc40278eff209a56d403f80d91c5a262c05b829b0a321d7a045ce251d761bf419d870b14aa022c12196930b792956084822304925cb4712839902120cec512852730b619a417b814d1dfe3a42512ce2520fd262e75d83a91c6601bc71280891c8209147168ebb144a2954b6e90790dc2262c49f4e419d760efc6eece3300de3772719ce251d2238c61e08eba9c5b38946b84e298a960602712c3b91d75388e1ae8e9c90db254cc11886c9c27020c04380289bbb07a40844ddb8672653c0b18ff49baf14cc01f8dd1843a37363cb87f71ed1371e069840a94d71c9453540bfae0a02fc04882749a87350c9199195036649ca6d0c34f020a5d1a6ccc095082136561e2900c9b27054c0a794c09b1b0d3405096069b17105ca684d87868a0cb26b7c58b012e52b4af690449a87350c0d881ad23d9350e8df81af274d30fe9d294390d9250da5f7cbef036206bc8de4bef9bba4e9257ec1ad154d2b560828afc954f47b436491ee907b080cc2486ef107929d60fd8f96937f06c40d691ee899b1b2429484cc8eab1b2c939418383065e5213bc5cf04ed1c0e13285350476027c2e185a51832004c22f994f048a61ac3aa85852f7a154c4df872b091e642c3548703059e2d3449e8be8937f10fc56c8bf317ca2fc45e58a93040a3ac23aac45f0e5215f44df46df8a3a1d5438886de949321dc457435b8a5a0d6a521c005044105be01d88872d2e05bc3cb4009ad2e00247c343e1b1ee521a011c02307c10d76296835c94430ea452444538a1a114a4dbc72b058917762e185dc83e3010c0f8418d831a2b52464c9b709be2322057c113015d180e104860291cb00746c543038606239250bd4c51c81050629b8140842b08547a843e180320f82229c50508a526fe7ee86e093673e8461f496985ce24aa45dcd432a910f9600e88ba870f0fac1c383e492cb0f14767495383ee07e40fd8a80853b510c28e8231053924f650b8aa7235606b490e45dd8112341c145986a8b2316442ee47f98ff221fa47cc0430782023245dc20b117523a616b8ac70faa2afa405c031007643b235dc1011f0a0d82350c9e91c0e1c9c6d744af8a4e14cc9e3446b88d61c9438d8e2c88d736e438b8dbc87d3) (ReplayFast.packedGroup 6 0xe0c77a80370a5a42341e190c30fb241b40e69053043a08e47b7421d8a9213542698057043a200c1c247d987063bd426a83d1914a41921c1c3d1205a42341fe83bd07063ff401d852d09a2133c1108797109242dc36681b1098d0f4684683d120da02a41f9866120a61f64c1e43d189aa13442c583d131fe20523ecc4d509a60e6c86182411ede015c2a7838531fe20123e3c22707e65a2c1de850329961f0ec99843e8d0315bc34047a3b07a447a2a6c53507e21654b5e8d83087e106c20c872b0db21534c9d86a70a351e168ae917722ea43bc86b8d6f226d1df63d697c91e6d1d2e10298948cef007404380830605107e00e841f00c20c0a2b1c7210cee29d20b2c4eb02c90e46296958104390e3e1c8838f00361194b274009abde158c004474588be621a388d4bd13d91c3e947919923ee4a2c49c92908e1710bc4ba8c4e8e132bcc58a8a8b160e229c575430b82ea0c2a382d26b073e492237ecac11a1233d4b718d108df733e467a8d0119b219fc67d44f3a8be13ca36fc6150dc1002600486de82bf00240af4621801218822cdc0090b351bc600488cc8dc7002451a46dd80121d1236cc009147d1536004854c871700241c5469f80121df2242c00909091a5e0048b7e842b002410a468d80123b32340c0091d3519360048afa8b3300242cc459d801216720b2c00902c918d60048a228c1b00244cf40638012018a032c00900c9156600485588beb002438845d380121c222dec0090df515d600486e28ae70024340456b8012193228dc0090c191466004856a89bb002426e44d9801213620f9c00903e5143e0448266888b5a3c90943d580121e1412e43ad83fe571a1c9c0090d1a321a1a8d83d26fd0316c21857101890cee6cb83211c5d0ce60fc81fb15c5072610695272be607240e1432f94124ea2181c0090416266214cc20f0f4505f6179817c804b105c012424fafce3182126c0db01b22f5c4818d8483bf0bec29686cd0b1a0cac3ec87dd0f4a1e5412a80030441075601d87da835706fc91881ab034248ccb47922508be1164917815707aa48b20dfd68f244a068491981bf21ca48bc91581df230e55341ae878f03aa48a439983ef039a489c0f3d49720e1077e915922f037e439401881a1246614b4b47922507fa52f43c7879303aa1ccc43894812cc2140c0ab86c728f248a40e68a5732aa489a0ead68f077248920dfd22b037e5a3c91281a124660ff41f7918724520d7491741bfad1e4894915968b0a7e055c22c922d0be6090c45992108343068491881bf21ca5bcc3cb87f704c2480404481d5245648c487296f30f1e1fec39983fb087210348389227039a3f0c91441d58ce648920dfc1bf135248aa0dfc265230e00dc0d092310a4e08743cb87f72ca248920d0c1a12d1e48920d5c24721c90686044845f02ae14c412390e5047647e40278eb7230e06fc2b285a51e0e3c24122922f038648441568be72cba344445a81a10356054407781d7110217920dfc24708be08ec8fc824507323adc90890e502ae0ab41d6878f0f361fec0df922f0386489c48882af056248ac90583fb038a354c5f4922d1a3612fc4b041bf80121554767801d072648a44e4840d04c23f0c90041b58c6e0ab20bec01d0cb60c64cbe8acf046218d431389f682e72d8c1928b1c82b712fc34c817703f61fa43c087df036e06e4ac384ab020a24ba09ac337143d0456004804507fa2dfa084ce9904cd02fe1d0942480ff63b43ca88770ce21b1c30d407d8ce2055a004c07d1d76117c15680bf137204242478ebb2dba117c004807f0e0a0ce437e81df03ce06fc36e8ddb02c621ccbff85711ff1042605f807d00fe3aec22f845902123adc08a8f031fa23f6c7e58e031fad045603e833b055a2d32084cebb08b2117c05f800903be079c19d81bd02122c7c0ad81350b7a00dc85490b5022a42420adc0091dd63acc76e8ef331da17ccb3d85ae826b00240d785bd006e3ccc0ab8f27022b08843388958821301f47618f031fa23f2c2de8c4c817f01f400496951d7501f603e845f1d7501f614c807d017e090c75640bf8672042486380bf0b1a162c7c58f8120d5042603f8ebb31ae422a05fc00921825bcc3c78031067202fc779811520d604247c08f8a822b0d7485a4109821216f400490c10062013c7fb826b04d2422cb79878f0f3641343998ebb065e41ac0e6905106960c5cbbc907131b204b40ff9020817f04240278ebb02ae097c7c5883d08b241ac851834d01425d4203ec5bd0532002403e82431d4600c405f90bb1a8e08743c988710b7a0024a3690a8817f002403f8ebb31ae41fa03ec24306721c2c03e8e6b1ce2221c3cb87930eae21c405f8ea9022a39e47c08e231d19045674a8e9c817f00dc1308e792dda5a9a03ec70b060604540188109009e152c2de96f30f1e1e5c3ca87930f221e6c3fd874f0eae21dc43887372b6a58ec2b9813500fa173c16b815b017e22120adcaed05e62afa05fcebb0fc2536c05f84591db904d62e782d700f6056c0b987ad2b2e0814c3187e90b1a1d8c68988ad026a41e20b9cb8f05e62d420adc2f505e226e209ac13700fe3aec38286fd03be079c0ad843f087a0fbc20681bd0db212dc832813520c1056e09b82d70e0a0ce437e81df03ce0cec0de86d90baa056c28c842f088a0bcc5c783510a35056e2468ba4822b)))) (q (q (ReplayFast.packedGroup 6 0xac22d8b891e21062e1c4847903150e260c5841108ce13542698433086238420c5c41109aa134c267818b1bea37b42178de083170594788841106be062c80c81af07c2308a0c5c165082200ac26a84d1099e0ec42378dfd1be2289c303818b082e0e2446184091bc911be20884d509a211ba1d8c41109aa13441d8846f841a06f40c58def085e378a1d8c1652002512c1af802b09aa13442678dfd1be2289c303818b08de14ec29b83b088df22fc285845b08e9119e3e5842d324d0f8626a84cf07c210cc2168c40882300ac22f900c87c3135426884cf184a30a47a58c268793134426781b30d9a13221d8d027203e3db440287990a42529a1c2cf6d07923a921bcc5950dba64021afc73b02cb117c01540ad8b261372015c16500560e1405684591dbd02b60b2802b08223ad2015c3b1070a516c01580ad09a611641af83e10822426484f909310865bcc82f83790f1d1046c7c80ac87c30d7c1c283b108b2516c01580ad09a2134c79d8f351e523cbc2f988432da23c740e68f1686bf0e1422c802b015a1344267835f1e763ca479798fb0d8e210c41284671e390d7e1c283b108b20ff41dc945b015a0f841af84112131119e42282270332131a208c3b1070a11641dc83fd005602b41af909f0822424a1afc03b09a20d7c56a8199029a3b92208c38508b202b403f98f904863f321f0c385015a13441f099048793135426998e0870b5a3c05683850f1e221c7884385815a3c441c28f49111d0e16056882131f6404c39981651d960ec401590272032210c80383f307920e140129000870b13542698051070a13e445843c98762059401580ad09a2133cb478ecb204e406474286c71086401c1f998dd0332131c7888f491095087605480a704390ec6056802b210e41ec1d8900d28c2211c3fa887e876341ec0159087015a3d8c22c907282cb0594056802b210e0ec483d437f835e0d264c6888682cb05940568349007214a46e84165879211641bf8349015a059482f98fb104a2114a30906282cb0f241a48165015a134c26783ef039a119c208846f1c3213dcc7d882b104a1e644229461321d13de23e847b207a0df47b084f7213214e42ab858489ef135426985492d360e1474b804911f111be23b802b136e0d2405683ef09a63874363846e88230fbc70b83ef08ee1042237d8f32125119e4008827108e63eca309092882313442678e1e87930d240569019076351841c1c46710950dfe056834909aa4194408884728c2135483288150f32643a1bec4d509a62a321bcc733039a5a6c81e434980560d248138f3b006a42c40d7802b1e7602b422c909f06bf5bc4c7d4349805642c401580ad09a2133cc8b87f5108e13140d78f3a82cb00ac1a483b9204e0f140b290bc86930ee4056852907321354269837907920ec41a48e85200201441bf88050f32529a1a4c379076202b41cc803906be1fd44238349073200e41af87f310e21fbc39980ad06f20f2426a84d306fa1f6427b88ad1d3d0de6056839909aa134c1bc901f00720ebc1af90490fde1fcc399887106fa13dc45690aa86f305941bc83c71d090de6b7983990f1e1ccc7b683af200105961d78399015a00e4015837902ca413a1bcc03906be1fbc3fa8733108e3db41a4d461208508767bb9907200d00961d7846f004905961cd83488057099405687db04c2022413280ad02ca0e0c29e837100560de475e821d1da90de60568411015a0de47f48f1d291606cc4c6437989aa134404b83d3102a1d643cc8379110e06821c1c261070505961308089003a0994056880302ca10e420b852f1dce406482199090f1e1ccc3ec8e9f307a0e6c2a690aa8a5f0984044801d0a5e21240d98ecb1da260f41cd839d1dda15347364849ad1e3f8a297c8491fc63b1c7b9852f1b31212626884cf0d96131c425879932123c3c76541659db23dfc7f6907b201a025429881649007099405684d1099e14f41b8802b10063fb456c907b0d96131ca4587991095200e29e8371002264ec21f990d04491f6e13087db1db23dfc7f6803732121e5c3ab96f720f51f6e13083f107f60e0e1c1873bad1e3b2a1c1c0372d1e0e0a208d063043a3e0a1c1cf77200e08763ed948a82cb06cc20840b187363db2056c21d219263940568f8d043a098486440ad812a059483680ad1d5e0e0c816873b20a61f6405888048e7702b47578849043a43248468bb3082e0064b818e7d21850e0e0b2906d015a3abc016908d039a055c829834b00a20e0cc7381050e75059610e90c902ae02b4757802d31d6205413087591f1a5a9c0d790b681631e64a4840ad90063bd4846821d219202b483689a9205a14cc26a84d1012e0f4c40a87991cee055a056c8a5043a4324846884907e22ecc20b80ad0162059421b48a5b1be414c10e90c9211a26a4816839b1eda1ccc3f796849093087404490c8907b634440a4803843a636a3edd493320d19861f98660843b0874b9c902c8fb313542698051073a0dfa10ec21d006214b43ec8ef52bae4234a2d90c309aa1ccc3fd907120a60734c78906c8fb3055caa6878f1042639c1c1c45921490876757821d07063bd484687d9205a0fbc85b835d20d91f661c18ef51b9a0e0caa68ef4843b3abcc6f8eaf07063bd410e902d2a9a42343c787970ff61fdcc75968520da0e641cd90530cc21b6605686d8843b) (ReplayFast.packedGroup 6 0xecc1ae9217039a4854aa6878f0e66073c90f858103ce438a0e7d219010a48840c09185243a0ecc1ae9217039a48541a5954d0f1e1e6c296823b183247dc009854f1222073c8ff8f812c721164b2a41cf855e1e942c696a30f120be413f85ed05424822042c181230a0ecc90c826107f647fc042921f09ae485c0e794a70a62055c120c2410c52305a26bc53d0e065af20e7c1cf0f1d02161d9921931ae00448ff85b921c60fecb79878f0e661fec26b8085242d135e2dc90e324320fec0e6967332aa48521d9c95f0766484a0c0c4452432516c90f83fd0766598475b815708b206021d9c3b924310e9e36683908303486c30a92210302438c1d392150a92487427f87c7242d0e9e1fe83bd0765060690d81570302485484b83a7039a485c2c5921b0be60d3c29087fb0f12152c8fb98cd081a5d2490e4181873e152402890970e66060443591ff081a135c90e84ff242d16e6b4785b92425199600e85010a1631422dcc247243e149c0448eb7230a311490b893d1ad51606910858107de485c1ae921c8b03487cb45853f02ae00dca5e879510ee116490e921b323248422b0c3b509e1126649e82e8892f5ddc1188560890f50843649422828b08bc0a2442388461d04b614415825e07fc03d841485d3121c60982e9186e303c61c42e9890e304c24b87210b022c9c54d8205068a1f9444a82e9186630e418084991845160624b82e91866229c2dc448798260b5c24b82db05be2ff45938be9090e30dc24c8c2318722a6c24b8bd50ae2081406c87af18ea088c18c863a890f2a6c61c9837316218ec4278f7929b6092ca7f8bd485d3125c609848705be0ba45934487892e121c61b95bf1825121e609849709062c9c24385811845121e24b8a9b08fe30dc6098487164e0b7c1608c38892f304c24b8c391536251cb2598370eea18ea24bcc37187630e454d8665092e308a332c49b164e01ec60982010e4a62ec5fe82ef17d22f542e7884d1036514c11187e7140655e4143863a8b03339454d42e9891230ec24182db186e2ff45f4866505d21604c1b47758ec22f52115c933306e08aa0b7c52302dd1d6e29885f332321284444888f10421e64521844c8e8f1fac1bc4743851e0aaa39ec54922a91cee390874a8de71c7c1f446e387e6362a36ac05b085513ce00184f28d0b14b444386c72d6919863ca84fb0e79181e018984c819b0334023459ba72e4e749ca8525807614922c9d16f0d8e45b2299c53312ad15368ca91f5288214948f34533961a2c3c25e8b128a5f496c292c8870f2e1db43c78821212a521c25f948c8a2f13ac108447188e21a3227cd41b26be49949e48a3922d913de33b951e843f087c92344f5a8aa62c209ad52132ea270c33b400b801604d226ec00b1b2513560058c5c89a7002c4dd44d180163eb2267c00b298113260058bb8898f002ca3844c580166522237c00b2ba5119e0058bae8863002cb36441f801657da208c00b10c10f8600587468793002c3bd41d78016075a1d8c00b0e850e0e005875a86fb002c37943798016219a11fc00b10c50876005885e837b02dc479418b841606f4a2581e50cee548a058ce7b140229ca015d411280a5be492b400b801602c41da8601005502c6058802b06f202c400590370316516c800887f0fde2084c738f1682cb0554624400b801608740b2901f1e220ec480998e731a220aa10ec02b043a3cd411f845b213108fe1c198e6843b39f4005c21d07921494005823f0f2e1fdc43f423f9cee39ca005c3c90056002c79198ed0f1e2084c73823e80170f2410e80b100163c5c1e480b1043a002c01598ed0f1e2084c73837988b640f2005c18b078e0e2400e8041005601841bc837d0052053407e845b07c2062c00e804100163ca21f0c5252d2d0f2610e80b1031641248408ea5075e01840208533011a00741c48f35029a00a407e9696843b02c401583c908be403480083c7043a2054788879931da407a1e4c02b08be3a121d9c38906fb00741bc83b300820df21c2c0a90cc10876806818b003a0de4020821d07920df639c94b5091e107c21b437987660184692400b8162062c26a84d109a60fcc43f87ef0ff62084224800b01fa0f4c0148061206509061bc8241003a1f221bcc5171b2202b2120c6dd0daa1372056c7c90a6e3b3c056851c816300ac22d83e107320e140b280b103161344267901307360e7484c8e9706f2090484f8f6106fa20043ff8847101e63c482f83f331ba0664262909287c302c40b283b1307a404a1e4c18b07fe0fcc81398f1200d0ec622d802a8713028c05286e2870b00ac058823f88b641ca058c16501623c44058810531ce208c3fe823f016240341cc8d95078e0e1211fc37d1eaa0e24806824106f208fc74290271f760554296969687130df47aa84d5203e41c411c8e8481630e243f787331042639c058438989a2134c1c18449088e001427a94a2816302c41be83891e6a090477d43898fb239ca1c1d8ff10550de60158689031625941ff86dd1b2109e616c827886bf11dc454418bad1e05940c5839906be00ac80690190712407c29b823b1eaa0de480398eb102a20343ac87fd06fa40042aa85850b3600dc7bb96f71fc50de680c900d00560e6400e8fe306f2409c1c183c886f314dc1f8859506f25af434287750daa146a1c4c35f07121e5471f4389904e)) (q (ReplayFast.packedGroup 6 0x70c17481af036606aa015c459001a117c0158053286a14c48f3926d035e506c0e68d6b2811014e1d4800d08be00ac029875508b21c3c2a694410b02187404d840d017a09bc04b84a1107a0f4a05ec00d0e05026e00687cb0b71014e0158459001a117c3ba854d08be0ea400684590056118c3ba944108fa11dc11f81a504de025c250805302ae026c08281af1f6e098c6f18b9f0ea201ec05e40538942025c2f98053088e209440783d3081a10dc932426f8a5e50520d2c45f001a118c0d2423fa1ea460c08285f30ece1fc20d2c1cd28524994029c5f3020a014a04dd1f502ae019e0d782e88057116400683a908be47b4a1d942d0be649cc082802b08c6014ec7b844a805704141a7803704521d54959917b009e221c3c788211d421cc4a4392ed012e127cb1c940e801b1dd41d4845f08b21c3c015948100a61f2c20681cd0a3e16941b986e1034a06e404d82ab001a07dc0ab917d282250e403381052de6162c2ff823f0f1d069622f85a50dc20ea422c870f0056014c3e5840d039a0ab413782c3033a0692161c5a50dc250ac934942f22e24e7c9b186c902aa56a424a8b6284df169437081cd2902147c1b9826f03ee055c8be943926d60414b6a426f855a0036006819d8d8e348a04dc3a908be1164387802b2902014c3e5840d039a147c0dc809b001a14940d599190eb6223c875879929f500360e694810a3e055c082800d14de4e4a006c03b020a01142c584a12e922044413844908c63014024800d0142041c12f92ca81370d3c16b827b06e607dc0ab917d282242cca1c93a9020a00ec2c59697035208840a9814f033a1e3c3cd823f0bee012c1f087c50586413411b92b48097012c04d96de847f20841a787890896152c2318229256907de1a785f3037e06ac89c938f274a3fcc08296f30b160c143c787950f121afc35c882110ee15142a3844b082220c4b4b978f2c7506fe457888f0f3253ec44390f083730b5c2d286e101be50bc471939e81bf037c0d2c15728164e8c083c03b2e51037e36380df22ba612c87740df8d8e00c406f9635280d037eb7987950f261f7443880310d8e08843ca88770c3e186c27d86450be2037c91686850ae237aa06fc66f00621b1c2d696350bbe15c482d9255043a07b40d887e102a6361a029c05324be50748379167282e506436396f300fe1e5c3ca87930eda21dc3ee88711162135c27d86450be219bc2cd81b10b5a0cb408f85df0e8e2212029d4810a3e02dc1b9805301be055c073c105035206c49ce40df86e602dca40851f00a6202c4b34053901645a4a11926104420c142f9810503521e3c3ca86c92d2e07dc4108877290e112cb1d81772f1e1dfc0dc402b8e1e11641d4845f06e651041bf834f0056041ca0f91692846477493090770a4e5bcc18285f3020a1e3c0d49509120e1afc35c8821033606940a7866b089611b42318837106208a41c18411255a03bc048805301be09bc0734107820e4784292918c820f041c3639841037e498a083c1570a5a3132015c37f0e1e116422f81cd0f961034015823f020e055c0d781e6820f0dcc29486c7020e610492c81bf91c606fa11fc23f23b243748f9883d2e9108fe2d2899706e6041c292877a820f1b1c2f9858b09425d2440887fb10ee209c423886f0c32113422384c3099616ac324810703fa31c2015c34f288216941b9802b132e43648f5919123de3b8c8eb96f3060a04142f9858b0f1e1e6435f86b92d2e1e1c410814f0a8a151c225846d106a08fa015c02b22fa5044a1c883d20c900aeaa685f306e61e3c3cb87fb10421db4832802b22be495c182950911b252344b6958910765e3a1bfc45908be0dfc8f19269285e505c44381cd0f961e3ca02840d2bbd0dfe22f84590e1e1d043e487d906fe07348ae9255131e5bca1bfd25f06fe50723ecc45f08b20d743e447cb8752288421b47c9a3d2238c8dc477ba31a07348c5427facee053413f4775875207c423e8755ad7614047b244278df2109a3a0d1e524d650ac1bf94328e1f0ea429c855518321614007847b2d051c0e0e685b88c3b50f429292768b73117ca14942108b2506c29292648b0345d487a91830a4a45ea2a7c035005e433a26bc5290c36187436385f3282d111629293a0877b06ac364875487674e6c363939686670cd419883331a890d264a28b750caa2eda0e7c34913520ef403781cf07fa598415686e119d234146a088e71599073e22c8085069246ac8d4852508be073a1a4c45908be0ecc11c8247039e11141f780850692021401a80b7020a17cca42870f035e28bc2a5891926a111161d981cf010a0ef4b458503069217cc0828887206a52143c7814d035e1fec410956311b2584c24f8924869302dc4b58348876726a40429365088a0ecc0e74445810a26a401a80b70a7e5a2c1f791af26aa4d94b859368876714949b4427f94c6112a0e7d36b010a4ccc0d881cf225a26a49b8827f2362070c17483ef06ba4d5a13fc1cf225a0ef404283fd007609fc3e39356839f0ee4042802f26d60ab499981b1039e09fc9ab81cd269a079ca2d8eb726de1b84674839f1a2909fe13f8eb726e233a4b1a427fa6d6021499981b103cf070c17441cfa6664dac04283fd07f6070c9b886e1130506060d78d6a810b11140c09185243a4864042922106ba485c1f79219010a48840c09185243a) (q (ReplayFast.packedGroup 6 0x159405e40d58b0a142c690865107d6079416640bd9a3e33dc63a8c6481370eec14d407f80765cbc0404075a1ae437429290ca80a746ac8d485252361011637a84ee805745a4175941e800300ac03f824332ea0002017d395273a4e649c6939b2d1213fa000c07f046e00041dc802f003a0b5c015804508be02dc00684590926122c2488367013601b445c8075017a046413280d505ee0a4402940d5803a0b5c14b8053989e014a05ec02b003a0cfa03ac49116d61b82029c80b00a6166c03a842112de36f470a87d501b6394cc0a874a80ff00ac022845f003a01fc1dc8001071208e415681cf0f8e04d42cb843f087212346af8b4c80ff01fc156802b03325ae4022800d0782296ca4086e108b2026ccba825f0a3e140c28280d501be246c24780bc81bf53d47db87010d8902f6a6580bd1235035693097ab282d02f6246820d09de26e434086f714d208f45a687c080ff0ab401596b9000200bc245845900fe366c48d407fa4c24d6ca0b9169283e0d1ca11402b808a00ac06a80bd08be01fa05ec3c1071100ae02280d50146029404796cb04ca089c00e800d08be1164c4282ad14c2174c47c80010772122c49f802a80ff000422c848b008a00bc1dc800d17620354132808f005701fc015409b8146331a03ac07f2841014e9328157035630bc92f402f803a011401780532d9611645304053805e11647db402f803a00041dc800d0152089c41489c30772003422c83672f72313c1f34001801a520422c8503000200bc7db94f50e021f0c362402f800200bca40800d08be116402996b900ea01fe9cb9417284617cc0df4075b2ea270c2848075087e123c24681c900da08dc45582ad169a27d2017d4810a06532c006845f08b2000431180531d6e5ae412f802f32ea270c0cc8509087e11dc247848d039201b411b88ab055a2d344dc8ce918e62d8c6828acd1a8227040858d2e80eb65d44e1843f039201b411b82ad1a0d00be0cc851f005e01d46f586cd273901d63638dea805f27449f18bed0d9a01d45e1809a80033adc22f86e1044e52042848459008a0004b658a608003011402994810a3e116475b845f2d720034000804b005e45c404d80bd22f900be0258121005e055c934924b24ae17cc1a785492da65bca017c04b04be02dc01780df27da50bc97594050696014403f816f297203fc080815309a2222a090cc3f1bd5037e082834f005e012c03f81f727ed01fe02880d5011e5b82000c0532902147c22c8eb708be5ae4022800d000201fc38294810a3e116422f96b903720ab41618983033a4e8a03fd17122e643bc8bb807f01bd000612f8001013600ec05e917d22ca460488780a109420a0cc6a40bd807617cc701917922be1cf448c409b82ae43c487590f30c1643a203ac9d117da00c404d85f3207206fa000c34f04be0354047809b020a00bc110878f0f2e1cc43b680750001026e0ab81ab077a17cc0df809b073e4814251925881371d6c9224053a902147c22c8eb708be5ae4022800d00a6078c04d825f0dc2089c05e80d5011e019c0158155024206840d8924e82ab4fc4a18839f22e902f6259804b27ea50b4939943722f6503c976834b00a200ec08298332de5026ecba8053a902147c22c8eb708be5ae40068053033204849f8943122ea0e7c3708067024250b4a1a86cb1bd5019e03393ae80a7520428484591d6e117cb5c8045001a5b2c06a82270d2e023c53086e1005624fc27597750097378c61184bf1bd500ae9fa942d24e645ec1a58051020a00ecb6f400d8752117c00684590e1e00ac75b94810a3e012c0298775017a50ec0ab93af0362026a05ec067017a05540d0d0f5036245ea0aac5f300621c4484a878f077a2084082827f2d2d048604d80bdaf5643d41de896081375eac0ab405380960ea401594810a025d7c28285031d6e1c3c22c800d08be11dc510848f091a1d541ca804901d6014c0e6841d09d213acb6586350ade06641298fb70d6a1294346825f0136460c0ab941525de00c40508da08137094c11480670136094c114864304920b9c16b8d73137219f43848ce51a01026e12482e704be0b1c0584067a74e11140d5405394420ea401594810a0211dc1ca80eb0032140c02280d5041a64cc27794cb084d012e1d4802b1d6e1164006941b075200ac75b8459001a012c23b822925621c3ca18875522ea117ca1a926d110e1e3c3cd904d055e2884a408501072a03ac246975f0a0a073420e84e909d61a34b6586e11f6e15bc3d4404b88b200341d4802b1d6e10fca0d402b80a60ea4015893728821c3c22c800d08be012c0338a1d02ae26fc0828c3080cf117c1d4870f005624dc029800d08b2012c0e181a10a4a019c8e0404b8a7a0dc4008805528820dcc02581a127524e940828887212a17cc298878f0f2a5a5c4108877290e112cb1d86992f1e19bca77882e8097012c0ab943923de0414532404ba8820dcc298809b020a012c84d876b23d61e54b79409b8be649c4459828b0109012e2f9834f020a5234b56996102422fbc0d38ee3029e5bcc3c788212cee521c225849f2f1e64ec41b91d700960e0a029c3a9005614f41b889370e1e116422f80532856015493496f30f2e1db49cf91e3035a047c0aa828b26c5014e029845908be00ac49b870f23d2435c8f296f30f2a21dc8dc86cb0c3619c414591a880a7) (ReplayFast.packedGroup 6 0x134ec9e8f0f2cc648fa10fc4af043d134625789d52936279a265c4e705661c7c4e643fd87fa0002261c52d30bd12961418c1c8947070c24c44818636312c47544538aaa3b3a225c5531d9d11260ce82e8888f382c16f8dac888b32cc0138c93114e32e221bc45f0555109ec1e93c88843543c3f1958888332284ad78274817b02f43a543eb92ba58e21f3c0d3087d0ece1d9939c87c32bdc6d882c11c190f4ec9481c087a334041908cee8787105c20443bdafaa3d5c14d9943053d0eee8f79191047e478a1d1c0fd0b2e0534b4b437f8d622622197c2f109ed0c56485832e8047004401140bd8e4a02f206fc62f01bd00fe01f860685db0bb4332429dac62062430883148427084c14e43739f8a3efa049c0930d750d1e3348c08842f085c36b433f83ca2ef219cc5e109a50cbe1768c8484df00742bb41d98e4a08146df411f84325a3c3c787970f4a1db48018f99023e04147259378824b4f14a0b812524c10706357849c83230f3c05b8406804f01545d08191004e2e0c5d395a705d1009e0e18b83174606445d38717016e2a0c01395a11679009e05b802703222e9c5d18a8300aa2e843668f471679009e05b805517422e8c59e80271505029e322821c80ab029c5418b83040a06445d38ba303b207042468ba5129222342b88b3d18ea03643d7832100a9076616b81c1891a2a0c5d18b831a9e2e920c8c19116aa076431881c083b32d541018ba5032223541748b83174609bc5bd81d92af509be5d18ba50ae209bc5aa819111aa0ba45c186a9065e2da4446864b0ac61854c85432fb0265f5cc3486630e5909be5d28b551506064446a82e906722e0c5d18ba104de15c406298ad306e223430a997d0c7509be5aa82038bba62120ecc7e710fa2e8cc4f8b3c83232d5431e81373109029e2458b9280ab088c18c8b7a802b1244007800108be029c04d83c31832116424a80d516aa341c00a805522ce45bc87690d50b266102053c45f055a0644053849508f65aec284804300de117c467800d06b220fc68c8b551a0e347c101978d10a620241d1837503b2345a0c8c48d01aa3472053c45f0002125415681bf16aa341c00ac07b1585003e29e80a7077210fc247848d06e20054007845f000206441568949039212620afc6990e8d029e00080a5838609ba051c5310a5a50a2047d8dd048e09940478001296a029c121985d26a64db499f92c11e1e0ba43c787930f4a21c459a932e811f023c1cc83892969023e00094b5011e029c05180a5067e09940af832e867f0004a5a95630112029c0478243065f60f477e92bd2682519c31d82f904aa1e943c7993c861f4a7c48893b2860b60f49e142eb81b205eeca198b10aca05ec42742cd81b20814392989d18ea1f842b2817ba9b605ec12442c78b9e1d743b194db1102120413b42c59a021c345af429f9322340214dcc6118be26e214bc4e930a90a0e62c82df165909fe01f8037238d0186102806084df2b6417441f18cb622da0a2c1a50f110456c1e914a80c31c6c7d186d080bb3be4aa5402f848601841e0845f08b206ac11c802f092a123423d88f900ba0ab40f88941140a2c0437d402f8356116422f83c1048e09bc021802f091e23e42cb956300ba016c15689b903e22d340bc8145053e29a427585190d020c3c08a826683e34ccc9968525265500be22c845f078200bc0f8849d20620ab45a681cf265100be0178061078210f2017c0610782282c11c826f08be091c22c827f00020fdc017939684ff10f4141406187820a5c030826f05365aec29f86e1058a09fc0e1848f092a05ac15681cf2b520cba14bc29b0001018614d96bb0a060a5c13f82c71a4a3b94ab180610f860faa163c26f05365aec281829700860234ab1806107d61164b2a95ea858b0a6c1e196bb0a7e4eb413793ab0dc24e9436380010356070c5f78c3c85370b1413f83fd07de09bc123829a858b010c13f83fd052e0fbc030808d07ca10bc206826f058a010c00e845f08b212543708a6105850b169d391bb07a24e3a14bc26f003a0a5c41697f304fe1064b4584530bda10bc4d186f90e0e09bc0d581c3048e08e4121969305360b0c9d3929b271e00ec2a58918858721cc28a85710cb90a6e9d591bd27220d749d2429784fe0dac29c853f0b8e01bc00081c3048610fc0e788cf055a123c23b981b1e2626e4131886d05aa03642bc428383564e6c9cb91b7273a4e54363984084ff117c22c859b035509be0448c451d6e26a422c89ac84c726e45af8d01182a34b211fc959110d018603086d4847b10f421f83df0855089e2aa856083ef0d5c21441cd8ab616420dfc1c32a5a0ba20dcc01d2c2a0c0a0d3c3fb0135069632286950c2e1c5410e970883430fbc04d419daed22e4c6f38de91b463784535812f0c9233cc3f2861510625f7c230415581a655fa0a9c7272b6d04d66878ac718da34f469c8b5d01b25174a5d83ac821704840858bf9049e2ddcca197e8821760dc0858bf103f22b1a090cabf1a023184ca18cfe821760dc6368c751a710406a80851a8137026c246995681bf1ca4162409b8136091406ac45f055902f6390871b1ca9026e1dd85391df25b2404d83710022516c21f95eb017a34ec32040bd8a72516c1dd8371002210fc21c80d5017a026cb6495eb0db634c205ec3bb0a72516c1b88011087e10e406a848f10da))))) (q (q (q (ReplayFast.packedGroup 6 0x11c2288739312207d401e80f715d102cebde8ef9189e64a412381c0814b13c422d82270d12155cb64845f015a011430a8565087a102c1228247015213e41f680bd021202943258675112a206442980b282130bb4bd440bdaee60e6a059c2dd05b6049405980bd0d9a0efa05ece3d1c7262c458240b38c7a2cc2052cad30de635b204fc5cd29ae5632022c04500ab0c3c27886891386015404f8dca80ab14dc27885110c021a24b64850d32ea116c23a855710ba1274106824512e6033c31082a4808b1a24187845b2d92117c1238241048a01146c180a529a20c8a022c689061e091412384f10a6e116c2a885112d9214342a9860100aa64a47498c4f070e07940ee86af096a011424e4055861e1a2427880551b96091415282410a6e5b2422f843f09d2123c23b85bd017a02cc19f8109016e0ba40ce838d0c7611ac22295a10f790cfe0598266817b1a241878245087e13a427880550aa21444b64848f10da18042a9833f1b960a94120853708b618542b2842b0966035c0f5838b113e099c05b838d111a02f41da4055861e13c428886892d9214342ab85530c02117c29b86150aca1b7422d863d048e09141e283c9087e123c69d847710da05041678b4d01360154174819d00f60ed21e4ce93189e56f41c343c5848a091cb648d8306462a5c2da8386864713e4b478322877f06ac5228f2485070a0c18f8d9d05be2df21dacaff30522b8a158c2b127910e6e99c93451a4e4a321c4c5cf06c71c742f4430fad1e0c3c1b183c507960ed41df839927664514028852d2dca48ea187c3c501120efc1cc84268563451494f930700620ac4486830e86c70f141df8399048a2dc2191d23b277a4f14083937681370c8c892809b2d1e447a191c45f0646433488f80ad1bae44aa191c32307fe0fcc89591272246447419ac10701090c8e191826508050c8e1fc912b223e14ac893887f0fe621c488e86cd1dd2097c87f43198ee620c444a82e58236564c02882e4860f1b9437685e885cb1c6c19898b32f1e33cc32485232e6e152430b88690e6e1ccc3c4893110d617441bc42e1a84e5064292941e84a31a3c397421f99221f5465542198a4a476a09bc2190c5e04dc317801d1ad21a9435188c0843318bc37041e7affe29320e2cef908a63a4a0cdc82d06ae313a08fc11f138e446208fc39d07424c4a056c08908be09946aa80ad15b20864b478797238e260491d40ad838a007405685570aaa15442858241048a14dc1fd83ff07e2091c130819b023e123c35783568337011c58b411f8482066c0e2801d015a0ffc2be81c310da0fec12390110a6e09841f885550aa6154428682450aca087c22d8bbb054a079c28d870b08ee0c4c1db810105f2094449e952d14fa01ec08f4251963e23446108b2e843f290477e956d141a18140d98bd311da30420f3c49d32360d5a056cecf0c4e02b20e2c08903361a2402e419b8b8609020bfc1c528c65ddc5ce416788520fcc215411b84023f047cb4079858e20e202fc7e9059a1d8cb054041a9b6225c13a40298052087c03c40399f52090c03c811b0b8603d402086690072059c13089d72f5e017c25789d5012a05fc4be897b03320c64606403981ea15c402f93e7255e4f1c488803912e1010608d80f500be098425789d713aa010410d80950f1e25f43cd81b312224f920b3c079023617042e1801d03e2094407a802919c2340476d826103c6275ca25848113b5046e03c8029081503d611c8fa880f301e44eb82611f520e640f8840d00be12bc4ea94a7012a1e3c4be87fb03323f0c31d80f50da61b64c9d40fd891e015203ccfa9047200a4c2e821b0f1e1e5c3cd87f704fe294c03c8363061d01e608d80fd00f236e208dc3991f5207c4206805f04865ebcc2e821b0f1e1fec529906501ea1b64014801d09a22b8c56184251a9a0b641468e13004d01e6014807903f2079a03cc0fd192603642e78fa904865ebc67b8a5300be617410d878f0f4a08e4037857901f236ec020875d00f20adca6d846b1b7a53fc21896a281fb0cd41cc8fa903e2103402f82432f5e617410d878f0ff6294c83280f50db200a413f87970eda08e400e806f05b60b641028041004e0ac415a81671c263a2492380fd0c9a046c06b819b01f2514c1e442518a06144c2ca8e9283e300a40f8826113ae617410d87970eae09fc02f82510b6203d47a781ad248d0946014821f83e2098420541f1895e086c3cb875700be2754014827f13ae5bdc4f9417f93ae086c3cb876d00be0534760924681eb50049ee839b2779017e01489e680b71734391961880834abc94f96af254d00a60bf97af248e0e647d483890082007402d814d00be12bc01d96630f1e1e543c987a50fa221c41ec826504be294c4eb89d50b1a020c01480fd043e3ba4a5687170d7a0c9419182e505c209442b8864b0b9e11ba02fc25f13aa491c01d830704ca294a02dc17f03e20ab431b817f03e20e647d482ad054a182492396630f1e1e9412f89d50082023402d85972f5e02dc00e806f00be29f44bd82a101ea0be43ae950b102e34a4045863f189d017e1cc8fa9248e598c3c7879b0082023402f82af2d1e0c3a0f8cfa907320104046805f02fe5ebc923838900de598c3ca87d103e20b145a689b930360b5415784a9141e0b820f8c0b703e2658c50280f528a62154c58848d1641) (ReplayFast.packedGroup 6 0x2a60ab94112826316ca054075801e0fd42008075288202a429882210f2e14c4056952d1ad502b68af8e7521d502a600783f522fa055c8b2893908b245da03ac00f0802436422c8074814b0b84931409f8a4e51ac0f7409b8c7a03ec370406d9a7218ac09a405d87ba10aa02bcb5114f62ccc1668b5e80ab075c3db8276807b1b0cb54803c8083036419e874b00821f82022c6131f6900ce01880e2802f0c3c00b84f10aae007434496c908b6117c05680450a6e00cc02b805d00aa026c173889f1d92078ccba87cf157613a42de810109660fcc19f4055802e1a2402b84770a6e3be4247805d006613c42ab801d08be089c056804500aa10bc7a5870b322a102c38986f501d63494036824504be0a946e380d1134e239405982a080db383c5cc8e0b195e37e45208c471ac636bc70085cf0caa057c4424055802e1a2423b848f0066159402a886d00da37cc7058af514825b8c6d7406d945258440368bc5175a2edcae48b7480db584403d83ad0ebe1dcc40483a512aa564c1ba808a80af18f40198689137100f67648b4c8067005c23b801709e2155c2a9801d0d123be4b64845f044e02b4022853700aa00cc206842f0e16102cc8a87130e5602dc122824701ae07ac02e848f017a1b9c436897b084629f416380f68067005c30a85650066123c436803d30520b7c5d58b95167e237c5d4403d9b4a2b9464a8dc109522e12019c0170066026c247801708be02b402286890a6e18542b2886d00da0f3c20184e90b7a1a4c01e8a4112f6108c53e871d0b9a0cdc2548349098d00f633d98291132015c43e803c813713c42ab86891df25b2400e853701363b24b2782e703c65474aa5409b802e1a2477c80ad050e34ecaa5403389e2155c34496c9003a14dc30a856500660bb4436809b0e3a00f443d8883112a1fac33d867505ae192476481410c7a027c6d38ae7192e12a45c3409faaf233ac2ea409b80ae1c84c14809b05be19245da409b8cea22743f5834505060d0a02bcdc91b5a32740c18b8c8067005c27885530a6e1a24bde86150aca00cc02b86e50dd61a4c33a84d911321cac43e83071819015e19980570e3a173401e846f1106192c32487eb1a923544abd8bfe80af35ec02b8dc91b5a32747988d5680af1c8402b846f3052175c16d8c7a8067005c247803280af08140fd8aa28067117c05680450d1218542b2886d00da0f3c20185650c2a1a24436806d002e13c42ab96c908b6117c113851709d2121404d863d2d422d3434f92f1250e4cb4992932726564aec12380570066613a04dc689002e13a42b2861510da01b41e784f108b6117c02281010326091c06884b3031e078c79e406d80da19ecc14889b1132207443e95e7007a3272036c97b08461c74660403d8b9a0d8a00bc4f1044e1a24b64845f015a011429b86150aca005c206843d0816100c05b83cf01520fb4084806d007a026c7278b111af234a406d867f103e390c3b2847d075a2f0204dc56501361c4c21a86a70b79026e08c809b162900f622d845f0d12005c2068247087a089c2b28615015a00740228403079e13c4b64840b01520fb4084806d048a5dccb2a8537014a02dc2ab8ef9013e1c7c04d811915ae192c01e968f03ea1884158411981b60fa204fc45f0d12005c2068247087a089c2b28615015a011420183cf09e25b2420580a907da042403682452ee60464c03809f1aee0b6c6e9411981b6281a036c06d13d204647028af101b6027a08cc09b1ac22bcc3258a468137173404f81cb309101b67058af5122e381a00bc4f108b6089c344801d0a6e5ef4b64845f015a01142b2806d048a091c052809b08161024023843d047a0f3c2288f2b0e720f6cc4881f5002e1a8461689771c16381c70097150dda12b200bc6890a6e13c422d8227003a5b241228247014a5ef4056804508be026c205823d008e114439c85570d16548c08c8f2b00da005c4dc80b38c7a0a343e740178d1214dc22d8227003a5b241228247014a5ef4056804508be026c205823d0812005c4ef409b8a6e1a2400e822708b65b242788553048a091c052806d2f7a01142b28167087a026a052c1eb0d5e11d424e409b813638ec71b8b03040e3594c24409b87a6059a036c06d016e091c056801d008a117c204840b087a0f6c113841b0a6e1a24bde823d09e218542b28245008e11447958739312207d404d867b305224f444d8c691836215c265406d848e01b406b824509e2116c113855708be02b405280b3087a02f427c852d2d1e4f0c8a28165247502ce3448045044e117c29b97bd02ce026c4ee8a0c8137011429b86892f7a089c0b383df002d01b6c03845b044e1a2400e85372f7a5b2422f80ad008a01b41e7809a80db01b4052c45b044e1a2400e85372f7a5b2422f80ad008a026e201843d085607740f5847531220782036c4f10aa6116c1138689003a011429b80a507be02cc1f9841b0136005e16b84f10aa6116c11386890aae117c056801d0aca091c02388b708a21ce4345952300da046419f8267002e0ef204dc0450a6e1a2400e822708b613c42a980b307e60f7cb64845f0c2a159433d809b048e22643778649048a21f42f4804713ba050c6fb40b3848a02ca04dc6150aca19d444d8763008a0f7c27882270d12155c22f83f30836091c1228125013646648d189dd0e961f5a092c01d0aca)) (q (ReplayFast.packedGroup 6 0x7413641dd803a07720e0c01d03810ece00e8dd4807b007401e43a7803a27aa1d2c01d1c25071600e81c4833700740cd439b803a16da004c01d0011072600e81c8860700741814395803a244a0a1c01d02850e3600e8ec88717007444f4387803a29821bbc01d15b503a600e80e886eb007450d4363803a168a1a4c01d0d210d0e00e8986867f0074465433d803a2312199c01d0c650c8e00e86aa8633007445e430f803a195a183c01d1c4d0a2600e828885cb007441640c9803a0322169c01d0a390a0e1b680d084db17642ed8d9e834f54ac16941a1a26a068489781a7035244f20d3c26d0356153ca969135034244bc0d383ef2266162c86791391e9e1d443ac87fb10ea3df4456913708ba44fa0d3c26d037d068613681a104fe069c3cb87f72dea433a136d13507fa44bc13297392279068689a968f034244ba0d3c5272de6529c86741a1a8b6069c0d090cf227a0a0c89c411f823e4c2c982839f222507ee45d975a8297379c172814b038607ea0a5c26d016e034c0a541fb83f60c1a172cdd91a2107ee579848d1c160c3c6158dad05ca123cc018a750fca225441887730fc22e5c0fd826d1bfe05dcbf6833108ee37dc0978cf30236564c22198b3076201c406d877685cb36b418782e5091e2e5a187c48d1c1636b42478b973006094c7068a2d061e080418c8f9684db379c191826d06663832136c3230b8609b2199c48f066636b41728b9686670ccc19143198fca1fac18c433381a63482191cdad15e638143938a9f06463834302832111c2363c68886b303865f0465680b72eca3c12191cd111bb2379a172c2010e361adc30283430fd2215c61582e529523812172c6b704021c6c30283430fca225441887730fd628b423b8df7091a382c22382e4861f11dc6fb42ef8052274410c800e85db1694176837705de0c1e3028ade85df6284c1c8cab30f656746d542ed85162a645e98c2b188605ec614421985da00a47c48225043200ac0d98aef12f90bb61fd88d71422078404a8858858f0a2c12442b1892227120a2c5a7028902fe36480be85070d74899427f850609fa07dc20501f50a0e9cc828303524eaa141d39907fa4e949cc81ab237a2fbc0e182e907de0d749c8427fad1e4df2071c0e30765090605b88a2847f0e84121916c828355440a0879509f6292211ed68f0433471c22f91e1231a471c22c821923b9017e10280d900be0d0a101c229072a1574acc41ef9aba06546ec8cda832b2d945208203032a07bcad38f5c8407123c4ad4195992236b40ca81efabea35720cac5cf1b5e1c746a5864b13f2264c62381ef182208f46c0820316ca357411f8da9032a256c3b094a8847f1a640bb8226832b1b4c0ca86b31e96092c25b8da5079e620a11ecc471326352c6d7864b0e3a173c0f78c1102ea089c34d82031b61089e06c8379099e1ee415a88a08407080c66d41ef83f2081460841e18ee24fcc1d0997083bb0a2c17683cc823b0474c6641d788ee37ea0e8c28b319a114c124419d833a072e2e1800e8383526451e849c833b06740d4c3fb001d06760448eb70516117c15481c30256067456c8a9317e2081c5fb8bf3051616945f28bcb059a173c0b1955f323e067a0cec12b01123adc0e1828b08be0aa456c8bf315262f941308d7d1796058c166412b80de04aa0c9cacd158e12ec562418fa4c2508ca0b81838a6208fa0c0cb7717f2129c12741678a62130a095c45f000904a6094812b0e7d05966d58d4b1b5e07445c0415faa5237120a0c6c913f504d6932941b0a4a5082099d68f000504960b181aa82331674312872e82130bbc26d410186a65a0477e40fb98ae179205ac4b90169038e4b78486817b1ae426340b3a2da29b489a400380064b4412f80e3277a3e0417c80bd238e03ec059937681f702649e4800325a2097c8e3954d0f2a1f741959376817b026405e93c881c702649e4800325a2097c8e3835d27890266001826125a1000e9bb80032792026413291c6813302649e599090f2e1d5c01b8440813302648e38017278e64f413f87970eae1102059c1b32789026600182652791000e2c680b326ee02649e58017278e64f43c787a504aa000c1d393c48133163429680990f4a095400180e3044102663c7809881c73dec3c940bda6ee1b349e240b3a47602f49e580b305f2038c9e194632f325afa071c8870f2a21dc0999376817b48ec9bb80bd03624f1205ed23b0a5a5eac22d93c281674c1c17d937681531e84b11408d9a52585caa740758e2e272a029c0d3031500be13291a304c24af4992802f321238fc9a18017267d00be3cb8757006e5bdc99e4005801e0fec145807508b202a41238005006e014c017808524c614c4110879510ee16bc2f9925e805f01d40298531001e0f0422c80a907f6091c0028097069a010c0178181282d00be443878f0a6200dc082802f2d2d014e007845901520fec123800502ae508c49c941c805f0534398804901190016200800502ae47a48f981050a4e06a44df802e800b1004145853100a6464c0429191231e19c42f984a12c76222444788210f32113400294bc80a714c4200828b00a602cc8f58671077502ce20083fb043102a622c800f07ea100405491d923ae4754292918a8153116400783f507f60a2c12380a924a614c4443879510ee02b4a0293512e365032056c52527f9) (q (ReplayFast.packedGroup 6 0x16ec1e48039051616940a480570d42052c0ca802f141a3b843d183d72d9a087a035c47b0071015e13282c70b8216ec13081492dae08641a94023878a170c0114039879200e4011403d89ea11a201cc28b00ae022403e83c50b8216ec1328261079200e4145824904520a0c01e843d00d608940ce83a721be0ab44d68a310c6e08640ca406b811210f40f88045b07a000a01ec28b011201f412483c50b8216ec13083c9007200f40f580eb01d20e2c0c68235055a0a944f186370e5e157a01ec089051601f41248229078a17040cd862d055900e61e2828b04c2099404485bb0b82170c00e807d0da600f403582490452011403681e3071602c4258857f0c6e00e2058c1e5078a1c041898357033a1012036c4b30afe0a92022c6d3078a0fd41ed83f103e2070c022406b878a16ec2e0803d061e170c00b857d00724f84191834307b60e4a01ec3c50b86022400e828b007a015e00b82ac807b022424e8265078a170c044801d038601f4145824904521704a9182ad29921abc22d845f03360edc0f882ec80730a2c15380238112007613281c30072007401e802308be0462011c03900fa0a2c01e82490446008c00e85a5137260545348b77049e2fe406c98991a822fccad38d00804700e41e2807d07f60344011403d807215940854023804600e41e283fb03a1008e01c83c507f60fc42e085bb04c2099400e872f051600f42868ef9024a088c02b81790382077425c80b50046084cba18187007201f40b1835303cd015e2d2829b053e5f544da8f56807b00e41e285c10b76099400e872f000a0a2c2d282e503ba0a6c14f8b4d03de3d5c2e7818b1372180cba64039807a00740028039085e3644767848f03e500f60028039085e0a2c13284a28073007414580390a76005c22f848f08ee65a401e8f13045203d201cc06b091e00744dc80050516606c78982c502be0b542548039048e2d440b9805680d700741459361137201ac68a8d41159a353c682406b85164ca4365935a803b1234035826104ca01f4334801d00da02c428382ef14e502c6246807d00d60ac4163406d891a57d41e2401d803a0a2c24683c500d6001403e82c7119e09940369445056207da036c28b003a123403e83c500d6001416383f107f626f44678261056210ac0f284b70636058c0dc406b892a12341e285bb067a159413085a500da042c09082b3053a60dc42a887d0bca0f446a0401d800a0a2c00b801d0d0e1a0c2fa9925002e0a2c2b9849508be123403e826504c20b84035809903a2040410c9680807314d4c8a81c52d9217141fc9444800b09940448039000a10f421c83f107f6170c3c6975330590016044800500fa091c095806f01620d7c01440b18b4a052c5608d0903b233d2002c089000a070c56c8be6800b2b640e1823d011200e41458005002e182417098cd04c23ea41778a5f0132003a002ca9317e62fac2d280b108c2001403d80f1163a660c2478bf08163116409940398302123c0ce80b104de0224168828b169a3c4c1578ed300723b3c2258557059d0b46145996884df12340c040b1811206740c09753091e02c4123823b83a207ce0af8f1283a30a2cb47802e839b5a3c99f40b1830202240f9828b09d210e42dd85c30b82123cba9819d134a09240e88261039a02c404c865f05a20dd4356944b02c60d4c115cf13125902c61458b4d0202007c05841f385160604044848f2ea611dc4d285a50aca112c11d81c3059e21b44698b4d0dfa219451d4181811210f40ce813282ff145c0f940b18bba02c20afc9b905160b54c0d82c5141e12a45a84125851601f47678248813308c419f407d81320a2c1e285bb00fa091c2e083490e2609940af83c9025657d40bf812502c60eec584968f1d1d05fe1e295f504c2057c1e4812b00de1b4c0c0407d82be026403e8597079208e4095806f078a185429d86830d0e17d4afa845b02fe1194b2a8181837206045fc8b77049e254447f8d00837308ac584417f91920a2c2d2838d1c8e115ccb198391d621bb41278c610b3e31ca0afc0990c6e041614582ac81330a2c04c82ad013204ac123807d04720a2c24e97772ac6165c3168261054a2b841e28265067e168421e9856813301f411c828b093a5ddc1df407d892a021c0b0808300fa270c181407d8256091c03e845b029a05fc21e8a0b013212bc01483051b8a04140af417f851604ac12383c900fa046429d845b04c218540438161010608e403783c50b762db40bf81b9161231a474081951f9e06341ca80e90c1906e628a82c30a662794439865d315a353cc6082db18f105fe1ed8386823309841e2962512520464be1827f05862c2203ec08305160f241e2808702c206e4156810b047209941308247025612544dc981500fa11840bf826f02c6266c1dd81af16110f2e20998b08793170c1e2c089087e003cb478098877f16944648aa083bb0a2c0ee849709390ef6108819703e5084e00c802104250b8600b824881cf5eeca4f82d2814b039c05283bd00f9039e1df82e10a4e0efc0c780e7007652f43ca88770306186c3659394877f02140ab926316ce497a1dec0a50a4e039c33893590a4a4d6a073d41d01ce508a03ec07d01090eee5498be517e6017c5e5405d85a60b9402e4383866e03641c143b588660d942014009b0220022020c5cf008109b601d96a4803b) (ReplayFast.packedGroup 6 0x1bc1758cb08193052c57b83cb01b232c2040c49500ab02040f78cb11c1e052c3918af7040e137c51985cf01b236c450b965306aa0afc3a598632b2e1f842b3856d29b61f4c02a827681030abc57b814b1c1e5e9c42a887d28a6213ca6d82071962036413b8839071203e4027904d005a1e843a78db119ba0202026c723123a215443e9453109e1f4ca6d885b02ee12f410383370b9e03641c1827729fe20e447f966f2b1601342a5809501761484064802a827f0b7c0978cf32c8a5bec09c413b8d9209fa095c0d903fe132208fc35313e2078446b89d3023e04860d881de819f083406740c38ba605fa048c8a71615023e9a08a37307900de01b824700ad00de0908057025600bc9a080370332023c8d1933d03664c92047c08f264a0fcc99b8335267900de0908057025600dc8d1932504be4af401793412f664cfc99e86cd03be4bcc11c928901220e1499a808503aa5eac73b82f926761e3c3df96be81234c949a0933d0d9a4cdca3c88750f3264f201bc121267a4c94090802f26821b3401b97b3267e529cb0f87970f2a1e4c3ab87dd10e2030c49d80910bc2594c196412b8006048602b81210249049e12384590149049622c845f048e0292090c1cf00af5a3c88f912500ae06a48954057a24a5a3c88f805707fa433202bc0572d1e117c88f4057a25a16947558056802b36e400a8da3024e18540028db9024a36ec0908db31b463f4c753887b112a0c0416b82ac824f04946dd81211b66237c649401589160052092c48d0029048623b8015992636e45718db713fe005401381198b9e036419b82072f1a0f2c7589943007a213c42d807100ee536ca7f88a10b1a025406480f3b1b200d448440c9898a0ec482681290f4100d606c8034802b36e42e78ae301b236dc10389ff029a5e341e58eb1328600f400a884f0a4210fca6d87d3073253fc450854b00ab013c015403582ea05c420c40159b72324c2e78ae301b2053410389ff2f1a0f2c7589943007a213c29094db0fa653fc450854b009e00acc2183a11b76000c17a80148057163404a802d01021cd43a4874d0f4a1e243a9828118f9001601a840d000a33dc02a802b0192015467f80351a022afc02dc3cf00b5023604683cf048223ca064c0c911e500ae67f8abf00562f940fc8d01006a173406d8cf50242341426095431d720e7c1d54055957e00ac5f281f91a0200d406d811908ee33ec2458cf52ad6206402a87731372126c5a8807b025e03cc0d78158823333dc08c839906ca10cc7374119957e00d467a847719f601544dc849b082a2d4202ac0351a0233d4bc48cfa805733dc015848d19fe2afc01a840d000a340423d8cfb32be33d402d83cf024900ae0158b51006a34042e68abf01b626e408c848b00a9046655f8d01006a00ac5a88cff023233d402d83cf081a001467b812581a623ca08cc03502322afa02ac57b19e900d601a84911a0233d409b80550056126c0924055891a2afc67a8b5100f604aa01ac03519ea26e46808abf18c2173c2548b5100562f940fc9843091e33fa01ac0351a0226e438e8abf0732124c5a881ff05ba049c67f847f19f61924630833701b2173c09f966f071215b42b3813b01f201c40a480550f661ed4418837d2c8a5e3c2c485fb11b9052606c8337025e19240ff89b3209a5e3c3cf8833106e20c4a2b87b50706104413a809d0b120c2412a413b8ebe04ec3ae413f90f621e409dc83129b604ea093c9b9006a124c5a882dd169a0e6416b975b10a6213c41894db024e33ec09dd78f136601566808055157d049e6808abf2eee088c02ad8b918c100d602a89b9024e2d4409d8cff18c25d6c42a9453109e536c4298831157e07fc0fd807110b6340438e899d01b2173c41c88a1027e131409680352cad04fe1cc89b32f1e11e467d413b89160152093c49300ab26e46808abf19ea049c02a8b50824f15c438e811b11062274c61411b8eca1de41d681d32c4101564dc8cf5091e340402a8cfe8057123c015411980f6046a064cd0101a62f9405b8cff0e46183c55f8c61297e3d1c2e78839098212f43ae87631a0a657467e94db110204840368b3111f653fa015c02b092633d2015c20b0c1e33fc1cc81190056139c09d885300de20c40b698930192049c09f8cd919f61954236839d0292000421f8002829300ac09d806f037504ee55f812b99fe340409583ca819300ac064412b81b23182090c12119e90326064951e8243340409b89b90ae20482092cc6117ca33fc55f8d052952215443e94530982036447f989f075a01bc4dc8b5105ea05ea08dccff02323f5455f41198e3e1c644dc81371a09010639280408213005c13f410180ee5cc207acb8b15022ce44878b790e461d8427140f185be046a075c28b04cd03a632c8108818b0c940ad40b5b19a0e3a058c47109b1024e126816880fb06c457e4035806a024a036c42d0735015e296954d0cc2560a02ac60f018900ae1cc802b048a05ac2478023029a070c2c183e70332000c4d5876f0ff100ae178816b00aa0914afa8399091e10fc000800d2afe246c0154055848a08dc0b58399091e008c0668055087e10f4069944508120f9420b813a80ab000cb9c823f284900e619b82b705720152011c28b0072005c1568022807300e423c8057004601ae14580d480af01ac03e826500460b1c11183c50b82)))) (q (q (ReplayFast.packedGroup 6 0x348c01c89b93086015402680531a6e071c0468d2a807300e4054802b000a002cad38c731a460664103872301ba12f469b84891a5e014c04088511a5660dcabe816280a702a401580050016569c25e8d3718e6348ccae81990e46008c0e38d2b2bce0f3c2f588f302c6241201cc0a90056001400595a718e6270408c8b628017002c029805880170014015820701521c8c5e58bf711ea62743d68d3102c6002c366819f2cde17ac440881d0071014e0158207015201ac16b849300a6319424a85cf1372610c683405980b201ae00287d5005501660358059163901ae03595f518c901ae01580a90e4657d44a4849100d50166054802b126a04645e54039879e0f6c02c402d81b208242e782b307966504758803d109e00b429094db1ace53fa005c4e5109e536c42b885b0b9e557cb8a87231e8e23fca7f88a1005a5cc417e82ff0706002c01c81510cda0b8c3e6904c81bb00ac0fe80a909ca066400295392b4e04dc5fc89c10ec2276a003c7230b9e0c34758856d0cda002c2c485b310de1e943cd80e104aa001c06e8be304ed038613a827301c208b205cc5670b965c5a054c00501522d7c01580f71a82569c5f980f92aea1fa442b80b881f30f440c4891481ef03dc0548b5f00561c9c5648207004660dc159884f10aa216ca6d94530fd60d1416b829f027a31bc689884d016e01bc0c597e52a462b2463780d92a2a092c138822305c2069a07bc0a9092a2d7a05ccac9040e5934a548d3317e6055468f40a9805602a44dc8727159231bc06c8f1f0922052a054c2bf005502560518239093a090cbbb408d81b61c8c0464089879e06f202cca9317e634a45f5402b80560b5c02c8b5d011212447804059892a26e40158f5709262b1c63680d91a72173c09e8005040a00ac16b80231a1e15c43d78579044601bc02c951f2bde042a015cc6d01ee2b1c69c80050f5a1f9c43e87e10fa6536c3f48763040a0cc405c8399135e173c06c884d2b2e0c344508d13005a02542c685210a96013c01580f3076204b409480a881e722840278095005a03ca07bcac71a7200143d687e710fa1c94b378c6c817303dc69c8ac7000a1c9405c965281ef343c07c8d39158e01ec5ae82f5137200142b8820501ed03e669c8ac701f231b42e78005040a1eb41aa87e10aca536c0f488a0820b62d418040f9814603e424a808916b903e60518d0f1a7226e42b8806f006e0d6412381cc81ef18ac1aa4089958e343c0028d390e4a022466f827901730364636408998da2b1c6878d39000a33944dc813700f607fc2e7884d0112206ca2982230fce2504abc81db16ee544c67640b5891a26e2056cbf503221082044c0050e4a1254035c0d9004e12346838f1f1a39003e18b93348013122c247825310da0024007862f0c7a252400a80b90fca11dc0568d188013003c31c86290c5e18f4247806b0e5610bc2e195c3002e02d417b82370112002205ac00f2b861d14317863d091e094c05a8111045502f6037968f006d02d60078017091e170c03586390c5218bc39580b5047211dc5658008816b003c00b806b085e1d14317863d091e094c23b8249072e078400f89f1052a606c1628f710362626c002408988ee538405a400fb10e123c39582530dc2003c07b848d017a022411d40bd801e16fc04485a50aca16f4354800503a2606c16280bd01f503de08286e080d701ac3a28132817b0a54386831f169d01ae0358d0303ea083c0138015091a122c23b894901721f940568e1b1bc2339457c40b99f2e60fc71540ad912a347c6838301137101ae0359884814b0b94a4a408b8046621201cc5cf01b20cdc01c822680eb122c01a407393962ca4c174035806a178c446403583de25ec21185cf14fa036416b886d163e2234ae1807304ea092c3698035016e02940bb8b6f1b9e3934192959e80e721b42e780d90f6e536c3b18879075a03e4753806f17920b345c7403594fa2c7c05680b901762234ae1886d03de2d3417c897b0846173c06c83371242099c2d2806b067e10bc2a1808b00ea220443c8763103a536ca5995ab2bce09d413b80730696163ca8580350f4e10641d8879d026208b203ac97b0b9e179cc1d8074815b2234ae18b1f10da07bc17c897b0846173c53e80d901ee08f43ae842f29b6205c04582752bce092ca8586d30f56029440981771ea502962e780d9066e107c07b875d0ec6536c44082771d4e0ad46ba8d5917ea35fa051c399307a0f041e3800280d7022409981cb00d60072000c45f000100eeadc977903fe5e1c838969b2e6e036c3249459312e03da000c03b02ae09941fe94290002508c1fb9403020e4e7201dc45907fa099409a800107fa099405183f711c6056401d86c7017a02b42c583911016090c05240ad815a494a05ec6c7048e202c84a963527f900ee0c7941720ee4ffc930821b0e3a0d3c2f9858b00761e3c2e487890722159c32380bc82b34e5c1fb826502b2494c932925f0d8e194c25084f282b3099401d85250ca6506a0a4d59104f60aa2064c0c91c1205242478b9a829305240a680c91c1212345b0414982922bdc0ff80c91c12052c6d8872514ce075a0a4cdb119622bdc0388a3302961c943d687e5106222540a48e0f02b237ec67980f1025e0574b2298b30be65f4c3bb4159819211dc70441498192123470440c995ee052c1f082d70192) (ReplayFast.packedGroup 6 0x1adc05a40c1818a030435b84950102123c66640c5891a334a060cb47091611dc0a588a7198902e624780b9167e339405fc48b194902e62478f4b168633942458ca8816b02040548004816757d455840a985e606d2040c081015102b605680b3166d02b605380ad191a02042478c8881672aac0538c81015a32340408c8919ca122c64140ad891a322409b8c8f000a02b459b8c8b155602cc05a40ad891a322405680b5979e569c64040ad891a32245558c81015a054c05b81c2815b124464140a9800e335a053c0050012022a046c08d05e20ab2046c63d010302040038ca119aa0afc5a582c1306e0b5c16d800518fe029c5f0808d0159029e18f8969191d020600280071572137c0454007800e2ac404095f51521020600395a71559001e0038cd3010202a405340b385e2023405940a7800e2d2464f8cd3058260dc16b870d08460c844958c8c800f001c04095f50029001e0538081057e001a053c081014e02a6054808d000a02ce19781612a4102b6105813d0cee624a053cc9d014e02a61788004814f082c103878318f604f4c49806f0cee035ca7e964a811b035c357806f079502060408bdf17ba2f440468bd32b7e15c416d98ad000a2f3430a9798811b2f4415f84931635020604095a71939020626095a7193e02342b8808701010236ad384c1002a137c0118c91014e10b40468c94814f324400a83651cdd028623f8cb2810f091400b802a810702cc0019855017e2852040d55d027662b2007d83d001d01461d7805080ef0e6452e4071a7164e0c8da835d270d01b68f990dd0742473a035c02b311600b202dc0cb180d016607783b1029e03fc4a74055919206143ea80f51719014e12b949f0285014621f83c30879013604180870c1a0c640cb802c807b3d2c65f4039a76e45243f693d2805b0a94002402b855a001200ec027000a00746ec8a8e803b2a04003801d150e29dc062950e803b2a2c00e8a8f0e2e29e42e7849f000e29dc463802b15122a0443683252a1e567463a87e90fc216a42d3881d29b61f4c0138f4b150a0394af295e704960284369960314fe1a5421885f9061500ae00e8a8f000e29dcad38a80803b009c0048a8900461a9c52c8a811bb2606c3ea4007abea009a002c0070009002e10283450fca22544188773025e564cc5980f12c8a04e402880770ace0e043b4948c800f002c00380b5000e123c015801d0072342406d802d0b9a268401e86690e4a08141988f1316a61eb446d83550efa618c39d87e50fd21f8403b80710ada159c2d38831103a563404b813f2d361ff449880a70f1500e600e802b005a001c672803916ae5e2423b8b58807b0074015802d000e00240648d2b19ca5e245b184831a5d00760158007001200740648ce5091e2d8a00ec02d0e4a00ac01e989d0fce21f400e8ce5313e00e4599401d800e123c0038009003a01346838f4b085e02b4686404d96a626840168725005600f4c4e87e710fa1f843e994db0fd21d8c0268ce70d36318c2e783892cde2134ad087b1114210c42b685a700e203cc480404d96a600b4015803d05f2318c392989d0fce21f43f094db0fd21d8cb37884d2b420404a7f403d800e0024192803d17ce39ec2f18d06807b00ac0038ce5091e0c940038009163a35cc2f180fc805b00ac00380091a82052c01689b900722d7c03d803d1a5a098c1a08bf3000e00246a083d10bc6347a01ec477000d00e62478006805700ac016c48d000d00ae003848f303629ec00289b9159222144f78ac10017122c003c02d009a001c054802b026e2b34554800b000a60dc3668eb0801700f4003800b01522aa42e78137159a00ac02680c10ea21e6c3d284e52abe5c5442785a7092a1244a6d889114f62b0400282d90ad200e467180e0809b00ac10480048017001401581fd000e02a402689b9057e002c53d404d800e00acad38137159900f6003802b007a2a4c00280a9009a26e415f8a7b03fa002e55485cf00150136003803d152604dc566802b2b4e001201ec02d092a001c0168137159a00ac011803d0312527c0028ac301a6512c11e804d032655f4ba9404daa7242b45538a0501d20cca01ec007005a2af40028039800e04dc5668f6b005500b64dc8007005a29ec01582bf000900b605480071552173c4dc802b000a0824005d84309262b02003c00b137202a4002802b057e001c1038c650b9e610c01384931a0d002e09b800a800f00ac0548023007a57d4029803d06ca0e6401c802b000e319c6358bcb085a12f4737400781520014015800b007a12444dc86b7009a00b425e8006809b0014015803d092226e415f803909262d6a01ec00b007a04dc4dc403d8072002c054802b004600f463189a11a1a0134afa8be6807b15c436f98ac8073002c00280a90056008c06f89b9007200f402a95c52afa0f6cb62844f056660dc42981111802225437086150dd1015601582070152342447e8c66807b00e4005802301be26e40158207015210342e6803d087a610c05b840718c60f3ccae95e68073008c01580a90072014e01e80b700b623ca01ec0db007900e6005806d01520014015802301be26e415f86b718ce2d5c0aa8beb000e60dc63380d9015200ac0d9803c800f081caa780b92a4a42b4427885510ae0c7c16d94db10fa001a005c0050056081c05480230016569c63989c10b9e)) (q (ReplayFast.packedGroup 6 0x182401f8199000e007c042891f042e301c0c4949f046618fc16940358386003a017c00b001e033401582e1059618fc16482890716031c5e34023815e039c6ad401f801629f44f0897b01b21c8c03c400f8056005c002803d00160b84b6b801f029a001426987970eda00ac00584930c6e008c0f78057001e0732011c35313e211540f0401f800a00f401180090056005c00284d30f2e1d3c00582e12dae18dc245801f307a07bc064802f0072023c3668efc803f00240038353003e00d402840238056001431e802b002e001401e8023000a134c3cb874f0056002c17096d70c6e116c026983d06a6010c0f0404d8056002c17096d7007201340d081ab04fe4c941a99664809b008c003804d2caa279432e853310e60d1c020404d80160132021c9d3003e1b340394039a47a00e499e403d8056182400b800b05c20b2c01e95230d5e0a64011800b05c208bc118849308b618f431f847d04060ecccb383150b32010c02e843d0805010e49f8042807b00f4003404d981a05a41758c0a8087002c21f8adc807b00ac00582e1059608c414380170c1218dc31e863f05a60134023804304b600f2026c02b0c7e18f431b800b05c20b2c16482870c12013401e85750a2e0844245847700b201dc7da404d8056116c00582e1045e08c4068804d023a40c402f848b00b210e41a98fb480bf10ec420404d85a6116c00582e5009a122c23b805913fa0dcc1a983e300950136005996709b20c8c49f863b06e5010e00b800b0a1e099c02c8023013217d423b8297089100f61658288806f49049eb89432545002e00282430146035401b848f001500de0058043019e002c01b8007091a002400a8027017a00f416f833a8087002c01b848d1dca010c01b80070016123402640598c2601463e78169181a12a42ea404d8c7600f2021c969006a126201ec00908d6005401380bd05be38ac02f8afe806f002c247800b2bea04cc217824709a61e3c3cd800900de08e40da803d307a00dc0f782af12563b4c309929312224dca01ec1b50b2e0ab400595f5026610bc12384d30f2e0024037863f2d1e00dc01e83ff04be0fcc692804300ea01aa021c363217d00f601b800710da00f472584a5163e173c49580930f9e15e40b4403d835646cc73a937a8017002c01e8043149610fc093403d801610fc099400b81aa002c21e82ad007a06d4016804d01a6032c1d2811702265654123802330ba18f4b4783a3247e0b0c91e404d8046099c0e1843d009a106c204403d855a091c0058239036a00b43048597087a008c4a68095007a1684bc1806b07e60b4c172837e807b10f4011894d0b42014420497830c5a106c02e400b824a04ca003c00b00c2327c5568059167207fc64e80070012328438b848b08ee324464b857100f6201ca3f8c95007a3d2c21795f519322f4425f941f048e29c2030c48d000d01662478007800e001201ec00b0029001e01e80590152001a02cc00b014e328201ecc9b001702d4002803d00160bc402c986b0101016601e8005016a0374005808d018201645ed832505e2124c655857102120ab202cc00510ba002e01e800b016a03145a2403d8016123c01e8b1b2bea03f201ec00b091e122c59d803d08ee2d0201ec00b091e007406080091696543c3f28895007a009c19282050e4a15c47ac86e901f62cfc30a85a5085e038a01ec00b016a123c5a4400b801600f40048ab9016a335c672848b196100f605a80050016022c040400b816a031410080c10662002c06e8ab5130a0b7cc228ce50fca1fa43f08cab0ee61e0440e8cb7007a2f6c1928061199212fc0bb842117ea06dc04b80bb08f20164ac98cc280c32ad40118089018100f605a80c501b6002e10080c10e4a0cc4059803d0d32002ca878325097e05dc2108bf50fca1fa43f080612b9e28641e7834d012e02dc05d87730fbe169405682df19ca02e407080592b26028205cc3b50172101c2178ca4815b12fc34c8177030612aa005c0b3016a002c67280ac801702d400580ad97be57d465c400b818202cc39282df017e0ba40e180b7019e11dc056832119e2002c65940bf81660304c2282df007a080439280b9001602fcafa847f17a502fe2458ca681731f8434c80c10e4a0cc42e695c1043a1354219864918ee035c653403d818202cc1008725066200f407282df308a33943f287e10fce225443e80b9017e037c3248cf3001662cc19c98b6817f00f405c993305d102e65ec95f5196900f606080b3040202d4392950f007a332c65a8ce5017100f605980c12a1e080405a8725017e0e646728f59007a038205fc0bf0916328a05fc20101660304a8780e905be1f9444a87e1064a1c941988f4b01be192467998b306721b3c05f40e9818202d43928cb9195e3d2c21995c1197d039605a8bdf3266332a06bc00505ce5e94a4c80ad04f60c84a61831c816702d455b80b31522035c1a0848b155d038605a8cb919ca328a05ccca90866570405c40df81821c947a58477194e23bc65d40dd818a333a040c08119a103160538080816b031409b80b4818b031424680dbabea32da062c005091a2f6c06284951689031606d80c1018a543c3f087d3092232ac1798725317631e431b817d029202b206dc48d1569035e23b8ab2818b04dc2468cd08113071c65e8cf1011234a2060c0c1014e3352060c0c1199a) (q (ReplayFast.packedGroup 6 0x47ec15d82bd2b6a097c901923d03be163417d8fab04d609a43668953034627ec34e85fd099d0026b478009000e002c86890e70002444c08181a1035a5212004c00d05ae001c002800b007e5c1c3c7879b0ff61e5c3fb80010556185412282370012001c008800126f64c2471a89d88023002c003803f131e5c1a006c2d7000e0014005803f2e0e1e3c3cd87fb0f2e1fdc00082ab0c2a091411b80090f2a1f748d980eb2392392c36681070656193c8e240098a5a00040d5920d231248fc83e800d00120a4c9018c35246e419491c84171a150036ada867323f5002600589ab0089001e0028437000300140048001002e03ac125828b0012021c151816705ce0bc4179823705ae001c22c98850386004417c828d0622095cb2a800d00260dbc1b39781180e0fac00f8049003211dc017814b116a010400a401380121164b2a8257051a0a3c17c81c3310a02bc125808702ce086c3ca87dd000e008c2a180130066301c0298049003a0dc41dc801a803b059c10d87950fba23cc01a8021003a03240a588b500520104193401d805600745e484e10082173c0828b868043059c10d878f066e09fc0d5806700e2273c010810d0dfe03242e78144806b002c0d0952f0f0a1604bd588e302ad00ce0e1988508b2002ca20808702ce086c3ca87dd000e0cdc1b4836d003211dc00d8439081a007c01780c90096052c61f85cf021a26540d293df12324fd2017c08702ce086c3ca87dd0042009c015c07b005600a41948091163100ae1938aa5114e2a72014cd4300fa1b240ab402184fe0e7c038401f801606fa00dc9ad01c62b641954019800e002c49f801b087e45a45b9807b00a9004e00583eb2a0602941f7828306ed0036057800900160034034828306d60854011821109da1562008c00903860a2cc42845905ce03ac05780870546059c10d878f0e660bc417980071f0212cc00980110032008405582a10a1a141400f8029091611e44bf83bc80530a2c00480870016294402c80c3034209fc4d8807112fe0e7c2319698803f0a2c1d4975f01862942009c00908b20b9c07580af1f0212cc0e1828b310a021c151816704361e3c39982f105e6356caf597fb2bb6004c08782910a06007c01483710772122c21280ed077900a61458007001623cc20380590186068413f807132aa03b200fc3a901622eec528401781aa0022007c00f247d00260048004801f47ec82690e68013003c004828b048a0a8c11b82f105ae001c13d80170332002c01f87110f2a1f7443b87970eda1e3c3cd8b2b066e366cc1e801f005e00d445781410d9217c42f785cf30ea0cb4064871d09160de43f5827c803f002c01f81a1035609fc6019293270207b4091809f01b207fc233904c802f0024007824505ce0a8c14583990332002c01f87110f2a1f74afa801730aa28ac17c80830655005e21f80cf1455002600b800f048a0a8c173823705e611dc004825f1f2500262458009001e0a2c005803f05461c443ca88770f2e1db43c7879b05ce2cac003827b008e03ac00f80c914560a3412b8c07009200ac01786c90069007e057800b001e011c145803f05461c443c988710f2a21dc3cb854114561d0c146825706220964603801f005213344e98307016213b4032402982ae34d4036401f88ee122c1a99855052e15ac20e80b0802f003c00b825f05e221b4145800b007e091415187110f2a1f7443b87970eda1e3c3cd82e7046e2cac16b8007066e09ec00f802905f200cc01780350d92050445783290b9e1a74c1f85f10bde1d1a01ad83d001600fc92093d7006e0454951996102de41340959626806760f4005803f0e221e5443b878f0f361e9459581a1035609fc1a893812586300c949809f03da31f406c904d013a1322014d83d016e003c145800b007e0a8c388879310e21e5443b878f1656001c13d96bf005200bc01985f3099a4f42019c61f115e1adc54a86c1297e3032017d83d001600fc38887970eda1e3c3cd815727b24f6c8a692a532c2616c826803302566142014c27f06a24e0496192931c524de200fc00f002e002c173823705e20bcc1cc849d003e0a34099843f087a03440a3805a803f003c1518a2a802f003c17380eb015e092c1788211048a08dc17982d7000e005c00d84790de200a412e8513003d00a6c1e800b001e011c145803f05461c443c988710f2a21dc3cb876d0f1e1e6c2a08b2b000e09ec14680e7180e150c024802b005200bc2669240805f60f469a88e3239900a6c1e800b007e055c9ec914d254a01fccb095e3005252e2015d83d001606840d5827f2366300c9c09293013e314c1b080298256413200fc00f05e2084417380eb000e0b5c179824b002e006c23c86f12ff60974aed850b0cce136404d8250803705940a586a12b2e09f457a801d11e22b4200bc00f01d60bc4108828b001600fc12282a30e221e5443b82f30732127400b85ed0a261d0c1ea84731ebe274c4578352802f003c17982f10732127417380eb015e002c023821105460a2c1228541046e001c00b8021051a5fecaed86e10e5e01440588352802f0e6415080e704ae1684603843d00ca00a2007c005001e23dc007800b019a00ac170802f006a031c00b820d00360a340c48063180d006e035801b0391005e00780a90056005c0178035018e02dc0059521019a134c3cb876d05c2) (ReplayFast.packedGroup 4 0xc000802c80075a3c002828b000e002c004914b046e4a8c122803130ba08843c782f1001a097c96b828b00024c3400597f122964f5c3cd95b50f4a103c9e0826904d60bec82682bd0f76013c018902324820aac081828509f613f42fe98d9000618f4013846b09b9000e1f98002801b001c145800b0012452c122803130ba08843cb91cd0eda0004986924102065a7c9ea4009ad1e002c003800d2292001c0058009001a003c87381a10022000488981070362450c0ef8d4d2205004600583f32292041c8a1400f800e000a006d68f048a00340038001000a0aac004825f00024c2c13f92d506b6116c9e7400d800a0b5c17982f1000e002c01f97070f1e1e6c3dd879310e2002400680010556185411b800f04be001c001800500020aac30a800d001202dc005803f2e0e1e4439b87970e9e1e3c399852d05160b5c008811f00764edc982812125990046b83878f0f4a0004008930925a6103c1ad93bf279a0fcc01240118a5a1b34083826d07224b3c2c386e2801f14b400092931fbe4be482695b502060af412f92c329425a9413585e106f60de410e87eb1126458c33c8aed30b6046c5c7400d800e06ac0028001048a48fc786920d0012002c01f97070f2a1f743c787bb0f361e941788237001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35758 : (runProg 6 (evenMask 217) (s35758,get4 s35758 0) p35758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h74 h82 h84 h86 h88 h94 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z6535,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z4520 u38 38) u96 96),(R (R Z7071 u74 74) u94 94),(R u15 Z764 15)⟩,⟨Z1969,Z5123,(R Z7800 u40 40),Z1969⟩,⟨Z2935,Z5781,Z2935,Z2935⟩⟩,⟨⟨(R Z165 u20 20),Z3831,(R Z6643 u40 40),(R Z165 u20 20)⟩,⟨Z1254,(R (R Z4740 u72 72) u96 96),Z7298,Z1254⟩,⟨(R u108 Z2274 108),(R (R Z5443 u87 87) u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,Z5984,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z411 1),(R Z4064 u87 87),(R Z6782 u94 94),(R u1 Z411 1)⟩,⟨Z1457,(R (R Z4875 u38 38) u72 72),(R Z7586 u94 94),Z1457⟩,⟨(R u113 Z2525 113),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6120 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4350 u87 87),Z6882,(R u15 Z634 15)⟩,⟨Z1788,(R Z5002 u96 96),(R Z7696 u94 94),Z1788⟩,⟨(R u84 Z2688 84),(R Z5653 u96 96),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3456,(R Z6334 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,Z6560,(R u65 Z28 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4560,(R Z7116 u74 74),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2015,(R Z5147 u96 96),(R (R Z7828 u40 40) u110 110),Z2015⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z5809 u38 38),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,Z6668,(R u1 Z213 1)⟩,⟨Z1287,(R Z4764 u72 72),Z7356,Z1287⟩,⟨Z2300,(R (R Z5463 u87 87) u96 96),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6016 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4106,Z6820,(R (R Z483 u26 26) u42 42)⟩,⟨Z1504,Z4909,Z7631,Z1504⟩,⟨(R u49 Z2542 49),(R (R Z5557 u26 26) u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R (R Z6142 u40 40) u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z680,(R Z4383 u26 26),(R Z6971 u94 94),Z680⟩,⟨Z1834,(R Z5025 u38 38),(R Z7721 u94 94),Z1834⟩,⟨(R u113 Z2745 113),Z5707,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3505,Z6428,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z6586 u110 110),(R u65 Z62 65)⟩,⟨(R u84 Z1006 84),Z4628,(R Z7135 u74 74),(R u84 Z1006 84)⟩,⟨Z2083,Z5168,Z2083,Z2083⟩,⟨Z3013,Z5856,Z3013,Z3013⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3939 u38 38),Z6706,(R (R Z271 u22 22) u38 38)⟩,⟨Z1361,(R (R Z4816 u26 26) u72 72),Z7431,Z1361⟩,⟨Z2364,(R Z5487 u87 87),Z2364,Z2364⟩,⟨Z3190,Z6052,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z550 79),(R Z4148 u96 96),Z6839,(R u79 Z550 79)⟩,⟨Z1629,(R Z4960 u87 87),Z7650,Z1629⟩,⟨(R Z2593 u82 82),(R (R Z5585 u26 26) u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,(R Z6166 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4419 u26 26),(R Z6991 u94 94),(R (R Z721 u94 94) u110 110)⟩,⟨(R u108 Z1859 108),Z5052,Z7746,(R u108 Z1859 108)⟩,⟨(R u86 Z2798 86),(R (R Z5729 u96 96) u120 120),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3560,Z6460,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R Z6614 u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4708,(R (R (R Z7154 u40 40) u74 74) u110 110),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R (R Z5420 u26 26) u87 87) u96 96),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u127 Z3061 127),Z5919,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4012 u72 72),(R Z6735 u74 74),(R u15 Z317 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4849 u72 72) u96 96),Z7460,(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5518 u26 26) u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6080,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z600 108),Z4188,Z6860,(R u108 Z600 108)⟩,⟨(R Z1736 u42 42),(R Z4977 u26 26),(R Z7672 u40 40),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),(R Z5614 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6271,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),Z4476,(R Z7021 u40 40),(R u79 Z746 79)⟩,⟨Z1906,(R Z5101 u87 87),Z7773,Z1906⟩,⟨Z2870,(R Z5755 u38 38),Z2870,Z2870⟩,⟨Z3614,(R Z6494 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z6540,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4534 u96 96),(R Z7095 u74 74),(R u15 Z768 15)⟩,⟨(R Z1975 u110 110),(R Z5129 u38 38),Z7806,(R Z1975 u110 110)⟩,⟨(R u113 Z2947 113),Z5785,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3842,(R Z6648 u40 40),(R u84 Z183 84)⟩,⟨Z1264,(R Z4747 u72 72),Z7333,Z1264⟩,⟨(R u108 Z2278 108),(R Z5450 u87 87),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3111 108),Z5994,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4074,(R Z6789 u110 110),(R u1 Z423 1)⟩,⟨Z1467,(R Z4892 u72 72),(R Z7593 u110 110),Z1467⟩,⟨(R u113 Z2529 113),(R Z5543 u26 26),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R (R Z6127 u74 74) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4358 u87 87) u120 120),(R Z6891 u74 74),(R u79 Z647 79)⟩,⟨Z1808,(R Z5007 u96 96),(R Z7702 u94 94),Z1808⟩,⟨(R u49 Z2705 49),(R (R Z5660 u96 96) u120 120),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3464,Z6342,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z6564,(R u65 Z34 65)⟩,⟨Z936,Z4576,(R (R Z7120 u74 74) u94 94),Z936⟩,⟨Z2028,Z5153,(R Z7832 u40 40),Z2028⟩,⟨(R u106 Z2997 106),(R Z5813 u38 38),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R Z6690 u110 110),(R u65 Z227 65)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z4799 u26 26) u72 72) u87 87),Z7364,(R (R Z1338 u74 74) u82 82)⟩,⟨Z2314,(R Z5468 u87 87),Z2314,Z2314⟩,⟨(R u127 Z3154 127),Z6022,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4114,Z6826,(R u15 Z513 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z4916,(R (R Z7636 u40 40) u94 94),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),(R Z5564 u26 26),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6147 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z684,(R Z4400 u26 26),Z6976,Z684⟩,⟨(R u108 Z1846 108),Z5030,(R (R Z7729 u94 94) u110 110),(R u108 Z1846 108)⟩,⟨Z2764,(R Z5712 u96 96),Z2764,Z2764⟩,⟨Z3521,Z6440,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z6591,Z88⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4648,(R Z7139 u74 74),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2105 u42 42),Z5178,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),Z5864,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z282,(R Z3976 u72 72),Z6711,Z282⟩,⟨Z1381,(R (R (R Z4823 u26 26) u72 72) u120 120),(R Z7441 u94 94),Z1381⟩,⟨(R Z2372 u38 38),(R Z5499 u87 87),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,Z6062,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4156 u38 38),(R Z6844 u110 110),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4964 u87 87),Z7657,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z5592,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z6242,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),(R Z6997 u110 110),(R u15 Z727 15)⟩,⟨Z1863,Z5056,(R Z7752 u40 40),Z1863⟩,⟨(R u63 Z2808 63),(R (R Z5740 u96 96) u120 120),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R Z6468 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z6622,(R u65 Z129 65)⟩,⟨Z1141,Z4716,(R (R Z7159 u74 74) u110 110),Z1141⟩,⟨Z2205,(R (R Z5425 u26 26) u87 87),Z2205,Z2205⟩,⟨Z3071,Z5942,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4028 u72 72),(R Z6739 u74 74),(R u79 Z341 79)⟩,⟨Z1423,(R (R Z4855 u72 72) u96 96),(R Z7473 u40 40),Z1423⟩,⟨(R u108 Z2497 108),(R (R Z5523 u26 26) u38 38),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3234 63),(R Z6088 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4320 u87 87),(R (R Z6865 u40 40) u110 110),(R u108 Z610 108)⟩,⟨(R u106 Z1753 106),(R Z4982 u38 38),(R Z7683 u110 110),(R u106 Z1753 106)⟩,⟨Z2653,(R Z5620 u38 38),Z2653,Z2653⟩,⟨Z3413,Z6284,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),Z4496,Z7026,(R u79 Z750 79)⟩,⟨Z1920,(R (R Z5106 u26 26) u38 38),(R Z7780 u40 40),Z1920⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5759 u38 38),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3618,(R Z6503 u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z6546,(R u65 Z20 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4542 u96 96) u120 120),(R (R Z7107 u74 74) u94 94),(R (R Z810 u72 72) u96 96)⟩,⟨Z1990,(R Z5138 u96 96),(R Z7814 u110 110),Z1990⟩,⟨(R u113 Z2956 113),(R Z5790 u38 38),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z6658 u110 110),(R u1 Z195 1)⟩,⟨Z1271,(R (R Z4753 u72 72) u87 87),(R Z7339 u110 110),Z1271⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5454 u87 87) u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3119,(R Z6002 u40 40),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u96 96),(R Z6807 u94 94),(R u65 Z447 65)⟩,⟨Z1491,(R Z4899 u72 72),(R Z7598 u40 40),Z1491⟩,⟨(R u113 Z2533 113),(R (R Z5548 u26 26) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R Z6131 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4366 u87 87),(R (R Z6897 u74 74) u110 110),(R u79 Z658 79)⟩,⟨Z1813,(R Z5011 u96 96),(R Z7709 u94 94),Z1813⟩,⟨(R u113 Z2727 113),Z5671,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z6407 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3719,Z6570,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z952 84),Z4584,(R (R Z7125 u74 74) u94 94),(R u84 Z952 84)⟩,⟨Z2061,(R Z5157 u38 38),Z7840,Z2061⟩,⟨Z3004,Z5824,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R Z6695 u110 110),(R u65 Z238 65)⟩,⟨Z1343,(R (R (R Z4804 u38 38) u72 72) u87 87),Z7386,Z1343⟩,⟨(R Z2342 u110 110),(R Z5472 u87 87),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3165 127),Z6028,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4132 u87 87),(R Z6830 u94 94),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4920,(R Z7641 u94 94),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5577 u26 26),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3317,(R (R Z6156 u74 74) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z690,(R Z4408 u26 26),Z6981,Z690⟩,⟨Z1850,Z5042,Z7733,Z1850⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5716 u96 96),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3538,Z6446,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z6598,(R u1 Z92 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4682 u120 120),(R Z7144 u74 74),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2113 106),Z5185,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3035 63),(R Z5870 u120 120),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z3994 u26 26) u72 72),Z6721,(R u86 Z292 86)⟩,⟨Z1390,(R Z4828 u72 72),(R Z7446 u40 40),Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5505 u87 87),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6067,Z3200,Z3200⟩⟩,⟨⟨Z573,Z4170,(R Z6849 u40 40),Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4968 u26 26) u96 96),(R Z7663 u110 110),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5602 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R Z6251 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),Z4452,(R Z7002 u40 40),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),(R (R Z5091 u87 87) u96 96),Z7757,(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),(R Z5746 u96 96),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3585,(R Z6478 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z146,Z3813,(R Z6630 u40 40),Z146⟩,⟨(R Z1150 u24 24),(R Z4726 u120 120),(R (R Z7167 u74 74) u110 110),(R Z1150 u24 24)⟩,⟨(R u108 Z2223 108),(R (R Z5429 u26 26) u87 87),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R Z5958 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z364,(R (R Z4038 u72 72) u120 120),(R (R Z6744 u74 74) u110 110),Z364⟩,⟨(R u84 Z1434 84),(R Z4864 u72 72),(R Z7567 u94 94),(R u84 Z1434 84)⟩,⟨(R u49 Z2509 49),(R Z5530 u26 26),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),Z6094,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4328 u87 87) u96 96),(R Z6870 u110 110),(R u15 Z619 15)⟩,⟨Z1761,Z4987,Z7687,Z1761⟩,⟨Z2664,(R Z5640 u120 120),Z2664,Z2664⟩,⟨Z3432,Z6292,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),(R Z4504 u120 120),Z7034,(R u79 Z754 79)⟩,⟨Z1953,(R Z5111 u26 26),Z7785,Z1953⟩,⟨(R u49 Z2917 49),Z5764,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3633,(R Z6512 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z6555 u110 110),(R u65 Z24 65)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4548 u96 96),(R (R Z7111 u40 40) u74 74),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2006,(R Z5143 u96 96),(R Z7820 u40 40),Z2006⟩,⟨(R Z2986 u42 42),(R Z5803 u38 38),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,Z6663,(R u1 Z206 1)⟩,⟨Z1282,(R Z4758 u72 72),(R (R Z7346 u40 40) u94 94),Z1282⟩,⟨(R u108 Z2286 108),(R (R Z5459 u87 87) u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3127 63),Z6008,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4092,Z6815,(R Z455 u74 74)⟩,⟨(R Z1496 u94 94),(R Z4903 u72 72),(R Z7615 u40 40),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z5553 u26 26) u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R Z6136 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,(R Z4376 u26 26),Z6920,Z671⟩,⟨Z1818,Z5019,(R (R Z7715 u40 40) u94 94),Z1818⟩,⟨(R u113 Z2738 113),(R Z5679 u38 38),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z6416,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z6576 u40 40),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4604 u38 38),(R Z7129 u74 74),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5162 u38 38) u120 120),(R Z7850 u110 110),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u106 Z3008 106),Z5834,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z249,Z3886,(R Z6700 u110 110),Z249⟩,⟨Z1351,(R (R Z4812 u72 72) u87 87),Z7422,Z1351⟩,⟨Z2347,(R (R Z5479 u38 38) u87 87),Z2347,Z2347⟩,⟨Z3182,Z6040,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z539 79),Z4138,(R (R Z6835 u94 94) u110 110),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4955 u87 87) u96 96),(R Z7645 u40 40),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z5581 u26 26) u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R Z6162 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4414 u26 26),(R Z6986 u94 94),Z695⟩,⟨(R u108 Z1855 108),Z5046,Z7739,(R u108 Z1855 108)⟩,⟨(R u86 Z2788 86),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z6454,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z113,Z3763,(R Z6604 u40 40),Z113⟩,⟨(R u86 Z1058 86),Z4696,(R Z7149 u74 74),(R u86 Z1058 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5190 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3049 127),Z5895,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4002 u72 72),(R Z6727 u110 110),(R u15 Z308 15)⟩,⟨Z1400,(R Z4836 u72 72),Z7452,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5510 u26 26) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u110 110),(R Z6075 u40 40),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4178 u120 120),Z6855,(R Z587 u44 44)⟩,⟨Z1712,(R Z4973 u26 26),(R Z7667 u40 40),Z1712⟩,⟨(R u113 Z2632 113),(R Z5606 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z6260,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),Z4464,Z7015,(R u79 Z742 79)⟩,⟨Z1897,(R Z5097 u87 87),Z7767,Z1897⟩,⟨(R u127 Z2846 127),(R (R Z5750 u96 96) u120 120),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3598,Z6488,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z156,Z3826,(R (R Z6638 u40 40) u110 110),Z156⟩,⟨Z1155,(R (R Z4736 u72 72) u87 87),(R Z7171 u74 74),Z1155⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5439 u87 87),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3094 u44 44),Z5970,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4046 u72 72),Z6769,(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,(R (R Z4870 u38 38) u72 72),(R Z7578 u94 94),Z1447⟩,⟨(R u49 Z2515 49),(R (R Z5534 u26 26) u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6106 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4338 u87 87),(R Z6878 u110 110),(R u15 Z630 15)⟩,⟨Z1783,(R Z4991 u96 96),(R Z7691 u94 94),Z1783⟩,⟨(R Z2672 u20 20),Z5648,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3439,Z6312,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z760 15),(R Z4515 u96 96),(R (R Z7057 u74 74) u94 94),(R u15 Z760 15)⟩,⟨Z1960,(R Z5116 u96 96),Z7794,Z1960⟩,⟨(R u49 Z2927 49),Z5777,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3641,(R Z6522 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z6536,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4524 u96 96),(R Z7072 u74 74),(R u15 Z765 15)⟩,⟨(R Z1971 u110 110),(R Z5124 u120 120),(R Z7802 u40 40),(R Z1971 u110 110)⟩,⟨(R u113 Z2940 113),Z5782,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3832,(R Z6644 u40 40),(R u84 Z175 84)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z4742 u38 38) u72 72),(R Z7321 u94 94),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2275 108),(R Z5444 u87 87),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3100 108),Z5990,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4066 u26 26),Z6783,(R u1 Z414 1)⟩,⟨Z1464,(R Z4881 u72 72),(R Z7587 u94 94),Z1464⟩,⟨(R u113 Z2526 113),(R (R Z5540 u26 26) u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z6122 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z643,(R Z4354 u87 87),Z6883,Z643⟩,⟨Z1789,(R (R Z5003 u38 38) u96 96),(R Z7697 u94 94),Z1789⟩,⟨(R u84 Z2693 84),(R (R Z5654 u38 38) u96 96),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3458,(R Z6335 u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z6561,(R u65 Z29 65)⟩,⟨Z917,Z4568,(R Z7117 u74 74),Z917⟩,⟨Z2024,(R Z5148 u38 38),(R (R Z7829 u40 40) u110 110),Z2024⟩,⟨Z2992,(R Z5810 u38 38),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),Z3874,Z6670,(R u65 Z221 65)⟩,⟨Z1318,(R (R Z4765 u72 72) u120 120),Z7360,Z1318⟩,⟨Z2303,(R (R Z5464 u38 38) u87 87),Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z6018,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4108,Z6821,(R (R Z484 u26 26) u42 42)⟩,⟨Z1510,(R Z4910 u96 96),Z7632,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z5558 u26 26) u38 38),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R (R Z6143 u40 40) u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z681,(R Z4384 u26 26),Z6972,Z681⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5026 u38 38) u120 120),(R Z7722 u94 94),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2750,(R (R Z5708 u38 38) u96 96),Z2750,Z2750⟩,⟨Z3506,(R Z6434 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R Z6587 u110 110),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4636,(R Z7136 u74 74),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2095,(R Z5169 u120 120),Z2095,Z2095⟩,⟨Z3018,Z5858,Z3018,Z3018⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3963 u120 120),Z6707,(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R (R (R Z4817 u26 26) u38 38) u72 72),(R Z7434 u94 94),Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5495 u87 87),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3191,Z6054,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z551 79),Z4152,Z6840,(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R Z4961 u87 87),Z7651,(R Z1630 u24 24)⟩,⟨Z2594,(R Z5586 u26 26),Z2594,Z2594⟩,⟨Z3327,(R Z6167 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),Z4422,Z6992,(R (R (R Z722 u74 74) u94 94) u110 110)⟩,⟨Z1860,Z5053,(R Z7748 u40 40),Z1860⟩,⟨(R u86 Z2799 86),(R Z5730 u96 96),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3572,Z6462,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z6615 u110 110),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z4710 u120 120),(R (R Z7155 u40 40) u74 74),(R u86 Z1112 86)⟩,⟨Z2189,(R (R Z5421 u26 26) u87 87),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z5923,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4014 u38 38) u72 72),(R Z6736 u74 74),(R u15 Z318 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z7461 u40 40),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2477 u44 44),(R Z5519 u26 26),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6085 u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4314 u26 26) u87 87),Z6861,(R u108 Z601 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4978 u26 26),(R Z7674 u110 110),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2645,Z5615,Z2645,Z2645⟩,⟨Z3397,Z6272,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z4478 u38 38),(R Z7023 u110 110),(R u79 Z747 79)⟩,⟨Z1911,(R Z5103 u26 26),(R Z7776 u40 40),Z1911⟩,⟨(R Z2880 u40 40),(R Z5756 u38 38),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3615,(R Z6495 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z6542 u40 40),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z4536 u96 96),(R (R Z7096 u74 74) u94 94),(R u79 Z785 79)⟩,⟨(R Z1976 u110 110),Z5134,Z7807,(R Z1976 u110 110)⟩,⟨(R u113 Z2952 113),(R Z5786 u120 120),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3847,(R Z6650 u40 40),(R u84 Z187 84)⟩,⟨Z1265,(R (R Z4748 u72 72) u120 120),Z7335,Z1265⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5451 u87 87) u120 120),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3113 108),Z5996,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4076,Z6790,(R u1 Z424 1)⟩,⟨Z1470,(R Z4893 u72 72),Z7594,Z1470⟩,⟨(R u113 Z2530 113),(R Z5545 u26 26),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R (R Z6128 u74 74) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4360 u87 87) u120 120),(R Z6893 u74 74),(R u79 Z648 79)⟩,⟨Z1809,(R Z5008 u96 96),(R Z7703 u94 94),Z1809⟩,⟨(R u49 Z2706 49),(R Z5661 u96 96),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6346,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z6566,Z35⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4578 u120 120),(R (R (R Z7121 u40 40) u74 74) u94 94),(R (R Z940 u17 17) u20 20)⟩,⟨Z2029,(R Z5154 u120 120),(R Z7837 u110 110),Z2029⟩,⟨Z2998,(R (R Z5814 u38 38) u120 120),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z6691 u110 110),(R u65 Z232 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z4801 u72 72) u87 87),Z7369,(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2318,(R Z5469 u87 87),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6024,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4116,Z6827,(R u15 Z517 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z4917,(R Z7637 u94 94),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),(R Z5565 u26 26),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6148 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z686,(R Z4404 u26 26),(R Z6978 u110 110),Z686⟩,⟨Z1847,(R Z5033 u120 120),(R Z7730 u94 94),Z1847⟩,⟨(R Z2774 u38 38),(R Z5713 u96 96),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,Z6442,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,Z6592,(R u1 Z89 1)⟩,⟨Z1023,Z4676,(R (R Z7141 u74 74) u110 110),Z1023⟩,⟨(R Z2107 u42 42),Z5179,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R Z5867 u120 120),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z3978 u72 72),(R Z6713 u74 74),(R u86 Z283 86)⟩,⟨Z1382,(R (R Z4824 u26 26) u72 72),(R Z7443 u94 94),Z1382⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5501 u87 87),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3196,Z6063,Z3196,Z3196⟩⟩,⟨⟨Z562,Z4158,Z6846,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4965 u87 87),Z7658,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z5598 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6244,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4432,Z6998,(R u15 Z728 15)⟩,⟨(R u108 Z1864 108),(R (R Z5088 u26 26) u87 87),(R Z7753 u40 40),(R u108 Z1864 108)⟩,⟨(R u63 Z2811 63),(R Z5741 u96 96),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,Z6470,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z6626,(R u65 Z130 65)⟩,⟨Z1142,Z4720,(R Z7160 u74 74),Z1142⟩,⟨(R Z2212 u44 44),(R (R Z5426 u26 26) u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,Z5954,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),(R Z4032 u72 72),(R Z6740 u74 74),(R u79 Z344 79)⟩,⟨Z1424,(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7475 u110 110),Z1424⟩,⟨(R u108 Z2498 108),(R Z5526 u26 26),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3237 63),Z6090,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4322 u87 87),(R Z6866 u40 40),(R u108 Z611 108)⟩,⟨(R u106 Z1755 106),Z4983,(R Z7684 u110 110),(R u106 Z1755 106)⟩,⟨Z2655,(R Z5623 u38 38),Z2655,Z2655⟩,⟨Z3417,Z6288,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),Z4498,(R Z7031 u110 110),(R u79 Z751 79)⟩,⟨Z1922,(R Z5107 u26 26),(R Z7781 u40 40),Z1922⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5760 u38 38),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3619,(R (R Z6506 u40 40) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z6547,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4543 u96 96) u120 120),(R Z7108 u74 74),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z5139 u38 38) u96 96),Z7816,(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z5791 u38 38),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R Z6659 u110 110),(R u1 Z199 1)⟩,⟨Z1273,(R (R Z4754 u26 26) u72 72),(R Z7343 u94 94),Z1273⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3124,(R Z6004 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4084,Z6808,(R u65 Z449 65)⟩,⟨Z1492,(R Z4900 u72 72),Z7602,Z1492⟩,⟨(R u113 Z2534 113),(R Z5549 u26 26),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z6132 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R Z4368 u87 87),(R Z6898 u74 74),(R u79 Z659 79)⟩,⟨Z1814,(R Z5012 u38 38),(R Z7711 u94 94),Z1814⟩,⟨(R u113 Z2731 113),(R Z5676 u38 38),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z6410,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,Z6571,(R u1 Z39 1)⟩,⟨(R u84 Z953 84),Z4587,(R (R Z7126 u74 74) u94 94),(R u84 Z953 84)⟩,⟨Z2067,(R Z5159 u38 38),Z7841,Z2067⟩,⟨(R u106 Z3005 106),Z5828,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R Z6697 u110 110),(R u65 Z239 65)⟩,⟨Z1344,(R (R Z4807 u72 72) u87 87),(R Z7393 u110 110),Z1344⟩,⟨(R Z2343 u110 110),(R (R Z5475 u38 38) u87 87),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6030 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4134 u26 26),(R Z6831 u94 94),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4952 u26 26) u87 87),(R Z7642 u94 94),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z5578 u26 26) u120 120),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3318,(R Z6158 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z4410 u26 26) u120 120),(R Z6982 u94 94),Z691⟩,⟨Z1851,Z5043,(R Z7734 u40 40),Z1851⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z5719 u38 38) u96 96),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3539,Z6447,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,Z6599,(R u1 Z100 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4684 u120 120),(R (R Z7145 u40 40) u74 74),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),(R Z5187 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),Z5871,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z3996 u26 26) u72 72),Z6722,(R u86 Z293 86)⟩,⟨Z1392,(R Z4830 u72 72),(R Z7449 u110 110),Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5506 u87 87) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6070,Z3201,Z3201⟩⟩,⟨⟨Z576,Z4172,Z6850,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4969 u26 26),Z7664,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5603 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z6254,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),Z4456,Z7006,(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R Z5092 u87 87),(R Z7763 u110 110),(R Z1893 u38 38)⟩,⟨(R u63 Z2821 63),(R (R Z5747 u96 96) u120 120),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3589,Z6482,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z148,Z3814,(R Z6631 u40 40),Z148⟩,⟨(R Z1151 u24 24),(R Z4728 u120 120),(R (R Z7168 u74 74) u110 110),(R Z1151 u24 24)⟩,⟨(R u108 Z2224 108),(R (R Z5430 u26 26) u87 87),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3089,(R Z5959 u74 74),Z3089,Z3089⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4040 u72 72) u120 120),(R Z6745 u74 74),(R Z375 u40 40)⟩,⟨(R u84 Z1435 84),(R (R Z4865 u72 72) u120 120),Z7568,(R u84 Z1435 84)⟩,⟨(R u49 Z2510 49),(R Z5531 u26 26),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),Z6098,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4332 u87 87),Z6871,(R u15 Z620 15)⟩,⟨Z1765,(R Z4988 u120 120),(R Z7688 u94 94),Z1765⟩,⟨(R Z2669 u20 20),Z5643,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3434,(R Z6307 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),Z4506,Z7035,(R u79 Z757 79)⟩,⟨Z1954,(R (R Z5112 u26 26) u120 120),(R Z7791 u110 110),Z1954⟩,⟨(R u49 Z2920 49),Z5766,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3635,(R (R Z6517 u94 94) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z6556 u110 110),(R u65 Z25 65)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4550 u96 96),(R Z7112 u74 74),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2007,(R Z5144 u96 96),(R Z7821 u40 40),Z2007⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z5805 u38 38),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,Z6664,(R u1 Z207 1)⟩,⟨Z1283,(R (R Z4759 u38 38) u72 72),(R (R Z7349 u94 94) u110 110),Z1283⟩,⟨(R u108 Z2287 108),(R (R Z5460 u87 87) u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),(R Z6013 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4098,Z6817,(R Z480 u26 26)⟩,⟨(R Z1497 u94 94),(R Z4906 u87 87),(R Z7617 u40 40),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z5554 u26 26) u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R Z6138 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,(R (R Z4378 u26 26) u96 96),(R Z6921 u94 94),Z676⟩,⟨Z1821,Z5020,(R (R Z7716 u40 40) u94 94),Z1821⟩,⟨(R u113 Z2739 113),Z5704,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z6418,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3735,Z6578,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4606 u38 38),(R (R Z7130 u40 40) u74 74),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5163 u38 38),(R Z7851 u110 110),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3009,(R Z5835 u120 120),Z3009,Z3009⟩⟩,⟨⟨Z258,(R Z3895 u72 72),Z6702,Z258⟩,⟨Z1355,(R (R Z4813 u26 26) u72 72),(R Z7423 u94 94),Z1355⟩,⟨Z2351,(R Z5482 u87 87),Z2351,Z2351⟩,⟨Z3185,Z6042,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z543 79),Z4140,(R Z6836 u94 94),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4956 u87 87),Z7646,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5582 u26 26),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R Z6163 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4415 u26 26),(R (R Z6988 u94 94) u110 110),(R (R Z718 u74 74) u94 94)⟩,⟨Z1856,Z5047,Z7740,Z1856⟩,⟨(R u86 Z2789 86),(R (R Z5723 u38 38) u96 96),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3553,Z6455,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z6605,(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),(R Z4698 u120 120),(R Z7150 u74 74),(R u86 Z1059 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5191 u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3051 127),Z5903,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4004 u72 72),Z6728,(R u15 Z309 15)⟩,⟨Z1401,(R (R Z4838 u72 72) u96 96),(R Z7454 u40 40),Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5511 u26 26),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),(R Z6076 u40 40),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4180 u120 120),(R Z6856 u40 40),(R Z588 u44 44)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4974 u26 26),(R (R Z7669 u40 40) u110 110),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),(R Z5607 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3382,Z6264,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R Z7016 u40 40),(R u79 Z743 79)⟩,⟨Z1899,(R Z5098 u87 87),Z7768,Z1899⟩,⟨(R u127 Z2849 127),(R (R Z5751 u96 96) u120 120),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3601,Z6490,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R (R Z6639 u40 40) u110 110),Z159⟩,⟨Z1235,(R (R Z4737 u26 26) u72 72),(R Z7172 u74 74),Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5440 u87 87) u120 120),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3095 u44 44),Z5972,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4048 u72 72),Z6773,(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,(R (R Z4871 u38 38) u72 72),(R Z7580 u94 94),Z1452⟩,⟨(R u49 Z2518 49),(R (R Z5536 u26 26) u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6107 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4340 u87 87),(R Z6879 u110 110),(R u15 Z631 15)⟩,⟨Z1785,(R Z4993 u38 38),(R (R Z7693 u94 94) u110 110),Z1785⟩,⟨(R Z2673 u20 20),(R Z5650 u120 120),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3445,Z6318,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z761 15),(R Z4516 u96 96),(R Z7058 u74 74),(R u15 Z761 15)⟩,⟨Z1962,Z5117,Z7795,Z1962⟩,⟨(R u49 Z2929 49),Z5778,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3642,(R Z6524 u94 94),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z6538,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4530 u96 96),(R Z7079 u74 74),(R u15 Z766 15)⟩,⟨(R Z1972 u110 110),Z5125,(R Z7804 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2943 113),(R Z5783 u120 120),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3837,(R Z6646 u40 40),(R u84 Z177 84)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4743 u72 72),Z7331,(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2276 108),(R (R Z5445 u38 38) u87 87),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3108,Z5991,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),(R Z4068 u26 26),Z6784,(R u1 Z415 1)⟩,⟨Z1465,(R Z4882 u72 72),Z7588,Z1465⟩,⟨(R u113 Z2527 113),(R (R Z5541 u26 26) u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R Z6124 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4355 u87 87),(R Z6889 u74 74),(R u79 Z645 79)⟩,⟨Z1791,(R Z5004 u96 96),(R (R Z7698 u40 40) u94 94),Z1791⟩,⟨(R Z2694 u120 120),(R Z5655 u96 96),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3460,Z6338,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z6562,(R u65 Z30 65)⟩,⟨Z934,Z4572,(R (R Z7118 u74 74) u94 94),Z934⟩,⟨Z2025,Z5149,(R Z7830 u40 40),Z2025⟩,⟨(R u106 Z2994 106),(R (R Z5811 u38 38) u120 120),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,Z6671,(R u65 Z225 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4766 u72 72),Z7361,(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2304,(R Z5465 u87 87),Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z6019,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4110 u120 120),(R Z6822 u40 40),(R (R Z485 u26 26) u42 42)⟩,⟨Z1516,Z4911,(R Z7633 u94 94),Z1516⟩,⟨(R u49 Z2544 49),(R Z5561 u26 26),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R (R Z6144 u40 40) u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,(R Z4392 u26 26),Z6973,Z682⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5027 u38 38),(R (R Z7727 u94 94) u110 110),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2753,(R Z5709 u96 96),Z2753,Z2753⟩,⟨Z3517,(R Z6436 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R Z6588 u110 110),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4640 u120 120),(R Z7137 u74 74),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2099,Z5170,Z2099,Z2099⟩,⟨(R u63 Z3019 63),(R Z5860 u120 120),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3974 u72 72),Z6708,(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R (R Z4821 u26 26) u72 72),(R Z7436 u94 94),Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5496 u87 87) u120 120),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3193,Z6056,Z3193,Z3193⟩⟩,⟨⟨(R u79 Z555 79),(R Z4154 u38 38),(R Z6841 u40 40),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R Z4962 u87 87),(R Z7653 u40 40),(R Z1631 u24 24)⟩,⟨(R u49 Z2595 49),(R Z5587 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,(R Z6168 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),Z4424,Z6993,(R (R (R Z723 u74 74) u94 94) u110 110)⟩,⟨(R u108 Z1861 108),(R Z5054 u120 120),(R (R Z7750 u40 40) u110 110),(R u108 Z1861 108)⟩,⟨(R Z2800 u120 120),(R Z5731 u96 96),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3575,Z6464,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z6618,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4712 u120 120),(R (R Z7156 u40 40) u74 74),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2203,(R (R (R Z5422 u26 26) u38 38) u87 87),Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z5927 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4020 u72 72),(R (R Z6737 u74 74) u94 94),(R u15 Z320 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4851 u72 72) u96 96),(R (R Z7470 u40 40) u110 110),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2478 u40 40),(R (R Z5521 u26 26) u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3232 63),(R Z6086 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z608,(R (R Z4316 u26 26) u87 87),Z6862,Z608⟩,⟨(R u106 Z1749 106),(R Z4980 u96 96),Z7676,(R u106 Z1749 106)⟩,⟨Z2647,Z5616,Z2647,Z2647⟩,⟨Z3399,(R Z6278 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),Z4482,Z7024,(R u79 Z748 79)⟩,⟨Z1918,(R (R Z5104 u26 26) u96 96),(R (R Z7778 u40 40) u110 110),Z1918⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5757 u38 38),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3616,(R Z6496 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3663,(R Z6543 u40 40),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R Z4538 u96 96),(R Z7097 u74 74),(R u79 Z788 79)⟩,⟨Z1977,(R Z5135 u120 120),(R Z7812 u110 110),Z1977⟩,⟨(R u113 Z2953 113),(R Z5787 u120 120),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3848,(R Z6651 u40 40),(R Z189 u72 72)⟩,⟨Z1267,(R Z4749 u72 72),(R Z7336 u40 40),Z1267⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5452 u87 87),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3114 108),Z5998,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u96 96),Z6791,(R u1 Z426 1)⟩,⟨Z1471,(R Z4894 u72 72),Z7595,Z1471⟩,⟨(R u113 Z2531 113),(R Z5546 u26 26),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z6129 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4362 u87 87),(R (R Z6894 u40 40) u74 74),(R u79 Z656 79)⟩,⟨Z1810,(R (R Z5009 u96 96) u120 120),(R (R Z7705 u40 40) u94 94),Z1810⟩,⟨(R u49 Z2707 49),(R Z5663 u38 38),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z6347,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z6567,(R u1 Z36 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4579 u120 120),(R (R Z7122 u74 74) u94 94),(R (R Z941 u17 17) u20 20)⟩,⟨Z2057,Z5155,(R Z7838 u110 110),Z2057⟩,⟨(R u106 Z3001 106),(R (R Z5815 u38 38) u120 120),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R Z6692 u110 110),(R u65 Z233 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z7379 u40 40) u110 110),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2319,(R (R Z5470 u87 87) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6026,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4120,Z6828,(R u15 Z518 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4918 u120 120),(R (R Z7639 u94 94) u110 110),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5574 u26 26) u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3296 127),(R (R Z6154 u74 74) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z688,(R Z4406 u26 26),Z6979,Z688⟩,⟨Z1848,Z5034,(R Z7731 u94 94),Z1848⟩,⟨(R Z2775 u22 22),(R (R Z5714 u96 96) u120 120),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3525,Z6444,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,Z6594,(R u1 Z90 1)⟩,⟨Z1037,Z4678,(R Z7142 u74 74),Z1037⟩,⟨(R Z2108 u42 42),(R Z5180 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3030 63),Z5868,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3980 u72 72),Z6719,(R u86 Z290 86)⟩,⟨Z1388,(R (R Z4825 u26 26) u72 72),Z7444,Z1388⟩,⟨Z2401,(R (R Z5503 u87 87) u120 120),Z2401,Z2401⟩,⟨Z3197,Z6064,Z3197,Z3197⟩⟩,⟨⟨Z565,Z4160,Z6847,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4966 u26 26),Z7659,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z5599 u38 38) u96 96),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3353,Z6248,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R Z4434 u38 38),Z6999,(R u15 Z731 15)⟩,⟨Z1867,(R Z5089 u87 87),(R Z7755 u110 110),Z1867⟩,⟨(R u63 Z2814 63),(R Z5743 u96 96),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3581,Z6471,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z6627,Z139⟩,⟨Z1145,(R Z4722 u120 120),(R Z7161 u74 74),Z1145⟩,⟨(R Z2214 u44 44),(R (R Z5427 u26 26) u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3080,Z5955,Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4034 u72 72),(R (R Z6741 u40 40) u74 74),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1428 84),(R (R Z4857 u72 72) u96 96),(R Z7484 u110 110),(R u84 Z1428 84)⟩,⟨(R u108 Z2499 108),(R Z5528 u26 26),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3238 63),Z6091,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4324 u87 87),(R Z6867 u40 40),(R Z612 u74 74)⟩,⟨(R u106 Z1756 106),Z4985,Z7685,(R u106 Z1756 106)⟩,⟨Z2658,Z5628,Z2658,Z2658⟩,⟨Z3418,Z6290,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4500,(R Z7032 u110 110),(R u79 Z752 79)⟩,⟨Z1923,(R Z5109 u26 26),(R Z7783 u110 110),Z1923⟩,⟨Z2912,Z5762,Z2912,Z2912⟩,⟨Z3620,(R (R Z6507 u40 40) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z6548,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4544 u96 96) u120 120),(R Z7109 u74 74),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5140 u96 96),Z7817,(R Z2002 u40 40)⟩,⟨Z2965,(R Z5795 u38 38),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z6660 u110 110),(R u1 Z200 1)⟩,⟨Z1274,(R Z4756 u72 72),(R Z7344 u94 94),Z1274⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5456 u87 87) u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3125 63),Z6006,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4086 u38 38),Z6809,(R u65 Z450 65)⟩,⟨(R Z1494 u94 94),(R (R Z4901 u72 72) u120 120),Z7604,(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R Z5550 u26 26),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R Z6134 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4370 u26 26),(R Z6899 u74 74),(R u79 Z660 79)⟩,⟨Z1815,Z5013,(R (R Z7712 u40 40) u94 94),Z1815⟩,⟨(R u113 Z2732 113),(R (R Z5677 u38 38) u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,Z6412,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z6574 u40 40),(R u1 Z40 1)⟩,⟨(R Z969 u87 87),Z4588,(R (R Z7127 u74 74) u94 94),(R Z969 u87 87)⟩,⟨(R Z2077 u120 120),(R Z5160 u38 38),Z7842,(R Z2077 u120 120)⟩,⟨Z3006,Z5831,Z3006,Z3006⟩⟩,⟨⟨Z244,Z3884,(R Z6698 u110 110),Z244⟩,⟨Z1349,(R (R Z4809 u72 72) u87 87),(R Z7394 u110 110),Z1349⟩,⟨(R Z2344 u110 110),(R (R Z5476 u38 38) u87 87),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,(R Z6031 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z530 15),(R Z4135 u26 26),(R (R Z6832 u40 40) u94 94),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4953 u87 87),Z7643,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5579 u26 26),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R Z6159 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R Z4411 u26 26) u120 120),(R Z6983 u94 94),Z692⟩,⟨(R u108 Z1852 108),(R Z5044 u120 120),Z7735,(R u108 Z1852 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z5720 u38 38) u96 96),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3540,Z6448,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,Z6600,(R u1 Z101 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4688,(R Z7146 u74 74),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),Z5188,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),(R Z5872 u120 120),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3998 u72 72),(R Z6724 u40 40),(R Z295 u72 72)⟩,⟨Z1393,(R Z4834 u72 72),Z7450,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5507 u87 87) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z6071,Z3208,Z3208⟩⟩,⟨⟨Z579,Z4174,(R Z6852 u110 110),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4970 u26 26) u38 38),Z7665,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z5604 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z6255,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z739 15),(R Z4458 u120 120),Z7010,(R u15 Z739 15)⟩,⟨(R Z1894 u38 38),(R (R Z5093 u38 38) u87 87),(R Z7764 u110 110),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z5748 u96 96),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3591,Z6484,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z150,Z3817,(R Z6632 u40 40),Z150⟩,⟨(R Z1153 u24 24),Z4732,(R (R Z7169 u74 74) u110 110),(R Z1153 u24 24)⟩,⟨Z2241,(R (R Z5432 u87 87) u96 96),Z2241,Z2241⟩,⟨(R Z3092 u44 44),(R Z5960 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4042 u72 72),(R Z6746 u74 74),(R (R Z376 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),(R Z4866 u72 72),(R Z7571 u40 40),(R u84 Z1440 84)⟩,⟨(R u49 Z2511 49),(R (R Z5532 u26 26) u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),Z6099,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4334 u38 38) u87 87),Z6872,(R u15 Z621 15)⟩,⟨Z1770,Z4989,(R Z7689 u94 94),Z1770⟩,⟨(R Z2670 u20 20),Z5645,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3436,Z6310,Z3436,Z3436⟩⟩,⟨⟨Z758,Z4508,Z7036,Z758⟩,⟨Z1956,(R Z5113 u26 26),(R Z7792 u110 110),Z1956⟩,⟨(R u49 Z2921 49),Z5775,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3637,(R (R Z6518 u94 94) u110 110),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z6558,(R u65 Z26 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4552 u96 96),(R (R Z7114 u74 74) u110 110),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2009,(R (R Z5145 u96 96) u120 120),(R Z7822 u40 40),Z2009⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z5806 u38 38),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z211 1),Z3864,Z6666,(R u1 Z211 1)⟩,⟨Z1285,(R Z4762 u72 72),(R Z7351 u94 94),Z1285⟩,⟨(R u108 Z2293 108),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3137 63),(R Z6014 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4100,(R Z6818 u94 94),(R Z481 u42 42)⟩,⟨Z1499,(R Z4907 u26 26),Z7622,Z1499⟩,⟨(R u113 Z2540 113),(R (R Z5555 u26 26) u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),(R Z6139 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z677,(R (R Z4379 u26 26) u96 96),(R Z6960 u94 94),Z677⟩,⟨Z1822,(R Z5023 u38 38),(R (R Z7717 u40 40) u94 94),Z1822⟩,⟨(R u113 Z2743 113),(R Z5705 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,(R Z6422 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z6579,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R Z4610 u38 38) u120 120),(R (R Z7133 u74 74) u110 110),(R u84 Z1004 84)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5164 u38 38),Z7852,(R (R Z2081 u72 72) u120 120)⟩,⟨(R u106 Z3010 106),(R Z5836 u120 120),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z269 u38 38),Z3903,Z6703,(R Z269 u38 38)⟩,⟨Z1356,(R (R Z4814 u26 26) u72 72),Z7424,Z1356⟩,⟨Z2352,(R Z5484 u87 87),Z2352,Z2352⟩,⟨Z3186,Z6043,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R Z6837 u94 94),(R u79 Z544 79)⟩,⟨(R Z1627 u24 24),(R (R Z4957 u38 38) u87 87),(R Z7648 u110 110),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),(R Z5583 u26 26),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z6164 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4416 u26 26),(R Z6989 u94 94),(R (R Z719 u74 74) u110 110)⟩,⟨Z1857,Z5050,(R Z7741 u40 40),Z1857⟩,⟨Z2796,(R (R Z5724 u38 38) u96 96),Z2796,Z2796⟩,⟨Z3555,Z6456,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z6606,(R u65 Z116 65)⟩,⟨(R Z1075 u87 87),(R Z4700 u120 120),(R Z7151 u74 74),(R Z1075 u87 87)⟩,⟨(R u106 Z2170 106),Z5192,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3056 127),Z5915,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4006 u72 72) u96 96),Z6730,(R u15 Z314 15)⟩,⟨Z1404,(R (R Z4840 u38 38) u72 72),Z7455,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5512 u26 26) u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6078,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z590 u44 44),Z4182,Z6857,(R Z590 u44 44)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4975 u26 26),(R Z7670 u40 40),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R Z5608 u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z6268 u40 40),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R Z4470 u96 96),(R (R Z7018 u40 40) u110 110),(R u79 Z744 79)⟩,⟨Z1900,(R (R Z5099 u87 87) u120 120),(R Z7769 u40 40),Z1900⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z5752 u96 96),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3602,Z6492,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R (R Z6640 u40 40) u110 110),(R Z162 u20 20)⟩,⟨Z1247,(R Z4738 u72 72),(R Z7296 u94 94),Z1247⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5441 u87 87),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3096 u44 44),Z5978,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,Z4052,Z6778,Z406⟩,⟨Z1455,(R (R Z4872 u38 38) u72 72),(R (R Z7581 u40 40) u94 94),Z1455⟩,⟨(R u49 Z2521 49),(R (R Z5537 u26 26) u96 96),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3252 127),(R Z6108 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4346 u87 87),(R Z6880 u110 110),(R u15 Z632 15)⟩,⟨Z1786,(R Z4999 u120 120),(R Z7694 u94 94),Z1786⟩,⟨(R u84 Z2682 84),(R Z5651 u120 120),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3452,(R Z6322 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4518 u38 38) u96 96),(R Z7067 u74 74),(R u15 Z762 15)⟩,⟨Z1963,(R Z5118 u38 38),(R Z7797 u40 40),Z1963⟩,⟨(R u49 Z2930 49),Z5779,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3644,(R Z6531 u94 94),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,Z6539,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4532 u96 96),(R Z7081 u74 74),(R u15 Z767 15)⟩,⟨(R Z1974 u110 110),Z5128,Z7805,(R Z1974 u110 110)⟩,⟨(R u113 Z2946 113),Z5784,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3840,(R Z6647 u40 40),(R u84 Z181 84)⟩,⟨Z1262,(R Z4746 u72 72),(R Z7332 u94 94),Z1262⟩,⟨(R u108 Z2277 108),(R Z5446 u87 87),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3109 108),Z5992,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4072,(R Z6786 u40 40),(R u1 Z421 1)⟩,⟨Z1466,(R (R Z4891 u72 72) u120 120),(R Z7590 u40 40),Z1466⟩,⟨(R u113 Z2528 113),(R (R Z5542 u26 26) u38 38),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z6125 u74 74) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4356 u87 87),(R (R Z6890 u74 74) u94 94),(R u79 Z646 79)⟩,⟨Z1797,(R Z5006 u96 96),(R (R Z7701 u94 94) u110 110),Z1797⟩,⟨Z2700,(R Z5659 u96 96),Z2700,Z2700⟩,⟨Z3463,Z6340,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z6563,(R u65 Z32 65)⟩,⟨Z935,Z4574,(R (R Z7119 u74 74) u94 94),Z935⟩,⟨Z2027,Z5152,(R Z7831 u40 40),Z2027⟩,⟨Z2995,(R Z5812 u38 38),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z6672,(R u65 Z226 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4767 u72 72),(R Z7363 u40 40),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2313,(R Z5467 u87 87),Z2313,Z2313⟩,⟨(R u127 Z3153 127),Z6020,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4112 u120 120),(R Z6825 u110 110),Z512⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4912 u38 38),(R Z7634 u94 94),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5563 u26 26) u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3274 63),(R Z6146 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z683,(R Z4398 u26 26),(R Z6975 u40 40),Z683⟩,⟨Z1845,(R Z5028 u38 38),(R (R Z7728 u94 94) u110 110),Z1845⟩,⟨Z2755,(R Z5711 u96 96),Z2755,Z2755⟩,⟨Z3519,Z6438,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3746,Z6590,(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4644,(R (R Z7138 u40 40) u74 74),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2104 u42 42),Z5171,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3023 63),(R Z5863 u120 120),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3975 u72 72),Z6710,(R u86 Z281 86)⟩,⟨Z1371,(R (R Z4822 u26 26) u72 72),(R (R Z7437 u40 40) u94 94),Z1371⟩,⟨(R Z2371 u42 42),(R Z5497 u87 87),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3194,(R Z6059 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R Z4155 u38 38),Z6842,(R u79 Z556 79)⟩,⟨Z1659,(R (R Z4963 u87 87) u120 120),(R Z7656 u110 110),Z1659⟩,⟨(R u49 Z2596 49),(R Z5589 u38 38),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3345,Z6236,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z726 15),(R Z4426 u96 96),(R Z6994 u40 40),(R u15 Z726 15)⟩,⟨(R u108 Z1862 108),(R Z5055 u120 120),(R Z7751 u40 40),(R u108 Z1862 108)⟩,⟨Z2806,(R Z5739 u96 96),Z2806,Z2806⟩,⟨Z3577,(R Z6466 u40 40),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z6620,(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4714,(R (R Z7157 u40 40) u74 74),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2204,(R (R Z5423 u26 26) u87 87),Z2204,Z2204⟩,⟨Z3068,Z5931,Z3068,Z3068⟩⟩,⟨⟨Z323,(R Z4026 u72 72),(R Z6738 u74 74),Z323⟩,⟨(R u84 Z1422 84),(R (R Z4853 u72 72) u96 96),(R Z7471 u40 40),(R u84 Z1422 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5522 u26 26),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z6087 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4318 u87 87),(R Z6863 u40 40),(R u108 Z609 108)⟩,⟨(R u106 Z1752 106),Z4981,(R Z7682 u110 110),(R u106 Z1752 106)⟩,⟨Z2652,(R Z5619 u38 38),Z2652,Z2652⟩,⟨Z3412,(R Z6280 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4494,Z7025,(R u79 Z749 79)⟩,⟨Z1919,(R Z5105 u26 26),(R Z7779 u40 40),Z1919⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z5758 u38 38) u120 120),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3617,(R Z6502 u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z6544 u40 40),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4540 u96 96),(R Z7106 u74 74),(R u79 Z791 79)⟩,⟨Z1989,Z5136,(R Z7813 u110 110),Z1989⟩,⟨(R u113 Z2955 113),Z5788,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,Z3849,(R Z6652 u40 40),Z194⟩,⟨Z1268,(R Z4750 u72 72),Z7337,Z1268⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5453 u87 87),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3116 108),Z6000,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4079 u96 96),Z6792,(R u65 Z446 65)⟩,⟨Z1490,(R Z4897 u72 72),Z7596,Z1490⟩,⟨(R u113 Z2532 113),(R Z5547 u26 26),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z6130 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u87 87),(R Z6895 u74 74),(R u79 Z657 79)⟩,⟨Z1812,(R Z5010 u96 96),(R (R Z7708 u94 94) u110 110),Z1812⟩,⟨(R u49 Z2719 49),(R Z5669 u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z6404,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z6568,(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z4580 u120 120),(R (R (R Z7124 u74 74) u94 94) u110 110),(R u84 Z951 84)⟩,⟨Z2058,Z5156,(R Z7839 u110 110),Z2058⟩,⟨(R u106 Z3003 106),(R Z5816 u38 38),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R Z6694 u110 110),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z4803 u72 72) u87 87),(R Z7380 u40 40),Z1341⟩,⟨Z2341,(R Z5471 u87 87),Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6027,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4130 u87 87),(R Z6829 u94 94),(R u15 Z519 15)⟩,⟨Z1553,Z4919,(R Z7640 u94 94),Z1553⟩,⟨(R u49 Z2549 49),(R Z5576 u26 26),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6155 u74 74) u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z689,(R Z4407 u26 26),Z6980,Z689⟩,⟨(R u108 Z1849 108),Z5035,(R Z7732 u94 94),(R u108 Z1849 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5715 u96 96),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3536,Z6445,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,Z6595,(R u1 Z91 1)⟩,⟨Z1038,Z4680,(R Z7143 u74 74),Z1038⟩,⟨(R u106 Z2110 106),(R Z5184 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),(R Z5869 u120 120),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z291,(R (R Z3992 u72 72) u87 87),(R Z6720 u94 94),Z291⟩,⟨Z1389,(R (R Z4827 u72 72) u96 96),Z7445,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5504 u87 87),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,Z6066,Z3199,Z3199⟩⟩,⟨⟨Z567,Z4168,Z6848,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4967 u26 26),(R Z7660 u40 40),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z5600 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z6250 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4448,Z7000,(R u15 Z732 15)⟩,⟨Z1871,(R Z5090 u87 87),Z7756,Z1871⟩,⟨(R u63 Z2815 63),(R Z5745 u96 96),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3582,Z6472,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z6629 u40 40),Z141⟩,⟨Z1148,(R Z4724 u120 120),(R Z7162 u74 74),Z1148⟩,⟨(R u108 Z2217 108),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,(R Z5957 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z354,(R Z4036 u72 72),(R Z6742 u74 74),Z354⟩,⟨(R u84 Z1429 84),(R (R Z4858 u72 72) u96 96),Z7488,(R u84 Z1429 84)⟩,⟨(R Z2504 u110 110),(R (R Z5529 u26 26) u120 120),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3241 63),Z6092,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R (R Z4326 u87 87) u96 96),(R Z6868 u40 40),Z618⟩,⟨(R u106 Z1758 106),Z4986,Z7686,(R u106 Z1758 106)⟩,⟨Z2659,Z5630,Z2659,Z2659⟩,⟨Z3420,Z6291,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R Z4502 u120 120),(R Z7033 u110 110),(R u79 Z753 79)⟩,⟨Z1951,(R Z5110 u26 26),Z7784,Z1951⟩,⟨(R u49 Z2914 49),Z5763,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3632,(R (R Z6508 u40 40) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z6554 u110 110),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4546 u96 96),(R Z7110 u74 74),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,(R Z5142 u96 96),(R (R Z7819 u40 40) u110 110),Z2004⟩,⟨Z2966,(R Z5802 u38 38),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),Z3861,Z6662,(R u1 Z201 1)⟩,⟨Z1277,(R (R Z4757 u72 72) u96 96),(R Z7345 u94 94),Z1277⟩,⟨(R u108 Z2285 108),(R (R Z5458 u87 87) u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3126 63),Z6007,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4088 u38 38),(R Z6814 u110 110),(R u65 Z452 65)⟩,⟨(R Z1495 u94 94),(R (R Z4902 u72 72) u120 120),Z7611,(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z5551 u26 26) u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z6135 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,(R Z4374 u26 26),(R Z6900 u74 74),Z669⟩,⟨Z1817,(R Z5018 u120 120),(R (R (R Z7714 u40 40) u94 94) u110 110),Z1817⟩,⟨(R u113 Z2733 113),(R Z5678 u38 38),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,Z6414,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3724,(R Z6575 u40 40),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4600 u38 38),(R Z7128 u74 74),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2078 u72 72),(R Z5161 u38 38),(R Z7849 u110 110),(R Z2078 u72 72)⟩,⟨(R u106 Z3007 106),Z5833,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z247,Z3885,(R Z6699 u110 110),Z247⟩,⟨Z1350,(R (R Z4811 u72 72) u87 87),(R Z7412 u94 94),Z1350⟩,⟨(R Z2345 u110 110),(R (R Z5477 u38 38) u87 87),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,(R Z6032 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4136 u26 26),(R Z6833 u94 94),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4954 u87 87),Z7644,(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5580 u26 26),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R Z6160 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z694,(R (R Z4412 u26 26) u120 120),(R (R Z6985 u40 40) u94 94),Z694⟩,⟨(R u108 Z1853 108),Z5045,(R Z7737 u110 110),(R u108 Z1853 108)⟩,⟨Z2787,(R (R Z5721 u38 38) u96 96),Z2787,Z2787⟩,⟨Z3542,(R Z6451 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z6602 u40 40),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),Z4692,(R (R Z7148 u74 74) u110 110),(R u86 Z1057 86)⟩,⟨Z2135,Z5189,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z5890,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4000 u72 72),Z6725,Z300⟩,⟨Z1394,(R (R Z4835 u72 72) u120 120),Z7451,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5508 u87 87),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R Z6074 u40 40),Z3214,Z3214⟩⟩,⟨⟨Z582,Z4176,Z6854,Z582⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4971 u26 26),Z7666,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z5605 u96 96) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z6256,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R Z4460 u120 120),(R Z7012 u110 110),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z5094 u87 87),Z7766,(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z5749 u96 96),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z6486,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R (R Z6637 u40 40) u110 110),Z152⟩,⟨(R Z1154 u24 24),(R Z4733 u72 72),(R Z7170 u74 74),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5433 u87 87),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3093,Z5968,Z3093,Z3093⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4044 u72 72),(R Z6747 u74 74),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1443 u96 96),(R Z4867 u72 72),Z7577,(R Z1443 u96 96)⟩,⟨(R u49 Z2514 49),(R (R (R Z5533 u26 26) u38 38) u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6100,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4336 u38 38) u87 87),Z6873,(R u15 Z622 15)⟩,⟨Z1773,Z4990,(R (R Z7690 u40 40) u94 94),Z1773⟩,⟨(R Z2671 u20 20),(R Z5647 u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,Z6311,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R Z4514 u96 96),(R Z7056 u74 74),(R u15 Z759 15)⟩,⟨Z1957,(R Z5114 u26 26),(R Z7793 u110 110),Z1957⟩,⟨(R u49 Z2926 49),(R Z5776 u120 120),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3639,(R (R Z6520 u94 94) u110 110),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z6559,(R u65 Z27 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4556 u38 38),(R Z7115 u74 74),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2010,(R Z5146 u96 96),(R (R Z7827 u40 40) u110 110),Z2010⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z5807 u38 38),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z212 1),Z3866,Z6667,(R u1 Z212 1)⟩,⟨Z1286,(R Z4763 u72 72),(R Z7355 u40 40),Z1286⟩,⟨Z2295,(R (R Z5462 u87 87) u96 96),Z2295,Z2295⟩,⟨(R u63 Z3139 63),(R Z6015 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4104,Z6819,(R (R Z482 u26 26) u42 42)⟩,⟨Z1503,Z4908,(R Z7629 u110 110),Z1503⟩,⟨Z2541,(R (R (R Z5556 u26 26) u38 38) u120 120),Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z6140 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z678,(R (R Z4380 u26 26) u96 96),Z6970,Z678⟩,⟨Z1828,(R Z5024 u38 38),(R (R Z7719 u94 94) u110 110),Z1828⟩,⟨(R u113 Z2744 113),(R Z5706 u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3501,Z6426,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3739,Z6580,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z1005 84),(R Z4616 u38 38),(R Z7134 u74 74),(R u84 Z1005 84)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5167,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u106 Z3011 106),Z5853,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3931 u96 96),Z6704,(R (R Z270 u22 22) u38 38)⟩,⟨Z1357,(R (R (R Z4815 u26 26) u72 72) u96 96),(R Z7427 u40 40),Z1357⟩,⟨Z2358,(R Z5486 u87 87),Z2358,Z2358⟩,⟨Z3188,Z6050,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z545 79),(R Z4146 u96 96),(R Z6838 u94 94),(R u79 Z545 79)⟩,⟨(R Z1628 u24 24),(R Z4958 u87 87),Z7649,(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z5584 u26 26) u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6165 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R Z4418 u26 26),(R Z6990 u94 94),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨(R u108 Z1858 108),(R Z5051 u120 120),(R Z7744 u110 110),(R u108 Z1858 108)⟩,⟨(R u86 Z2797 86),(R Z5728 u96 96),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3557,Z6458,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z6607,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4704,(R (R Z7152 u40 40) u74 74),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5418 u26 26) u87 87),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3057 127),Z5918,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4008 u72 72) u96 96),(R Z6733 u74 74),(R u15 Z315 15)⟩,⟨Z1413,(R Z4848 u72 72),Z7458,Z1413⟩,⟨Z2454,(R Z5517 u26 26),Z2454,Z2454⟩,⟨(R (R Z3227 u94 94) u110 110),Z6079,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z599,Z4184,(R Z6859 u110 110),Z599⟩,⟨(R Z1735 u38 38),(R (R Z4976 u26 26) u120 120),(R Z7671 u40 40),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),Z5613,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6270,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),(R Z4472 u96 96),(R Z7019 u40 40),(R u79 Z745 79)⟩,⟨Z1901,(R Z5100 u87 87),(R Z7772 u110 110),Z1901⟩,⟨Z2860,(R Z5753 u38 38),Z2860,Z2860⟩,⟨Z3613,(R Z6493 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z6642 u40 40),(R Z164 u20 20)⟩,⟨Z1248,(R Z4739 u72 72),Z7297,Z1248⟩,⟨(R u108 Z2273 108),(R Z5442 u87 87),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3097 u44 44),Z5980,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4062 u87 87),Z6781,(R u1 Z408 1)⟩,⟨Z1456,(R (R Z4874 u38 38) u72 72),(R Z7585 u94 94),Z1456⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5538 u26 26) u96 96),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),(R Z6112 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4348 u87 87),Z6881,(R u15 Z633 15)⟩,⟨Z1787,Z5001,(R Z7695 u94 94),Z1787⟩,⟨(R u84 Z2683 84),Z5652,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3454,(R Z6323 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4519 u38 38) u96 96),(R Z7070 u74 74),(R u15 Z763 15)⟩,⟨Z1966,Z5121,(R (R Z7799 u40 40) u110 110),Z1966⟩,⟨(R u49 Z2932 49),(R Z5780 u120 120),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3645,Z6534,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35758 ok35758)
