import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s35938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 9002812830075578630164) (lf 57349)) (node (lf 127005875314855) (lf 6420223628153316507676) (lf 7748524331441874059332) (lf 127005875314855)) (node (lf 1695823) (lf 114362027737096) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 111057922941002) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 107212853674012) (lf 801730900873592868) (lf 11476787339)) (node (lf 855780147877691534) (lf 8855274917277769089064) (lf 9003056064037875679324) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 860285395295158292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020102025499227619436) (lf 90163174998024) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013723795) (lf 105564055715904) (lf 990883184735125542) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7084387493895012302902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 134148204101640) (lf 3227913) (lf 3227913))) (node (node (lf 14832378013) (lf 756683908678221840) (lf 1098993765584617520) (lf 14832378013)) (node (lf 614467) (lf 1135020364117213262) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 1098983324385181746) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 7674728317161321299980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3416479) (lf 9002893894868871446548) (lf 1597579)) (node (lf 57728185999399) (lf 8855220867485170778140) (lf 8117513256112264724548) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 860268902083624972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 1004423677276291154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 819750800632234030) (lf 7674755351953225105444) (lf 10537279629)) (node (lf 11216124835161333678120) (lf 1080956277062533160) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9224371956933029675210) (lf 1004423673115541524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 91266713174024) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 113262784593998) (lf 828755797172748330) (lf 10537312389)) (node (lf 12953526455) (lf 100063611977782) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 7231862344203410636812) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 819734302656217104) (lf 882803390747803698) (lf 1564833)) (node (lf 12027664488512300269574) (lf 138546787385428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 122607895412792) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 7748569336651822268428) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 8560280123490093989908) (lf 13221601413)) (node (lf 128105521160359) (lf 981870486714220572) (lf 990900776921169990) (lf 128105521160359)) (node (lf 16174948497) (lf 828739303625916428) (lf 16174948497) (lf 16174948497)) (node (lf 16577880247) (lf 127558314983528) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 95668451344430) (lf 828753594659766310) (lf 13892706439)) (node (lf 1089973376418857106) (lf 819750796135940142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321749) (lf 882810541331480612) (lf 6510321749) (lf 6510321749)) (node (lf 2023647) (lf 1044932977064558600) (lf 2023647) (lf 2023647))) (node (node (lf 101165808402580) (lf 131954482479190) (lf 882806686598234160) (lf 101165808402580)) (node (lf 138001260109979) (lf 1135009369001033786) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241445) (lf 108864469516336) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 7231889365801174908940) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 8043645186436697161744) (lf 7453367412465659838520) (lf 6509830161)) (node (lf 6107553867) (lf 1135039055815180400) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 6567779561946705330196) (lf 3408215) (lf 3408215)))) (node (node (node (lf 891803995751956615) (lf 89619862323216) (lf 828752495148138532) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 783718699776720936) (lf 1098989367538319434) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 990868890211549196) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 990868890009567240) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059469) (lf 864793387533336634) (lf 828753598149492774) (lf 114908697059469)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 1044940127917113380) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 107759387836424) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 6198808649475800924176) (lf 1098986069003108400) (lf 51129237020685)) (node (lf 1581247) (lf 105561170034752) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 882810542271004722) (lf 16577781959) (lf 16577781959)) (node (lf 3522869) (lf 6789203536828359393292) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 1134986279256752144) (lf 8117504242315940200504) (lf 1351717)) (node (lf 5033730061) (lf 12818186248) (lf 5033730061) (lf 5033730061)) (node (lf 62129454063665) (lf 1044943972181205062) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539297) (lf 801722100888240148) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 7674674278363839266836) (lf 155659)) (node (lf 8486285992611741450374) (lf 756690504942682140) (lf 9002902928456405270596) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 122609640030216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 945870277333106768) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 837761900606865448) (lf 7674674287159932289060) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 8043645199630836695080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 891794096455729172) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 936838887815544840) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 105559559241763) (lf 801734195516145706) (lf 14161436819)) (node (lf 1515577) (lf 864791189785149494) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 936853736994242598) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 6789068428839538032652) (lf 3178765) (lf 3178765))) (node (node (lf 14832345229) (lf 6715398548333900709904) (lf 127550597431344) (lf 14832345229)) (node (lf 1663171) (lf 1080977167783559246) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 891817741928415288) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 882782500026875916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8117477200926966628372) (lf 872488965)) (node (lf 57727649128485) (lf 819740900531290140) (lf 8560280149878373056580) (lf 57727649128485)) (node (lf 5436465169) (lf 738667311078342668) (lf 5436465169) (lf 5436465169)) (node (lf 8121131093) (lf 1098993770618060882) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973579) (lf 864786790463569966) (lf 7748569349845961801764) (lf 1140973579)) (node (lf 3959873587) (lf 1080956277062549544) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 81371108990996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 97859890708488) (lf 909407) (lf 909407))) (node (node (lf 1237139) (lf 113262784675918) (lf 8117504234619358806058) (lf 1237139)) (node (lf 1531963) (lf 1135007169977974838) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 1044940128319766570) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 738667311950757900) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 819734305072136208) (lf 7674755359649806499890) (lf 1564827)) (node (lf 1035941177349128326) (lf 119853210615894) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194661) (lf 891820484734795844) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 9002947933666353479692) (lf 3490127) (lf 3490127)))) (node (node (node (lf 882795696851353733) (lf 878307490117713936) (lf 9003056024455457079316) (lf 882795696851353733)) (node (lf 127554691580068) (lf 85768350122012) (lf 8117504252211544850506) (lf 127554691580068)) (node (lf 63227757764691) (lf 1004410478438940684) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528440393785) (lf 134148204101727) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 26939175854089) (lf 1135014320159031342) (lf 990883183661023270) (lf 26939175854089)) (node (lf 7852204083) (lf 7084387489496965791790) (lf 7852204083) (lf 7852204083)) (node (lf 6510321693) (lf 891802892548751396) (lf 6510321693) (lf 6510321693)) (node (lf 9445859000902036996286) (lf 891813885987192840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 945857082320945200) (lf 6107144219)) (node (lf 1532061) (lf 927847082797678656) (lf 1532061) (lf 1532061)) (node (lf 1099005867796758692) (lf 122609505796144) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195179) (lf 9002776796880513089548) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 9298023783451228373008) (lf 8560172056890246201400) (lf 12953329821)) (node (lf 129207314800843) (lf 122608834625599) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 122608700719172) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 7453223277486374420500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 756694358065217564) (lf 936838887815643172) (lf 9740061023700435124228)) (node (lf 1351821) (lf 9297942731852075089960) (lf 8560280156475442823248) (lf 1351821)) (node (lf 51132995624981) (lf 1044957718492545036) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 738671705165299720) (lf 8255135803) (lf 8255135803))) (node (node (lf 114358941237388) (lf 107214866661434) (lf 8560172046994641551398) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 95663954755630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 1098983323445657636) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 1098989367538040840) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875817996) (lf 7084252365015470014480) (lf 1098987168514752560) (lf 10478164982626875817996)) (node (lf 1581121) (lf 9298140903429819285568) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1004411580500721714) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 801717706734059532) (lf 3522871) (lf 3522871))) (node (node (lf 15369281669) (lf 79172890968080) (lf 8117513249515194957880) (lf 15369281669)) (node (lf 6241787973) (lf 122607492284424) (lf 6241787973) (lf 6241787973)) (node (lf 111225898279995991730552880) (lf 1098987173548294214) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342691) (lf 936830091722620948) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 828743702544842772) (lf 1204357)) (node (lf 26940786663461) (lf 8855193845887406506012) (lf 8560199085085080240196) (lf 26940786663461)) (node (lf 131405666967695) (lf 127556167467016) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 1044949475577888848) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946263563) (lf 981891932425502760) (lf 7453367401470543560740) (lf 1946263563)) (node (lf 35737416622097) (lf 9298023796645367906344) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 1098968476816801800) (lf 17249050869) (lf 17249050869))) (node (node (lf 46731190509587) (lf 1080969474624847936) (lf 1098971775351783466) (lf 46731190509587)) (node (lf 66524816023607) (lf 864791192066850870) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1044940128051331110) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 7748299120674179547148) (lf 3440913) (lf 3440913))) (node (node (lf 270351) (lf 783705505637187600) (lf 7305739413381651562546) (lf 270351)) (node (lf 5704818693) (lf 9298239990318203011150) (lf 5704818693) (lf 5704818693)) (node (lf 7315742795) (lf 936853738202202168) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 8117459182130410602508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7748569341049868779540) (lf 1409392645)) (node (lf 31339370061833) (lf 8855274910680699322396) (lf 9003056050843736145988) (lf 31339370061833)) (node (lf 7584096337) (lf 860280996711710732) (lf 7584096337) (lf 7584096337)) (node (lf 138554908754148) (lf 1044956066809110620) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 981880387217866798) (lf 9002947946860493013028) (lf 5301985295)) (node (lf 63225878437907) (lf 92367030583336) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057755) (lf 860278799299035172) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 120952453464072) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 1098971775352274986) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 8043645209526441345082) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852630117) (lf 1098983323848310826) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 837748701299949584) (lf 9002947954557074407474) (lf 1826967)) (node (lf 15638077639) (lf 131949449314390) (lf 15638077639) (lf 15638077639)) (node (lf 7584211051) (lf 1004413780731969604) (lf 7584211051) (lf 7584211051)) (node (lf 3293521) (lf 8560280119092047478796) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 89619862044688) (lf 7231871364596804927524) (lf 2617319431)) (node (lf 32438747488267) (lf 85769960816668) (lf 8117513259410799607882) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 909832137485139980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943288) (lf 747674506507681800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26940249612301) (lf 864791188510081078) (lf 7674647266661679644710) (lf 26940249612301)) (node (lf 3825508373) (lf 837765196256067630) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556701) (lf 936853736860024868) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 1044936275599491080) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 131954482479200) (lf 1098979471933243440) (lf 12550643867)) (node (lf 2072769) (lf 105558888316992) (lf 2072769) (lf 2072769)) (node (lf 7047274567) (lf 122610311200816) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 891789696731316236) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 927820694518611984) (lf 7674737348549831868472) (lf 303139)) (node (lf 1053962173196812426) (lf 105013292728328) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023)) (node (lf 3178845) (lf 8560027921910960783380) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1138699) (lf 878304192388087836) (lf 90167201628196) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 819747496929968168) (lf 9003056057440805912656) (lf 91276186993368266130636814)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 828743699054886920) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1080971125435793466) (lf 7674755353052736733222) (lf 1204243)) (node (lf 101717107957927) (lf 95663954772014) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 1098992666072973320) (lf 3285391) (lf 3285391))) (node (node (lf 10537361557) (lf 702640714760290320) (lf 111057922768944) (lf 10537361557)) (node (lf 11806492703664705503264) (lf 1080969471739166784) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66527500738601) (lf 1004418177570586674) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 7453313345080875483148) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 981863891657768976) (lf 8560280143281303289912) (lf 88858040197222780681601030)) (node (lf 6241787917) (lf 107764957872136) (lf 6241787917) (lf 6241787917)) (node (lf 140753663541480) (lf 1004417079669555274) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342697) (lf 81371108605972) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 7748515297854340235284) (lf 1204359)) (node (lf 31339370061863) (lf 7084333436405832597532) (lf 8117504248913009967172) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 14966161416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 122609506025552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940491) (lf 1080956280485314600) (lf 8560172045895129923620) (lf 9731940491)) (node (lf 62126769446953) (lf 927833890268758056) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 909818389160312840) (lf 1056891) (lf 1056891))) (node (node (lf 5704491029) (lf 1135012670153392192) (lf 7453313361573549899818) (lf 5704491029)) (node (lf 8120639529) (lf 100063611879478) (lf 8120639529) (lf 8120639529)) (node (lf 1892515) (lf 1098969576328912934) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 9002677717688710758412) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 783705508053106704) (lf 7305793456577180106802) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 119853210615892) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 990893079467360312) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 8117477196528920117260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 9002947938064399990804) (lf 4630683653)) (node (lf 89462576903014139050622984) (lf 8043645193033766928412) (lf 8560226107782356140102) (lf 89462576903014139050622984)) (node (lf 12396716473473078771728) (lf 860285394758287372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 1098999263142862940) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 95663954616366) (lf 9003001990056021557284) (lf 13892722831)) (node (lf 133603213598867) (lf 1134999473396580392) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 90166329212964) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 828760191729549320) (lf 2056431) (lf 2056431))) (node (node (lf 12416458901) (lf 13087211604) (lf 990889780730806320) (lf 12416458901)) (node (lf 12550824107) (lf 927843784262795322) (lf 12550824107) (lf 12550824107)) (node (lf 7852564517) (lf 122607894986800) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8560036924712169029644) (lf 3326245) (lf 3326245))) (node (node (lf 2214830097) (lf 9297996761853464100880) (lf 1044932977333436466) (lf 2214830097)) (node (lf 1908933) (lf 1135026961187274842) (lf 1908933) (lf 1908933)) (node (lf 7449960527) (lf 1004418178778546244) (lf 7449960527) (lf 7449960527)) (node (lf 3293523) (lf 9003056020057410568204) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 107212048171024) (lf 9002758795676143108132) (lf 13355835527)) (node (lf 12550791339) (lf 6715398561528040243240) (lf 990902975944425546) (lf 12550791339)) (node (lf 133605361344659) (lf 1004417075508805644) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125199416) (lf 882782497342062600) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 82209907429028706310520840) (lf 107214598504502) (lf 7453313359374526644262) (lf 82209907429028706310520840)) (node (lf 1387172460663029796) (lf 864786791738638382) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 16913244378) (lf 1004418176631062564) (lf 16913244378) (lf 16913244378)) (node (lf 8658034753) (lf 936856480001851400) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 138551552344160) (lf 945863679390810160) (lf 14698111115)) (node (lf 532543) (lf 105561170018368) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 14966161456) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 990868890009862156) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 981863889644453904) (lf 7674755362948341383224) (lf 1351843)) (node (lf 7315529803) (lf 122606552645640) (lf 7315529803) (lf 7315529803)) (node (lf 62129856913457) (lf 1004418178912763974) (lf 62129856913457) (lf 62129856913457)) (node (lf 3440993) (lf 7231871355800711905300) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597722763) (lf 107212853395484) (lf 7305712384087305895972) (lf 9597722763)) (node (lf 96218744414351) (lf 7084387486198430908456) (lf 9003002015344788996178) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 860278798225293332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846119099) (lf 990873288056143880) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 936839989206581286) (lf 10134659219)) (node (lf 135802102669479) (lf 1135002771931267118) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 1004400584578973734) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3482023) (lf 120953527566344) (lf 3482023) (lf 3482023))) (node (node (lf 14832345243) (lf 6862945479326081286160) (lf 114356457701424) (lf 14832345243)) (node (lf 1153027620231119008) (lf 981897974504915022) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 1044940128856637490) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 8560117989505461846028) (lf 3408193) (lf 3408193))) (node (node (lf 100617059377319) (lf 1134986279256850448) (lf 9003056044246666379320) (lf 100617059377319)) (node (lf 7315431437) (lf 108858027065352) (lf 7315431437) (lf 7315431437)) (node (lf 140753663492304) (lf 1044946177043005514) (lf 140753663492304) (lf 140753663492304)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 7231952420594004721684) (lf 155653)) (node (lf 100617059360903) (lf 6715371533333206204444) (lf 8117459212916736180292) (lf 100617059360903)) (node (lf 44535523139655) (lf 114355585286152) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 122609103372362) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624270987) (lf 1135014318951071772) (lf 9002812838871671652388) (lf 13624270987)) (node (lf 1071961176664260774) (lf 837761897721184296) (lf 1098999263142969436) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 882810540257738772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020102025499227619420) (lf 801730896981164040) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161207443) (lf 107215269314624) (lf 9003001991155533185062) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8855274924974350483510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 891817740720455718) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 10537312397) (lf 8855193839290336739344) (lf 1044956066809086000) (lf 10537312397)) (node (lf 680003) (lf 981897974504931406) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1099000916571226162) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 7748515293456293724172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8117459186528457113620) (lf 1597587)) (node (lf 57727112241161) (lf 783712105122873372) (lf 8560235113882099269700) (lf 57727112241161)) (node (lf 1712209) (lf 666609717040283660) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 1044950569250971730) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537246853) (lf 837765199141748782) (lf 8117477209723059650596) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 92367030485032) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191345281055680184474) (lf 1044940126843371540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 1098969576328445960) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 981897981551394894) (lf 7674728333653995716650) (lf 85771907383428)) (node (lf 12416639145) (lf 1135007169977778230) (lf 12416639145) (lf 12416639145)) (node (lf 1990819) (lf 1004410480452206634) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7453223273088327909388) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 819734302790434832) (lf 9002893911361545863218) (lf 1826977)) (node (lf 12027736546106338197510) (lf 131949449314388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764498567338) (lf 1098983324787834936) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 8117504218126684389388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 878304191582781456) (lf 990873289130475540) (lf 11074183301)) (node (lf 128105521160357) (lf 85768350105628) (lf 9003002008747719229510) (lf 128105521160357)) (node (lf 131955422773392) (lf 1004403881369075724) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 1099005865245966440) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 95665565229102) (lf 882796790993518630) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8855256906177794457646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 882795693293994020) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 97863783038984) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 13087211606) (lf 891813885987192880) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080966173204283450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 122608834625584) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 7674611223571009454092) (lf 3326247) (lf 3326247))) (node (node (lf 6510092321) (lf 864770299735310352) (lf 7674728341350577111096) (lf 6510092321)) (node (lf 7181295691) (lf 14965792776) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 1044957722250641476) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 6789140490831622602772) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541129293831) (lf 107212048367632) (lf 882795691481890852) (lf 22541129293831)) (node (lf 1400997) (lf 783718700582027304) (lf 8117513262709334491216) (lf 1400997)) (node (lf 1089990970752647314) (lf 1004423672578670604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 1044912086343319560) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817677) (lf 878307492936286266) (lf 9002839861568947552294) (lf 114909770817677)) (node (lf 30239992635415) (lf 927837187193028654) (lf 30239992635415) (lf 30239992635415)) (node (lf 16913244316) (lf 105014367191076) (lf 16913244316) (lf 16913244316)) (node (lf 17249050817) (lf 1098986069003108360) (lf 17249050817) (lf 17249050817))) (node (node (lf 10477894764999764770828) (lf 6420169578360718196752) (lf 945864778902454320) (lf 10477894764999764770828)) (node (lf 1564859) (lf 1135012667535835200) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 882803389875388466) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 7231925394598193938444) (lf 3359031) (lf 3359031))) (node (node (lf 10773348921001831055364) (lf 981863889644470288) (lf 8560226100085774745656) (lf 10773348921001831055364)) (node (lf 7315628107) (lf 6375735304) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991999184976) (lf 108864469827654) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162467) (lf 828743699055116308) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7748461254658811691028) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 756690505076899868) (lf 7674755369545411149892) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 120959097602056) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 1004418179583852624) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 8560118002699601379364) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 864783493874843688) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 990882084149297160) (lf 16980599029) (lf 16980599029))) (node (node (lf 7748434236364146507923) (lf 105564055797824) (lf 828755793683021866) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 8043645207327418089526) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 1004417077253636134) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 6862972500923845558288) (lf 1099005860212703280) (lf 8117288054694580748428)) (node (lf 1728707) (lf 113257751511118) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 891813887665029176) (lf 16175145129) (lf 16175145129)) (node (lf 3260741) (lf 9002893890470824935436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8560199058696801173524) (lf 1409359877)) (node (lf 31338833158153) (lf 8855256896282189807644) (lf 990899677409542212) (lf 31338833158153)) (node (lf 62128917192783) (lf 1004392886252634124) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 1098993765584724050) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973575) (lf 878307492130979886) (lf 8117504231320823922724) (lf 1140973575)) (node (lf 3691405331) (lf 981877084186689576) (lf 3691405331) (lf 3691405331)) (node (lf 1810525) (lf 122605479493652) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 101158828245000) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237127) (lf 1080977171206242382) (lf 9002947950159027896362) (lf 1237127)) (node (lf 32439015923739) (lf 7600923351756606799930) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 105014769844266) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 9002749775282748817420) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 9297978747454954586128) (lf 7748569357542543196210) (lf 1826971)) (node (lf 14027382981) (lf 131948912312406) (lf 14027382981) (lf 14027382981)) (node (lf 8389533805) (lf 1004411581708681284) (lf 8389533805) (lf 8389533805)) (node (lf 3178833) (lf 8117513225325939146764) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 927831143100301328) (lf 1098959680724369428) (lf 1105927)) (node (lf 127555698237606) (lf 981870487116922908) (lf 8560226109981379395658) (lf 127555698237606)) (node (lf 47834460741651) (lf 891817738975625228) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528440295481) (lf 134155384815724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361898505) (lf 878304194132918326) (lf 1044926379994775590) (lf 44531361898505)) (node (lf 3422855189) (lf 837765193840148526) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057693) (lf 1004411579561197604) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 909828284765110280) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 119859854639194) (lf 990893079265738800) (lf 6107389979)) (node (lf 2072763) (lf 8855365002464456196160) (lf 2072763) (lf 2072763)) (node (lf 1892455) (lf 115455096930352) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 801717702841729036) (lf 3244331) (lf 3244331))) (node (node (lf 1319057) (lf 927820693713305616) (lf 882806689282687032) (lf 1319057)) (node (lf 1053962173398212802) (lf 105012755791880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1098986074036666436) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 7674584206371291693076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188972292462395396) (lf 878294296783290396) (lf 945846087204601892) (lf 1188972292462395396)) (node (lf 11409850508) (lf 6863008542915004121128) (lf 990906274479308880) (lf 11409850508)) (node (lf 64327135158341) (lf 105012756578316) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 747678904554258440) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836693155233932) (lf 981891933633462330) (lf 882796793678037030) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 1080959575597416494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1098968476817285156) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 990906273405468680) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 702640712344371216) (lf 936859778536783920) (lf 10478164980977407000588)) (node (lf 11806208975238511067168) (lf 1080969471202164800) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66528037642343) (lf 909832140035276850) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326265) (lf 9002812825677532119052) (lf 3326265) (lf 3326265))) (node (node (lf 1026913085091496068) (lf 1134986279256768528) (lf 8560235107285029503032) (lf 1026913085091496068)) (node (lf 7315529797) (lf 105015708942344) (lf 7315529797) (lf 7315529797)) (node (lf 111225898279994892218925104) (lf 1098987168514957382) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178857) (lf 945837291111579668) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 9002839851673342902292) (lf 1335429)) (node (lf 31338833174565) (lf 756690507358601244) (lf 909834884116725828) (lf 31338833174565)) (node (lf 131405532717255) (lf 127550328922120) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1044949469739343952) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 92365419511843) (lf 7674728330355460833316) (lf 1946296333)) (node (lf 62126769446959) (lf 927833887852838952) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510733439179) (lf 936853735786283028) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 91262686642184) (lf 17249050845) (lf 17249050845))) (node (node (lf 5704425491) (lf 1080971125838446656) (lf 7674647268860702900266) (lf 5704425491)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 105014501408806) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8117234002149041668108) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 783705505771405328) (lf 7674674294856513683506) (lf 221207)) (node (lf 11953940565910645915652) (lf 1135020364117508174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 936849883938816056) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 891789699281633292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 8117504222524730900500) (lf 2483134469)) (node (lf 57728186064937) (lf 7600923335263932383260) (lf 1098986069003436100) (lf 57728186064937)) (node (lf 6510223377) (lf 1004396184787566604) (lf 6510223377) (lf 6510223377)) (node (lf 16913441010) (lf 120959097733212) (lf 16913441010) (lf 16913441010))) (node (node (lf 9731956875) (lf 981891932828155950) (lf 9002956954059747770404) (lf 9731956875)) (node (lf 102816619585683) (lf 1134999473396383784) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 1004393987374891044) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 127550328537096) (lf 2105567) (lf 2105567))) (node (node (lf 12416376981) (lf 119859854393428) (lf 828760191729549360) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 864793389479493690) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315693637) (lf 1098971775352168490) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7231871351402665394188) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 837748701971038224) (lf 8560280139982768406578) (lf 1564815)) (node (lf 1908935) (lf 1135039055815114838) (lf 1908935) (lf 1908935)) (node (lf 7584211047) (lf 936856481008582724) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 990868891083964428) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 107212048089104) (lf 7674593222366639472676) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 1134992876326617116) (lf 945866979670638666) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 76969035268104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44533509398541) (lf 981891933365026870) (lf 801732000385220646) (lf 44533509398541)) (node (lf 7852204069) (lf 9297996778346138517550) (lf 7852204069) (lf 7852204069)) (node (lf 8389369885) (lf 936838888822538276) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 101162317971464) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 10939727968) (lf 891820483057057840) (lf 14698127515)) (node (lf 16980123805) (lf 981890277923520576) (lf 16980123805) (lf 16980123805)) (node (lf 7047274535) (lf 127556167467056) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 909804095509233676) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 8855364976076177129488) (lf 8117459206319666413624) (lf 319523)) (node (lf 8634058124478159274122) (lf 81370235961352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 936857586962661446) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 738671709997269012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 878307490923020316) (lf 1098968476816900132) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 819747497601056808) (lf 1098992666073202768) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 1098955282677751820) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 882786895388639240) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 107214866939962) (lf 909818391442309158) (lf 3422724115)) (node (lf 101717107957911) (lf 1080959575597432878) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695248) (lf 105014500917286) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 115455969345544) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 9297861653864642740240) (lf 1098989367538040880) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 9298239982621621616704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642281) (lf 990896933328093234) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 7674674273965792755724) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553314) (lf 9298140877041540218896) (lf 990893080339775544) (lf 88859811120685952419553314)) (node (lf 7315529741) (lf 107758515421192) (lf 7315529741) (lf 7315529741)) (node (lf 132507124957392) (lf 1004418179181199434) (lf 132507124957392) (lf 132507124957392)) (node (lf 3178861) (lf 1098959680723877908) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8117450179329202356244) (lf 1597575)) (node (lf 26940786663433) (lf 783712102706954268) (lf 8560226106682844512324) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 134153237331976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1098992671106433104) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 107213658980392) (lf 882795694166409252) (lf 10537246859)) (node (lf 62125695639569) (lf 92364748783656) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139035) (lf 945837291984273428) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 936839987327189000) (lf 1056887) (lf 1056887))) (node (node (lf 5704425477) (lf 1135014321366990912) (lf 7674674290458467172394) (lf 5704425477)) (node (lf 66524816023593) (lf 100062001283126) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 738667307924226060) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 9297942718657935556624) (lf 7453367409167124955186) (lf 1319067)) (node (lf 56630687948871) (lf 1080983764853276756) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 8560199054298754662412) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 8117513229723985657876) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 864776896805077020) (lf 936857581392625734) (lf 89464347826477860678582308)) (node (lf 16174948559) (lf 801717705861644300) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 107214061436974) (lf 1044925280752042020) (lf 11745222795)) (node (lf 837769598262853778) (lf 7084369475098456277038) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369947) (lf 122606552743972) (lf 8389369947) (lf 8389369947)) (node (lf 2056415) (lf 882803388063301640) (lf 2056415) (lf 2056415))) (node (node (lf 1319061) (lf 138551552344148) (lf 1044932977064558640) (lf 1319061)) (node (lf 12550824091) (lf 1080966172667183162) (lf 12550824091) (lf 12550824091)) (node (lf 6778560549) (lf 107764957872176) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 747674511205515276) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 7600923328666862616592) (lf 9003056040948131495986) (lf 4362346525)) (node (lf 1908945) (lf 131949449314400) (lf 1908945) (lf 1908945)) (node (lf 7449960495) (lf 990899676537126980) (lf 7449960495) (lf 7449960495)) (node (lf 3391829) (lf 1098955282677858316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 765702099828031524) (lf 11208417415)) (node (lf 11745452171) (lf 6862972514117985091624) (lf 9003002010946742485066) (lf 11745452171)) (node (lf 133055538421954) (lf 945832893937762316) (lf 133055538421954) (lf 133055538421954)) (node (lf 2056315) (lf 909804095508938760) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072140) (lf 1135014320695902262) (lf 7674674288259443916838) (lf 82209907429036952849072140)) (node (lf 1387172460663029780) (lf 864786792409727022) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832844956) (lf 990896932388569124) (lf 14832844956) (lf 14832844956)) (node (lf 8657969249) (lf 945863679390810120) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 131954482544752) (lf 990899676335603760) (lf 14698373275)) (node (lf 516155) (lf 1135012667535818816) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 134153237332016) (lf 15638257831) (lf 15638257831)) (node (lf 3309873) (lf 1044912086343614476) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 79171280338960) (lf 8560199078488010473528) (lf 1368227)) (node (lf 5436432397) (lf 105014500835336) (lf 5436432397) (lf 5436432397)) (node (lf 62129722695761) (lf 990900776048754758) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473761) (lf 7748380189865518874644) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10403029131) (lf 981891931620196380) (lf 7674647265562168016932) (lf 10403029131)) (node (lf 131403384971431) (lf 837761895305265192) (lf 1044950569519480914) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 1004393986301149204) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 1044916484389896200) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 105558753935395) (lf 9002947947960004640806) (lf 10403094675)) (node (lf 100617327796375) (lf 1080959576134516782) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450596896) (lf 860288695038050342) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3383707) (lf 1098999263142838280) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 7084306408210998558736) (lf 1098992666072973360) (lf 88521223348365)) (node (lf 1597507) (lf 113256140800078) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044840) (lf 105015306715186) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440961) (lf 828739304498331660) (lf 3440961) (lf 3440961))) (node (node (lf 96218610196615) (lf 1080943083460100112) (lf 1098979471933669432) (lf 96218610196615)) (node (lf 7315628045) (lf 122608834625544) (lf 7315628045) (lf 7315628045)) (node (lf 1990771) (lf 1044946171204460618) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 7674647256766074994708) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 7305739396888977145876) (lf 90119)) (node (lf 6715398561535624495238) (lf 6862945485923151052828) (lf 8560181070686570725444) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 115461539381256) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 1098989367538212938) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 783718705078321192) (lf 7231952429390097743908) (lf 11476885643)) (node (lf 1071961176664260750) (lf 7600923341861002149928) (lf 1099005860212736104) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 882786897200971796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227553884) (lf 828752495148040200) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013756563) (lf 981890282822516800) (lf 1044926380263669798) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7600923349557583544374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 666609713886167052) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 756683910288834576) (lf 120953527566384) (lf 121506572181645)) (node (lf 1614019) (lf 113256140816462) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 882810542673657912) (lf 16175145189) (lf 16175145189)) (node (lf 3178821) (lf 8117450174931155845132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 9002902902068126203924) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 9297942725255005323292) (lf 945863681135755332) (lf 31339370061861)) (node (lf 6510223439) (lf 1004384090159480844) (lf 6510223439) (lf 6510223439)) (node (lf 66528306045013) (lf 115455969452114) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702640716170477700) (lf 864786790262095907) (lf 8560199067492894195748) (lf 702640716170477700)) (node (lf 11216124835161333628944) (lf 1134999473396285480) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224371956933029675162) (lf 1044916484390510612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 828755793682972680) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 113256140750883) (lf 8560172049193664806954) (lf 1237015)) (node (lf 12953526441) (lf 1080963974181027894) (lf 12953526441) (lf 12953526441)) (node (lf 8929278100447367282850) (lf 909832139498405930) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7674584201973245181964) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 819734303461523472) (lf 7674737345251296985138) (lf 1269911)) (node (lf 12027736550504384708614) (lf 1135039055815114836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 1098979471933562936) (lf 7584194667) (lf 7584194667)) (node (lf 3408207) (lf 8560226075896518934540) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 864770297587589136) (lf 9003001981259928535060) (lf 13221666949)) (node (lf 101166412513444) (lf 1080949679992766492) (lf 1044943972449714246) (lf 101166412513444)) (node (lf 1728595) (lf 882810539720867852) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 1099005860212703327) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7600842263877932630150) (lf 107214061633582) (lf 891803990382477350) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 819750797746552878) (lf 3825623077) (lf 3825623077)) (node (lf 53332555767837) (lf 1004410480049553444) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 1098976173398310920) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 138551552344150) (lf 909828284765110320) (lf 1946378259)) (node (lf 1581243) (lf 9298239979323086733370) (lf 1581243) (lf 1581243)) (node (lf 16443547813) (lf 122609103093808) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 8560054939110678544396) (lf 3424553) (lf 3424553))) (node (node (lf 1319069) (lf 8855301925681393827856) (lf 7748515317645549535288) (lf 1319069)) (node (lf 58829174300683) (lf 122606687084582) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194343) (lf 107764958199876) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 7231862348601457147924) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061023700435124228) (lf 1134996725959720976) (lf 891802890870849572) (lf 9740061023700435124228)) (node (lf 11476967565) (lf 8855220874082240544808) (lf 945870278205522000) (lf 11476967565)) (node (lf 51132995625029) (lf 1044940126306500620) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332411) (lf 76973061799944) (lf 8255332411) (lf 8255332411))) (node (node (lf 87970662170764) (lf 927848738104918074) (lf 7674728331454972461094) (lf 87970662170764)) (node (lf 65424633258023) (lf 927837188803641390) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 90167202013220) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 936859778536783880) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 6715317483540607893520) (lf 990900775847247920) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 981890278326222912) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004410480989077554) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 7674647252368028483596) (lf 3424567) (lf 3424567))) (node (node (lf 11342749829) (lf 79171280355344) (lf 936849884811231288) (lf 11342749829)) (node (lf 6241738765) (lf 14965669896) (lf 6241738765) (lf 6241738765)) (node (lf 111225344864161882050265136) (lf 108858899685446) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3195235) (lf 882786895388868628) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 8117396136133673811988) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8043537106642709839900) (lf 7748542345840383574084) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 120952655151112) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 990906273606893648) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 92364614205475) (lf 828752498637864996) (lf 1155085)) (node (lf 26941189333009) (lf 8855301938875533361192) (lf 26941189333009) (lf 26941189333009)) (node (lf 104575551798932480008470554) (lf 909832138022010900) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599005) (lf 1044925280483049480) (lf 16980599005) (lf 16980599005))) (node (node (lf 1220629) (lf 105559559266368) (lf 882798990016774186) (lf 1220629)) (node (lf 3825655849) (lf 864791190456238134) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 7453151215494289850380) (lf 3260685) (lf 3260685))) (node (node (lf 270363) (lf 7084333429808762830864) (lf 134148204101680) (lf 270363)) (node (lf 1613893) (lf 1135020364117311566) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 1004411580903374904) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 7674737324360576057356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 909808495837659156) (lf 2483101701)) (node (lf 57728185999397) (lf 7084387479601361141788) (lf 9003002007648207601732) (lf 57728185999397)) (node (lf 53331750412305) (lf 860278797688422412) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1099000918718709842) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 107214061338670) (lf 8560226089090658467876) (lf 3154255887)) (node (lf 7718002739) (lf 8855419032465845207080) (lf 7718002739) (lf 7718002739)) (node (lf 53332555817045) (lf 1098983322371915796) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 107756703318024) (lf 2105595) (lf 2105595))) (node (node (lf 1499287) (lf 1080977173353726030) (lf 990885383758381098) (lf 1499287)) (node (lf 67623924949035) (lf 864793388674187322) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 93465736896554) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 747674507178983436) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 7084387473004291375120) (lf 8117504239017405317170) (lf 1237135)) (node (lf 1630405) (lf 8053850198) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314408036) (lf 909834889686761540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211601) (lf 8560235083095773691916) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 927848735286345744) (lf 747687701318516772) (lf 1006706695)) (node (lf 127555698237604) (lf 9298140883638609985564) (lf 936859780415881290) (lf 127555698237604)) (node (lf 63228026216531) (lf 891789698409218060) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 666609712007053320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175837705) (lf 864791188308672547) (lf 91266713255974) (lf 26939175837705)) (node (lf 7852154917) (lf 837765194645454894) (lf 7852154917) (lf 7852154917)) (node (lf 8389369941) (lf 909832139095752740) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 936849882931986440) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 1044936275599491120) (lf 10537361555)) (node (lf 16980074653) (lf 927847084408291392) (lf 16980074653) (lf 16980074653)) (node (lf 7449944167) (lf 122609640030256) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 828739301008605196) (lf 3309867) (lf 3309867))) (node (node (lf 1581217) (lf 927820693847523344) (lf 9002893914660080746552) (lf 1581217)) (node (lf 981897982089117834) (lf 76972189384712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 1098986069003329604) (lf 16040943791) (lf 16040943791)) (node (lf 3473755) (lf 7748371182666264117268) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188972292932182022) (lf 783715955829489692) (lf 990882084149395492) (lf 1188972292932182022)) (node (lf 1433647) (lf 7084369471799921393704) (lf 9003002014245277368400) (lf 1433647)) (node (lf 46734814781461) (lf 76973062479884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 81367081844744) (lf 16980599019) (lf 16980599019))) (node (node (lf 114359947894926) (lf 102265520914490) (lf 9002893904764476096550) (lf 114359947894926)) (node (lf 93696104730989123407757334) (lf 95665565368366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 1099000915631702052) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 1044949469739221000) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 702640713149677584) (lf 945866977925742640) (lf 10478164982626875768844)) (node (lf 11806492703664705568816) (lf 105561170116672) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129454243881) (lf 936846585403932722) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 7231952416195958210572) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 981863890047156240) (lf 945857084065988664) (lf 1368103)) (node (lf 5436383245) (lf 101161445556232) (lf 5436383245) (lf 5436383245)) (node (lf 132507192074449) (lf 1099000917913403462) (lf 132507192074449) (lf 132507192074449)) (node (lf 3211625) (lf 990873288056373268) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 7453367392674450538516) (lf 1597573)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 9002920942854914785348) (lf 22542605918217)) (node (lf 113813078204559) (lf 12818677768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1044957723055947856) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 92369916264488) (lf 7748515306650433257508) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 927833888658145320) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 936830092729516052) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 828753594659684360) (lf 16980549853) (lf 16980549853))) (node (node (lf 1946329093) (lf 105564055994432) (lf 801734199408476202) (lf 1946329093)) (node (lf 4362543145) (lf 927841585239539766) (lf 4362543145) (lf 4362543145)) (node (lf 1990887) (lf 122606687453222) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8559955859918876213260) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 783705506442493968) (lf 8560118010396182773810) (lf 221199)) (node (lf 15369543813) (lf 119852807929940) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 945860937456959544) (lf 8255266891) (lf 8255266891)) (node (lf 3227975) (lf 9002902897670079692812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 138551552344099) (lf 8560226080294565445652) (lf 4630618117)) (node (lf 57727649128457) (lf 864776895999770652) (lf 8117477228414757322822) (lf 57727649128457)) (node (lf 7583965201) (lf 105012756086796) (lf 7583965201) (lf 7583965201)) (node (lf 16443654372) (lf 120953527591004) (lf 16443654372) (lf 16443654372))) (node (node (lf 9731956871) (lf 95663954444323) (lf 8560280132286187012132) (lf 9731956871)) (node (lf 133603213631667) (lf 1080956277599633448) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 860280998322323492) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 7248150536) (lf 2105535) (lf 2105535))) (node (node (lf 1237141) (lf 13087014996) (lf 882803388063301680) (lf 1237141)) (node (lf 11585104751532957909018) (lf 8855301948771138011194) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 105015306240048) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 7305658327697637818380) (lf 3227941) (lf 3227941))) (node (node (lf 1826959) (lf 8855274904083629555728) (lf 990889781804892210) (lf 1826959)) (node (lf 1712325) (lf 1135026961187078234) (lf 1712325) (lf 1712325)) (node (lf 7584211023) (lf 1004417079266902084) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 9003001976861882023948) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 8117315080136474017828) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 1080949680529866780) (lf 9002956974950468698186) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 1004413776973873164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466164280) (lf 801717702841434120) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26940249612297) (lf 100066497658934) (lf 7231952430489609371686) (lf 26940249612297)) (node (lf 7852204053) (lf 7600923345159537033262) (lf 7852204053) (lf 7852204053)) (node (lf 105181121531399715726983196) (lf 1004417077119418404) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034801) (lf 1098979471933243400) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 13087211616) (lf 909834881834975280) (lf 12550627475)) (node (lf 2072733) (lf 105559559405632) (lf 2072733) (lf 2072733)) (node (lf 6912794663) (lf 12818677808) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 936825693676109836) (lf 3522863) (lf 3522863))) (node (node (lf 352291) (lf 927820696129224720) (lf 891813888537444408) (lf 352291)) (node (lf 5436432453) (lf 105014366601224) (lf 5436432453) (lf 5436432453)) (node (lf 8855513644349823500462) (lf 936857580520210502) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 9002749779680795328532) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 927848736091652124) (lf 6789203550022498926628) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 8855256902879259574312) (lf 8560280157574954451026) (lf 91277957943850287122137102)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 936830091722391560) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1135014320964337722) (lf 8117504232420335550502) (lf 5570207763)) (node (lf 135802102669491) (lf 1080959575597514798) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600452128) (lf 122606686961702) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 1098993765584617480) (lf 3326211) (lf 3326211))) (node (node (lf 10537361549) (lf 6420223621556246741008) (lf 990906273405468720) (lf 10537361549)) (node (lf 12953526433) (lf 1135012667536113728) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 990889780932476978) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 7748461250260765179916) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 1080943082923098128) (lf 9003002001051137835064) (lf 88859811084653856798556166)) (node (lf 7315628101) (lf 122608700391432) (lf 7315628101) (lf 7315628101)) (node (lf 140753663541456) (lf 990902975072010314) (lf 140753663541456) (lf 140753663541456)) (node (lf 3195245) (lf 6789203541226405904404) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 8560172037099036901396) (lf 1204363)) (node (lf 57727649128487) (lf 783712102841171996) (lf 936856481880997956) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 134148203995144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159701) (lf 1098992666073096272) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720901) (lf 1134999476013858856) (lf 9002893903664964468772) (lf 86321394720901)) (node (lf 62126769446929) (lf 981877083783987240) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 990896931314827284) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 990883183660941320) (lf 1056879) (lf 1056879))) (node (node (lf 10182981046450943836164) (lf 113255335444515) (lf 8117396148228301717546) (lf 10182981046450943836164)) (node (lf 11511308769138242404392) (lf 1080963973643943990) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925315) (lf 860285396771553322) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 6567779557548658819084) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 6863008529720864587792) (lf 7674728338052042227762) (lf 1319063)) (node (lf 47834057990151) (lf 131948912312404) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 105015709368376) (lf 16846250187) (lf 16846250187)) (node (lf 3375437) (lf 909804097791148044) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 8560235087493820203028) (lf 10000375941)) (node (lf 101716168335525) (lf 8855301932278463594524) (lf 945864780647383110) (lf 101716168335525)) (node (lf 14027448465) (lf 1004400582834143244) (lf 14027448465) (lf 14027448465)) (node (lf 8121147447) (lf 127556167499880) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 9003056033251550101540) (lf 13892706443)) (node (lf 1089973376620322978) (lf 819750795330633774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241869853) (lf 860285396368900132) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 936846584397053960) (lf 2056383) (lf 2056383))) (node (node (lf 1515669) (lf 119859854393430) (lf 97863783039024) (lf 1515669)) (node (lf 16845856947) (lf 1080966172667199546) (lf 16845856947) (lf 16845856947)) (node (lf 16443580645) (lf 107758515421232) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 765688905688498188) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 864770298930003984) (lf 1098976173398786098) (lf 6509830173)) (node (lf 127557309087940) (lf 1135039055815114848) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449927759) (lf 1004423676336767044) (lf 7449927759) (lf 7449927759)) (node (lf 3424597) (lf 6125057704176870785044) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 1080943082922860560) (lf 765702103854563364) (lf 13355901063)) (node (lf 15772016811) (lf 7084333443002902364200) (lf 1044946171472969802) (lf 15772016811)) (node (lf 119860928987282) (lf 1004418175020449804) (lf 119860928987282) (lf 119860928987282)) (node (lf 8389615731) (lf 936825693675814920) (lf 8389615731) (lf 8389615731))) (node (node (lf 82209907429036952849072136) (lf 864793387331960867) (lf 8117396146029278461990) (lf 82209907429036952849072136)) (node (lf 1387172460260261908) (lf 8855301942174068244526) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 138553297944732) (lf 990882084351082532) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 990899676335603720) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 1135039060579942512) (lf 1044942872669356080) (lf 8043618171440365453450)) (node (lf 516151) (lf 105559559422016) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 134148203995184) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 76973062094860) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 1080943082922999824) (lf 909828287046959160) (lf 1400995)) (node (lf 6241738821) (lf 122606686879752) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695729) (lf 1004423676470984774) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490145) (lf 9002758786880050085908) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476770955) (lf 107212853477404) (lf 8117369123332002562084) (lf 11476770955)) (node (lf 131403384971407) (lf 8043618178033072422952) (lf 9003056058540317540434) (lf 131403384971407)) (node (lf 12544308438262509764628) (lf 105013292957716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366109) (lf 1098959680723648520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 105558753960000) (lf 9002956955159259398182) (lf 12013707411)) (node (lf 135801968418983) (lf 9298239972726016966702) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 127550597431304) (lf 3178761) (lf 3178761))) (node (node (lf 10805813389) (lf 7600815242275805528080) (lf 990907372917112880) (lf 10805813389)) (node (lf 565315) (lf 1080977167783460942) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 97863783407666) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473729) (lf 9002839847275296391180) (lf 3473729) (lf 3473729))) (node (node (lf 127005338443943) (lf 9298239956233342550032) (lf 7453376426261984362564) (lf 127005338443943)) (node (lf 12249124504285802479684) (lf 111063492804616) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251)) (node (lf 3441009) (lf 8560090972305744085012) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 7453313349478921994260) (lf 155655)) (node (lf 8486322024707362447522) (lf 7084306414808068325404) (lf 891820485607211076) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 115455096930312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1099000918181838922) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 878301994170105896) (lf 7453313358275015016484) (lf 13624369291)) (node (lf 1071961176664227982) (lf 864783493069537320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 1004410478975811604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025498824900700) (lf 882795691481792520) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161240211) (lf 981891934036115520) (lf 9003056034351061729318) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 864791189650931766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1004413778718703654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 6567707499954620760076) (lf 3326217) (lf 3326217))) (node (node (lf 14832345237) (lf 9297915697060171284496) (lf 1098999263142838320) (lf 14832345237)) (node (lf 1630403) (lf 981897974907617358) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 882806688410271800) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 8560172032700990390284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539325) (lf 7674755343157132083220) (lf 1089541)) (node (lf 26940786647049) (lf 7084369465202851627036) (lf 9002956971651933814852) (lf 26940786647049)) (node (lf 7583965263) (lf 860277698176778252) (lf 7583965263) (lf 7583965263)) (node (lf 8121131109) (lf 122609640243282) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 864786796906020910) (lf 909817291930681380) (lf 1171471)) (node (lf 1466419) (lf 92365419888680) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 105013293449236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 93465736462344) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 113260637192270) (lf 882798992701292586) (lf 5838921751)) (node (lf 105565532897448) (lf 9298239977124063477814) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876069) (lf 1004423674591936554) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560027917512914272268) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 8855256889685120040976) (lf 9002902918560800620594) (lf 1269903)) (node (lf 13893165191) (lf 138546787582036) (lf 13893165191) (lf 13893165191)) (node (lf 8389501035) (lf 891820491177246788) (lf 8389501035) (lf 8389501035)) (node (lf 3457359) (lf 936825695555420172) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 864780748316999696) (lf 1044916484659019796) (lf 13221798021)) (node (lf 1044936279962468516) (lf 1134992876326518812) (lf 1098987168515063878) (lf 1044936279962468516)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 134153237332076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 936839987327270950) (lf 1187857)) (node (lf 3825623061) (lf 9297978763947629002798) (lf 3825623061) (lf 3825623061)) (node (lf 8389402717) (lf 891817740586237988) (lf 8389402717) (lf 8389402717)) (node (lf 1827007) (lf 882806686598234120) (lf 1827007) (lf 1827007))) (node (node (lf 3959660571) (lf 119859854442586) (lf 936849882931986480) (lf 3959660571)) (node (lf 16980123835) (lf 927847081992372288) (lf 16980123835) (lf 16980123835)) (node (lf 15369543845) (lf 114362027737136) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 765688909715030028) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 864770301345923088) (lf 8117450199120411656248) (lf 10805813393)) (node (lf 58829979607051) (lf 107764958093380) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194319) (lf 107759388057668) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 7305649324896429572116) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188959098322862084) (lf 1135014318145765392) (lf 909817289648767012) (lf 1188959098322862084)) (node (lf 1400973) (lf 783718702192640040) (lf 9002956978249003581520) (lf 1400973)) (node (lf 64327672045651) (lf 1044912086343999500) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255266907) (lf 1098955282677071880) (lf 8255266907) (lf 8255266907))) (node (node (lf 936836693155233932) (lf 107214866645050) (lf 7748515307749944885286) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 95663283666990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 122606553235492) (lf 794719) (lf 794719)) (node (lf 141304157569216) (lf 111057922768904) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10478164982626875818004) (lf 6862891436130552741904) (lf 108858899480624) (lf 10478164982626875818004)) (node (lf 1564847) (lf 981890279936835648) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 891817741525762098) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 8560090967907697573900) (lf 3506487) (lf 3506487))) (node (node (lf 15369314469) (lf 1080943082923016208) (lf 9002947957855609290808) (lf 15369314469)) (node (lf 7315480589) (lf 105015306240008) (lf 7315480589) (lf 7315480589)) (node (lf 111225898279995991998988336) (lf 122608834936902) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309923) (lf 909808493555744788) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 8560117993903508357140) (lf 1138821)) (node (lf 1384489) (lf 756690505747988508) (lf 8117477227315245695044) (lf 1384489)) (node (lf 114912858300559) (lf 122610311200776) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 1004423677142073424) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957195) (lf 92369916166184) (lf 9002839860469435924516) (lf 1140957195)) (node (lf 62125695688745) (lf 864783495485456424) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 90167201529864) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946329107) (lf 107215269396544) (lf 936842186350526506) (lf 1946329107)) (node (lf 8120639543) (lf 8855301946572114755638) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 1004423674323501094) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 7674512144379207122956) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 7600842263873569800208) (lf 7231952437086679138354) (lf 270359)) (node (lf 6778691653) (lf 1080977168320561230) (lf 6778691653) (lf 6778691653)) (node (lf 1925227) (lf 909832140437930040) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 7748524300655548481548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 9002920916466635718676) (lf 4630585349)) (node (lf 57727112224777) (lf 837755299040804892) (lf 1044942872938086468) (lf 57727112224777)) (node (lf 62127843434513) (lf 1004393985764278284) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554908754148) (lf 1044956072647655516) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 107214061355054) (lf 936838889694953508) (lf 5301739535)) (node (lf 63225878470707) (lf 1080956277062631464) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321755) (lf 1099000914557960212) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 114354578391048) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 113262784872526) (lf 9003001993354556440618) (lf 12282159251)) (node (lf 67623924883483) (lf 864793388808405050) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258149) (lf 122606955888682) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 6567788564747913576460) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 837748701165731856) (lf 8560226096787239862322) (lf 1564823)) (node (lf 1712327) (lf 138546787385430) (lf 1712327) (lf 1712327)) (node (lf 1957999) (lf 909834883244310596) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 9002956940865608237068) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 107212048072720) (lf 6789149506826970382372) (lf 1543577607)) (node (lf 1400875) (lf 1080949679992864796) (lf 9002947967751213940810) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 1004411577950584844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 738667307118723080) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 1098969576328527910) (lf 44531361882121)) (node (lf 7852154901) (lf 8855274920576303972398) (lf 7852154901) (lf 7852154901)) (node (lf 6241820701) (lf 1004413778584485924) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 990893079265738760) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 131952334995552) (lf 101162317971504) (lf 10537361547)) (node (lf 1581213) (lf 9298086860234290741312) (lf 1581213) (lf 1581213)) (node (lf 7986815079) (lf 120952655151152) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 882782497342357516) (lf 3326251) (lf 3326251))) (node (node (lf 12953329809) (lf 8043708236831480463376) (lf 7453376419664914595896) (lf 12953329809)) (node (lf 1053955576127045770) (lf 122604941836296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 8117306064141126238228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188972292932182020) (lf 878301993364799516) (lf 1044925280483147812) (lf 1188972292932182020)) (node (lf 26941189349415) (lf 819747496795750440) (lf 1044949470007853136) (lf 26941189349415)) (node (lf 64327135158293) (lf 122604942622732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 801722100888010760) (lf 16980599003) (lf 16980599003))) (node (node (lf 114359947894924) (lf 107214866743354) (lf 891803992932794406) (lf 114359947894924)) (node (lf 93696104730988573316399126) (lf 1135002771931168814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 860280998456541222) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 114356457701384) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 8855139796094808195088) (lf 990902974870536240) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 1135012667535917120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 945860937054306354) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 7305739392490930634764) (lf 3440955) (lf 3440955))) (node (node (lf 30239724216359) (lf 8855419019271705673744) (lf 9002956965054864048184) (lf 30239724216359)) (node (lf 7315628113) (lf 122607894986760) (lf 7315628113) (lf 7315628113)) (node (lf 1153054011731804368) (lf 936859779543466058) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3309929) (lf 1044916484390125588) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 7674728321559367811092) (lf 1138823)) (node (lf 57727112241189) (lf 6862972507520915324956) (lf 7748569367438147846212) (lf 57727112241189)) (node (lf 131405532717199) (lf 7248535560) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 114356457824336) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 107213658783784) (lf 8117450188125295378468) (lf 86321394720907)) (node (lf 35737416572945) (lf 8855364989270316662824) (lf 35737416572945) (lf 35737416572945)) (node (lf 138003542139083) (lf 1004417076045676564) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 882796790993436680) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 46731190509573) (lf 107215269593152) (lf 7231952432688632627242) (lf 46731190509573)) (node (lf 8120705081) (lf 1080963973643927606) (lf 8120705081) (lf 8120705081)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 666609717912698892) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 828760195219259442) (lf 188431)) (node (lf 125357547602052) (lf 6443155540) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 7674755338759085572108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 878287698908119056) (lf 936830093601931284) (lf 2483200005)) (node (lf 57728185999369) (lf 864776896133988380) (lf 8117504250012521594950) (lf 57728185999369)) (node (lf 62128917192721) (lf 122604942131212) (lf 62128917192721) (lf 62128917192721)) (node (lf 16913440996) (lf 122610311331932) (lf 16913440996) (lf 16913440996))) (node (node (lf 11745239183) (lf 95668451147822) (lf 990882085223497764) (lf 11745239183)) (node (lf 133602945163411) (lf 9298239969427482083368) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 105014366699556) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 134148203610120) (lf 2056439) (lf 2056439))) (node (node (lf 1515671) (lf 131954482479188) (lf 936846584397054000) (lf 1515671)) (node (lf 11585104751532957843482) (lf 864793391090106426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 105015708942384) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 7674593209172499939340) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627507527822) (lf 837748703581650960) (lf 9003001997752602951730) (lf 8191210140627507527822)) (node (lf 15638077637) (lf 9298239996915272777818) (lf 15638077637) (lf 15638077637)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 1044912086612508684) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 89619862126608) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 8560280153176907939914) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 936825694683004940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417144) (lf 828739301008310280) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44533509398537) (lf 107214598307894) (lf 7305739406784581795878) (lf 44533509398537)) (node (lf 7852040213) (lf 864786791604420654) (lf 7852040213) (lf 7852040213)) (node (lf 139103053766813) (lf 945860936114782244) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 909834881834975240) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 138549404860512) (lf 936856480001851440) (lf 14698111123)) (node (lf 138551351525532) (lf 1080969471202066496) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040927463) (lf 7248535600) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 945832893065068556) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 9298086833846011674640) (lf 9002902921859335503928) (lf 417827)) (node (lf 6241787979) (lf 90166329114632) (lf 6241787979) (lf 6241787979)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 747678905225494548) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 107212853379100) (lf 7231925407792333471780) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 819747499211669544) (lf 990907373990936658) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 860277698713649172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 945837291111350280) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 927847087293972544) (lf 8560226090190170095654) (lf 5570453523)) (node (lf 101717107859607) (lf 95665565466670) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 860285396503117862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 1044956066809085960) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 6715371526736136437776) (lf 1044949469739221040) (lf 121506572230797)) (node (lf 17248559289) (lf 113255469711438) (lf 17248559289) (lf 17248559289)) (node (lf 13282160193960349040680) (lf 1004423675128807474) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 8117396131735627300876) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 79172891050000) (lf 1044936275868319800) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 108864469516296) (lf 6241689613) (lf 6241689613)) (node (lf 1153054011731804368) (lf 1004423676739420234) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3244397) (lf 7231925398996240449556) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 882786898073387028) (lf 1335435)) (node (lf 31338833174537) (lf 783712103512260636) (lf 9002947964452679057476) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 134155384815624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131123) (lf 990907379560972370) (lf 8121131123) (lf 8121131123))) (node (node (lf 9731940485) (lf 1135014319756378152) (lf 9002902910864219226148) (lf 9731940485)) (node (lf 11215908654132681310224) (lf 92365419872296) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 138003407790235) (lf 990873288258060308) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 1044926379994693640) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 113262784577614) (lf 8560118005998136262698) (lf 10537312403)) (node (lf 106115288719529) (lf 1080963973644025910) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 860288695306485802) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 6789140486433576091660) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 7084369458605781860368) (lf 8560172053591711318066) (lf 1319055)) (node (lf 12027736550504854511682) (lf 8053850196) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 101162318291000) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 9002920912068589207564) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 819734300642795536) (lf 9002956945263654748180) (lf 11074117765)) (node (lf 128104447402149) (lf 864776898415689756) (lf 9002956972751445442630) (lf 128104447402149)) (node (lf 132505178595473) (lf 860288693293219852) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986667575) (lf 127550597431391) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 95665565057059) (lf 1098968476817391652) (lf 11745222791)) (node (lf 1089971177395601554) (lf 819750795464851502) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 860288694903832612) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 945853783786012680) (lf 2023663) (lf 2023663))) (node (node (lf 1515681) (lf 13087014998) (lf 1098976173398310960) (lf 1515681)) (node (lf 16845856939) (lf 1080966172667281466) (lf 16845856939) (lf 16845856939)) (node (lf 15638241477) (lf 122608700391472) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 6789167508031340363788) (lf 3227943) (lf 3227943))) (node (node (lf 4362346513) (lf 864770299064221712) (lf 7305793459875714990136) (lf 4362346513)) (node (lf 1663051) (lf 138546787582048) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1044942878508122180) (lf 7449927727) (lf 7449927727)) (node (lf 3490133) (lf 738671705970737172) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 1080971122617221136) (lf 801730896981262372) (lf 13356032135)) (node (lf 12550758539) (lf 7600842277067709333544) (lf 9003056054142271029322) (lf 12550758539)) (node (lf 133055068520594) (lf 990896930777956364) (lf 133055068520594) (lf 133055068520594)) (node (lf 8389615723) (lf 945832893064773640) (lf 8389615723) (lf 8389615723))) (node (node (lf 82209907429036952849055752) (lf 864793393975787578) (lf 8560118003799113007142) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 864786794020339758) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 1004423674189283364) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 1044942872669356040) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 138551552344184) (lf 107759387836464) (lf 1286173)) (node (lf 516143) (lf 1080969471202082880) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 860288695843356722) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 1098955282677366796) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 79172890951696) (lf 7748569360841078079544) (lf 1466531)) (node (lf 7315480645) (lf 105014769303560) (lf 7315480645) (lf 7315480645)) (node (lf 62129722499121) (lf 1044943978019749958) (lf 62129722499121) (lf 62129722499121)) (node (lf 3514795) (lf 765693303735009300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624254603) (lf 1080971123422527516) (lf 8560090981101837107236) (lf 13624254603)) (node (lf 131403384938639) (lf 837761896110571560) (lf 1044956067077619804) (lf 131403384938639)) (node (lf 65426781003847) (lf 81370236190740) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419804) (lf 747687700647411720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161191059) (lf 107215269298240) (lf 8560280133385698639910) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1135002771931463726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 882810541465698342) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1099005860212703240) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 756683907872915472) (lf 115455969345584) (lf 121506840682637)) (node (lf 581699) (lf 113257751412814) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 122607492759602) (lf 16175145191) (lf 16175145191)) (node (lf 3506497) (lf 7453367388276404027404) (lf 3506497) (lf 3506497))) (node (node (lf 100616656707719) (lf 1134986279257047056) (lf 7674737355146901635140) (lf 100616656707719)) (node (lf 12249124504285802479628) (lf 122609103093768) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7852679219) (lf 111063493083210) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 801722104780570644) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p35938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c841ad81470e5205a4053808d01c94ee68428477211d0a16102820b0abe0a129dbc171036d4ed601c8392a76714f42c693b18a2a18c23a2c8130e894ebe3b387c58fbe1f123b2c8130ec94eb602b81b6a75717242f853a9839603b27eec205040e003428481ea90131e344044fdb9fb63f729d3c057274608229d2c05f0aca0ea29d1c0bf017600921c9c37d07254e8628b801b0411439e27386df09ed117e1c5845e9fb74e847ed847721cd4e86237846b1fb14e7e2629374a73b06ec0a38166a73711bc910539988ee11bc91153978dae13ac9c884470f921f2c41588210faa1f0427b818f09094e5636b84c527064e4e0de87e102ce1c9e3c18726a6eb070c9ba5391829619a4223848ea71f072c0a044fb89ce13ea9c6c5c50b8614929c5c365025a0bfa9c4c1bd098a4e1e27386d709ee193c9c2c7d91023204c408538389ce06f426284f6a703156c2c6537f87be0fe47cf537da08a48b42369278a1fb1abc35b869688bf185c22f4fdd9fba43f423690ec995f32bc716846d1b9d4dee8b08ff308da460222fc10908bd4de626784c114a14dde37092e126ce14929bac4e70dbe13dc9738370891b0524223848ca6e7066c0d28140a6e3164c039850704aa1fa43a7c7750e9d4dbe0d181b102814db60238396a6d703fc230536989de116a9b3c5630abe1b229b2c1c502814d8e14a8adea6c30e2c07f845ea5c31b84970535f8716117a9aec55100a615e49adc06b26b31fbc382c7d30e094d5e0ed855b040d4d560568274a6a71b343118682850f0d9c14353518a5a15e29a7c0cd12ea25ec1498982a6930a0c2e6c5d10b9a149212bc1d500e6095a7cccf9926923e141ef8fb2a6933e649a483dd1f114d362968392a697076411e830304194d261f18f999f3a3e641fa8f7ea68f4d1c75580cf1e994d1e06980d71cad4d1611a821b1e714d0e7508eb5043a3bf29a0d0c30446457299fc3e507c248aa99ec1d500ee095a3c6c7d30f194cee2a3804703d54ce62a286308e371f4c38d53378d2a18ca38ec7750e394cd61fa83f71cc929de2b28a76a66704640b353318b6e0d7c14a80ad04e51fee40f88210ff54cbe369836ea65b139c36d843709f105be050809b02de015c012532b8e8e1cc2994c38709e20ea2077c07704a903a6077819f01d14c9e0ec804303d54c96147829913194c8e99185390a6a48ca991d09b0a624272990c2270436414298fd063042a430a231c10908c50bae1ae82eaa63b1bfc3c352e586b24b9298dc38700b2030c1d45319804a4aa415b8302a62f01fc1e6531582a6053c1e6475190561d42989cfbf042a3f5a0b2c4e709f20594988c7d7261f2084390466b8cda19ac292530d816e03b2985d069218e085475753098b321752104c1db04114c1e03f83ce94ef076c53b5305a2f20f7c8b553039f2e487497a920a9f2f3e5c1f083df1f4d3e5e92683f91f2d4c062ce83cf0796007c3388524a5ff08548574ee59db23bbc1ef8ee486f30d841bc52fd8a7a163297dc19501b54be60e780eea5ef052424852f587ce0f7c7c052f38b6e0a3c2f452f180fe0f42977ced91dde0fe472e52eda5da48741fb8fa6a5db0fd41fd8f80a5d73e8c93583f924314ba627381c325ca13e4973c77f0fbb1f7c3ee52e583860dca971c66902960cd2970c5c30d914b7e30b8109057d4b7605b92db839e039296cc6070c694b5e2aa805507494b5610a92d383c64b4603492cf8e661bfe40d86fea59b17242fa52cb8dc21a5a964c22f03c54b1e3758784a58b08a40f147f790161fda961c5210a1a0e5a960c6150cf20b02394c1bd033213dc394882b0fa91c663fc8718a57f171c2fa52bb833e067414386bf06094ae62e48286a56b195c3b1882b10194a8633784a48bf30e2495045f38be61ac42fc52a18b4202241e7479181f603e40db473ba5761cea065c0c901961e4413492b925694a3e1b382848f6f13c42e9842082df05bc0bd809b036e03e40ed80a5004a05bc0bd928e8e87077c950441d89e2107237bc6f70e851e663e987988f23032c3db802d00523c940168029005e0ed479046eb8dd61e4295ec791257720643f547a190021e82959c38525654ae601683b520d11d1e40c8746a56f0f8c8ad476b8dee1daa3dbc0c9256e151c1c28027072d1bc637887b68fdb15441d146ef8dde1fb23c9c6ef0f254ade01780291e9d4ad6017802d20c54ace2a1839685030d9c140473d8e7a206c3a452b190321cea3a5c80b0e954abe07f8122a55b037c955c7db0e27200438952a9826204bc0124129825604a401252a78cde054c25252a5815a0a4406e4a7780be082a37dc76d105620721b8c35906e11be62db84310db613a405681c109f21f543ed86fb0df21f2438987ff0922036c1f385e68c6f03f415f46338c6e1434319430d861a0c5c185831514ed0c369528b11061a2a3a952c30f063229b2951c5e10bbe47da950c0fd0c1a0afa94fd29f23ba0fe48e0529f87ce0f848e5529d88e211948f741e383a2078a94dc1db0a2a0ad4106483d907a244c4248295115520f641e88bd0522217a94cc0fd004a1484160529785264a5614e898a907b0a4c14e883ca5271ad4359929180ae4a3e02d81b6a51b0a4c14e8998a51701041cb5289807a048a726d2891c9a00a40168f029c9b4a2473480331c994a260158031006e393a943c1c306dd) (ReplayFast.packedGroup 6 0x162c9d55465815a0a4406d54638faa13d2a30c4cb28bf1b4427c52f38fb61ffc38987d50ea20a6c05685b725e6208411180dc866f051c3318336a8bb070c36f84faa8b7201c3bc54598242047c01253dd8db64f74996545783da0922a2ac14728a705a498787d709e9514639c878ea89f072ca1b944d835a0502a25c66907821242a24c09f01d1511e9548304a88b02c420454438cf212a2a20c1cd064a0de2a1fc14502cd50f604f8099004950ee27184a6a87318fc0938486a86f072c0725435886e0a749ff5433825a0c0a9fdc5b527f550c614880ad285950be01e80a4a85b0dc4a0580da857319cc15c542b816a03b215cc15505720d0aa09c5ab0d9e134c0a4866107821a14a098490a8531a14413c727104d509e21194258b1617caa11c26104d55086127826aa83f04b4182541da7ba13e297dd2fb02d1506e2ad8208a833054c25354178b6a101aa0ac149097e198424854138eea20929f7d3ef0bcd17ae0ad8679094d17962f5869d0bc9501ea0394118efe1f7427d540f8dba0dc2a06c6850d46179aa05c7150efd502605b928ea80f1b7c1b85405a62205a2a01c7dd0ea5500605b93e6a7ff1b7c1b893fda5ce13e29fdc0af080d4fe63ff85e8a7ef051c0b453f587d63d3a9f9c169262213e29f8c66f094d20163c08804a7df4fac27d53ed8b6a17a29f5c7dd10054fa605b825927cf172494753e58ba64a3a9f1c5c104e94f86378878aa7bf1f0c24253dd8d0a4f6e40387d6a7b3088c83753d78efe1f7487353d58f1a1cb23a7c74f0e5d4f4e02193d18a8207aa9e7d14f22820fe47a653bb8fca1f529d3c1c906f14e5e379872ca72307341bc52ad886e4ab4996537783321fa29b8c0db0bce1c5e38b8804a6ab171c20f534d8cc2204a9a5c5c70bed4d2636884cb2795174614392b90ba2163299fc46b1fc94cbe22085f2a64b1ffc2f353218b920a0a98fc3370ee61f8298cc1090c2e0b02980c00d0032048a97bc1bd27754bd60ed937682df00f40b752ed83aa4dc2975d34b04114ba61b293188e53139c39446f9895e1be2142c1db05094b8631d9396a5ab0d9c9a44165837a0592962c02d25a94aee0ed93a6891b13a424652a5a6424c7a27bc6d709ed4a661ac92e8a50f4bb4975483383be4a62418c4e9272120be1f3933e905b00bc9a6482b8cda4b821cbc389072d20861af9354903f0a6c992481b86b24cba077c59701dd206637285f4902713a497b480b83424aea3f6c37f0fd920061ec92f48fbf0e2498047d38a5e4b121b9c35906e509ce1af827284a70754129425583aa09523e7c1bf254913e627384f8873f0dfc1cf43a586fe0e92176c35d05d907de0e981f683e7074c0f941f583a607d20f8c1d303e109d61af827484e30d7c13842ef86ba0bba174c35d05d10b9e1ae82e686670d6c199427786be09da3c1c359250d0dbe1ac836e86db0d641b6436b86b20daa229c38308a50e861bf83a087470dfc1d1444f8706113a22bc38308ad11461c18450892313a4248440789da101a395c7830e551e063c187808ee71e0c3b947698f061da23b0c7830ec11d563c187548e2f1e0c38b41998fbe06623dfc7df0f7d1c963ef87248f531f7c3d447758fbe1f3a38ac7df0e29002e3ba800a8e731dd439c47078eea1c1a379c7d30de51ec63e987b08f731f4c3dc47ff90021ffa3d3c8010f4d1ef640987bc8ebf204c3af47c390261f0a403c821103d1f2e41087ca8f7720843dd479f90421e7a3f2c82b0fc91f2641587c88f4720ac3d1476d90561db23b1c82b0ec51fe63fc88068f5f202c3d7475990161d62385c80b0e151eb640d87ac8eaf206c3ab47e390321f8a374c8190dd11ece40c87b28d5720cc3554829905a1aaa3f4c8310d551f9e41786aa8fcb20a435545078fca141a3f1c7e30a0d1cbe3f485068e5b1f9c28341998e5a0662395c72f03311bd6395819880171bd400546f38de6002a376c6ed00151ba6374800a8e4306f427384f90fae2084390814702ce207c33186830faa20ac3b682cf06694f3602293c686630d6c198433586b60cd219bc35b066d123e274848e890313ac240448589d61212241c4eb0905121e2758486881313b42044455870611529e5c4e709ed13ce27384f289eb139c27a50e78386439a950c4ef25414a2e1c2928aa6db0e149b6536b87164daa996c1c126594b9636f92e4a67b165c99e531587124c5298bc389262d118e30b8462a5e30e2497852c183be4b02971c35b25c54c1e1c49306a5af0dfc96b52c380824b0a95cc36725714a9e26b92a685070d9c141428986ce0a220f5c1d903d510862788420a7930e2494544a189de12829e3c385072d0f4e1c483d2879b0e241e643cb87120f2a31bc1df0c6d106e278841a883313c420c441f89e2107a180c36506010c161b28304860f0d94183445b8716116a1a1c3630685082e0ed820a840f076c103420d83b6083215dc1df05750afe0ef82be88bb0e2c22e420583b6081217fc36505fd0c0e1b283028587077c16142bd83be0af2160c1df058109860ee826087530e1c1d443cf87120f3a1e8c38907a111861c58460895313bc25444a589de1292251c4ef0945129e27784a6a74b0e1c9d2536987164da29e2c545264d4cee0ec933aa5bf077c96f53c3808a4aca9e0c53d0c614efe1da80e8a77b03b402b8208a777139c27b87d71042)) (q (ReplayFast.packedGroup 6 0x1bac3f195470fda34ac2008591079e3492aa5c7eb0aee0b3467183b50bb63342aa3c55106fe551aaa4c2cd198d551e37587e30fda165c2c984012a8b0f3c6ff554398362f541668be6aa83164c3f15537a6be54c600893c6aa5f1a543174c01980221726e9c6f10f2d1be60a586690df135ae06692d2992713b40588198991b1e4c3764c019ad654a436281b306ca0d9c9b693c7001a003c0088027008a0104102820d041e144c28a858318020f3c1da841e98030d8c1b282c32a5e32341c0807519263004a9883b51ba530061da8c0099270ed46495531aa620ed4668553180a60d8c1b282c303a254c437480f501e635be9af8d6eaa631cc40f182cb0a5e35e26b5d52906c61b140d9836506ce108c20f936d278e00340078011008a010410685130a2a0f3c161952f07b632366468ccd059635aaa97cc2118720b2c61349d393ea10944e9552986ca0d9ca10c56500be083268bc3cb079a144c00b820c9a27005c0524d1183060292684c53f2799340e20585f899ff15441cf4cfb89264bc267bc5dd0b5933ce24984d899df150c9454cb186c60d940848617058531e629f928a985b0234a104bdb8fee16b23aac7550d55217642e8c79185a00a45ed4c79aa6209a4658485daa6e54c4658885d04d20d546168cf31a2631e4a988cb12a521b140d986b5034233dc67d824317b6039468885f1019a17744b7811913b92176a9b8d1318f254bca988cb12a520d8c36281b30d6a06841b0835702be098c1348cef19e630b40ea80731a2e1c2467b8cfb04862f6c0728d110be203342ee885d07f20fcc3748cff1a12014c1d58d0299ef0d8c1b282c705aa33da68bc073012a03345ed4cf79a2e33dca9fc60d057954de6899531196254a40f38269185a0fe49e68cfeaa6354dc67b82cb18f20b14a98553d8a7a18d2a9dc185251154e62a88053074954de1b18365057a52e43068c7905ae345aa9ac36306ca0af415d95338a1a00440f5552f86c60d9407880f3057633daa96c60b26d554a6a948cf706ca0d84a978cb1058a54b2a97d52919ee54bc68b82cf059231e4a98c13d19f554bea948cf706ca0d849e28c79058e54b61938cfaaa5715140f5552986c60d9415e82bb29721434306801118f207ac68b82d7196153462db94d0a6ab10fc9aa552786b6198c3f2542d8dba06fc14e942caa4b07740ed8282aa47070c0e089baaa431b94a204615888e0f0425a92508c23185430842e98c7a0aa418782e88d0b198c342551fa012479c16b9088a93f00949d1949e8df30a5437c4169812606e40b45471816251c2a8ec6af0d7e17c2a8dc4b10cc21b440de94b528c154660e080af298613eaa8bc15b0cf21292a5bc6d1296d545605980b50049502ea058372aa27051c3318334aa231b4425884f8aa1f12bc1e0842524914a4e3589293050d54360e0842d2911542e31f812705d9542626581688edf1d943b7542989a650a2a83d1891dfa089c85d5505845641baa81c53b072554069ed8686a9ff53fca80908b044e4532a80c235045e4182a7fceab1da208a474254fd87760932a7dc1bd029212cca02d40527954c7e0a381bd28c2198c98f54f98c424e1aa7bc63b24b220543ee87c509f6063c24253ed8ae64fb292cc63b0ca5041e7cc882f241e0fe492c4103820e040c0db54f5898e13242578a4ca9e7131c26484c1148d53c6a7889f7084a2752a78c43308522e2aa77c36302a206da1d3c0c10b8e0e9a5bfcb7f085a277aa75d4eb17752e3ea778bbb13f610b45c754efa9de10dc2178b8aa9df27dc21589d4a9db174c061841e9013202431654a9824e52a2a75c425171d53a6a7489f7086227eaa74c433086a2eeaa73c30b135153963068634a9c706fc99886dd0ea21ddc1b954e1829212e4999532589a616ac36781bd08625184992941ca6e306e4367809326e14bee0dc87150e4a4beaa6fc093037210cca3094dda556036aa6dc1270c7e06643b382eaa9b302fc1018286a98b53140ab82baa9af01440fb54ab8ba652aaa6ac281035a0c1aa62d2df298a0af2a69c1bd08625182a68c2950bcd533e1668eb6a99b131c2698a50a99716aca0e54c98da21c82a63c66116cd531630a84a4a5831adc9608302825f04bc17f54c3880e53063d387daa97f0bfc32082c0a97b0aa497154bb85520cd2a5cc0fd057552de9e594b5a7b61a0aa59c0af015a2b92a0ec6d1283952c69ed84f8a95f4e8c14354ad87160e2425154ab81860a1aa54c63f05d5529e3158119208952960ab81b6a947069c20e54998d5e1ac4a4c54a1904e05a2a14c1470cc650a40b453258fb61a8c992472189961c82a4fc25b251d52763b687a3066a101c0a183bf094d526e3778506a92f07e414182810d7e525aa4cc1f9050e525e0d68304a7cb030c9f254958de61d32a1fc10f287d524e9ed93caa923069c07653ff83864ffa982d30522ad523e285851b0c69520e12f9482874f0e9c20f548d8f961f5aa45c1690e4a1dfaa44c0af01b55146a288392a6e316ac9b854878dc24b32a42c20329070acc012414d829a053c01254818c164d82a3fc7cb0f4951f62a18634a8f71b842c585f0a8f31b4ca1654779eb23d3c1ee8f52a8eb0f848af5473878251c62e084068c231844364546f8b8209caa36c57928d71bbc3995469a8d20fdc1f29154a8d3456c1f0916ea6e302b42db9370a8cf) (q (ReplayFast.packedGroup 6 0x32b423580c7056255860288bf6aa8b0d8c1b2953eaa53007415d5451856208541088be0a6a30a9c6024dcb86c60d94a5c4d9588d63652698c36306ca52e46c48cb106c60d946988c991b9611aca9f8cac9b9700ec1c9878f0e721f4c63e4d319b1200ec158855306c60d941b382d705760af400e85fb0a3618341308d311b961f4c6ad4dcb86fa0ac40e987310fc6164c7234d89854e0d8c1b294b9180a0b5c6414d6b8aa2014c2bb8069085e0e8a688c5510bb615da600c06917fb4d642bb485d90ba00bc0148c4490bb2fc401a8bca8a9715442bb42b190ba0d941b38c0105624d5c11f854b1b1234445fe803b005e2f525fec36506ce156c1068019001a4d5c11f8d6b17fa048a6b5c36506ce156c1068019009600349ab820f0a760b146f48be71a6a048c0c18d6b187134466c48d110a960d941b39357047e33046e58743058a35826c4cd890a95386e07a8e1a9b13362416882c51bd2320270dc36306ca32c4161860d1c51378e06380a49b130d941b39357047e31dc1638de9197934462a5836506ce4d5c107823f2a5234446c4853705a6331c5ea8c77005e11dc6d3d5571b1f4c741c94d118a960d941b39357047e34446c4c2d3198134461b283670ab6083400b804b001a4d5c107823f1b12344423882d319b5344629b8d8f17ee031c68882d3196e03346134d8f85a62f526c4c36506ce156c1068019001a20fa6c2c03b1acf51440f14bf7805e0e4c98e8068907f061c091454b86ca0d9c9ab82411b0a0d941b39357048234dc5f5823f197e00ec107855b041a012c29d81e30e6e1c1403480d707763642158cc0110ba54a41b283670a9655846df883f2aca083c11e8d851b1237a41be85511abe075c5fb82b10b1e144c28d87e3041a181400c8da6856354a46c48beb00a6075c6c2802f06fa0d941b38de31b121bac1d184010e8e075c1b1836704c2359c1e78d1f0fc6363c03b933d05621ba26f1c071002e007410685150dd203dc6d3d35f1b292fde3f58bf69acf0d8c1b382611b12347c1d1859708020f3c6c74d418f321cb23a7c5970e9e4cf241fc1db06ca0d9c41f8fdc98971e3c383806a907f369c41f8c4b04d22f2a625c3f9182920fe6f495291b7e1b140d986b5034220fc6a08d670be2378c2ee826901ca312c066884586c60d944da82a9134d20fe6f481e7041e36fc6d39561036606841b2836126a234d413480e51872386c066883f061621129a8cda72ac236fc10781e703ae09a470dc02f036606840728e1b186a4d440298551005e0df431a85fb00d61bf438386eb0fc61fc41d183c30aee10042ee9544aad300bc9ae535198e219349ae4e1b80a61544017956926a215dc32685d700d61bf437583a30802109c1fc83e12a8a110c70d554586ca0d9c31a85150a36083400b9544aad300bcab1d5510fdd369e6df95291b4e2fc402982372aca558c69d87ef0e0a09a4622956780525552ab2c1db06ca0d9c7ee5563aa52369c2a88d3b041e55842bb85dd1b892fde6ce8d890aa22fda6dfce3d1b7e0fe41348c64aac355846df85331c795586294852d1b89152e600854b2abf557c297852d1981557e6df853b19c1152e600854b10b9557614e829515ad5566249845aaaab033403455538a3618c25fec1870306336c1fb8c268fdb0d941b083268a97152c6f48bfd0fda3384aa6c2cd1af11fb66f4952906ca0d84aa68cc719c632f42ff82c9197e2f543f6820f064d55366f49529059a55546b34bfd99820b346b047ed8aa2075c1be83df199a553465a85932aa61cb22a5c54b17fa1fb2aabc05300d52ff6a948bfd180a37a465e955580762f9c11795469bd30d8c1b283671bbf0af415d851500320832602c36306ca372ca9f8d6097fb0d8c1b28d672a7e37a23f6c36306ca390ca9f8d788a971fb46df8c112a52377c0298ce1007638f41b283671aa6089c0f187310e6e1bac3828069018e03341fa83df18ca38bc6fc807f0a9608340068bdf831202922a5c5130a964c1c20083a28fdb555caac8bf1182a0f7c5fe954d0fda164c5ef47ed87be2ff43f685fb0c0a0d941b38c0507ea0fe4605955517952fdeaa48d368fdb0f7c01d837d2aba075c283872f0f261ce43f6820f03c51fb6a94836506ce0814103804b002e144c5fb8bfd079e10043f6555daa5215445fb555997aa555e0eb952906c60d941b39559041e08bc10282071982331c671804b002e144c28a854b06fa098465a859307be33341e784010fda1e4caab8506aab354a4aac8da7198e378c01d952903c61cdc39987050dde55742ee8d40aabb0d941b385770a960834aadc04b00d55566aa78cc119c60f7c666855106fe075caa68cb50b26554c39685fb2aaf181466b836506ce0fd41fc8cdb184e5556249807f08c20f4400c85130419554e017955180a634926b7c02f00a635baaa7c02d2a8d55361b183672a9716840448260aa9317742bb554780a6550e0f18d6f8e6e3496382806a98032174a94836306ca0d9c60085090a4e142c28685470a7e150c103820d041e012c00b801904c20b0caa18d251bd2390c6c08ce91c8e34c41bf855103ae00b42c981e30e621f8c302935f1c5134961b1836505860d9c1308d251ace32f46bc8d1d1af60dfc2a881d1005a164c0f187310fc617f46b74d25aa9234941668ce09a4b0dfc2ff81d706c60d9c13085512a96) (ReplayFast.packedGroup 6 0x36d61348c6e9acb09a461b4d23895e2ef262cc25704d230925dcc3b518b10f962578bb884af0f9412b8d232b560fe46434d2398d2095c1f295ab2b5e563c29495b309de13c41fc8d232baa36e40ea80730b260e0c6b283f30e121fcc6da84d909b62fd433d815f005216b4ae68094abc3031c22155afab565782697c6291749322e014935c84af0f9463482570a5a56ac6e4425798d20f9465595af1c4e56cc6978e4b09de13c41e5858f2b56372401a82570f0a0e4c1fb846b191638da12bc1d504ad32d61378cb4abc700740914e4b89e2154c2a88de684af0e0c3a387e304ae18142fe83291afe56fc72552c580a24b126b2c5930e8e1f8c69886050bfa0ca46b295bf1b9d57861fc83fb1b791f4e01987d2ab3f151c9b64d45966a0a545644c8babae392a4f7cd45011a06d40d184ef1be203ac06989ee87cb322cacf83e4abbf154c028822303e927be4ee89ef088e279a964c52f2591577629781e29bcf379c9d28d14abaf061c27795acab97154c2a88ccb99664e9466553d783861b7c9eb83729c8313bc7204c8b99220f9c6554c7b89e2154c2a88c7b274a322a4e7c403019e273a1f2d5cb2bae0f941da83f11be1575eae583f72bad576e11a8d4cabb3108c1de55d787ca36c2aeac4f10aa615446d5cd01274a36aaae9c2291a7d37b62788d1b274a37b2ae8d58f1c41573e2788bf70aee573606385d70885572e6fb83e71c6d572627885530aa2571e68793a51bb957161f08dbcab87014460755c1a7d6179aadfc60d2b7b03f416055bb89de13c498b47e790221f9a720c69509b1385602a8555074537f622e93690032145499449cf89de13c44e68447139d370e9c286568deb1f0c37a4c6998d237f47208e1507be370aadcc4ef0312136a70ac3b51c2a31a46fe83d91c81122e04681a3035613bc08681610316122c2348a40ab5f13bc27883cd0796007428d846098d313bc27895af262e31a2adbcb5b174a0a4c57755b586520d5aad9c4ef09e202242d083d2ab63183416055af9c820fe4ad58dc2ab5b1a5426f55ab89de13c41e683cb001e142c9e355a98d3a13e2ad3c8110cad56962779586a8df02c4a3755a389de568626c835509b5567e277818709b5567607a85fd272d566e9c284f2a7f34fe41b955998c7a4e22acbc6db086e4cb4acad3eb0bd14fe69fc877ca8b7070c36f86610962206ca2d8682ab2709bc0fa559189de17ec2fe936b18b9563e2779588ab1b11dc2368c7518ba562e3059368ab1303fc22e55878716118a63bc57718ee01a2ac2cc4f274a30baac1c6d10d0d291e52384b1148151dea349476ab03131cabfc653270a4f2aabec1db03b2091aabdc43b083d55e627384c30c4213dcabbd3850ca555d61918304aae7040c9af5571846a5522ab7c2f125360afaab6c05503e955ae2ad8ce89cdf39bc16682cf1cd139be73782d71d051c3638c870caacb0ce417882baaac319bc25055538a2a082aa9ac3b50be554be2d083d0a8f314a4688946b03c5514611a9072a7ab04fc09b81b6a6a313640a984e29c5313642718e1f82a612a26c4c339058136062d285769ae7154402983a29a63164c12b4ce985e2082a66dc55329ad33462a88578999b0bc415f4cbd806600b472c4cb583ea0a8c658c7590e7d32b61b18361030e32c2641c49326d532061708c3e98432af41d88c21157a320c1d88c80993b2f443294c81993a32b46404c9d996a333465e8cd11939320e55e83b11ac20b2c6414c2198720b2c6104cd787be31aa668c3f5194d320664082d71b0132b616682cb1959333665382cb1af5331e1708d9c997b0b2c1fa8d72996b0d8c1b0818919631a541ab4c77852a07d25e8c781102d2af61d88cc1197a2af465f813d18ee309c5e882cf19d12f461b1836119c632c41ab869517a132c6671818917a30fd466d4abd984e0d8c1b08abd19622f4466b846d18ee060c1ab4bd199620d8c1b08bd106ae062466d4cb1997a32c466b8bd119b61a541648ce897a311cc63b803d17a132c6235846519d21a5466d4c998a16554a5e8c183255d2af665e8c2705620b841b2836704ce32d465b826f15791c6e0df947887631c6c5e88c990762309a3dcc78b07250ec66588cd719820d8c1b28367057652e415e80f1003a31dc2fd851b04c232d467185930f720df415881d30e5a15542a983eb198e33841d88cd08f7311b43dc845509120f7c9788ccc9933551464c826918e132666e58c9905aa34c264ccdcb193234c61348c2099330d8c1b282bb057a146c1b3801d04c217eca9a8c9917a234c41348c449a6311dc134837d0562074c61f8c310486164c5e58c65105a154c9ea4c9984d231aa602d2b103e92f465e885370a6237125e8d3510a665514723471b854e1c6c29d853918091c6e6988dcb1b122f4438d8c992a8a31c264ccd891b9634c45e8871b05ae308238dcc990e360b5caa28e428e3732c438d846d08e611dc7148e1f0a7a306e306952e8e371c6c16b8c1a9c37004400e80a498370d8c1b282d12ac91c6e1b2836105ae0c9c70d954500760ac41078c1b00a2078c1be82b103a60d8c1b287310e6e1ba438d8071023a057c15d8011014932666588c992a8a32b42358c7d00760ac41088d669c3703c470d4bd19b12372ca288bd105ae55140638cb1056238a460d846d2ac15596a9f8da297a32f446588c992a8a)))) (q (q (ReplayFast.packedGroup 6 0xe941e38d010a5a11e41c9878f0e0e113468d84630bf618d42a28cb317ba3244aab4463874a0f1c680856908f214b41c987850f661efc2318d0d08aa1e3c38e84ef023a057c25e891d09ba343a48ec3a5078e34042b484790a5a0e4c3c287b30f7e118c6868455089a346c25e86951a1d11361e38d0108c634342fe844d1a0e0f7c68a444d874a01341e38d010ad211e429683930f0a0dfc02795b319e21aec68a43c788c634343df83a5009a0ed45ee8d0b005656ac68383c70a5234521e3c05306fe013c27784f1080624745bb8b791ae611343cd879300160f1c283446389de0e2c2318cf92b160b3c68d47bf89de03d40798d0d2b0e33e223cc039007607cc659428585e21b1c0da8284874b0e943df84792b1611cc23693371c4111e6ac58db908d211e24e7c42715291efe3df83a5139e0b5c6e749cf8f7e0e9408684ef08ee32bc1c5846317f51efe1d287bf139e307c662847719d9307e08684ef255a31ec23b8caf183e346a63dc4ef1a0236e460fc23d08ba54cc9b44bc98a1a07aa4e7c7bf074a562c6dc8cd91a1a4ab4ac58545047a07ac01f8e2707f256323dfc3a508da11a42378dcf08f34cdc6de43c58a8a18d21d2c04d078a151c28693690a8631ecadc83a4878b0134277936d17924a2c1d2953108b90e961d28c0908de390460f43a5821a3934ad5838d036a068c1d28c2b199e33641da80e7139e33521d2c05309560dfc02781d10a5e08bcaab935d0dfa1c1c37587f11ae60e942bb863b0daa0b5c16881130ca61ba440a87bf08f211243f183c5266e381a5e4cbc9076a321c2348cd91812382c117802d00a601ac37e86eb1ae6100cad58df2990f0ed40278cdf181e383c297822f0f161bf438386eb0fe235cc213857698f731ec71d846f1c4131ee23a84691c592f261c284ef08c6562c5e4847519da2fee1658d829793337c71d82cd1aed2f166b987998f321cda3c5cc0f08a700acaab404d98f6332c026852d0f16011c29393c6809b15a463d8ccb03e601342298bc517921e2a5e2c1f31a0a04342b6cdd926dd114e63d8ccb2b3e1e2c1be8bfb105a1e1c377804d009e321cab88d42809b31ec665804d1bda1514229800d2652141628a863488a731ec665856903e601346f685450a0a114c6b8838317f600ac9e3878b105a1e3c38381eb0c6a083c28a8d648a0b114c6b8846d1a4501362298d710ad231ec66581f308de114c6b884f1274a2fec026823519e9114e2778dfc809b0e1c282856918f6332c0f9856d17f600ac5e284e5070635a432383ad0f1620b43c2878f0f661c74383845308aa04740a4804c9ad32fec02785790fde1e344168d23875a1e2a665c4f1199531ee63d8bfb009e321c655c02d0a5e55c43f887392591321e2788de698f713c46a193a519e91fe6995933c8f1713c46d54789830618b607e81228adb03d4079862d1ae2185c2b646f5805a4b22142c339050918b627780f101ea11846b8450589de17f42ff8d7108c615b2027c5530aa22fec2b48c872a8215442a9804f1bda35a4aea802f178a153c27e850509ca13bc23b82cf07261e143c7878b0f661c7438387f90ada56946b880f508a6047422a815f029201342b7862d0cf612fc26f95c88adb13c46c6404f8aa2154c643813d18f635a4aea802f178a153c27e85050a061394ac586331ae219ec23680f507261e143c787890f661c7438387f708a6115408e8149009a15b42d68e4a809b01bc03581b9009e013437a8486990f15442a981b10d8213c42b48d231b2e37b495681f30fe6321c1628cab274a0c143a1c74319f14ab6086936e9ad315442a983ad255a348c6cb8ded0a8632ac168936d190d32ae2a885530ad2095c0f987f31956321c1628c4f1ad1365e2b482d305aa365a956d55b075a15442a995691bda150c31a860d1ad20b2c95655698aa2154c16b92ada55a321aaadc5692a8304f43f952ad9a0a376611e933a979311dc2368ded2b1635c25e2c4f117924e945e24d9783e6321a6c6cd69274a33e26b8c4f11a1a4e946ec4d65aab64ca25fdc4f117f64e945ee4d2389e236349d28cfc995713c4ac24c97a5621bf2648c217045e2f72643c4f12b9531d6ac7813d1b2e0b146b88c4f81fa30f60c19288986f08a41178be498671c1c3cd4c2fa7861fce3f98caa984b0bc415e47f384ae309427784f10fe60f6464b83b507be321a3f9d317192107ce13481f304ae309409e8c6903621b0462187f3060a30bcaeb8c751866193462795d718ea563c62e8043186e2c641708c3d18b303f441f4c3788d60eb46244c338732310c63487f3185e08842a981d318de14a4ac78c5d070631d432695912ad215e4ad587eb18aa16443f147f583824ab23f9c4f1274a313c6378c690d861acc2f88c370bba1544294958f18ba0e0c5e780532ae21fac37583a50fe61aec1318c328fe7563c62e84ef089a11245cd46bb83aa14a4aa041f384ae31a435d86b309e23164691867b0d2e4f141318269041e0d2c6198c6f186e56fc2c985290bba30f42d687f30fea4ac4377813d188607cc61793a5189e2f3c2a8957083e7154c13782e103e5348e12b8d230c663592ab4cc6f18922f3c62785292ad136d6131928e9acb35941348c749acb573433e8db49a47095c63486c30d6617c46b295af1a4657361348c62ab5f13bcad78bb69a47359469195af8bba) (ReplayFast.packedGroup 6 0x340484883e71e4134061fc83df1e4533f61f583f31e4133e684983f91e4933d60cd81a701c933c6919926107c23eea676c02f00a2577c64b806899cf10349834cdb838e039263bc0510f0a1e3c3c392b10e0e1bbc63b4cd9823205920b7c1db02dd3356ac595728e9f0e043a74ccfaa4a527a665c4eb29b533160ef9484997b148497443a5895a0e9265dc6cd2af132ce2949570995f10b4a8c4cab837a5422649c43526e132460df9430990f1344a5346c7820a1b1a2b6c1bd0ad911fe0e0847e98f700cc0f14c758a5a4ed262ec5291a2131561af8c92989f0a74a714c43817e4a4a61bc0b128e530be0a5944a985706fca324c1f838250d260cc1d91fb9123625c848c89ef139c27b4c098dca0de2446c13111192ffe1118cda97f704b4aba4bf58b8e55ea5f7c03b19792fa60de9460905b0df441640ef83aa03ba3c1c6df0f052f9605c9354874f10ec1d34bdd89de4a9a5ecd0591f7a11dc8284bcfa9fe08941198e8c978701cc2c9825496fb124c1e8483f808620fa5bcc79102452dde2ab85590d910bae31e82ea80fb01f403c928e948f1b6c2d5950129a527be00e801101c605fc052496b82a6129248ec2d105aa3a4202cc059036d22360ff83048fe753fc3f3c231046e54123dfc47108ee41023c5c55303e91e263c482cb05ae46c23c4d039059a3fea3a1c743059a0b2c81247439ff20b5c8d3471d8e3a46ec16b8ffc8e3b0b3416590488d8f06ac0d486c18c220b02359c4f1017206da333c1270c7e0c2c1548485275e52a22b6c4b32795139627384eb17590b6e15482da89bb40cc85582d724d9122e2e5852488ff0a54056843729ba4cb223cc6df25311136043849907a1100e35886b90d2d027627794a4812f0714a27809d012e0f1e0948140874b20c4a4684f484af07042169510836306ec9fb41a38dae4962026c1b1009a068c6e441b58c1a18c20d1c1b1009a0f1c662804f17ea32ac69f404d878e095c02686c30d6613c42b4844d00a611fc1d2802b076a068c29485ef036a34442ed87ef16fa2e74382842d00d106d61da804f08f1068e23f83b5089a150c1e382572b1638641d2804d036a068c94580e70916100cad586c30d6615a462a8df3019e276c21585f713dd122e02784f11ae62dec4e586eb019e10dc3f58c2b0a5e15da23fc569185d11e666a8cab1a9111362b48c2f2b1630242a193c700822f3c72095ab181e122c5ff43c7878e15a40f9810d0ada1132231ca93153e10ac550444d8ad207cc12b81b1078e4ab45fa86c3036a1acc0d18479047a00fc62487bf04c634fc07285f1251e4d3a12bc1b104ae11345fa82351a7d1136107933a850b291c5214257836206d40d181ab04ae113408683a5050a118c1da80e7186e11fc6158cd517b2033c99b818b12d50a160d8828508c7574c662428584ae113410783c72b760ed423182850f12137466783d919a9137611782cb17d111362b487f3027a118a12bc22d046e2f620d8c1b1089a13742728667009a14b42b4802f0d82095caa38c2a8d8300bc026852d074a369a333c569179e2f64168825689cb13743a1844d009a14b42b481f3074a00e407a83930f1e1c743839557179e4cdc3c581610239137626e81b088ff13bc0af95ad0ccd06c62b484e5027a1fcc1d280390a5a0e4c3c7871d0e8603d423f820f023a0f1c142844d266e1b1c36181b503621b0461b866708f20034131928f25d614541e247bf850a1b1c36181b503621b0423c800d04c60d4494793390a2a4baa333cc2b02c2337a142c60d05e20afc15e801905091396231847f889a14b42b4847f007613946218257074a0e4c3c787390fa634e2272c47f007614b42b4813d0fe60e946b3447f889a0134296856908fe30ac0f983a50072369c5e7447f88fe15a4956825688ff0134296856904ae00c41d283930f1e1c1c23f955717b111fe026804f0a5a15a412b8031074a0e4c3c386ef0af215dc3c787070f0a1d0c07a861b078e0dfc11e95571786199c36a84e509e22a4c54d85b508fe1f9c92c46678f66180c22a8667111a1f8a3a1c44d009a14b4ac5856918ba095c01883a507261e3c38387432aae30223a1d58b2bb63022226c04d089a1d0c01c83a52b161efc604852d07261e1c377878f0e0e1e14375804f00a608d46b595cf1c151efeac58d4c8e8715a40f987f32b1e31d466c444d8ad211343a187bf0fe604f46738da1058a313c6bf47bf8e8611343df87898f12339a3dfc52d00720e941c9878f0e72078c6734789845235623a1c44d009a14b42b481f3074a00e41c9878f0e0e00fc2a281eb041e555c60c44798a8a1d0a226c3c7089a11e42a2803f0e8708f40f544798ad2113409e87f30072013429683a507261e3c38e80f5011a04742b486c30d6617c401c852d07261e1c377878f0e0e1d0c2ee8cbb186e11e23a1c04f09de15d45ce8b9b0dae53ea226c44d08c6137611b823317c9118e69c823517dd1136026852d009e15a422681f3074a00e41c9878f0f0e1c1c37785770bba11e2226c52d009e15a4231844d0fe600e41c987870dde15dc2ee8cbb05a234e2226c4dd07ea113226ec52d1b0911e6aab8be488c715a41d284650fe600f422695d71b360b143c48d76889b575c66f43c78ad20f1c0f987f31966113468d82d3027a33f2226c1b10d8204f467e8305058a1d0a1e3c04d0ad2)) (q (ReplayFast.packedGroup 6 0x3c0624abf820a0cec15d4a1d95ce2afcacc8a1cac830aa4a5455998c525662b1fc3a9077958f69b3820ca7bf3f4425487d9088a4f7ab1dcb732c1a28f2b0ac6d72c2958e6abb8b508aaf155c2af824aac6f55dc4de5635a51603a2b19c441284952460cd9490ac631664983562f921e109447c562d8c5228d268ac38b0712241c68a88e2920b07740ef89052652237ab15d607119d55c621284f49ab3186c32a46fb8df61a126a6c4e71ab215b2655c0b91a991ca625981490e511c8e265957119550b6e0a3862902320b6c3918162ac2b1d9c3b187dd101a13cc32984ab2c2958a631e9576ac4f561431d8dc2a9ab07740ed81df29a93a6e74d822720a558960dd836eac47076c0ec8244ac43162c126561f838210b427d561d898635c2b0dc1bb10362f44b0156198a2a146c2ea560589da30bc3349604aaff1304abf4301884a30da098c303060204c41045617835a03b2b0ac61b0805584e31181a2904f1344413560d8d9a5832b08c20d0495583e9e594b70fb21f5c3508811100e193c2ee9582ac1b06f4ac0560b8a3a1752999c147266558262ae83bcac0f076c0ef8300ab03132c3119580ac0b1f2c41452d18aae16322e7c02d25a21bd2245c5cf0915580e36686210ca55806314811901263c62affc1fb00c14ebe9d7880cabfb0c2c6c155fb83be0e2c30b8524abf30eec1244fc79f8e4ab234dc63f024e1ae435f87c30eca1a6aafbc3171ae157360ee81db1a153f267e28fc907be3f4a34dc4852952111415386188cb3573424246558cb21a6c32a55f58c76195a5e7cbcf046253faaf9c3230419577e36895deabe3054c0c555ef8cc657b63108682aaf718a4abd55eb825a50cc0a080fd107d57a606281b6abcf06f44b455778dae18a42609576a7fb131c9fe881aabcb0c5c6c155df898e13caaedc44101d1575e31486231549575626395d38dae188c27995cf8fb21f5c40888070ca61a849a955cd888a12a2a3fcc2f28fe30da413c683104e059aae5c6230c562bb2ae4c3bf28e11a0640888070d0156e6266862b0d0d1a063118680ab5b08a41088e9eaaef55dc27950f7ab5a43daad7c4410b0a17caac0d4b70d42560287bd0ad042243daad6c229043a414aad3c2350436089c82b5591884a26eaa4dd49b0a95506626b9418931f263c2128994ab1f10cc2148ae2ab1b2b041548accab0b1b5c27d42e78ec60b9a199c01d00320312173c76d05ce09bc199557ba25609bc87d5493a926560aa80c6d70c465402abcc4c901263e8aabac7e30df955ce0938484aa03132ca808be8a7274e4c27c424783f2091aab8d311279541fe36b8ab49f8f08d41138fc68e3b1c747e3cfc720fe42f23c4c78921623f2c167907aaadb014ca9c9569986601a2956ce6f25591a0634086a10ca5556e7d2864d1f5141fe16782d720fd551e36884c3279555061888d22a8c31b7c0e19460aa6742641138edeaa23544411a82291d1154c603486ed8dfe1bb2a8cc4a70942055c9af5511a15a089c7764d6b8dbe35aaa84c6db09f53f4636d84f29f8f1c747e847438e863f1a9f9c4c927e554165868b07161218a4260959b24b153ee3148652a94b52942a554e380a6359e6b3854aa9bb1b6c68384faa9b702e421e93a8a9a704140db529fa53e3dec7b683df1ee10f1e288850f078d03be13780eea94f00b437a805325a152963f592b1293d3016602873097b72f6c39a549f8aaa55b295ad2b52a15521692e8fb707c248ba7fcc1051ff151ce3ab94658e66078aa30c4c91ad735ac27c4ec1a3720b2c8234e6f83c239bc73e82cb1d8939ee7608e7a831b0b5c751416d8f9230ba0b5c16b031a05b2a25c03703c53b061658ec0a86b051c9cac11927294c6e9d2931b050150c6187899ea75f1d8ca85537196e20c3c587536f930625f49b6c42b13014da695191e50bba478a9aaca97084a2aba9a7c05b0415427e84f8ed1043a3a5284fc2350436437a83cc231043239fa7e3d09f1f8e0b3c83c4f29a1363ca41f090a6a68733f484d83ed1e514cae2658d7096972dac2128b4aa653056c1a14d1b9a36429c84d83dd216d4bae02f8208a5d339fc10e8e8ca593154caef873b8e7615da956ce6f1d214a9e5a5842d16d54a665ab8d831739441e3119106a52718a4883d57709f541666c189c49a5f188c69750018c7a32ea3b0c7610d553fe619d82c09fbb293c5ce8c8717791c8e3af87229e470aa4725c62902324002720d2710bba49ca705c5dd2439381e7058e069c5b0aa41754e27a03a1efc8244e0b8bc2177c8234e07a06e177481a4dfd8d9a188c3294df39e4a03347444deda1620b2483d473d8e0a1d320fac73d03e932c60fa8cb1053d373e6f685df1b9d37b685d85e1215d379e1f384069b9f17748564db981ae2fda6d5c02b1d0d369e40688170ec61e04176818f06dd36861b795a70ef5366e7dc80cd1dfd365e7dc8f15059e3d9a6c6c5530aed360e0e18d689a7334e46bfc1ad01c935c68738d6ba5ce1e0a6b4c6df28221e0a6b3d35900d1073e0e783789acb174c2214d598cd24eea6a6c43d01d9352611a93429a8707e45fd4d3f881a17e269cc50b0a121b1467a80e50d6602dc2ea4d238c7a195a68dcd1b212e0f8c8484d1b87be0fd48514d1582b612a2688d38509f53436883821b1dfd342e05b82809a0f1f6c3ff85e29a0b2dcc3118b709a03) (q (ReplayFast.packedGroup 6 0x4d8e9b19658acbf599414a829116bd4d8e9b1829d2cbd599656c829d15e55966b2c89f4acc726fc14989e6acaf2bdc1488b6ca6c72dac1488af4a51b595c9468b7105222bea946d28d26c5595eb2b89faacc32714b12896eacbf0a5456d4b1d8dae597c0e084fb0fb2204432b8d230c762c7414e8b08acbf1b5cb2d88150fba13ecb2ec1c32bcd596e32b8d230c76268ab2cc9950526270ab2bd28d138d58f6009801f014928d635f8a35060658f49c64d13801a344ab2ace1b05814ce63059338aca70d5426c56518d9a2dbab27c2b306ad534e36286c30202534a8d9d041216a0b2c8d9564ba3ee3de41fc91c8810b021469c43e587ca592ab26c6d906dd592ea668bbe87cb53341f256498c6a1a5ab23c5ab250558f601182c0ac7709a412656398aba0ea2b16c3e1203d520e7e982cf21012d2ea418b4b1a7158a6b1485e10bba3bbab14ceed0bbe3bf2b0bc60d057d585605c841aac231b5c36c8b6aac170b347ff4da18db23682b04c0b500c155ee2a88cb2aa0b014ca11c02d25a535fe02d8cb0963b18ec31e8b1c9a73166c1304cd9801e0794a114c87838e02840724b4b803a0b020cec19d1afd2c6e2849610946f2d641498aec946b223465e4a1d833a585a32cc1dd03b209aa2abd4db0d6258cca2086590e52155c419d4eb05262bdc2158ae48aaf536c35894412c66155c32c87290396108c07680b50d7e027c04c8d390d8a1b0c35c960916ee175428f81ad2a2a20cc658856901422874b0592f70db20c24b12877b1022550432b863b16352876a6d86b1288258cc2ab86590e52072c21180ed016a1afc04f80991a721b1436186b92c122ddc2ea851f035a54544198cb101424bdc36c856906121e0c3bd88112a82195c31d8a1d05262c72394cb4b0862109c5a44659ac66536c69c96190aae0264358809f0142072ca2086c50d721b0c35f8a3516ee0eec2c485d501da147c0d680b52a2a20cc65886590e524bdc1848c868e5332c4358944125ee0c2409e82430c6a1e2415382bd069628da32cc6bf0aae027c04c963329b634e435886c50d861ae451a8b770baa147c0e583bb01da06b405a95151066069c053958d0142510466c8b7116da2d8456f8b59147e2c4436d812706be4e0c31f87290fb22d9c3e1865890670c8ca1982b310664e3a66cd63329b6155c0e58a35077603b435886c50d861ae45bb85d5016a069c2cd85892c3202846588cd925ef09a41224cd98ad21ac4a2083090c6a58a436a95051a4620543ee8cd916aa55ec56d4cd98c7a1b5435c963909e64bdc2558402946b1ac4b1985570142072ca2086bf2c763f74b168309146a321c2ab9633146a1b140e586c30d7e0284b1d8fdd2c1203840db8143076a58b409e830929b6586404c958d0d620234063820f0d721b641348d2f0492012c00c9367057e175428586351b06582c956871d1c96173c2558d1a946b1b140e586c30d7e0284b1d8fdd2c1203840db81430d620234a208a3516e22db45ac8a3f0db6132466c5609a9b6072c07680b51a5e3c8eacf96092c7d28d60e580a10d7e58ec7ee962d06121ac4a2096290daa541409e94db2c321b1435c86c301c20ed40db82691a5e092400c81ed26ce0afc9af85d50a1618d4791935114693c8e31e834b1e4658e4b0a950aac532c3c5b5962916ad58ee191812d2866050407e9288ac5b05041258cb100324a22b05d60b149d584628585d4ac170a4c50f55d58c7a2c6a6accd710f0612ac3bd8403102235628ecc3df23b1522e31e961a9c9706eca459624946b392c9ef960d0c4628d4263937ca7bf2d6cb148b129fbb04ac09b96108aaf50dc05a80e90776155c6974c879b0659249ef4a3789c628dc7ee82931b062ba457c8c87143d3f766c18fdc946f138caea86d52a0a28dc725cb5516de321c51d4a379c9628daaead63b1fb934e628b960a9a5f1b1435c86c30d62591a658c6c50d721b0c358963c8aaf072caed8d39286e02e405980b5035a33d407486b128821ae40ec81e504c632c469785570282175428e802528b203f4ae4c34306ad34bea1b80b92c3218d413184230166072c358944106120c8c09e83b52b1a34bc9ef95c91b065922ae4cb7516b216ac3158cf0a7bf2eec6c18b709a5f1ae42d78d2f27be360c1498ae92b922be29efc6d52a0a4f7c5aa8b6f2b9316ac3108cf0a7bf18f4b1c812725ee062c25593df09b156362cc83cea5ef0d5c1a182a71c9752a43b387630fba2034a8481a3037a58b2697cd2f1c961b646c18b1f17562ef45ce863d09d64964b0d880d149e549c1a48b3e9c972dacaea8b72996350dc05c95db2c32072c69c8635016a03a435c86b10d7e1a5c1dd8cb10aae092caf5820c99631ac4a1b80b92bb658640e58d390c6a1ae434b80e906aa0d2c26d84ab0846029c67a9441041e0c24191813d057a32c4b258f2325ee0a4c5748a1f2b1a392a97bc359163e2eac5278b3f03760aa40a38cca9e472d5451d8b0d1e462cca658cd7119622d8459b8b11147e2dc409386db25ed32c66b880c70d721b5ca8284f30c7a1f643ea96152c721f0c40887a3024e542c0d18d23090e12142a9962d00aa111497b8cb109525724595564b97762db4b24c29315ed591e1268249064658f2b08c5572c2128de5b1960d146d59163069338ac87132cafb559980f601e40db497d886610944be4ae7801a) (ReplayFast.packedGroup 6 0x2c7410093630dae5574b3f8d452c4f051cb07c43317a15576148829d159e28840a3939515d520f60f3826a8b371ac4a209363038234bc41e8d450cc6526caae8b56810b1b14361859b04c2021404081b68ed30d6c31e830f05521aac3b487732b030bac19ac193066920f60e08291053a2b3c331949b15d508061a4834b0aae1ac4a20928d163a34bc3119363107a1a6c32c86bf2c1e59fc26596272b022feca1982b5111a0804159833904d60cec0f281e72c8a009424593090116067caf58efb019a3ed2ac0c6b12882155c94693631a5e583c0e08989061e5602b13c6b12882155c9469363163a34bcb0781c106125602b07c291053a0c5cb068a209a5f5a0414e967a963b155c358944126c6583cb13966706aa155c3589441251a2c746978147272a59dab13c5570d62510458e9363251a198cb139643103a4d4c26189bcac871ac4a208b1d0dae139c2d795270c765982b13c6b128822c7433181c3293659dab07c5570d6251041a5966706924a3431193630dae597469784cb2c86583c4e24d2f9a5e25baab8c1c1086613e2324c66309ce1b4c3244bd183822f42324c4f90faa1f5c3f09527100e1e0434186490f05526e3108f99898652da58ecb1d136920be7cc8107105e0fec1fb9212909b109442653f3986e5304ab853dba7b64d4a691c4cd16a93416b13965697a3024c9f94ae597a237f24eacf73019a3b32397c9d515ca0a445a6461f9a0a27fa2cac6d72c3e1f543d184090fb2204465784e70c7a348c3f286530aa2165430f8627293516462c885510a521cbc3a786f704ee07de02a81f6acb710ccb2d568596de539e1488af8958f2c4c1488ac69aff552c1354d2f9b4225a258ed29713592c3e2d586848df71bec19b4989961e26223b0c76105b11a6e2ab96850d361ac4a20969129ce2c746bf8d2ead275a24578569190b222ec148890eaca31b64b284ae3815e02b4571568f961a0a445605657acae27dab46c2690491581625a9604971310a45c4568b8bc2177c9424fdd825a3f72b44c6230d9a06fc18b881b2d0f2f4492c56858aae1ac4a20869b26c559e6aae967916ad5a0e4068dfcad0359ec1488afcacf30a445755677937a27741498990ace71ac4a20566d861e2c4ab35c7e52a4e2cc63308b30ab0b0704ac2565b862e59aaabec63d1bf941665a78c3716d12c2e55d8b05186e2c2a34dcb1d2c761a6c58e94e71aff09a40e283230b8a09240ba8d7e8d372c7434d85570d62510441e94e71a5f028cabe809b02521b14361965a8d371ac4a20869b163a155c184832320b22c3c31e81c10d62510436b8d2f086613ec3ec88111bfa59ac1aa967aacd707046b4557f898a57da82cc69b0aae416435894410646262431e83090dae597cb3681c305262774314957ea0b31a6c2ab94e70d62510418490590d6251041918989061259ac40a880d0fba1d8ca84818f03860bac1548349135959ae35894410646262431e83091bfa0d54b33d66b13915996403867e961f2c3c14e9672acbf10c44e255818dae59fcac0967a8d372c742ab86c50d861ac4a2093ad29ce028c04d869b2afa04a4b2dd66726ca092c00c816e8d37539c1aa869aac57360c4e3469b86460c24a7385570d62510494685c7038a2c749d685c52c4e0704b2d84331a0a1b4426384f90fb21f543f087a30f02206c56f8b4d162230dc5b381531afe092431981e7271a1a6c5b05627938e27fca7893fd83861b7c9fe54e78aae2c74697cd1304d234ba9d6d66510c535fe36286c31afe4eb410654dd947e0a445114d5986be0a443f28b110c7e2d82682caff05222dd258ec6b128822c742b485570d7e162c9468d5929ba0c3c18b8b0f111a4d8c9468317107a1afc187962b161e04b4b33967f011a1b5c0e094e70866598c31d84fb0fb21f5c408930f0c9e0b546828163028e0d2c59a54e7acc610dc14a81c10dae0c5c31d84fb0fb22044327862915ad53762c58d590aae4a349b181c10b1615a4219965f0dae589a6acc5570b164a3441e8589163a1afcb3b8d5928620c5cb03888d025a50cc4e2898d26c6599c4b496610ad218ec18b86bf2c0e02342d781bd29ce122c4dd842b09f653743ec87d50fae20443d1930f0c9e51c416a83e302d5539e0de808d056a26b421884c928a935662ab858b251a2c742b49363107a1afcb318d592c0e223409694e72ccf026ca2c9364a9cf59dc31d8657102e1e0440a87dd2cce539c4b493831379539eb128da18526258a6accda11ab12b16148830b15892c3eb3c8b0ea863539ca1889c6a9cf0c5ca73567f947a59f614a8a18acf72dcc14a8ae09313267c4c489a6acf30a5455d4b1d8b162c72b37c6230c522782b32c91705222312b2dc91505222302b2cc85710b24e3258ec3090ad2155c58e834f251a4d8c36b8da1038259ba58ec325061215a42ab928d06464d8c58e84332cb1356636b96652cb6356440a8969137a1f749c156778db21b544e2567590b60a4c423567385222b0a4c4c2931311599e4b79667138959c615495129ab33564b358293265625bab37d65f0c76195c40a87dd086613ea6d0c34f2cc218ec6d089c5086258da6d0c1c3069e598431d8da0acdb10c44cb566b93360a4c4fe56698e4a05aab33c1bb1b4159964c68963131206ec31e8da0acc7597cb30d6631325596636b8b1d2cb6205c3c084312cc1))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e32c850d03ce2d2c13542db8402509c358944105ce0cd4b4782ef0b222d74358944105ce0cd4b4782570402171c06882ef0b222ccc1548adb16920c3c35c94a90ece1ea4a3883bf186e2d94a0c8b55147606e404982da8b230c3c31e8291037e1b641b7877b102253ec574433585ce10cc12b82e705de0344b2d86b128820cd4184830f16120804b2d86b128822aec056835f1602171c58286d70382139c35c85af0c7613ec65787d5077e162c3a887a30fca092c58581ed283209dc5838a27065e4e5219ac20104ae0b9c17780d12cb61ac4a20820f0b8e175c2d78355066a0d7c056859116022c1ca1a8a268b231b5c0e084fb0fb2204431e86530c5223ec47e8595168d0cd645288a915aa2b2455d80af06b61652177c2e704ae034410085c70d6251042ab965708661cbca5981c1066a2cdc56f8b1106b60aa41758b610c7e049c6658c5506121d9c17781ed0663162c12542eb828e0d5451f42e784ae1ac4a20855728620b9c2c889c3132a26944d986d90c7a0aa44ed86290ca618f436c880d1b4e1d8c3b6826f05d6064c198459185ce155c358944128620804aae94270d6251044cf863d2c6d0b9e2ab86b1288250c410085c72cae53c4b1542578696034610085c30d36196435894410aae16bc35f8fdd05ce034466c872103c2079c12b832317f650cc51a823f054e4c64b2285f30846164446896512d0a188c6cd861f062e192c5998b5d06b6198c27587e50d561d743b982dd2a2604349b28a3a91a3171c35c85af09ce070436b95e511a2188c6cd861f0c9613ec3ea87a32a4e2b24595835f28e259ac4e6c3bf1079234636b81c10b8e1ae42d78ae1169e13ec65787d5077e1e8c82c883d82b212a230fced5019a3df22c8d6570c3e07042c88291166e198c5ac84c30ec318aca5b459183822b443318aed2b963e6212bc6b12882034417382010b8e155c2d782572cae5944b42968f0c7a0c3c2c88b331a8a2d2212bc6b12882034417385af0382095cb2d87610c4620f418788d0907b188c41e88d196022c1c3318f98907b1b5c2739001163a2cb23b0c6d703821ac4a208ac7086659b431e929316b5095e0e086b12882155c219861f0da20cd459b8b590cc6130c31594b10d05034617382010b8e1ac4a20869b0aae1afc19480d1064650cc2cd93ad2d221ae42d784e70dae1d8448188f91a2a246c455863b0cc2095c1af93ba8ec30a444649689115d166e15a8659107916460df83a595ca206a068c201284e1ac4a2085910b362b6c10085c716920b9c1d2968f2d0a188c571869b0ec2034406a86331ccd1d861878b5d024e18f41ae86b909d637f440a87c50f5206642429471186e050c22283bf09522d922cdc6b128820b9c2c883a52d0a0a44b494591874a0b9c100859b0ec210cc0e086b12882164458488cd8c7a0c3c36b91068b23188c0e086d709ce0ca42e386b12882083c2d7863b1a2213ec18787d90faa1f5c55d8b05119a234440887510f46201c1af80ad195e193c20487e50cba164426395828ec30b9c21995e50749192626384f88b371ac4a2084332cb659b49ef43a585ce08042e394b30aae1ac4a20861f2cae10cc35c833515be2d84588835f024e19241d283090b364b7c1a182632c41166e17385570d625104b2b861f0402171c219833516c252cc56f835f1622049c32483490d62510456f85572cae187c36884e70b8e10cc35c85af29ba166c5f483bf0faa12a4a638d58874b1ac4a2085570402171c21994b315be0d7c58881270c921cbc35c83a506860d2413194dd17d21f643b2950b0b16515a324c1c109ce050c0a8872b29ba1f845f443a596221b440e082a725be52a43b387dd04ae13e45b384ab2a2d0cd65628d8285cf3f7410085c70d62510434d85570b5e1afc64e82e7064650cc15383350e4207841d289d12ca227e44e189b313ca13b41ac83170c46198c31d8760874b080435f82e717f61a6c35894411fba3274390823f0be6108c19a832328660a9c2ab864907491c861358357038a0212324c6d709ce171c2d78649131a26b44df835f0cc618ec3f287d52bbd192635c85af0386188c18b945b1a221e0c4f18993139a26c43bb80b10cc61924255949c874b272418b9642866b08042e38fdd05ce327435894410aae595c30f89e929e21b4435894410aae271c0e189b706461afca1993190d361ae43908971038a021413595eb12d627c41d289de85cf327435894410aae16bc17383351392270c4d6899f0d9a139c58e43358aae1ac4a208c9d05ce08042e385af0db255744e889f9134a35144d942e7a862595c30f8999138e26dc4d487830cc60aa43bb876d066a0b9a64ec2010b8a170c34d86590aae1ae435f8d05193a0c8c5fd9433056a0d2419c833b04d6079c11f96590a4a57ec2f9838910ce20dc25484230c46546c42a4c9d9a0a1ac4a208557286232744e186b1288227241a4960d12d132762ab86b1288250c4682955d13f2269431e86230db20d244b68c9d2c49590ea138d82aabb155c35894412862360ca1382009a0b08042e3869b0cb21ac4a2085570d7e4eb46828309286250cc15a883d867220f49c64fdd8402162c7ee54c38c46344636b8d11034535162768b1d8cc61da22cdd6570866595ca6e861f0e5e52cca618be88403155c3589441251a2c74100859b06aa155c3589441251a) (ReplayFast.packedGroup 6 0x183c36452ff88e211dc7e752f5a57a152a39dc5530e754bae05d928ea5d3408416591a2854351cc15046098ab6082a303c6090c0e1b22970c1bf0db25a1c1b952d18cc212dc33f52938da2130c3158663296a13ca93ec0b127c5484e0e5809f169547be1339400a38306fca0580dc8b2b0a742ca4f038db63c0a8a5c6a70bd13c0e0e0843709f5299678182cf1e3901be22c84a880db01bc000806c94bb2974532898305222a32883d6792ced15862b086c88cdb142c28d866ca1bf575c86f50f7861e2622879d14b229e19f48a84a5d94ba0a74149897494bb297414a897aa1df1194238927c829f048408f8367274606dc0a794588cdb19b4b2450df954618ac55c4cd9951e261414e8ab48513076c1444587837e33621b8c1bf06e109d62e094710b0e09d23aac4ed06be17043aa8274a197502c06d50c5825a05024e6c9cd246142ce6cd915b230e11dc7f650a788e64562850d15b22fa11b47f650958d721ab42f8466b8afe1614335433583860cd282cc6b90d5a17d282bc12d060d161e3d487528b0316042c3866a809b0134634503b844e31ea6b3c0530bba14a411a8d66a01728045088293140d400636d86d116e52236447888c99270a546494fdd895a4b82584c53b16113f3636b96509f3b1b54b084f998b82511263dc53518f53e0e33794189eff15949754ce78b32339a7b8c3f307b23dc2749d3031d260fac1f983d91efd3cd679a8f8307d60fcc7b64f839ee60fe48e14f35a3ca472c1f68f7a9db70f648e04ebf87d20f5c8aa4eb39282252422389369d3f16641e54e939d260f6c1f692129d273e241ea8f9c97f743dc5fd4e8d8ae62e7a73fc4bd09922e6273bc46f1f05273693e846d2091238647089cd1fa9238623584771f990e76470839d26f5273e9aa8431139d366e6cd8ff308e23f926cdc47508e6458262ac28b05322baa5fdd06922ee085c8634a7d8292051c53e4b4b816e03922afcc5517f608bc10a90fe840f157c103488f911e0a2c14c8af485d71b6c17548dd96962372542ca5d28e22a12446c88d1515155e2ab85949a0f1b6c68384f89ad33aac8a68223218135662a092d09a8b541c68aceb5045e41c2682d0f925fe3bba676c427171533662ab940e900b070c4024c9d951606ec5074805837a281a2abc8050aad315674e8e8b042e3bda5fdd0b5044641525e8c129271d2d2ead395ad25d12cbe5308a8705262a8239ec73d00d12cae801901308d6402a58ec22b1d2528b6297928484432c745168e8d1cfe08847424a2d945a08b41098e9e945b28b47684b1d963a08dc10f822b20ad2c7658e904f0446422a58ec22f042a437a585cee507aa0fac7734b098a6614b485d4b0187aa0fac8534ae58a5e14d429d922e95c70f548794ad5816e4ef2563c55f04112b1685783df214128e68c684771fe128d61ef9066945b085c74a4a27844633b203bc07708ee11b48f74077a39a11bc8e2405580aa074c03b939693e317f42ff8ebe93c7278c7398e7708d639f24f1c9e308ee11b477a49e39dc611bc76d49cd88da42ca46ec8fd1d66237474048fd91fa4f6482648fd845e085486548fb9d6608b474048e1a6f611bc23b915891bb08bc10b8e9291a342547e2846f213922a626488a5837a514a447cb6b051e2b6a446caaf0526298a41ec88f112a222c9cf88688ee7104c984475d80a6014479a474f80a60144877472f80a601448624721806e39ca38fc53326451b0e1ec83eb22a91aae0de94548d375304a3846279ef60f6c8ee45e7820611722cdd03b08d6406a2cac6dd06e5164631d95d48aaf1b742f3439da67e3faa1cdd3eb0bc90cd6a0892e485df1b6c9f742ebab8213d2173c1c305b71b7ca034277a99a4de45d3425782ae50ea100c43129d505a6311862916b60a44577411583ca0932068c2010b8e170c34d86590d62510435c86bf01a20b6c191812d28662234153825719b20d5498c82ef05d60b9c51a801d2b621a5c255811515c609dc5998b49147605a438f9427066905a60a384ab02d10cd635c85af0eda1e8c9718407139a2d9213bc2910db20c5c5668a1f028e024c72541158d621ae419186bf2866196409685c319b222341738a35003a56c434b84ab0582171c5fd931906aa0a9c0f694410dae596cab887d90faa1f5c3af930f08661e8c3a886d7038217ec03885af022a09dc2d7876d25c61ae465783bf066a20f451c433583820b76049945484ef28cc9998b46822b28b459788dd15922384595943f015a09dca389445049e4cf41ce839b04d61d343a781e10de6189c08a82dc85cf143c17342eb85de1afc16d8bfb04020c8ca1982570d3603441aa85c319b2223435894410aae1b1435c86c3275a595c21994dd05ce4bd43068697066a2cdc17584ab0382024ca29433585221b7c568814717a10bbe34d80d105b6095c1aa82010b86336419186bf286622345fd86b12882155c36286b90d860bbc19a9691138626cc4b682e725ea1b6418b81bb0c1a0dbc34b877f09561c9499989da866b0bbc12b80d106aa1ac4a208557066a26b44b48147272a26f219ac2ef040203441aa86b12882155c18b94272cba35a2177c2db06461afca19888d17f6034410085c70b861ac4a20869b0aae1b1435c86c3275a595c4e394f10b361b7c0e18cd906aa26dc4b882e725ea183434b84ab09f21f5c987933313bd)) (q (ReplayFast.packedGroup 6 0x343e1138d5083eb318c6a88227019a07d46ee94a718d24dac6fb83e11b7a0f6c1db8e0e83eb089c9d6803309e24e9468793c91bee56cc693826f03e94f26ae283db0756383a9d6c4f100a2014cae3536b9c6e0fe4ad58dbc9aef03d40798d76a5cf31a41148d508bff17fc2fe8d779aee56947104dfb88624eb2340c6d3062e206c3bd86810ef1378e3689492980b03d423785fd08a913fe02080a483eb01cc60284ff09fa07d412a4c0583c6301439885030e8e09526e9c52f045e1bd4a358cd0980b30140f14d57861e0aa431e86631aae5a0a6dbc6e50be1355e3b1876d2b01353e26581bd296d32e678192e70b291f063e587c0882706f4a02400180020e7a0acc159082530ee04183ce97db528434147b18dc218ba3d6c68f0c6515d618888231022580a272c3112c35000627286330001139627484e709d62ea4337800108461a543d884e50a864f242ba87ad1c691ec6a8c860b0f612f8e271951697bf38942368dc68f2f1444291862e89cb13943cb4b95930210d455744e587d252c2209c1570049000627484eb09ce2ea4000841327be108c1cf84e5172a106420d86b917af069c25444e5873e000421184e5083200041cf84e50b8e13ac2738bd717551396272841327be0ecc1d68dc108e251547184bd789d6139c2119615086a27925c2c66f09511ec625084a30d72528a3d5c15b2885107633886750a490e562e3841c8003000420983950f560fa41f783b91b8d1eae1dc80010f2f52746dd4395872a38c41f483f11b824f2463344e589d6139c5cb439f89da13ac2738b848003108c9ef839508261ec424984e5077200046db83eb1c49000621193df08261ec42498b95072a13941dc84e909d617f41cf80010f361e5c38386f1287e115c2358003000e2fcca6e8066873f36a43d58bf8800313b4275839f074213f4000805327c22fca272ce23172a378427684eb077a304c2728053287e374c1d04b95875a0ecc6098dc11c461eae01787958a6e4f822f7c18909c513969e683b91c4611bc65244398b56371a209d3df084615a43d585db07d610e43ca83d907e6311c6d78b95260e104c27584e7172e2eac27285ef0c421b845d74b9589da13ac27387b107922e123d8c4e909d6139c5d447af89262df428d845a8f2b0eb421cc7ab07d610e4a6687ab08720e542bac3ef07e64f1c0208c6088734f7c3d583eb072a10e46d483f30f6110e63d585db07b24f7c1f5852b072a13b4273837f0aa233fc3cb87950dd61e4c37887af0fd610e42ba83f3018e2e543d88db71b5e311c03f94c6972b14ac3d88daf188e124c67d9587172a163c6b1861d03ae141a3d8d3cd2516567c3d84bc7808201fc05247b198460b5c61447ad87e231b23d5c7ab072a567c9458ce5187631b40678c168f57371c1f68dc727be14ac3d593e1005e305a3d5c7ab07aa38023d5c3e9077e389471a94450926146c9b59457195100260048094872b1eb42a393df178e355c3d58bd71972151c6ab87ab17c61bd46ab85db07b20e5402084ed09ce1cc439b86eb0f6233fc21c80c717be0eb46e84bdf80fe2f7a5f1c3ef1a9d2f5e3d693df178e151c6ab8be30f57176c27684e717da2f5c06b87ab08712fb62ed8de305ae2f4c169813d17d9378e27684e71bc5355e2a384ed09ce33946ab85e1182e378e06b93ef0de930ee27583ad182e3794016822f2ad90e561ca854718760fcc1f78c2918c20b5c0c38c229877339463694fb1aad0e562a3839519ca0fcc61447ab8f561bac67f83ad19910e566f1839505ae308c166812301fa30ea6f1d4fb07e6355a5e3c7ad0a7e2f1c633853f07e638fa5e3c7ad0a7e38fc5e383ef031238c25e3c7ad008214fc71f850b178e02941ec8dfb29b64c1a5e3c07f07b237ea3d6c50b27be13b4273945b2966371c1f983d9188e36bc03f8cfb260e4bc46db8499178e1ed43d68de31b8215046619411280e10e26f1d3df28b652cc6e383f3188e142c1ec8daf19f636dc03f930725e212645e381890f6a1eb427684e70ad2176c2a48439007e378aa7dc4ed09ce17843e980d327dd537606b8d3ca98f0624a1f80a508de531aa08c0c700fe0624a0880a4a99b0fbc6dd54c7807a3212a59d45b1b7652c61f78dc6a8e71e6467f545ba8b651caa4ec3eb1c6951ce1f583e91c69516e1f693df0a4e516c9f0802f07d6305aa2dc4ab0a160fac1ea9444a8af11dc5ca545589260f546fd4b9589d213ac5ca53e188d60e4c9f0943ea88b38d46368e0119f63892a1fc4e909d617f42275411807a0b5c6424bc78bfa2f1c288850f09d213ac22b80f101ea321401e8185004a0294095813b0d65501e2ef8d3ca7bf4f7ca038dcca7bf0ee460e8e45075a50446f5879b27be014c38393c72b3e01046758c73045e033c9f553df8a8e4f7c675543580f201fc20e4cff89da13ac67f5427a7c2506627484eb01ea1142a08c4eb075a3074a9c8deaa81f014c1d0540b8a8e4f32a03c3eb1c914fbe21c87af0e694fae0148068a5a700b405280c725a54f8e39886f4a7bf1e6c9ecc7390de94ef62658c1ea75b1b6c27c4275816209d26b5c1c31ad54a46044952ea0ef4a441064ff7a0ee0b5c1668ff6a0ef3f141679076a6f7184415e5379859e417a9aad66f13bd4cfe99f893b0c52257a99fc62b0c4624e2984d043203e0f7481653038bf24bac1e746138c26) (q (ReplayFast.packedGroup 6 0x23e42148d0700420054a5b9457014a5234483816d297b0eec9d5416d895e528447c86cb09f20d243ea816d11c552de4248429004200541c4950f120e523443980a52af152cea468906904f046431588269a0f244c42494a111f216d42178385070e243c22181c10db652cca5b891b0b56131c6838569077952dea5088f907162f741a5890711c612bc0c854b380420e1400a8389014a3a4aa58c1c101ba529e38987db1e051fd604987f4a943174ca5054a391c619843d58906a9430e1c1c480c30841527693a846d2081524e2e38418a91b054ca56545b899a12d44a65457870a0e2441747b781861eda971d5b1263204149504167828e06f436b856d0fb21f543eb88110eda4c3c9718167058e0b3c92c5455886216ac175544594ee52aa794c1c529dd34066808f28a8872d5414b89daa83b0734372832106f133f60e295f099f333f467c54118bbe4c7aa03d09d239a0b448105405853a2a2a9f7c6d72c1d4f269e48aaea7c70c849c553e1898a104a9efd03908da499a520c4af099213045204dff87f20f846ff459f899606f4a0e433f8b3e0cfc1304ff7898e130455245ff9fee17fa442c899110a0a4c44553c993020a5453153b7911620e41488884a7635664af453ad8a7636129b5cd7113012dce4fe829716e54d3e3578378a5d30a644de52e7852e2daa95bc6ad0c311bee36884cb0df542461f583d921212c26a55958d16112a5e54b842d155d4a464b7829114412c262fc828295cb2b94584909b0a524262705d2910bc2382a948d21b0bbe48ba8d6c437299146ae5dd8b1f177a2cfe6ab8b3e99b333648d5829b0532271a8d5c9fb052e2dc28d4c9dd15420a5c5ab51a585360a74543519986ce02ec04381b69e8b299c14a89848f1709bc2c9878b000a0952077c0ef22453ce679c826f1e89452e1f583d92421315662a8ad7051e2d5a828d051051a0a2c4de505195ae0a5c4c84fad9f5a414410e90989f5b08a410890e89d5710a45a447578a361d5a40fc81f1d560a3414589c49d57265c14b8adc9c7710a454a4e37817202cc1e74e21ab1e263a707c5c901a137de1368f7e9bbb06f425984f89b5b1b849d54d81886a53426b0c12d269d342689f82cb1fe517fe2ff909c9907124cac3476f839a43123abc25d25a91bce15494bd0ede52a2225c0530aa20e0c014852903aa01cc2c985070e5a1e4c379844b2a7107460e883f907e646741dd81d107f244d48cf83f907e607448ce83af2332173c75d47498e921d5c15145cf8052173a24bc59d092e0f425bed29127ca0f32374c083081e0f320b9c49902e6136a293c20b26ae015c94741d196fa0dfc37483f307ce0fec1da91ad1ff646a49e693c31a12149c2868547236246bc641907b0aa246ac0e885fd1d7a08bc37a93e30e661f8c3778d8096fb0ed41f983ad23491ba61f983e707f63584008801d278e142c3748445076a2df26b0cddd26be1ba66b0959f00620fcc6d683b5075a41ec8d591a503a21bd41c180f500a63544398808f0dd137766b0959f0a3614349e3800f1bb92df68d691a916fa46aa6eec3f307ce36b41da907b23521bd41e783ad0e6210048d28dc58dd635ca6dec4011ae536b61da83b9235d35861f98d609aef124c2304d61876a3af2343c6230d0d354611794a69a7734ec4c3829d152134ee14c829b13911f361378bc28f4f124ca964491899e4cca0c8c3c10cd2052c61784910f9a06443d38406992f1e440918135276d037e029821b0aaa01a464b94d681b303640c880de8f771b543bd877d10221ffc8a5865688fb4f2c23e87bb0fad349e25783c1092313e4a4684909a430f7c95b4cdf885a2fa25f6c09317d933061679072961f1b3c5874ca18dca073a634c50927610e6e21b839b2659318e14b831b25c9311610982151d552c7658e90c0981f0a542db8bf18db63c0c21b9594965701dc595474d8e9a3eec7c583eb1f5121761f883ef1f111d363a683ed07f249ca3a6d23307e6487a363cfb908d63eb2038c3eb00e117fe0f08ff725d11466299852d0a6e4a121a0c3ed07f242ba144c5130a161632129c5190a2216320fac1dd051107ce1a08c4504d234ec1588bf1043601441a083b11ac237140fa8d210b2607cc6608535005a078c39887472562094c15481f0868334ec158834104362fc21a0c1f51a42371469d81f317861d34382808d05622fc442e80512aa907d61338c4506ce0d8caa58dad07ce37120f9c2b104de3482038c38d250e0fb41f48fb2809f04b41b286c9060e0d04363404d809a013cadd8c6307e638da027cdf71c6e0f64026ce0f181e0ed46de81f519be0eec0f9803918d2013c296837d07261e14038804d1c7617fc6ee8df72b66349c35d8e3680e30ed46de84ef09e2354403883cd26d5303e0fa8cdf077607cc1da8dbd194211b46078e3a9aa30ed46de81f519be0eec0f980391aee0df40e995c30dd1343e0ea80730dd1303eac58e208b9f03346b341f583ea31a429792e72792173c70785e11aa1173e0fa92e718d2343c2788443181e031c9d685ce83eb07d41dc8dbc9a1f07d46de8d0f0a5e0ee46344d0f8bae07d46de8d0f279231a41db8e0f181e00b49d681e30e6e1c1403480d71aa14f2602785770fe21ce437a8c0e9a1f343c60741f583ea13bc278931726d737dc6eec3df1c6d07d60fa8c0e994311dc23595d11941) (ReplayFast.packedGroup 6 0x257c26685ab24ef49dc915846b25051d9e04987668967034420c41678966059a9a6c1c3062e344205cc387071202e22b6c6d70ad94ae61a882dc9c5b0eec2fa4ddd8c762512465c3170f05225e290802311951e763ce8896990f1b343298c87101d361631d893e8347068c4a24cdf8c7621e261bd6650fad2e161a982dc923745048a283df229d02e605c8420922709ac1a28260921f16d42db8929294222ea483c43302c923fe049847e91f30f049a641ab83561b2222bc4eb09d2115a471c29126e922ae1a782dc910f1b4439147f98ff2078a439c53b03c521ae2db85b5125e528446248498a6e11ac6c241f78aaa07da409c52100460c8c0fc949727160964160479d913e221c44d830f2c191a66257947e85bb0b7434c859f870e0e242cf4699921e1e7448d8389071658bc34c89070f562f7420288e310e612ac47f81bd09ea1f5c98784908d3358bc47c890f0f3a246c0b688ab095e0f0461b947f0f4a1e8c47187cb0faa534440986991bb90b76487879d12362e14202890710d602340b682dd122622ac42484af08fd2e16435808d05ba244c424816d115612ac23f890e90d7243c16e8913109205b44559457095611fc424879d12360e2c5c2890717ba21aa5c2c48902da22ac16e891310921e7448d84db0df20d34471486b812621ca16ec2dd10d521be1c4838b17090b76424890f10de070466f84ab02da22ac16e93f3120d0b763ce891b10de0704255838907161eac5ee88e305ba21ca66fd4570f3a246c010801506aa0292435c84d11f11e7666f879d10d618ac47f479d921e1e7443984ab096252ca66fc90f070e0e24211886f10925854b17486f884610dc2168913120623e2435c90f0da221aca5a886e990f201c341484d8b8e0e241c3884c92070e1c1c4949290df577c487486b87120e2c33194a2909b10ec20c479d870e2134435879d17ca244a435c90f037a1b44269816d11560e241c588f92c5e13e43ea87d70f464c3c4038c3728e2241c3d588e327ee0f9c342484d921e06f436884d302be19ec0108385002a0e241c58849014a10cc41784f909be1f5c3d5930f1206238a3cec16d11560e1c1c48c931092167e21e961482db52840b6879d109a21ac47c8873123621bc4898c8711c6198c2d584270b3e243a643c84d02da1e74435891b10de244ca5088f910e60e241c587ab2826241a437c79d02da21344358873121e5004127891b10de4c7c9f488e290df05b443594a12c5d21ae2908023068a0b0400d8517128621ac1058d0b04ce4b72435c0b7288250dc3588267281121361a8890f294223e4212879d10e613240b6834b11c60e241c5884d290e244c2da86db0322241c3379491095121363ce8873099205b41a588e3037a11044898dfb0fae4c3c99988fe8f3b05b4328c0b7190d05b60b6879d0ca221bc1a7884d10d621fca508875085e12ac66f887d11020c3cae9486b85be38b41a7952110d538b61a7801b0a2e083c10592b9109a528443a887d085a21f40cf8c09061212ac44095d319bf0d44441486f8ca221bc0b64bed8e261f6c27c486f869e21ba46cc2f9041521be290802310de232e1a282c112851d9e1a988808ca305b43ce94c7068a2134a508651015e24c447287671aae24ba328c345109a12ac3288767837212ac290802305821d9c4a188d911b6232c36686230cc62fb24a1c1cd064204b49a783028ecf008c1c4838b028605240a388eb119612a4395c321025a4b02328d4a10ece0d141c4838b06ba1cac0a18149028e23ac47a88e50952196c35688f30d9a18f49a9830f0c46208c40e88110fca19442da8569275623c23b3c4e709da24a2395c3450372528439587e1102e1d9c0938e2d128a355c4aa8cdf125d1d9e40b835d03321d9c3b889431c5b23d4479830f2af9250eb38895f061e38b2395c35d068a06e4395812712862512a66c6bf0505250e4748d571285531e1a8816c909b21641a78837298e21341a294c910852136a50884ca98f0d4443354b78dae13caa31d0b9059646da3cec16d069e1e72929d25312aa1b6c4ad52538daa1b5c4a852499aae235a683c38912622534a878958922f0f7c924479d8042005405294568d3b0e241c594ad0942069c35c928e880b0e241c5956087fb3ed477d80cd230d05b64878849294223e421485210a1e0e141c38389071607040b684ab298e241c3d588e307fa1a7448d86d10cc613e43eb88070f3a101448b88ff0c5e188433f83df2411240e04993f68f3b05b42558849294223e421481c10d3a246c36884f90faa0e2c1c494c7120e1eac47184ed2a4e245c31d89028d3b1e8468343fd82da12ac42481c1294223e421480af07fa1a7420387a328c50ff642494a111f210a40b684ab015e07041fe94c7120e341c27c87d50fae1e8c98784070d4e1e7448d87a18dc252da3cec38b07121eac47184ab27ee21cc70f88ff0d5a4eac2b494f9122d0ff6a5088f9109202bc21481c102da12ac3ce94c7120e0e141c4838b012621cc7c18e1f123623fc32d86d109f21f5c40383fd07f245540668ed687fb0e241c583fd0cfe11ac929479d8f3a1e843d187db2b52101aa63d4a111f205b42558849038210a405794cd09f2531c3ea54d1869a21caa66c6d7122d531ea5088f907821e8c3e48407185e1a8c4718813069221caa5bd4bd259905b642481c12942)))) (q (q (ReplayFast.packedGroup 6 0x350c0db889f016e318c433444b89565234a2d41a3829625640a580eb1276068c4a68fdd1289068e07586d709ce052c46d80b9110606c46ee893b106a0d6c1bd83890716387ca4682eb0d5a1ae42558931084a13cc3ec87d50fc220443f287810b8216d42dc85bd119225740b683112a82068c2b486250c3a17dc28384410dde219c631857685d7052c05c8883291a03ac4ac86d709ce12ac1c4838b1c3e1ae40d88ddd06b60e1ca5084191192108c27987d50fca10ec2db895c83630e241c5865b0cd2387c4a640b98172198c0a5815f0896138434285210a1e18bc07582eb017203ac3668147126a06f4391808d03610bae366838507120e2c310925b24f248b434183e108da59a441240b98296112c342835b01d637744a689590dae15b46a687d50b5e1f24617893101720baa342c4d3099e24ea225c15f02960e141c484e326a252b435681a705d620bc13382690d3a4ea41dd844b2882225c9d088dd0f39112e0af814b2b690bae010801502be02940d8c14b02be138ca2b414b8896052c20284ab01d60bac046835105ba1b640dd81b1261e1de418b836e85d70bac0a58cf510dd112e0a5886f07162f74075887d034e112c43b835105ba21e4314934c88970e1c1c48423084a106c43a42eb829621bc1c58bdd05d6112a332c6ed00d5112e43e8837086603ac66f8877002a008c091957706124dca175c2eb0042052c00a838b17ba0294437814301d61484011850f0c6a048cb00939510b10bae0a5886f028603ac49a93ef109d06467c093e91f41052e075814b0dc206444a386d705d621540e0844b084613ec3ea87db0fc21e8c38987812572318c448858b08764eac2f889231166383ca388c2b07ce21aa225c2eb128e03ac95c86d710aa240c491961f0fc21e04a128c6311210bae07589470dae1a8c499835105ba130487387d910221104b1985f3112215a418d86568323052c0c892b9095e439c3ea87c9185e21340758685123d06460a592b9032224d425a843b08461b84494947f297a22ea0c8c0eb0db2240c49481910b82521c45d4273888e55ca0a5c7a101d6052c49b895112923f744a0414b82961d9ca50925306b603ac13984e90cd20bac6c28935121e20a425a87cb106224fa175c66909d25284929835b01d612bc21884f30fba0bac3f485b7115a3f7445742eb8c7622bc37c885284e70d6c0758385070e0e241c58933128e22cc35188550982139c21884f3015a0a5460785b7038211fc3ea87db05d61d443f2871307ce0fe4139866501ba47f4225920c8297494c1c284010886052c0b686990b6a109c0c88933128e22cc42a84c1052a0704657847f05d60234400414ba4a6052c0c88933128e252442a84c1084a13cc0e1829d195e1f6c175871329651e86929859f0ece1e84431816d016e052c0c88933128e21ec26084250386051ca29808d286d218e92986990b6a06444998947116621ec1a882dd05264e7a34cc951129222f421286988f43167c3b386510f4216d42e088bc8f43494c0c88933128e252445984c106a60b7414993748d4718ec49e41918d4612bc21281908d470d6c0758d852c0a24d20a5c6a30b6a25444a481c3084a052c693476781d6247c49489230d0b3f7449040eb871224e44aa84c10d0a03ac3b3895b08623f443ea87d70f92201c43188f3161e1e82431c76707120e2c3d5886309b24d3a431c34d01d51e864af8f83129630bc2cf892e8ecf1a1422080eb070a0e240508e9281d703ac4aa88810d0a24e4260838907160d4416e90e70fae4c3c3b384db0f5621bc47981a5273a35c40868309271d1d9e4aa8939098203ac440835105ba439c3eb930f037a1014a70894a81d7255444081bd0d0a24e4260838707120e2c4af84e32a8e4d3c3ea87d717ca1f24987892f11f2252c3d594ad11e6066c0d393f7011a1104075468592aa24e426085210a1e00841c280150716218c3b3862f0d0a220405284e301263e147d5846b1f691a1645588630f42255421989390982070427a87db113623143b3895f0da21c4c3eb8807070a0e241c5829118561a1447987ab09b251a23b3c89b118a218c3d094a30ece0b74148886a8ecf218c3b394a390c6226c4628955086624e426081c109ea1f6c3898c2b2571226e43187a112aa10cc49c84c1038213d43eb88070f3e4c3c1c4838b294205b449786df11360ffc1e0894b0f5623cc0d8868511023e0c4af489b90c6024c440835510c6024c440816d12aa1b7c3d08433127213040e084f50fae201c4af8685294521ae1c2838922be0f848b847a190c621ac44d87a11189226e4aa8433127213040e084f50fb61c4c1c28389015a036c1fc83e722a921ae431886b12b61e84462828d0522226c16e8e0f1b6e504e1dd88188f43218c435895b28261e84a50892f12aa218c21989390982070427a87d50f9200841c2801507124d4426c894b020e30bc05294a3869223ca9a8c389071612a49a884a0a82717243568e2d275521ae4358295053a504a435c9550db621ac21989390982070427a87db0e26528c46294a1125e32bca59c3e72a19528eacb85a90db610cc0e084f50fb61c4c1c28387071211fc05692f307f20f9c06e8caf23fa35cc95ed2bd19a1504e0b688c4a7e740e42359016a7d311ac7d4534f8a42143c317934e8c2b0e241c58614a69f256c49c83850716) (q (ReplayFast.packedGroup 6 0x124603f942e889714ec296906e880b101475f8413a2de0f548ad4405a2d645d41ee9156872327c476286051de90e2e25c84d1098a2ed21c4c1bd037606e44e1438783be077433c8342870b207c52e437b8952128c33784e2869b2a7c5048a8726562a9219acf5322aa0fe48b84301a3524694974897e85d71b749fc42dd8a6e0e4a161c1bd092109ce260847882db1b7c19a414ba5821282092c63f04e5041e6228b1c81d70a4493e40b98da24f2a02ac629062e4b82010c65f0cba141a00dc63d061e580a00ac0550042112c290850f0c5e02e400a84231206006c075838507120e2c08387ab09b2341c092862107aa48b2010c0b9002a108c481801b07120e2c01081070f5615d2083c8ef084a2392010c015070a041c01083d507b248aa010c40501720054211890300421094491810700aa0e241c59251088e2482010c0b9002a108c481840500aa251c4948615127d005602a8021002a015400d80eb0a42143c1c283890716052c317812509b2138c3d5935111de23d432d86d70c420bac92a921526fe11b40c2902e8297015400d80eb069623bc95c8629269a23a2092c38507120e2c907925108d6496a083c02100a9005602a8015004312ac1bd84050895005600d8389071600543d588ef00420e2c1c48390804303ac00d838b071200543d588ef0dae02e402a85210a1e0e14317935111ea196c35686b90c420b0c90f83bb0be1005605c884d0036049401088e51246052c00a40238c7a0c44329401581d61b5c02a85210a1e0e1400a862f1262188433082c32459005600d88e500aa03ac29080230a1e0e1400a838b0c6a18a41a6856c804303ac02a801b078223ac08388d302da0c0443d80210d460d1c25d402181d61a8c36b84f30fb2204405c8055129a1394b0182dd06123284010430180360d24475416d803623ac0a5c14b09b5041e1e0805501d605b41c3802109b60c0426c4021803623ac0108385002a0e241a480a5020d0e1e05c805501d614842878387060218bc26c894d0c421104936438781d61a8c05c8055070a0e1c26d887b08820ef490c856908d64e22180c6a308262e120b6c3c1070e0e2c07586a30dae13cc3ec881101720e140b688550882498c1de84db09b215a41a984e10cad05b61e0838b01d61b5c27987e10f021f6c38980b9070a05b41f383e1244905b6a0e82dd1856318c4598813112104964a383c1125102e600d8389071602e447887ab1d6602e4092894082970d3426c412581722544929814b00aa0e2c1c4801b11e21eac4a484b501d618ec180816d084613cca7b87d906121f0c3de848508f60494086936482db0e2c1c4838502da483490b83d9244905b607580550172006c478814b06021484287863502d90c06310834d12b905b61c4838b24aa0f54933414b8172254405c838b0712006c47887ab129221fc0a48055096a03ac0108385002a1b5c9c184db0faa1e8c0b688bd060224b42cf80a510be052c0498f8508da241a0b6d5f702d9138616e831701d5112e34284cd0896220a0a5c38507120e2c928922107c23eaa05cc0550036052c28e80b90a2e101447584b509c102e628e80b88a2f12ac28e814b00aa006c1c2838b0d2a0e742cb84db0a2e23a22cbc10d01d61b5400d838b17ba21bc47788710286066c0d3843102ca023404980e5108514760a5834b0a3915d61a684da8a3b14741c583890f56136228ec38b07121eac02a85210a1e0d2c317945b070a0e2c8c3917d08d6456a28bc0eb0c7601541c2838907160d4c0c282dd0a2e111c8ac916d07c23d5a28bc9470862104a270c3850712068e8c28d2122dd052e02a801b01d6148428783890716068c31d88e90f561384a2d862f1bba13640a544e181d6068c00d863b069623a21c8c7ab17ba21bc0a1801b10e201549ca80ea8347006c0d18391086203ac02a835109770b74209c3172aed0e461a588ee86f7130425a8946834703ac36a80550a42143c1c4838b0c5e02e43d5945b09b2052c4ac843109e61f6440881a30bba4cfc32741a3870a0e2c93b414b8c42591a05cc5210a1e18bc07586d500aa006c1c2838911de23d426386210b56498491992830586136432d935080ab006c4738055069624ea02ac01b11ce03ac366838b07121eac49984bb0cf60e1449a84d9105e01540468149082501561a488768037052c290850f0c5e02e40d1801b267e24d4263887700aa0e141c48189071d0bae33f8825069e1f7487382dc8587131c1ea83df186e577a02ac3850712138200dc1a30a42143c0a5862f065203ac011801b004214741bd83850a2e0e1c1c4838b0c42133417582c30aea05b4130820d072201522bac1b11b0a1b340d895ef0aea235a1c8c14b09c60bac0d180eb069e0b740d89248871f33c49bf921507ce3e2a02ad25b24f248b492191b7225e440c30280f7071e0e442aa859700a915b6091937c85d70bac0d184cd01d61884366814b00464d44096872b05ba06c4af7893f1046204492c830925810bae0d184cd01d61884290850f029618bc1c2838905d6138692d922d07be4a0a175c14b09b106c633181c32935068e0a5894501d624ec0d1894d1fba25620d1c14b127602e4441844b0716068c4a284eb06ca06c40758ddd06b60e242778e1f02a60bac4ac86b712621b5c21284f30faa1f843f287810b8223240b681c5025a) (ReplayFast.packedGroup 6 0x16e202ec1bb04da0172423c3fb22bd1f3e2b6801f087650923cbc4330f9d16f678f8f7d059a3d822d7c2d71fe90cbe36785ab1b01007e423884b0cb216bc00f8013014a0d5419745b9864e0c340ef81d90a23454483082cd2265139621d92be897f12fc3cb432f89ca19640468183031216e42de8511065d13964a7885709ca242a25fc355097d16e60ef81d91fda16e4836485b8382036a425c84b10b610cc4a7484b886a10c442b456d8ada222c42548919d02533c754488b885210cc493484b909615b4212885690cb132447f4861838215f2428c7dd1e05211e1a784be8c5f3fcc7f082cd1f7d13960dd80ad09ca50b22b6c4bf069e21442b6885705ce211a2b6c56d0c5e0b9c1aa89568c5f0d5448c456d8376219431784e70da21f3c47b856d0b8221823e7c4c727fd18be0dd81d903b6242c49386d319220dc4046877f0eee1c543d487510f9e51c47cc927d00520efc445862f042a4c2c1db8d00911707dcaa8874090cb06ec432890b124e1b4c27685c106e21ddc445834911d9222ea93863d12a5219617388650692237a428c1bb069e214414888f7121613b42e0834906aa237c48c86630da22182432cd57122921860dd835f1202245431d93bb2b09214642b884706aa219442888610c464d3202ec05d276e0a2c423405d837609b414693b680b3017402c488981264bea443c4c71bf522160a6818a9107030401248818862518243fc1c129350c46188964c83eb198c0fa487d885e4db243dc243264d1d263a48bc2874735041d1445581ea1152312ca5114521b6431283110c7a369a05cc66109621f943ea80b88afb131ca2a457b8c1a1514ad882bd002207e40f544fd8afa13f42bd45618aba1582268c4d102490e9618b83a490f30c54a304015802a52ba3abc0150ead107600a841c82b300540ac414d802a05322c0c0150b01053e00a814e90ef0054a23466b802a19aa245c0150915025e00a809690eb00546674873802a5452438c01528b1173600a85cc90df0054662486d802a50f2435c015257521a600a938c90cf005496a416f802a05ba431c015255104a600a8128804b00540124525802a149242fc5f916fa3a7c975485994ca3caa42ac27b04d5214e660905e909f4a841ab47bb8ae61eea0d5c62b09861a0a0d4c1a9035521360de88868b2f06fc2cb48438da60dc22bac575110901c6211807090830844622483b838632e2334c0bf2bfd0ace291866882ab05541594839807621ca3b7c6e525991656190876e82af06fc2ca406f82ae01ba41bc6df200120d60008c94903f00046d948138002300a400c0011c251fa60008e0c8f9700046b647c18002364a3d0c00119a51e760008c568ef3000470b4769800237ba3b3c0011c111cae0008e1c8e4700046ea471b802a09b40dd93a28df31b34ae746a3837a4e4a34ec38d16151a662638a468d0b182c66a435d86ba332a334c6411979197e2678e7e8c5f569c47e46258db2550230ad3e5263517de083904d20c2087c74045bd898e24622dcc2cb227116be0dd85af05220a5448845afacea06ea2cfd1a103a23d8a139c43304e5165e14883728aeb06ec145828f122115b632d86610cc62412288c4c70a2114862c582488a3b0f8c76e45118376215c056871a865f1b7c0dd80a110ca10cc648432d8f5251c20fac147104d06ee0dd81db03ba342c0fa432b8ae617a2172c2810d62067c1bc42e39fa60b1c84042db83b2076cafc41f585b606ec0fa852108850b6e0dd82e305b6573428882e5085a148442d42db85c614740dd82db2b9a549441c86bf0d625354a2088472bfa210216dc2db05c614740dd81df03b60774a9282810d72069c1a1832b1112222c1a7835110d2532444e432b83760b6ca9286bf29aa1ac41959441119d0cae0dd952503b6077499082db05c60cac48881df0d720a040d3834311be1b6cb1182a922260c241ae80a70b5e070427389150ed20cbc6658900865759cca9242db85c6070428e81bb05b6148444c81d903b6360c184824485cb07d40ed81dd264224aa16dc29d05b50b8e0dd81f5124e147444a8521129e16d427681df03b60774ae695250502215c28886bf0d621ae405381a729aa0d0c46a88ed05c6510448542e386ba077c0ed81dd053a1b740df9137221e431c195832d05c60b949bb452183b60774990451d8376076c0ee9321037607d4ae685210a3a144442d842d125514760ed820f03b21472290c1bb2b9a083c0ec81db129e144428ec25317f514460dd81f50a3a144442b451d837607d421b842f124d145e83d9089058e3f2a288c42b109513861da882e83eb030c2e981f489a31f0441843879fe241c4165913c837722dc268838710da138445386df0376231c1a588a30cb2051c046851d1c9506ee1c3867b118e21b427081ba89a30e1c43684c9116d12feb1e8658870f22dc1c38355098e231a1c3c34911460d5446385170cc6138445386d3037e14443bc880709a21a0a0ddc1bb11620e1c1ab41bb89c2229c0dd85110ef2201c25f866126a6230228ec4e1114e0c5c46045179076028432c451189c2229c0ef81db10360c24185938b1141143e29185110c691396046865889c3077c0ed84e127c62282270c8c1068a228c6ab8351118d134631188c0870f056c1c344bb802a03a49d480b528790ace1598342894700545e844a1830a))) (q (ReplayFast.packedGroup 6 0x3a7e47782089cff16142924e4b89c6346c1138d891dca1a741ec8ed699bf337c74e82111d1532fe19e86c097ab181ca9e404f91ea256c027436d8db20db2109c2b1197e087c1098bd4997f0ac45f58215197d3276a8b845f197522ce15888b2900b201464e408b834a022c4314df1898e37c23aac6791bdd02c605887549c3b0b5c8c54413882645d270cca9f1ae22a1a70bce091c05384e54f8e0d899e283a704c4c9098228222b0c3bd0ac258fa701caab097a283a3f3c7e729fd37c62698a0e9bdf4d7c2544ddda0c6458416691349bab0d8c0db4dc9a54a3ab26dcd147228a0f548a04db3807a22f2526c4ad149936c61ec8f9a9b4f14bc0168da69247088c4914da7845e538a6c9cee11e0211ac7794ae395c643aa6c4c69d1dc1361687283df21e136061e78e929adb146c2ac46279ee2189a6a7cab305ce2a426a6c00f079d350e26484788ab315643224bfd97fa01b26a0c52d0a52457a499cf4b03a244f2487c933121e0b4c81c4d2792b60c0a685c95b2865342623792009a0f0eec3b74cf18c4627aa662ccc50c6533b695680d70f1133163488cc49813072460445a38b4614920d7c13d048906860d081af028119ce339824499bf089c10d905499ab22ec97e4c49a8360094624815499a7086c7ed4a939526109454f4ccf94fe198c55946578daa195a665c6d70d9a2ef238fc5370a761c7c85f4cc58c0e18d2318c53d0c0e18c2660c07f084119ce2ad88c0868719cc1a14cbd8d6e168c4ad4cbb8cf24ca265cc6e10be132be309935e992f188c5b64b3f834206cc0724b1f97762cfc58f4c9595f22b3457b8d57158131de00e80c498df181c31a85090c89318e4e7878898af23bc102415d980623140ae41c7838e062a624c6b7067a0c1a622c8b3118130be46d882e9857010c957893693e71a344f94c0381c603840db4c0192b61b225fdc05704152f768479075059e3f0a4abd08d12ae40425ebc12b00c117ae27185ea97a306f40dc898097732ee484b847521392ee62398477217125564aa9282970b11cc2cd4b798b3611dc9be4915922a2db25bbc1c110fe1a8465d49af896e2d924d0c9e113be26846ab89ae96d312b42618b6887e30fc425684b113c12c76a0486b1039d12fe32684be8cef0ae41a186770a492c2e0e688bc94cb11b423b8fae94bb040c9af4a479e163c642358f1093e71a4c36449f1ac5a40b24eccf0b1e2e0f7c786495f92be11cc23a91cc92bf471c23b91f492bb11c4806495b8c8619042924959886225622cec59d0d91256621989d292af0b2c8cb495588ee11d491549539f2a11ac7c74951859a3d924a7c10b0e3525361b3812911e503b60d081b301d9252e04080c492931ad436285f0928f00bc29694e2928b04d409d81b69283556c7b9493fa232445c1ea911a927b49ec235928492770eec07449398bf23a4a46cc56311b124de1bd84da82ff05fc0bb81b6926b09049c04933921e3f2a498c421088524be01d852f2ac6152a496c6070a4924ae284820c925309bca52492785e25082491c0510aa63002483c8b30419123e382806c890705340db448181fa00920c9c7d90faa1f0c3e4848109061a840c9848e90a7241c429492185a20b54839491f85a241a248cc51b057924561878b0c92231abc35f85f4921f0b4416a90b09217265414589c2920f0b5c684490586fe0e0c8b148f98c7a23e2481c611057d240620e84a691ff0a3414b8ad891fb23f416882c51ff523f680482cb232523ee98286c38d8645c41ea915e887f10fc95f469b8d362fa247cc1ef06264ad247bc19f289923d61b2812d036d23ce0e580b7036d19d61e4867517ae108246fc1e111be089c1148efe91e3102c9d248ef80b6015c0db48ed8212185c66648eb846e114a474c5372769239e11a855318ed166e2cd88e7207e11c480c48e788ca119c810459b8b364112472c6631a9d237e839918b045e3ada46dc3cf079a1674252405984f634e2026c04d00b11586026856091af01349bd48d5809a4662469c04d2761233e0268f289193013464b48c7809a4f52027c04d009d179e02685e68d830134360414f809a053a462c04d2b31184e02686128c0f013430348c1809a41da45ec04d16f122ee0268b768c23013430848b7809a53ba081c04d020520ae026882a916701349b3416f809a05ba3c8c04d0f211b2602686c8836f01340db47e786121f9c5e788fa91631b34af648af85160a344df48ad8c1a3622100c20119d922ae21b8a94914f15543f148a38e661bbc2a548a18a1a163244fc50b03d50f4e28d83d287af4e04183404d87ae568c026489d848255aa44cc07303aa014444c489b84964cea44cd4950f99225e2a0823f264d225610d8db891170b7c15f487b885a2d1a389c1c30c760e92277c7db0e26216a1f8c9d9098627ca1ebc3f109de0f741f183d7076a3722277c4ef076a0f5a277c4ef1c0513c69ec87f089df0fd41f18db087af0f5c1f783e31be10f5e70183d71c310fc627784f1262e21ec1f883ef07f62ee21f8c87b18de0fc41da8e1890f721ec6e483fb189121ee1fa83f718dd215e1608306909721a42fa47cf8dc217d231fc63f2ae51eaea4182d72c1516e6148829714c515b62a0887a897f54e411b92bc836b14f40da405da5be1eaa00fc05d0ada139400f405d8f9e007c25f81df03b61abc372805d20ae) (q (ReplayFast.packedGroup 6 0x51b40f1441b883609aa81fc59d07953fae7f284651fd535de28d8d769bab3fbc81f918a820b04140808dd5057924864908fa0a07f0b3c89d502d8b3a0f427accfe322a20b3c89948479eb23d3c423915a9eb33d641fa83f71eb93d668c283f91eb125ae4b58356866b40fc19a4e27869e0d442714341a1260d0479247bf9c4e1efc8164f0da0c23c347f150f188662e72873d6190c0d16762cc859ca18f431c85950c9856e0c1a3efd58d0fbd431e249839ca16b124c22e4031806200e401a8f04972b2e542198431130524864908fbf05a63fca48fc91f1fd13d561ce845f0c5d36766ce906e883709641ab441988361064a76819f035a02127a9ce17058138767f482d722f5367670e8fee8c5f214c31743db9b3a3d4c1ed8f5c9ea70fcc1ec8f529b3b3d548b583e722f10f6e1ed9170946728cca388a18987f30fc1fc8d9ca13f29e41498a5a9e5f3cbc0e890d28f7f389c3df8473250142767ad909187f24622600c3651801420613594ed127140fe81f94751eb91f7e3ef86c8a07f0f7c840502fa88a53b2805d03f205e0a648054497ab1a125c364508187ce3d3a83bd18d1fe20b3c89e5019a29e451c2ed914c98ab0a6c80c4b2f98aa2cba81fd03f1479228628a88a08aeb3f442ba50198532270a54bd01922b922ae54b88aaa0ab0a5452c5051a0a20a3c14d899aa0a327f41468afc9e8b284c5588ab9263e2a0a54bca97051e0a6c4cc4a9795f60a344fd48ab9e8a2ad243ed36f152e4dbc43e88aa8917122c20f40319e9e00c47f2504fa9b221d281fd00b05162882817d00b051e2862816d23108ea48a280cd0c3042e418a806c95b0ced40067bf85650c293fee7f7906f059644ea150c52f04520a82786c2cb22652256028889490af04b442b41ab8da206aa0a7c1c5029d2f862648f0c80471b640114015aa4a00523abc50b0ead219e7e8886690d3010c434493f97c224fa665c6d5199519d60de93488b97172c33a48f386ce23ca7fac6d727053f7601d95028ce310bc9fd4669825619a2037c67100dd3f46ae6801e916707b445946f98c461be27d7c6d527d9161e14e85868d0f1b343434fab84464b227d0cfe320c20b5c8a84df1a9e637c45594f0b9e1a13345294ee5a9e63c345214e998522281a6c4c0c5036d0f561ea83eb23b10f568ee83d523c936167f29063059644d22d1c109003e168a530c6e5272111068288440921f458483182d71fc911062208a86909b243ca8f444192fe0a4453041ef953e2a944268a08821311040e581ef025a576c084963304ce17cc4889401060e3c2ca0d4d2787ea45d2691cd2316dd34168ba8eeb044e42aa650cfcd0da22dd25e4c3032c0e218a5c2ccbb06ad253669381db05fd22961358e1704c10426220810890d32f24ade46259ad6229225dc469170a489a084d6330be6077c25d801103de4f4400e8105129a576c09681cb01fa0ee400c83650d660284488941b060a0c2408482b720b250742c2953d10d21f3c27184a511b618946504ae39a0a3a64571821b1b1134167728d0504363612719ce331eba4fd47aa4e339c66455c1fc91789c670fcc1f6915e8a3f38cc28f83e907de472a74cd09107b2089c1088e989cb70f2c1e685131c97005c1044e17867209aa650c4df069a35a45bc4be5a1124eb48e14877992e2dba33bd60710ed147e8f291c307ea47820f7d63303dd10fe13195c883df07bc650830d2bb64cbc33b8be507724d5c04f809901421b8421f81ef088215fcad783b30f9e416450e85c32b1a07acb048ebf0a3e1494012806f09b6385c719451f83ba147a5f2c441290d23ee1a582608cef19dc8f795da8cef19dc0f78ca1061919de22095db04ce4cbc9ab809f013202840f783b917ca147c25d8019194215fcad793a911ee524433b451f8a3e06ec98388fa8cef009407e867706ad2f965f2932e9c6747cc8e383eb23c131ae08281b697cb0ecc5f24be18562087c10c8be0927f0ac469b821b17d523ee49f88fb04de436c87083eb21a9317e62f83f507ee31aa62fce3307f2317a701cd55186b0fe461a4d69a9ea380a65acd8314532a3c5368a791aae2a4247cc0510aa632d2379cec707f23b4a152d09f1ad107beb198e5b2c660a9499781ef0dca0d1451795db23de4d5c134843f01320284184844120b22064a4884e32b1a129c3798f0d19bd07beb1981ee8c4b392c47d41efa65e576c05082a50612099c13494010ad24d5c0f78b6d15b62a2c5868b5d1f9a23e20f7c4e303de3c3466f8e1914e62acca458ab083df28a45078a1f03de1892786c4cf09a62e82517ca7315662ac46ab8a7e8de728a45248a2f0de6292a773d42104910a96b1982a48b4721a42d142a5854a396e1a88326914b22945034ad58826396c1ef8e6488270fe41f08ee6854b4cbc2bf8ad52bb60264050844129b6175c0638269064e0da440c958d0772138ca79841319be0a943ad848f1e19337e66f8eb1219208548364b79a6fa2de49cd859a9f1f040c4364f83810a09aa7b8c22721693ca619f826a986f1b4461b84f89e23131c2608b5a9e1b1a7476e45818b021b22785c1ed05625244477468183861a02429c10d10a53bfea6982ba9deb15dca3588389de735840e588ef11e6082275fc10720c23a1410d904e95ab072c2208ad5275121062e48206820f041c4208227044a3a52759c0870799) (ReplayFast.packedGroup 6 0x12de4fc84b713d93a2e11a82291d15280e5018a13140a355c50a4ee7863e3b9a277c4ef09e529d682a8a74936727e44d28d5713654976510828d1421496e00781eaa4ab1b5c3294c77a60222f463b8122a4a708d41148e86a4a3278c0668a46a14f428423490a6a49300bc01c8e68a40348049145227a0c645741178eaca4470bc46ef4a418aca017c80086152be5197e8738634896b290425a865ea44309241919420a42f4eb4900d2031aa23b72483c2490646241a4adc95b20ad477e9d6915aa3b703347954901a6c2562428a89009b1350841de49d191de0bdc6c4495992b227428e7c1f9049146fe068862ea2ef39b475482cf1d6d253e14081a7035a253a4e9d4cd13a53abea88906922ee08bc75750c9a0da460c1178eb0948721cca1b49d390ce0a040d690c90e35085e11782171d4510ae2158437137510be2178b4893a3290c4e8842713a5275e4eb8623171d45c64fc84351779220e66586d10db62f0205ec0bd1105453602b841ea0af415c1934ec9889a3b22404c2dd0a6e2022877c9e3054a2ffc7ed44118576235c15e859b0822586286ec01919d143663099360a1af43bc91184672461292e940922908d649d21ebc95b07ad197e520865e899f15cc2f244b5896a133c5254bb7886e2eda4d7c9af16dd435652984b7149540f654f8a87154210c40b64a0d953e05b45434a0b9406282c50684d11409036604980d89cef0af4b0c88d69b232c8c31f8bae820b041415f4b19886e2e92514c3e107f249724e6d2c11c3d246e88d84e288974cd477083fb1cb10a964e69399207a11ac80e42138426092c530891b1452112c152818723c928a62258183054b084c152844b0212007c1aa90d709560714862834914c2084c1258a291ae228ba583cb07062e0c2c58c4b97acda2dd2532d689172d291e5328a46960f2c1c1878b5894cb299473b8f8a8897084c125821314c2246c109824b089525260288553240124a68e1846b23bd112e109844b1292364453085f30dc204242eb93ab075e4f3c8f2964b242e437422089290c521a548e64d9184260a924a4c9490426092c530891a9293112c27191e4925f10ec9a5444b84d22984109824b0896246ea8e941f0619112e10982211236175c22582210bae17cc21d83af1b2224bc86a90d89237084c48d8109285e01e403d89491289246e109824b14c25474a0f830d0be6547413381a10bae246c67389f309c5084e1dd8212a1af07149b990d7031544764e1831713ed4436687910ca2331b5c32750e18102251286ed1a913092c861e484da8427162c1094915922a0c2c18b8b208427298410990dd0619084e79a919914c2091486e830d04263cd286ec911283d084e109810922e10f564ad941e84270914084801f21ae0f5428f857f0b0a0ecc109491f923e451a86bc0a30136430609493649e630fb4932846d206d3bd61dd8e329d93103c0db4ea785220b9a752c3f91db9330603c8cc09d2b3a841378ea6925314b477a8e951d9224a47524ef58a5a3bd40668f31239e3cfa77ac02f0a5a251c49190d688974504860914d20c2112c2a98ef4a1ab0fd48e490d51d8d436691090dd04de447248dc91b21b247dc8e590e11da644848b691cea1b346fc86c91c921ab435488b8529239d43668b683df23b6436488c91cf84de3eaa497cae50bae17e46c8892f237f3b1c765c3df1d9524be49791c9210a46fc278c4f10a95421e0c2942e925f0f7c8ed91cf125e421a809c97b1b0626024afd36b12f5084e03f891102120294271803f0dc2084c95f87de92bb257c801895d20251bce3798e56811706b40455221a38e47c476790dd0a5a3eaa8f2d1e524420fdc1fc91f2a4433dec1fa8f76a42f3cd494f843b0bf14856216816ca41f138c2524d91a3aa47dc8e58ed3125e4232109c1090366084c6c88bf512f948368fd91cd07f23df2030c1a700c148069ad857694bf13d4955885b2a1a02b452f51ef918a02928f2d1cb238e0fec7b651dd819e3df28ecced505ae39c28dbc61308b5413e2e4904e9d0746dc16982c91d0546de76282c51d21463e8c79085059a4732174c77b0eca0ba28d4ca8f0522299a8d2c3f91d59466601f93d0a32732ec26f5171a2e23cd40c2851ea2e30f542488f349db70c34091801901fa506c0974e3b95620c5c545497d92fa38ec4c04bdb97b6078a1eac3d523963b6c8e1507987ba45c275fc8b31d3d3aae7559192983f131460f45f78c12041a060c41f0182506a083c5f71d7e041c83c49d5a68e27548a3519791761492293c55b0a4d46560989356a2fb1004af0516f805e019a8b6c52d0a6647da8b5c02f007239c28b1d1e31d9a08bc8444eaba3ce0b348444b8991de506a177c5b705dd2de6164905e949b166c160438b8716130c526496baa2e25aa42ecf1505963d9a038d28700e22172521c4351711238647084332b21238675589c290bb217491583f31f09234647088d090f726f443d8b5493af2de44eb89f9085e2e324ebc42b086e275a32fc65f148545160ac8eb2a27b42a423590b0a2670bcc19d81b686834d0c1a0512f8ba658e288dc18102f206da889c1590951443e20e84a4997b05f40ba81b698d71afc65e4b91858258643604b7993fa2ef42168b908b37040463544bb96f2166c23a84ba93e3403c84582cb232927664ec89f107ce0fe480a51038a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d046cb8f3311f23e22706c3fb203e4684167923298df33d41da8323027a276441784db266e0dec22c805d071e0b3c7b18c6f23411cbe75680311e9e0cd48a9806d0e5e17e41bf910d0df91bb676e92031f0a48a42e7922a80eb3ab40188f4f22a6430c8aa806d0e5e0dfc0e980750dd9241e191824904d6246446085f9067e042c28a890708b64eec96a4a6f953e2a1cafe8a6e893f427c540440d8342297425d41a9881a021c24f81a89b470d443194d6988ee2cba637c3e7233524ae4958248976b4c6c2ee91b2953b2a745da46738ce60932555cf5514192a768598685214113062608e0c88c729fc2314a9b8d2229ca53ec5ff0f120fac3d5c7ab237a42fc165904a94f7424c76c92c521c91c7e38f93229417031c2ff92ad273a1d0a504d22b1b1e3be2231c4631419059e54d8a7b15462a7c5048167153907be0f78a7b028e282225ccd69155612e4505888314fa4f82555c1ef14fa282253fd2990ae64c72539cc6f0d9113461e7837a89732a9c5078a73155629fc25c84d09b2b36546d153bb8d264fc29cfc545273d4ede04383ce893f127c1e845058a1214129dac66f2a3125564aa9042a763131435153a391a2363a9d0c4c5140d4e7e348865ea1cf1a44873947c8e1b1c3408e539d80a6363a8dcd1b914523d9a448cddd1b1e22429cdc88d1152402a1c1d13522ba3ab4861915903ae01b42a983830c0a55d29ccd399246214c491753998a5214ac91953938bba48ca882d1891dfa086c882538f86160c5c592516f9de23a241668ebc9b1f45bc0178d8ea42f4eb490b922891fb077cb2788728a2f23f428b538d89323aca514ca2907ce48429a5d34b10594e269bf8f871f6e0fd47d8537fa6fe48bc1fb927ea6ff0fec1fc9228909f545c427537d8a72508a77bce8b1ded4dee80584c911194dde7618e8f059a3c0298fc345145e22a450149199c2e2464452531ba16e410c16591b4a54f2abc2d58ab2a54b260c2d589868d2f2a0452d829512f101862548061222519ae37086970cd64252929c03f03d5167e167859e896327044e184b1139143fe1f4915e94bf070452f4dc99b924a9474382111d2d43be89380731f1140a60d393e69daf494ca994e9da1fe08d410e8e9c8a3b3b8428e8ed69e970fd41ef90289cab104c72a4e599dc23b5c1f38e589e2339b498f8eb6885f3c147af82cf1e9510ae21592a7086e10ba691cf111a451cee7ed82a50e7643ba975cf251f520b5c7874903a5d6240a91bc9810986261a062c0790189461e4de816d13b544e689c9186a3fb0df41bf91fc9253547c9b08928a327464c1ab516385ae424a827c8a303c53dc61468ade82ab05548274ef79ee23bda86bc96d098e25ca785cef11f5203348bd4e999d322802776c8b3041912f63ea875101d50a1625e828494b322bc4c9439588760e524e5c29114b1159e77294f31e15109621289db08522dea212c4250866272a20ec6c90ace10720b7c11f02dd252e13c894a9497435c525422da2c648dc776822d1d1148de11b822b21594356980943319612ede25684c3176d374e91b8eeb2156374c93448f9843623e23c5c21d0f1512f626484bc96171ab45854cbf80ae4c6a3abcfd10ead3126255882e8903077c240486390c63122637c6af18dd0576071815c817313a405c43a386fe0e8a47cc5dd11f12266014889896171ae465f475582b61d521c5c36116150a16142838b21a94dbe8f08eeb24da49a491b8fa3215600a4326853926b94db62c18524920324049b5c50d26c14d9e2c183bd0aca092289ccfed059e44e26c4cd8904914d6e1d9824ca6a74a748e652a989b64aa2045c08b06054d46219965ea63b2d640b68b9ea19f00ac2298477263a0b726a3cd47219d4d3e19190c4a3cf56f431b812d119d04c628a864102612f962e6928e92532f9449491e68cef536410186bf0ced4d3614a89ac82df07b4158816ea69737143c24867a702228443347f589921fd29a4c62119b14d1e0e095e6a687110c4ac884ca67f0ee4126532f847e07f4b1f4e5f9cb2397c2358e66a6571b542f153298b360aea25ec4d309794c7e16b8e80a08b518c8224fd7853a59f26a3cfd705ae413269dc9591a8d2dce69d8b73156d498e98f926308de40ca98fd03924ce11a49364901ab12054c480531b84f20812982c4c308f912de0fd887487e30fc425b4931875624c24adc95b064d4bfe0088ce9999a145467452fd95c251c45a75171a2e210c421989fca5f702f420f52eb86c60aea974c25b24c910ae21589c4a5bf4074165919ea5ab0ddc37352c98c4641468288a69156e0a544c352bda51a188c69752bb92ee25e46ab8986809f013c1934d2f9a5e599a15cc8670572499295cc0cd1ce943fe77b821b21fd477e83990cf042a3ada5dad1df20d912f625e8bb480bb017415e52b5843608447444419aa961062215c42b13854aae4ac8788a553116c954863509754aa65979476a50f07cc9d68abca17b00349e84eff8f121374a6284b49bbf23741788fc691bf237c85e94511d2109fe6ef88d704fe3bfa7c5cee3019a3e2a93cc47108e63c6293bd2ff1fa93f1e7e3862e99a70e7466989e2936726cc4fb5275964650e45d74a05940a282450a9293141d499638d8280896f12dc4ed526189860ff292ec29b24b93a8e10e82351d4541560de84fa93db2ae455884cb1425) (ReplayFast.packedGroup 6 0x50c0788391064e116499b809d08c7382470944598612152416d89d305e217fa1c8c42306420d4498f42dba7362aaa159c625111903c676b922680eb10f41d783bb0396031c5a58cf501ca09ac05985f9067e01d499b84a7096a027203ac659027a012452180f1087a09ac2fc81cb01ca02cc5a583bb0bfe243c48c8ed706420bc403a415d82ba117c0e5826901ca02cc084843d169633d409e82b3002230bc271869306962e420aec1cb04d203940598109087a2d2c1c88cf505b6057400880270a320eec0e58b4b087a0ebc211813d0612017419382df01bf072c0728cf50212147471b85130a363bcc9af80df073a118c6ea40df8212031c59789e31fb6037c22c415d821210f40e5826916960e4416d80e5027a01740f5850b1c6e16b41a8815c8b5b042428ec38f066a35a44ec42db839609a407280b3021210f45a5839119ea04f4159801103d20b6c28cc35106ee138c617882f2b1a32ba16dc1cb01ca33d45a581d9027a017408482db1d3e144c28a8e3726be0dec95442db877604249cc8423027a0c244ad90570b1e146c31c935f05b612766698b2f14fe457216dc3bb084604240638383165e402c446957728c22a3a159c109039609a45a580e500ba07ac2858e3702ba0d444ec8335165e0464805407583962d2c1d78109027a031c03a8b2f201604644ec415d89c620ba02ec15d00ba0806acf933e80bb01749d480b3039650ac0ae944911ee18b49579491261a03a4655820f25ee09a49d2824d0ce616244a182b30c6a0b6c38f8109018e127428c8729062e0804a7545199d0600bc03687070dfe1e3c3998393107244f224ec92907d642348f6884923f50b6e08480c7231e0b6c76c921f23fe424c029937c85b71ca46ee83171065057616d815d071a0c8c09e805d275202cc0e5930d01d232ac10780c704d2099c6c48589093a4c5cac68c9d298a331438f92ad071a00bc03687070dfe1e3c399839303c62ee493b449d818e12561c6869d1a3601b4967883885b705741c68323027a01740e5930d275232ac16d4405a70a195a16dc4e301665244074810904d21a4c1a58d8926ce39dc2c482db1c6e35b43ef42dba66e138c26d837b237e1a4c4f986130ab1057616d805d02ba162412183b9064604f49d480b301d2072c6558267080a4c5cac68c9d298a33142ff440585b601740ae858904860ee40e5930d018e083c2028d1b0a3a0344036802d198a1bfc38f946485b701740ae824307720c8c09e81cb261a32ac2718109266e1a4c1a58e770bfd057619181cb261a50aca24815d2b3e24ac9e3415d8646072c98680e904d2362202ec1cb07760b6c02e811502ba02640708db309450e469cf863282bb0eec02e8115286e02cca2792af19ea53f41da81cb195605746158c2e82bb0eec02e811505b6290c07894370166029ca27862d255e33d40e583b5075e108c655820f018e0efc2fc8e3711b6163c25584e3266e19ec0ae8519072224cc0eb909d092a394c1fc8eb4892b0df4017806d0e0e1bfc3c7839308b255b49ae85510a0e187422491808723042406384950722127473183f91df9127624e83f90bba395c7338e5f0c9a2e8a24eced31cca364c78080350c9a202224ac519005e01b437e87070f1e0e4c22c8495127a0fe4363449580a61bac017837d128e359c6b994170f4a1e7c1ff8d0f222a4484164913088b3254c1fc923d08d6491a0aed39908b205748a089330592458222ccec71d760b24771415d80da1bf438087f702ba0dfc02984950b5a17747c3845922491256029837f1f12449c22cc0291a1d05769028cf7240d017616d83b5075e0eec0e58cab041e031c09e813700ba09b405b92130cd22d2c479886d02b2451408184db096a057454e809d083b346c41c92170e6e1cd4a4e87050eb201b415185dd1df1057611e826505010276900909680bb04dc1d782db00ba02744369609047a03841da83bb027a072c655820f018e10740ae85e709b612d498b834b1a3618cc25d9216883b0eec09b805d18060c8c55f83b5075e0b6c04e886d2c1208f4572804b01c2027c04c8325027a083c0e580c702b60d5c20e8459092a2a741fa8eb525a641c224ac495266e0e74448445987760ed409e83250646017409b8c0305b60274436804b075e582411e815b06ae10743378abf15ca027c04c820f018e034454d8459093a125468d94231cdd116606392ad25a64e8a20ecabf1b0a19bc55f80d1153617fa04ec13700ba300c070809f076a0eec191813d05b60ebc0e58cab00320274081914509b612d410780c704d2092468d820d242e141425d405d827a0b6c1da805d148610460f2804880bb33d4a1b8109076a0c8c09b813d0396017419a88470dd2138c249869306961044085405d8e5e04240e58cab077604f409b8cf5286e02cc05a8907047a079c19182db01a204241da83bb027a0ebc063805d1c6e1ba4289851b198a191428c841d25aa1a4c1a594c508b2365c47393351cc1239e017875d1b1e49e47c88d671f6511661fb83f91df225543a78a0880bb2764417803909b64cdc1bd845900ba14641c78477059e23a472a91b911ce3cba397c0c7041e072c65583af076a04f408483bb01e204dc67a9437016602d4483823d0e5e03440f3832305b6098c6378e370dd2144c28d8cc50c8a107496a869306961bb4a62844b1c1a)) (q (ReplayFast.packedGroup 6 0x47c0ee8025029a43820e7d421229a08320e5d13b1d5208bc82f41c79e36394c1178f5a82d728e48af41679a9244120aec6af256d042e7af83f922c103ce3118b9e81db1ae4a1d40e98aba1dca073c5db1245039638e85dd0f55037e079809881430b3c884409986fe014ca9840978a6214a48c5405d80ba028459f8099012e03a205bc8a12a79025e1dd809681670ce499440978216025c02e80a1289d025e04b80998142017204bc0e9027a025c070805d026e32f204bc0b3012e0ed4084805d19ea071c1598cdb01da02dc0ce81cb06920d3c1358099064e552c04286c90a3a0bd42ff40b588ee3422059c10900ba33d40e382b319b603b404b80b7016a02ccacf843d06920d3c06f88d92446125c07240df812e01741a7832706aa042467a81c70566336c07680b70166567c21e84230612037c22f82f5092e0e3c28e849d21bd037e04b805d069e0c9c16f8355021233d40e382b30956336c07683af016e567c0ec843d08460c2482b86bf01ce004401381e9195e256c2c780df0212031c24e93991c321cec1c190df27260a92073c05d069e336c05b810903d6142c71b80e5866a0394597409781ce0174b11810b012d039e073805d014203a2085c05d023e048402e80a10cb2290a073c43d076a039a076ccf5266e071a073c137027a108c19183250612017408480a10692194466d865919ea071c99b835525aa39dc073810b082221ca073c4d9092604241c7833501ca56dc94c8623146d03961c789d908ee167a04ed2b51d3502660598f2880bb0174076805d056207b406383bb076a027404c824b167e023449f82690562557c55e9287258a1304605409f84d2308204ec05d076a07cc15881ed0776108c04c81a10496027404f893f06ca0d84656830d14de4abc6ca409d967e017204cc05d06ca0d8419383bb056207b40d9968d286d01d6562909280c32b5472c405da9b601d402e81cb0212031c03083b50772567ca48809d0132027c13393c70fce1424285850d078e273c779930726c20dec26d84b5225245d4775926b24d223e487a409dab3e0eb41dc83b500ea01740e5810901ce02cc47b93c3279a1424285850d1de60f3c9b0822106f6273c26d84b526dd0186a6d807500ba072c084809d06a20d140e784e30d5a03940468099013e09a41338b1d02ba52449d4942b143a23dc20e928909024abc12983b3171204bc46d8061020e12e20aec09f0132023403a83510c6601740e583bb01c21f9c1c581ef0946148c20640e580ea536c04e83510c66138c1a2805d018e4be496d8cf508460eec1d780b311ee03943f38a0521be2f8477d92432502354485c40e589c6010c9578c2e813b01d402e81cb0212027404c809f04d2099c0ae9491275250ac98688f701ca107476d851e82bb01d413483bb0fce038404f809900ba072c0848db3094615d441e409d813a03a2072c4db09c61a4c346856111420a249b084d0813b059c1d783bb084605740e58b4b00ea017408480c701ca1f9c47b810d108e2cbc805888d26f606f404e84f50faa1f5c3d1930f100e05ac99983f907c2127c542834b2bee1b7cadc8ab882cf057426d84e306961a4c0e58b4b00ea09ac67a80e5033a17e404288f721b20dea0aec07500ba072c67a80e5016623dc993850b079e30ac417407582ba04dc0e58075076a524435988f3077204f402e81092b3e059c1908da3068a315c46e89cf1dfd059e09b8075076a5244479805d0396059c74f82db0a12027c9e3416780ea0ed4a488137039606dc359815d2b3e23cc1dc813d00ba03a446e809f278e150ca4883072b3e04241938c6302ce23f2183c0b31c6e236c285851b2a6d0b6e9df807482cf567c873834b21fa4fc418384b508be157c4e7926302cd057608482b3266e04dc0e58075076a52440db86b311e60ee409e805d09c61a3475f815d1c6e142cb1a415d89c61a3426d959f29220424254845f11ba318a03ac15d026e072c03a9491036e02d405986b311e6042409e805d05b6027c1348267083a0a245c483b31c6e11641908da3068a0ddc73b871f141642cc08480c715c60e4222cc253114254f4193886306ae4ed425a845b19be12ec0b3441d816a042406383bd2c7e2b94800851311ba38dc1c8c9cf092a29ea16dc07501d10ace34992d482bb4cdc25580752922136c27183510cde1a4c02e832700ea042409b813d0612072c47988f50d6602d42b0828904a622ec71b85d5180212a42a0845f0f12273c3948d71111e18ba0acc2a5046a278a03ac15d087a0ebc1dd8423021204dc09e805d0396031c03a8459013e0384601826702860b6c28786331b464cdc34286910d160c9c159826d05024a3c178820319ce056425a839121923a2c8d94391883a2a72159c3270d0a0234184865f0a162c6c98386c92ac20be425a88dd05662a7216dc13708b2300c0a1826701c202340ae83bb027a01740e5854905b63f44140928f0d7e1ae42e6851907220c9a28ccfd105e2080c7c7861885b7050c1dd8423027a042416d832107230e4455f8fc685b70c241938ddf05b5116603a815d087a042409e805d03962d2c32c804904d6290c2fc84590a3a4cdc417445983962d2c07280b304d60cfc67a8137027a0c841a8834506ee246412b8085236e042a03ac15d075e0eec2118109026e04f402e80c700ea023404f8c0304ce) (q (ReplayFast.packedGroup 6 0x486c0708011004e00f480e81f30a6a0b5c16582d12462467c8e4860d2b62585c7fc833905e64494601832881c3241c1ef83d90fbe486c0f98923122e14d4495923101f2407401b82cb05a2467c8e482670c1a449419480e301c229348998104865318340c481e11c3656c4666832911ce1fe207cc18501f254ea495c90707be245c3ef892b05ae4072495c90707be1f7c491818503e619123efc923122e241c1ec8cef00820ed4708927105ae1f7c81a4923920e0f641ef83e324d20ed49144917920e0f7c48b9099120e0f7c1f382691f0d245e48383d9076a567c8564907922e3e6c4838a28922f241c90883f524ae248c48b902b04d2429449482d724bd24a634a84e29247241c90883f50312495a07cc0fb01f2386a48bc185007a37e43224907920e0ed49254907a296108c0bf83ef24ae01046fc8189120e19148154907a296108c0bf8cef24be567c16b90a482ff05fc1f98db082ff05fc7d2430787d60c1a17ac6bf05e923f602b894a8d7b1af45854381870247f2105c20b0a2a076c2848be5040923ee0e1805d268d022eb03808a91e73b9c12648e987f23cc205cc6d10171239e7d68a9691b3083c92e427f9bd209fa451cb69135d22460ca960e8bd70efc2f5451f869e0d44a908085283a36dc420889111ba4cec134863309c6211c28f8e9d04ee18a4772489191465484134808505b650741a88345069e18cc2718df11122437c7da48a3839a5074a90808514c204dc09e8db70dca4eac0848351068a0d3c451863309c637c470d90df05764112451c3451f0522460498a028aeb15d47af408586a202122bad16107f2463222dc18709c502161dd9521010a09a499d834f09c601c2042c63307721b942fa8109283a548442092bf259a29840e6871f08b604dc09e83b30bfe18bc3c492ad0e86035c02983450aea363c042898f07d641741378bd888b7298409b941d157e416437292bf259a17d40e68361068a021415d826b0032116a447c58926d922361699146910b0ecc8324873838a2212431c02d006e39d241ec8fb04d51576121855c820733ec249851b0dd211844f78102907320e481c904b107a0fac81048399cfa0ebc8128863209620f481088391fe621b601785dd1ace45f4422483d877239f47f9883d01ae21ca41ed049107a3c644468d5110d922361d6902490e70ed481c483da092412c2e7902507e60eac81c48399cfa412c7f9883d1e3221cc82485f30b9e40941fc883890e70ee4825883d1e320fe4810483d907a21b61348fd4907b20f481083b91cfa175c82485f309e20eac812483da0960fac81c883d10c70eec824483d907a39f2424c03b0a5e08a482748458a5a08d497a8d72907b175c27883af204920e61d5902090670b14291480980a63234a9c417f87ce492a02dc1ed0562344c02b805b02fd1fde0d7803d0fbf061432247a5835a0c0c5fd478fa836084a3b9c3f520f11cee39d935323e91cee39d91e908d6471a39dd29d08ce4712397ca7512ed06ce51e8fd712d106be0d781b3011a09a455e83b1027a34d41628d36835f0d841b382b103da1cbc134805d035e0e120d9c05d03061cbc1b383610e760e1436281b3178e50bc49894351a751cee09e82b103da0ee4125472f8d8a1ad42f882b103da0ee409e82128e53060c24846c785620d8c1b2836706c22624363826f1a56347469485dd05522cd414888448d8f0d941b0836713120ac435982a917ce35ec6bc85290bba3eaa359c36306ce0d84567929515911a7609e8d368d1f4f0c1094689a19a3cb41fc90c28d0b09f413546738cc616ac9ee465fa26a3f94167916088df4894919846f203d196676a82cd1d710bd635782f51205195e62a89f48ca353c4470831b12f9191602e813b026a47ba30ed0f72519163e23b88e88aeb089ca114523a27e163c8dd8645237a15d4841858f2376148c8d384f11d89148e30e8523227e0eac8d880d71d8918762ba9083227e163c8dd82290a5e468c41c87330dde152c30e91a68c8b17748de45239d8a15d4841858f2376148c8d18d51234e46f430ec3eb075e46c2291cec50aea420c2c791bb1aa2148a30cc05327d5163e89f8ec50b1e15d484182270a760eec1d991b1234e179e06b950489e314bc11784f08bab14bc451944a8b5b14bc2cfc22f2a9d163e1dc91a28aeb09a48de81d11ed5157e11f855da17a506a073c0cf01cd155e12193d08a470eb48d3451f9d46343228ec8ef0c1114668c48eb52696459a287d2d90d9113d6221882b079d1346a019330898318348f344b98d1e1a24303919689533b8410d90ea8947014410a81dc83df090c0f7449f93a2315a24ec53517b5125e2828545125912569848f4b20360f8c80a445b821231144698137042503e607c8c02806700cc0168e5288b31b949d5441d8a1a142486e8ccc8823003c051920f07a1027604e930a87830f04338440d8fc21e0446543c78c661a2c53943918aae1dfc38a87a91bce036a1c5c38b0db641fa1c5caaf0daa2ac21c1cdff19ae31421bdc5390a7647321a9d21d24160f8c90c430787ea245a16dc109130a04244bf810905b60c24530831712f50b6e08489810dae17cc211862905b650744bb863d24aa20543ee9055296e25841a9923685b704242f982b38846404a129c5c70f9d088636482f511ad07be11f821283bb00b4aa140258242) (ReplayFast.packedGroup 6 0x5625b8014878b0eec96643b1aa3a025437085810be10cde616833687070ed48ae43678be625621b1cd5714a9087628f832682cf0d8c1b3821d07f2059a10ec36311ba083c10e823504364cec874421d86c623741078383043a4cec74b438391ba083c99d8ede86cf0d9c1b188dd070608741348e50870723741348e6286cf0d8c46e826926890d8e46e836706c609a47ad436386ce0d8c10788dd267642449a0436786c62374111836704d23cb21b3c363041e237499d934104460fe486643658c160f121b1c8dd06c609a4729436391ba083c75a933b23490d8611e841d03d50d6607e953a860f0c1c92683dd24d503062e394ed01810ac66c687eb0e8e4ac43c542aba4a61424285893d04110866238883883e708fc9c041ef86b20d7c56b41b581c242ea0d7c1fb24c9068683883d920cd06062e48d64813f01cc4044095812a0ed40d082b103da027c0c08248813f027c36286b506ce0d8402e85f507090686acf8094813f0254acf8cb7013e31f40d08d5b2a8a0b2c69a41a1996e027c16b8c7c813f1a7404f8d5303030ee404a409f813e34d4aa2809f1a6a372c63e82d51ab5027e0c0809f0ad206841628cb683430c2415881ed04964f120c0c2c91ab5027e18481a0812b027c0c08095013f023404f411d8c7a495204ac36706c60254aa5838303e502560f9809518620fe469540958d8a1ad404a85690be20ac4137855303e614b41be836306ca0d9c1b08b3f0d662624154811d179630545f392ed0bf60af208ec6c50d6a02542b485f103e60ac451380cd07621b1a04ac095023a308404681f306c60d9c6bf8382823b06d404a811d03e609a459f81af03de08641d8954507f2329c16a8e46843330e40e88d7a835f06bc61f81f283df0ac41b2836706c20864170898903de29b44e58976836b025463e811d036a55146ad82d705aa32dc0d78d36836b34d40da82cb196d06d669a8c7d035e0b1c69b41af84861fb204ac11d012a35540f9811d012a06bc61a41819c0607ca04ac1af167e372c0f9837d05620d941b38361030215042b6932704c607bc4c481b5012a0aac170830b1a3a2f9c13780cd13190aae1588d5f1a3e0aac5f541b58562320461c4181830206bc6e581f3036a0fe42098e47059a338a209cdcb1af506d661c8c27059a31c20c0c1af03e64cdc62f411d83e604740c081b5195a0fdc71741b58302372c6bc811d1aa607cc1be82b10d8a1ad41b2836706c206d467085f11c7a098c02e8d2918222624155c2ab11310bce02e861c836b390c0c08dcb2a9906066df8ce1194606047219545059635e20c0cdbf19c20b5c651411d98ca027e0d7809e81bf0174a1840958562331c6bd40858ab64652033c64d046e3342032ce0f1b6d00267ae80cf22f1001ea9580112b6100161218557267646640068011004e02140028ee11f12098c8af912721de033404a87092562001c8d08ce921d624b44a3400784864cec002800724660b3c06f400784864cec8cc80051f123b848af80cd0aae009c13190ef224e003431981f31dc21a443458cd500ca506c2e48bd4800b090c8cc80051cca001c99b83f71df1001e1219199000a39941318eb5182a037c04285570022003c0068f0108ee4cd420983ed1df23bbc1678ec319d23a545848007081e2b9c1e781090511001e50d81810692446c1799328800b150400394e50aae00340088243000e33a406f9199267612a429b84770012037c121933b233212a423b8ef50aae009c06f8085019a0012004cf3b1eba22541dd8fa6800f155c00682430a82001c004941b270217241dd87cf0c6500260038243077602dc488851f20ad001e1d980df0486155c0069199267615b42a08009095211dc033874f20ee03340034067a8364e042e48109077641dc3e786b726a900267b482cf1f75001e29b8477059e2fdc10d90d2800b00240338005000e1c3404a40098e061c0438c870b001204720b0c21b1c2a30cc30c4085810a037e121856d23323c5c99d901f07da0eec81b408582be090c2ab8027002200348cc933b0a820ecc042826309524cdc0da80df28364e042e493e7077620643e781a720b210fa06fd19901be39947ae8f471e763e4c3ae821b125a1d04382806907761ada06fc1611df249048969101230a46d40ea80730436033406f44a987761d32042c15f0aae00341218541010a2274a0d93810b920eec3e7881920b2098c814843e810b098c1219199267602148af8f5d07da0eec8bc40858486155c00885410776017425485032642021408c84408d6f033406b8fa68a071634433838506c20ddc45d44a98d6e1ae435e90590506415c455825586a24b220dad5b1069606d2032d0eb0952014413780650dfa1d1c95882550a06564a4a5c3bb1d25251e1d99206927f0b6c4c1493da7ca4c1a498c40b260d24b602985550436564a3d7d0b5003a1eba495cf0b019e035c7af492395c22a4414689c8922f493c93983e71f51241e81190410b9e3fb2453c37f114d218e4318fcb00563a22195c6d50655239e0c489288ff30c049a48b728fbf0bc4b0b432981f20fcc1d683b5247103e607c959f1e4d03e61da8fa507de3ec407c93371f7103e607c82d71e2903e61da8fa507de3ec402293c301f23ee20bfc90707be0f9c0708f87076a05fa07cc2cd18b23d9a070c923122e241c1ec83df0fbe)))) (q (q (ReplayFast.packedGroup 6 0x1c1c69e80cd207601a4661820f27890f8e9e1804c845733fc2ae8c128273013409c8c2304564f0c623422b8272308c3ce804d075e31345e6802f0aba1e6c383813d2aae3104107822b278a30a21d5c60501ee115a09cc79d14160eac63083e3189a04e4623847308e90eae3ce83ab076a311a1d5c3ab08da316c026860b18da0f7caac8c5287570eac5e644758b7231d21d5c3ab189a0f8e1d7879c875704e4623879d0aba1bac3c28c75141504e61da879c809b27cc1da804c8267029409981390e11013625f804d0e560f8c1d58c471b7611d4642826919860b4c09e8d8687570f8c39584bf009a11c41d58c6104d23374169813d1b310f8e02e872b07c6287426a879507ea1ca41ee8e008f2b1cac1f18a1d00ba135451b8e3489ab1cac1f18a43009a28a464f83f519510f8e02e872b097e013427484e7188e371c6dd867d07c636bc03f8a4d0fa213540af8491014a1e546424a4d8dd627cc521855d075e36a2521cbf30e56282251bc3df0e5237d2514ca43146e27cc1fa8a28946f28dc4f94a438aba4b1c2c74a37875e3792514c3af1bb5287625f8c6d07ea3182504cc0d07ea305a3ccc3bb1b811e5601f82d719851cae39587990fee321402682d704d2330a395c7990fee1e644f9804d143a1e5439583af14511cae0268a1d0f2a27cc3958a09012a326a504c4770b1e282452187848e57013450e8a3708ee1caa521c6eb0aba301a51bcca907be323a395c9f3009a1cac1dd80e11c7d28a60268c891bae379423b8a09144f0f7c6e84a1d805e00e45e94799897e311c3cc8c23097e00e4026847713e60ebc626872b14170eec6334a0989d2139c2498b988f3312fc3cc8a0918511e6625f89f3009a20fc62d846b287e1ed43c98bcd0aba1e62504c4bf009a04f41698c4093e7282425f879d009a282c40f80412b3e1e8416b8835030a18b44f94a0b941201343bc84bf0f3a282c3d083df05ae1da441a8a1b80fe01748434a0b897e09a43ce4a098ef21fa450483f5103d28260268a09106a567c16b87a094131fa4505804d0772200450d8a090ecd286e275943f0f6a1e4c40983ad2a721c8a505c04d08ce11c423a8767103e20d4504d36b279927ce16687ca897f12fc4f98778907f03fc41f49f387f224c640f86f58772567c40088130f420eb437a94730e4521265e286f4897f12fc1da83bb075e371c6d48dc117e6173c69e44bf90920ebc0268537006a13ac1fc8de5182e1cac25f84771b3e04f4654484987760fe471f4799875e3132395c2dd0b734b1c67f43ab88e211dc64f43a18b722a2c1468ada809b392460e872b0f320eac6e6804d07f231ca026c72b0f32212470283ab1b9a0e846758d03009921263cc872b07be0eac6e647998f3237aa3dcc52902ce55223cccc1d074233ac3cc826918e51e6639583f91b9a0edc72285cf1ab90e861d08d5c8abb13b4275940e87431cac2ae8dcd183a14d41d083af1bd51bde11381e28abb307401685350e560edc722822f0aba1cc40f1455d8e560edc72284ed0dd635cc1d58dea874300ec27684eb044e014c0f1879907410ea62ee8848809b1cac6ae83f51c7234cc01f853300fe339c3dc80a5018e5024071855d1bd6102c498938d0a2601341d4455d805e13b427580531ace0e84722879b0dee1c1c49680691a3208c42ae8da48f7300bc395818510720254715846d28321bc637887b893df198c59849d3a086241c78949d187760ee479a49cb9da63b341f98e56905720ac31949af802e00924c8c2cb05ae148a4c7c7890bfe0fa482249559df642e42d6924292a706fc865494580ba007c38d825b1289251e0c4826a928b04a40db430180ba0c0249ec945127a2b5a4a2cae9128e25146c1494780ba10cc4c8494595da24f418b8ad6927b147c02e893d15ae2bac4c886b315d10cde2658336927b2bac02e899106a22ba4577834f068a286c8d68aca923715a40b348ef8d6a19bc3c748dd8d9e50a246bcd7300a655a2469c8fb270d20ae05b86e1105523262ed84f08b5f2f742d788390596148a2d7c2cd0b5d231e41c864d1fdd231646283ed07f243e2462cf3b07d63cda081c1a7271a113428d848a812b02540814645812a191224bc095092d0f1e04a83c68a1f025428744b9812a12e224fc095093d147604a851c89eb025427a4221812a0882012c095004902ce04a80b29183025499448bd812a47ba45dc0951235226604a8c76912b0254764482b812a2f52404c09517111fb604a8cae8f9f0254816459b812a166a3c8c0951979167604a859c8f1f025481f4561812a15823c5c09513e518c604a86308edb02544a2475d812a315a3a7c09511dd013604a804c8e9b025446b4719812a234a386c09511911c2e04a88c68d8302543604709812a2312309c0950c25181e04a86068e0702544604701812a22f2364c0951175184604a86108d8f025441546c5812a1e4235ac0950d9106de04a81b68d670a7421b82e68d3b025452e4647a7a24cec006878e8c3b191c61b4619899606f45f4931127ed086623982188b6b046431488388b030b141688ffc8a070b4c41c44b7801e578a1c8c1bf053a16d4057839102ad12a68f0926d1ba619349344015801e007400a4413801e104a19bc7d7261e1f543b6833727ed0ae611e81e703ca098c15c4483812a0714241443f83f64cba209c01d25d1) (q (ReplayFast.packedGroup 6 0x400c21185328bc70fac80845cd8d22181a2dcc413161114ce738900f201217841d6900509e2567c7e144398a660e4c2dc88390b9a400c1fc83df07d63c24803900900fe339c1d790051ce20eec8078fe30bba21b44228cb9080210e22e6c8390a864a2c78483f30bc516e630d85cd0b71178e1da90088b9b567c7e183b9076a0eb48078e712012232480245b9a0062cac4ae83f907be0fac7849007012a40222cdc62b107100d601a802f0076393a2c3c58706a647622c3ce85123a39a22bdc1011cd20844735455d8312061c52345178876171c40c450fa2be34848aa43a18742242c4c0450181fa5592276d3c10a7a1b8442544eb8e5e22ac8288d570d2d08568668eb5042a41c2274c85501a1139e3ab900c89af552c41744d59c2e0d5a099c03d026513061fa83eb215512fe016872088eb028c02440098d6e0022239d1db20e511a686b84c909a627e21a9c2d10a050c1e183835288cb053438c445196da0a444fb444f8c8a38ca182cfd71b4108868d482971ee10406113821b1f79001e02e800680b30eec03840078c1a0d2c1608101003a1a54971844f081611447fc86910d16001c02c854504420bf43e7882e84434b64182405988a2102c34586910c1a3fe41a58007058208842cd8059003a09ac41e8d390a16143a02cc60d06960b0400e880b0af60bf4135805907b508861a595bf0d161a443068ff908a2102c47b80078c1a0b0400e82210e160c8c003826b0d0a34e222bc76d009111461a5953e889f18341a582c100224aca21ecb8f062e10aa205c34b0c1a0d54b2a43e3916608220ddc26d03761732000c0012a4d0666000819887c3000441443dd80021f921edc6910d161ad21d5c3bb04590e7e2f6844286cf108c1b34359827a0932116c22d22f243fc8c2422d845a455c1f7915a845b0fac693422b89022f22103c1c526e6062a0efc0511895072619a83b507b505ee090848282730714090870c826318bc178892081ff04b424140e3a14e3fac85040698b9204c41038212809b3e942ee8fa680071e949478084800300041d9800100060eec391400180060004391804d076a36a2026c00300020134034813d191101a600180011bc204e40718dd700d2376c1fa8de480d3000c000872300d202545138de4809b05ec0018001199201a46c5804d1bb61fdc07f404d800600046c5817b1992013407fc2d11911013602680ff187a01a2026c0030002378409c817b199208bc1158dd6800305ec00081c9075e1e8411687c1075a207c0ef804d0ece08ae23293ac809b0134a4082d11069077e1d7880102720eb440f817b0f4207243e08001009a077c3b3948108be145a0efc0e3106a0b1411541c983920eb41d7881e839304e40bd83af0f42200409e883501c61d9c22f82cb0f9504e60018bf9075e204a071c46d284e20b204fc5291f55000e001809f1a9604e47128c070aba1bac3f5957b0776388a04fc09f01c604e45f9855d1b8e1bac3f58d3d2af61e62071c0e3009a182c31a417b84d201a2071c13901c6013429e80691c7e03841fa80951c61038e02685450a16182c09c806919fe1bac3c281df19ca3f741ac8e0100fe4c1c0e4840f08e61a7465480e302f650ba1acc069009a0f744738e3483bf013403483df07ea07244738df4839333fc3cd8707009a151409c8069012a337401d8a09045e555a09cc04d00061d9c305809f103e1de41ef876907ea55643f440038006027e1da86f48007000c04f81391909027e04f94190f6a1e4c0018456813f000c034804d0272027c23488e71b7504e6001844500d21fdc09c83ab0f6a1e4c22b4139809a13a427584e71ac656fca8b8ba8813f01a40268cef1909000e001846508da111404f81c90755027e09c809f03be157437585510fd632a46598c7e83bf01a402684ed09d213ac01e87f71aea077c07e95bf073e545c05e8b82845701a43e583590fd1027e034809f0fee01347188d750a7a539204fc09f106904e60348bd30fee3032001c0030f0a1bac09c400389d213ac0e48451089e000c280839283931ed43c981398aba08ac1dd8812813f0eec652406987c601a4494804c80d30f8c27484eb09ce2ea41f084d7087a072421d84ab027201a4205849307f2027c034838d009a186c00086a90d4a1a7c2738ca91bca2f7c23a8b9d1742178c3fd867e887b027c034838d027213b427484e7170e0f841fc83e309262dec5ef8ca8813f027c1f0c06902720f841fc8e00887332641e7409f87c601340e4809f08161e9c21c806902720fe46f28e251afa0eac3da87930aba305a04fc04d0f4e072421c813900d200d41be84ed09d6139c2fc843d124a0fe41dd8de51c4a35f46968e3f182e03dc04f443d875e072221cc1c90272013427484eb09ce0f8c62c800f087210f45d489e50126292426b863288730f3c2858c1a87c701a409c83f907ee38d21cfc4c10c59072609c806907f21de2034c931027213ac273806914920e7c21e809313c901a61f1893100d213a427584e717520e7c26b843b175e10e45d5406987c624c40348dbb095604e400086a909d213ac2738ba9073e054c1fd843b087a062c5d589e50392161c5ae43e3876a24c2034c04d07c604e41d7804d00d24f0c6d443e3a786207a034c3e308ae1e6c39c80691b8d115e2ae8bf280d30f8c5f983e3009a00a4029855d0f36) (ReplayFast.packedGroup 6 0x537c28f8220818f17dc0d589ed068a09645478609021226149f28a99085a031c9ff45f786962a0c0d58a13028e17dc320838b0356583c509464186a22a3c36f8109130a06ac509834b2c4e2a0a17fc4c7299506ae0d5835515720bfc1a48a8285ff4a4c55141ab835610cc4c241ab821210c455a41558da21922063c0c719b20d2c55c8a8f142609649f28a99156227b42168d6b17d20c343eb88071546437c31981ab023220e432d82ff02a9182655a8a13151e2ae455893bd0bef01744c24549876a061228ac54329c914462d588dc89ab0b541698fd2891f1e2c373833c88af245421b83d5a71e4dc21bdc96d149e0cbc50f4337866e211a19fcd7322b90cde719876706690c0e01e804304d6004c0228e33108e0cd42d0844d0bf2103c22b42ff808a004c01e82f789c6211a14fc5110d0a2de483940b7816e09aa0d2d08f1daa475c1bd82272a09067617b8279036d02de2fc882e802704f40d2829f00260d4401e804508b601c2009c03d008609ac006800f008a02dc19f81a5053e11cc0ce825900e2061c009841b12721a5434686930ba6106460083b30a91069601e8043016e011400885150c863d4c18181a5035a115a14fc423007a010c135833f016e0114008800f001a0eec5e782ff115a3d4c19c85490a3606742478459071600f4006800f008a010c0ce92dd06a20d3c1358013021a0f546b081cd1be2281486f8279036e2f440a183370d460a7c5598ccf104d123e006800f007a011402180b7067e004417f8f530a36067432083bb04d622b42a48617179e004c02e812107aa135442a8dad0f163364180882f0c521cec52588f11c760c5c9d0895485ff010c1dd8bcf05fe02dc211803d04d60cfc006848f2716082402e812128660964a8e838b1c76336418088fb09f60c5c3eb8a79140e4c3c161448f80860eec5e782ff08460cfc02e87b520250bfe4a180b6833b082448988a504260bfc0ce8384867f02dc0218045007a004c0078245049a07e42c5858901a209ac19f83bb08e50cfe135833f1226300441e86e688e71684749429f9f164eb42398e90816f04f405b8043007a093449d800d008602dc12682450ab60834136820f007a00444e8826b04b20aec2fb943106d20d44319829f0eb6123c74145f7808602dc126803d13a20034122855b041a09ac12c80110576010c01e84eb266e011401e805889d71a1474180cd08e60ace1648f1c816f1824006803d008a010c05b813d0bee00441a282bb04d6093c1a882b3069e04346f8805d09d60e2c31994ab10fa3d143d38a032576051c37a830f14d51826006803d008a010c05b813d0bee09ac1a2835105660d3c0868205197e4b7430483790d96115c6f881430f4e108c817887c8f4f28bc3518a028c13073405b45f78426182410288551b6d02de09e80b6856717dc5e740b78f4e02dc53b805d070a52ac01e804304d601141d78938816f0c343d3803d008609ac0228011001a0acc304810700ba0e1412c82bb016e1c7c32c86f512f225dc15490752a0a4642159c7a705661f0602e8384856701141868043179e00f4135801104b20aec02e87b505660ef23dac043007a011437a933723c91e9e021803d04d60114006813d04262104304820519722f3c2f98259145e108c1868cb48f4b082c14047a18afe39fa3cec6851d5500d601a8bef1d0e00a479045c58b9217142e38e4b2b1916362a086c90b190cce2e485c706651e6633194ba8f2b1a9c9954779859639b23b4c1311a8d1d9e2fc85a11129022e635808a8e73217c68b472f87723aba395c41d270106160c2872b20d238740c2872b20d245ec09e888c8e57567c32241858e563fa49e1813d030a455a395c72b0a86567c83482cb29ca44da395d33722ae45d41fa9178830b0614322c2691c65113e01e8644830b247c1c6822d1c66061401e844e8e53048c391c3550c651c862f2871701b11c6647d838914751c0e072862e8b3718cc2cd40e7805214a407346f58cb2187c0668f61059a3c7a32cc6591d0918c63738630837706ec94740e181c2411a35bc03b249100e601c80371b550dc614883708d4b024ca16469f87e603e234ec3e302cd12a61dc85f289370b5c939436780ba01041b395a10952126c0c48bc6895301741b392c30312386c9af449b8952126c0c489368953007c8898e1f1a250d9e1dc83b50be60d9c1dc8269049a017434e8bc706aa0eb41da836700824acc1dc87e7172a1334254469d8d4a09a41d683b500ba0d9c1dc87e70d3a0104959869f03061912352c367077258ea34fd59f0d4a133434f46a580820d5420180a5197233049a1436780ba09a402086b5014a0ee4352824925664a2c1da85090a1a060c0ba817d06923094191870b0e06030c1b387888d6b01ec03c870a8d5305fc93f46a587720ed42f9928b008204dc354933b25661a941aa81830d6a059c20e8fc68d6b13345ca84dc8d4b010409b86a48d530624352c13f11791a7e81991e105aa49b219ec6b5067a1b0234ec97d29262e52266cff71566133454f468585a620ca20cd4ed083119d613685eda442093219bc98112c2261c4bc83370ce9178e26f9095287514ce2e791fa887314cc8048439076a400a21cd0110bda45ac738900f08721e1c377853320123f8cabd85e28bdb14cc1dd90088bc70ebc80245338bc6400c1dc8fe30bc6))) (q (ReplayFast.packedGroup 6 0x1952090c35516dd047e3e28715090a065c0c780da81e7345411a82291d1d03ae14483d6819f112c7308ea51df102f6a12933a80db49649c284f6803701b400d80b081730d9c10940b1830609aa036c11f024207140368171128901b60c383490242060c03693c70a1626bc130406d8692135a00dc187023e006c99d93d3278a048409e834f069221a4036938b04c64994186816706aa071402e801f0e1a084c05e838510fa43cc6a7406d8242006c0f58509023e07146b0886b02e206da012c10727a6059a010d4bf283d006e09e834f06aa01b42ac816f0c66047c090805d003e006c012802116b627245b18629016259b40ff80ff10e202f40418b4f085a3c2c1da838e816307040758d10804301741aa855902de01b4010817b026a053c00d80250c660c5c05880b90c5259bc5c08169242900963198b6f174227e40798baf0c52187c970401b86aa008403686330c46006c01280b9862e47ea012c14b06aa01b47e6817b026a053c010855903da047c090805d003e2b6c5ae863b017207fc07f814d10e2009405e808316921704067881d25a22d944e692c11bde117c28d850d1a15033e56d835f07ba00043308b3316ca32ec94d8754817318ec48a8b0d275e580a00dc06d0c4601741aa855903da00840bd8135029e3f3434080b90986033c4df863b0272267ca1893af003504e602e898d06be047c090801f03fe03fc0a68871004a02f404189bb0b8204e433f880707c104e632d86610cc6270409c89ac819f008403686810172130c31181c11bc502e61aa806d1f9a05ec09a814f0ab205bc319811f0242017400f80cf03de24f45a889bd160e18ec0e081ff01fe05344388025017a020c43d8b472b0a17043ea83dd0172000432d8b53165a04e66f7929b197503ae8ee8ed480db05ec010855906aa18cc0b7842b041e047c09081c500ba007c0c381710e1a1d3c05e887129e2020c270927324de3e9c777923b0a56322a010c06d004215640bd83550c6610ac0b7813901d6052e02e8b9f16aa29944ed41398ab205bc036802102f60d54319842b041e04e4067814b0cfa35c20a5d1d71daa47e47be80530052173c035816d0e0e1fc462e40cf80ba26f45ac81c10c463b547be8b51019e344209cc16f085603ae31591d71daa47e47be85cf22a101b6010855906aa18cc02e806d01d62d6c4e48b6f0c5207045b18ed51a2205bc8ee40eb80da00842ac83550c6601740758ba113f218a45d7805502de187a075c0210ab204e40b7805d003e015c43880830c4e360a058c17b026a053c2ac8355023e04840e2805d003e02f43b68483116e054c0ff8bf51a5e02c40b68b19134102c669793d702da2edc1f8406d804205ec1aa805d13fe2dd45d38bbf026a053c57f829104e500862ac83550c66047c090805d003e1bdc0fc81ff02de21c407f80bd0106008405880f30d2a03ac0368b9313fe2dd457f842d192101b6314806c81e72dbc18b8bbe81d7008402e801f023e048437b855903fe03fc05e81f903da0d5434a80eb172627fc5ba8aff097a587a075c05d06aa156437b801f023e04840ff80ff00421a540588871010604b408683170c5227240e083f908fa12ac4518901029502c65d3831716b5008602e801f0ab21bdc0ff8871024203fc041811f017a00940b781f903da05ec1aa8633021a0084058869501d603cc1fc837f260a09d45ac437f838607044e34275927a277c5bf8ea681e718ac33e95cb13be238c5ac40eb8c46017400f81ff10e2048407f808302de0fcc1c783b5122d02c6058805d223a0d540bd855903da1bdc0fc816f03fe009400f8871023e048407f80bd0106008431980f317162db457b80eb0da61d443bb837081e70c5c56d8b4901e60f9c77440f3819a033c1f38274816318ac64b8317173d0086319802100da18ac079406d9f3e0e3c1da83d91f510086319842b041e043402e86950eb61d9c315873b1f2a3ee47338f490386548c1bf85510a5201b40ea89c7131a2ff437f864b0bba0084058476793be0c5c4de475b8c6604340e0873b127a1d6c33e93cb0fc21e041b8862316b11d6e26381871f691cee31584c31f3e0f7c23e46f78ab20d54319805d28622c1c48a872902de061c37b4729972e0c2c18b8b288def18ac930417b8ab204d408f812100ba007c02f817b27491566215824a82f702f40bd443d8a3615642ce442b8b1615a408f812100ba04d409e83bb0766053c1aa8729069e1bdc21e8d2f220e4d8c94696630c56130c41b87130c76193c215959a887b061421e89d722a11bde08f8121038a017400f80bd0e19053e02e801f0cd2053a1fec62b07f91a8e47593590a951a5636f8ca08cef0174a2142b38a1a0aca324c00d0ced03062c580c08723109c1c841af801a06ba033c52b00cd074e0e988a68c8700b437b44bf807612fa0f9c54103e50cce08483328c830c0481e46099bbe1f9a24bc6bf21a907660ec8496897314f425c41a98b3a06a2080c101262517de47f8a588bcf089c2f3433d92060bf419e45bd85920b547e042c79072148c16385ae8567146c3068d0a835716f434282b31e5503e67db80f92711031e5588609156a10c40d58a130bee2ae40638a830c122ad433181bd05fd18260d58a13018e2a0c0a385f715721b44084960f1309031e0638a670bee2ae40d58a1300ba261443280ad156a) (q (ReplayFast.packedGroup 6 0xb441628ffe8807152ca7187eb085237121f8c25919750b961728282873716ac263839a87cf3fc47f683f51fc90f6e5d6847916c10f669b1928d1a22598a1ebc457286100e601c8fc48763281c146896886f70e140c240039222000a02dd33700b618ca083c4c709a60dea034cae312f9016e02e801f07720eec29e805b0b1615fc370807129ca0d441aa92cd1a2617d448884ed0412415c034405b86a201741d983b907760f6c1d8830712b2041c02d43b180ba0f9c1dc83bb07b601c42c1801f076614f41ec83d70a4a4bc430592a1034e0ec420f43d987720eec1ec807087cf01741dc83bb00e20ecca76895907b20c1a1edc05d07660ee41dd828900e20f6ca7683e192b24c1c18343db87760e1402d43d9a60e0f5e28d953c8763034402d427b88e609aa03bc3bb00b501661aa850b0a8201dc12080592836005c0d2883c80b301dc120841d06a214fc2a0850b06aa161402e832705f209ec3c5805d00b2099c03e93e5079e09c6221827084f7174c13d826b0266110c95540778b1201da0d2c05d1a2501de1d983bb0696143403b95bd0b0a0ec41a8853f0a820a7c0a9865901ae0694180805d0c52336203bc58507620d441a5853f0a823e840a88439263201dc18043b186a20d2c1dd85890a7e1504286858507624c64ade892106020d4c46843b18b0a01742a083b119b2054c18b8319151a25ec21b8a8a8763150414f43a782761b121c5d31920ad0dbe26484ee86170dbc5ab830b06a22e92185c36f16ae0ec41858a45173a0d14a648b3a86df0f5c5d1836f0efe1f741ec436f8db201744ee830b148a06e41b7430b874e0e2c5d1805d13ba2e740e0830b09560ec4368840d09f10c2e185838b869e2d5a185c05d13ba2e7400d843307162e6c2578355174a35ac184830b040d0e2e5ce801b19fa0c2c1c58ba4861701744ee84330dbe0234648893d06d24ff43cb83090602099ca4b830b162d0e2e5ce838b07b60d2c59d43db899201744ee809307621aaa1eccb9d00ba2774219945c87af0c5c5d143b180ba43c44ee43a786aa2e921c5c35514890d8600d9364868f428c1ef90b681df482c07790e486870f6c1ab43059f52254479242f5a5360d0a176cdf325d60b5c95c42c79dee4322159c67b0b350ab6665838b11062eec14d89f684eb0ed4a12408983464c1c423408181020224210427192b20c1a0d1c1a30ee6143a130caa104c22844557805d06aa2adc261898303820d2454086630ec1098602e898304c22a040a38aaf0716583a130c0c7154218a408c8aa900ba260c0dc815f155e131427b95f70fb22a343de847b068e11142238be3155909462228be2847758a4066804c836706cc182929084734a5c56782911369085649c826a820f53b4259405b80b60ee4116805d030a25640c283b90d8638ccb1893070a36142c98b84a10bea10943d890c680b70ee41168e33047206141dc822d0d8638cc11d83b900ba08b471981850d8612841d994ed003e016c09f8107083e069c10a888f06460f2421e869309b108565ca8809233237241f58214820f166420b844d0e15016e1d994ed00ba007c47b848b083e15042c48b95020e016c563423b80fe017425083b329da228411d88f7083e062402e801f014a344c0f2824519620acc098423b8a361134450805d0942007c3858243064a105c11d83550972386c31782f5091d08ee31886e70c2218ba11cd2bf0dc217ba111c58b1efe030210bc51b056a09820ffc9b3192a0a548d541efa92e096c273419d8a6a28b20c7c2b30c6905ee07e801b024505e61b0800d25fd05de269888882e32fb406c416f846e088c1764159880632e20a9ceab0f3a37b20a8c5af058e0b4c2de414f8372024c288414b8b16383c1d8414188c60d542664139815202ac33241218da22244a6f411b871e276416a929e812b0d2404a8a8b003607149a78b0d16da2ccc6ab812082270d9c1de409d803e119204ac11b00ba007c089809b014604a4107801b012a108c47083a70be6120c06188f706920e842ab8367076608b420c8946812b046c107811300ba02540c283a10be601741aa801f0136028c094820f003607140a085571a4602746828177128e067428e409586aa2dbc02e801f0226026c051812916da006c0e280950ad2246c0f68b5d0c7605041848b552c0620343b1950b161a0bc431982691f8d02565b6835516de044c00d836707762d543108633250a0a943df809502fd046e5b6805d13862dac2b98c55086a0d540c28b6f0b560eec8c441138242044c00d81c516da0d245998d57218a2c32089cb55003607141aa8b6f0226062c67e815116ca228c4f78b3316da22c4412877510622d72089c3550c660d545b7811306462db45868d570295044e5aa835516de18ac00d88390236044c0bc84ab0612017448681c51516594c19388f516da029c09c85230596053c0f683491666198c15688b1104620743a288110ea2054c0b7826d02e219545aa856904d6567c1c7849302b105c60f688390a460b2c184823b22223d7c2b7857125da41da0b7ca8b138624244868adb074220842df85bb047208ec13880630ae209449cb415384c606741d08852829f2db4315830920ae18e4643866302970d24599413986920c9c17882a706aa2db454584ab16aa2dbc31583091666198c45888230ebe204416c8309042e) (ReplayFast.packedGroup 6 0x3a40098047001a04e41fc80048273172447b8db481d3162c9e8404d8ad217ca022c78d06d9009e0268f73008a009c119404d804e3c9423c804581d2011402d8fa51cba009c792853b0b5a128c7c68f37009a3dfa074c18501d253b40138045071a0852074c0271e4a013472e822707660ac2026c045004e3c941c6820f275a3e5c03887af266e0642013c045071a009c7d2852d030a07c41078e5d005e0ef402689491e6e017c074912f027103a60138045071a17cc74983bd01d204e60f88e5d004e3e94022838d041e00bc2968185009a252479b823d00e23a4c3d781d91f5225040c8813883b31eb4a4781d883e306140138fa5056208d472e4027804e087c2b68f0f00b63ea42ab801104860b3c7b282bb068a0c9a013c21f1cba08c479b80510aae009c16f8263030a3d0c10d826f03e234943a04231843e15b4787805b1f5205e41678f64843f016c7d4821f1e1e3dcc0228e5d030a08c486782ca843f087c022805b1f5211c47d1838d107e064210fc897008a3dcc72e802f1e6e087c0288c4b008a016c7d48e5d005e0b72165c3b31f190ac60c285f3009a0982119c13d25d505e611e81788273011429b802f07261e1c3778fa5046a013427e40459f0204e4022959f1e4904e609c93c31f0104e67c08f0f0272150c1198f2529ca0b2c7b24233ab3e3e0209ccf81027208cc0228f251cba0ee47d283ad1f1a0c146ec8fa7030a3cdc15882631e850c167d48fa50a5625049ae404583c23e0418292eb008a05ea182c1e1060904e60158e5c822f024c20e4111822e044409c447d803633f223cc2d31f5111968368eb1230613c48b2445787d62c041f48341216e12847e9419d8a72067212fc91904d6097ca94422b802608aa225c5c910564eaa21ed4110df507e66b7864283df07940f381f903dd06660a381988557188c4724057a75617cc21d84bb0b921ab43708e2909c64c0c2d093e700ae0aac11e894685570a944f1839d046a12ec08485d7127e251c1559250885b1abc3f6442ba77210e2214c36700190fee1e583cd0a16496a0d4c1a9276d0e5e7f8907105a2453a1b6c02f0725091e2d58b74840b241c73c4201993231a41e593b7221d03ce079950683b705fca42414d8e3605340db408b827a003412393c306ce0804022817b03b6022c1318152811709ac2a3839701150806022801b02761c3410082792b3e09aa100d30104020812170c24d018d0ac62ee85290561091e00682330772091c1b6813d05c2436c87d90530a86539416290d085c304f41dc836d07f6422485890ad1d12150ca72855320f60b84a6b92b10fd606143dc90ae87f704f41dc83fb24e2478c2a194e5058a46ba1fdc52f07f6128c77843fb827a150ca7283fb1d9a0b1475e43fb8aa604f41d6802d07f6440c297830f0b3e47421fdc5530a5e535c95887310c8606121b6c13d1135091e09e824684ab3c9485783fb2155091e006804502f6186c00683b91136054a119c20f001a4cec10bc72f001903be1b6877b1022008a04fd5871d26124c038408586061202006c00d076617cc0c28e0b013e486c0778f81010a083c13681850466424c131921d2246085c3a44233841e09b43e987350eb20a8c10bc0cd1db103be133921b030a003404f8e0b010a03bc90e852904da4f9410b93a5049102160428184842f08f476c8fab21c903be13491c3212610f484981852436470c119809f05a60b1490f919d0c1a18dc705824704c1027e0779093013e003410b8249124e46741658464842f03bc04f935b001903be0c28e0b01de061410b8ed9019a09a47c04217869e0d4402e89fd12de27d4a648345136903be04f81851c16487490d805d04d2098c7c0912301de470c76c80cd138a0c5c94640ef847a3b6421590e4813f00340c28f7f02ce11e2006c18501de003490d85f31c16021613082351db10036077800d00ba027c0c288ab00b6487c12a8384801b003476c805b243e03bc09e90170852458a006c21301de027ca0d8057002e0034488808526ae0bec02e82170a16150421688a4842f084c077809f2836015c00b800d122202149ab82fb0ab6017400f82170a4a10b42af827a842f03bc04f805d042e4f44135842d8f220292077c20f23fe3b6402980ef085a1d04382847c885b0ef4077823f21ca3b648ff8185125a120a077d21d23fe3b64029820f030a424c29a80ef019a508a077c20f243a424c29a81851db200b40f1873125620ef48ff8f8104ce448c49690e5048210b48e1409f830a09b422b80ef243a112c121823d2436382c76c809f21c9112e76c8185090a486c2f9844a890b115c21480ee8907098c891442980b6487c2b6901723323e0490e82cf233a05e41318429224503be22b80ef077a470c9e9901705aa016c90f44799c160982077c45729da09b48ff8185041e0ef411f90e50eae3b64028949f0e821cfc382874b08f2099498380ee88f311e40c2447d830a09a423cd5671f0111ce00d844e88cb04f480b44579db248748ff8185212614d432182270e6e1c14029802d00d5112e705823504c110f61689016885b016c169921e8857033447c4429a1ca01440148185019a086c39e87cc883f19c4a60932c883b10a4a444419a6d24062164cf5905aa0b247f0423984722b249a682391669081e00d8206882f445c79f83f922410b8e171908c881b))))) (q (q (q (ReplayFast.packedGroup 6 0x17411c43d980ba0f6227fc05d09fd0f5e02e83d6855b0174156410780ba041a1f0c05d07c118e602e918686ff01741bf40eb803e03aa318c05d257907fe02e81fe8297007c0a5409d80ba02720c7c01f031d189e02e89b28c4b007c3d0461f80ba1c62099c05d02650e8602e83a088a301742284103803e040a07fc01f01fd184e00f90c0830301740c0461180ba1942307c05d1245183600f888e8c0701743fc41b380ba06ca300c05d16e517de00f88728beb017432b449f80ba127a27ac05d09e912c602e84b0884b017421245ef80ba1a5a2e9c05d254911a602e84688b8701744af45c180ba23f22dfc05d0bed16f602e93508b77017495d45af80ba4d0a2d6c05d1a5d168e00f895a8b3f007c97d459b80ba41422ccc05d279115fe02e91708ae3017444c449180ba12422b7c05d2025157e02e8e208ab301744be454780ba21ea2a1c05d12b114fe02e8c548a7b0174470444180ba110229cc05d115514de02e8cf08a5f01744d0452d80ba22ba295c05d285d0e2602e83888a4b017466c452380ba2f1a288c05d1729143e02e89888a170174883450980ba2b9a27bc05d26c513b602e966e89cf017494644e580ba386a270c05d29d104a600f8128814b017405244d780ba262a260c05d12e912f602e8960897301744bd44b380ba26d2257c05d1339128602e89b6893b01744d6449b80ba26e2247c05d1361122e02e8978891301744b1448580ba266a241c05d131911e602e899488ab01744fb444f80ba268a221c05d13d110b602e897e885301744f0441d80ba277a206c05d1379102e02e89e6880f01744fa43e380ba27121eec05d13010f1602e89a4878701744c9439f80ba26621cac05d130d0e1602e89aa870301744ff437180ba267a1b6c05d12d10d6e02e896e868f01744b3433980ba2592182c05d12e10b8e02e896c85bb01744d442cb80ba27ea158c05d134d0abe02e89fc84e301744cb425580ba26fa119c05d138508c602e89c6843f01744b9421b80ba110a0f8c05d13f106d602e89ea834f01744e4419b881e1c2a071c0e3069618ca071c05d00b6186c099836704ce386c68983092b6218cca47804106a21a2c348819b27ca0e141f1816720ae031c13086390d7e10b436a865301c6205c49e897f150e1e041b8419b80820666983819180ba09c20a1c623131d007e02e801e8213176c34f40e186b60662062c957081a0b8a057c04302f5013e2f9826080830d4413480af0dc20f14020868d0dc20d54057834b04ce013a034d1df1e220b5c080404f8b0a013c2e18e2c809f013c03f84e5079d013e63c81091a26162ca0d86c90b46031449b8213034e066c2c58109003e0e54027839f00ee01a401d40c58b16506c084860f0c26171c1cf803b1c4225f432888e107160a2c6dc40af815e1b849d5835504d214840848d13212a3bb41919620815f0d9c13486e127560d540848d13015e425434e40af86a22b940f881b5008217cc3fb84bf03c61cdc3828109011a12ac37093ab125e108c1aa8d13018a0ebc0578191212a0f8c10983090e16050c31240af8702023405780e102fe3bf4229924483e317cc6738cb8836b2b94084808d008212ac37093ab125e17cc21183550fee0ebc2eb8381036a02bc49f8fc90a3e110408c8e98832304241a883a0815f04242eb8191152a283c4c08a63112602bc2e08bd101b61c4438787650ea21e8c93e946f1f32101c0f68d8d0aa60f0c10987eb0fc60c243a386eb25624cf496b81f7055e52a20c8c1090bae297c49f4159862a0c5c06340418082162c3708cb90cda171c707808919de01042c581588083042402083551c36344c1a8819103e24b2c87e86bd20ad07c608483551a2606441a880410816016c0f840418212007c1aa8d130322084c02092b30cd50646370821b0d1606441f1421b8212007c33541f1aa3a415a0c8c05b2755054e096836082734f6ca2f40e98c02180c1ee40bd873a2c1a045c347212d01d69ef846b08ee40c2026c03f0aad00ee05e804d007609542f981910077013403a808b04ce10a41fa91290b2600ec2eb80bd1a0a12742f99425275a031c310805b24d9022e0c2942524d605041138eee80eb10a402680bd098242ba026c5f303e2022c4888185031201d402685f3071a03a4113844f206e0f7c02d90270462124c81893f3275903a60458189009a02f42f98e75007a016c316916e811701d40c885f280eb013405e85f31f96022c1c6807501d2016c1358e932a960ce409e815280eb013405e8fcb011604242508074817b17cc13480bc80eb0e34749826900e901362f9804d043604e48578191832207c210dc04d04d242bc2f9805b0935013610d826904ce06240848d130be650941b3804d0426506ca4384e2809b0d9c00683df0be6016c10f85351222061408688630956509402685d706120b5c8958ef1249e164c11386430462127406387310912124c36686550f66499c407846d08aa201c32e8682843f244408688630be6016c1b390b1001a01d41188493043e42a2118d2f10d8e137a10fc47700b61c7c24486f11809086e2f9802707f207c61dc800c832317cc29d838d004e4bbc1fc8191118a00249624191827203a4111821481d303a409cc0bd0be503a62f983b90be60ecc84040bd804e03a400280bd07f20032074c0e90b16191a074c185004e) (ReplayFast.packedGroup 6 0x574a098cd83037e2e7c5d085910749044e57286330bae015c3df845f022608642ff4113833239e47e7902303f2406a078c07900b20114034809b043a0d241338269009a10ec076951d06aa05d40c4818302fa0d9c31980f126420bc430484cd21be4112078c49f08820e2c25d40ed8776013602280590be6162c034817d02ea087447a807904ce013402d803b030603b429e85590516157c99080bf113a0d9c53e40ed808a01642f9858b00d20d24133891100f206240c193e504460e2c1b3858b00b612ec22040a78bea14fc973405980b201a403c80450f82099c9f283550c0209a40c481830a4a188c2a1821b014e137493984cd07ea085a053c72300890166022805906aa4b5202cc0450692099c03c806906aa062402c8241014e03b49f2875706ce0f82076c2390b5a139c6ab83230a1d029e1dd8059808a0d54319805880f708e42d684e71aae143a02cc04504d20d240be8059064609fc1244059808a09a4133807900d20d540c481830f5601ec10d93e509ee16b427384c700b101ee3c4857f09c20fbc02c4079869e0112034c07900d217cca8e851f0876108c1b3804506aa05d40c4818302fa023418481370e1618cc38480a7216618e40d1808911b6167422f86cb2272254c691407986ce01140c4822d034605d40cd821a80d301141b3818907550116034807700d20114107813304d203b42eb8041284a42541d780f10a4613fc03c807b094e0a1423240f18c66175c2b384e307ce460c0a1906c81db0d9c0348045026609a413380ed27ca0924078838704ce4f941348133008a01a412480f11b0a0fac10d818481e304cc1348069008a083c27280f1199a23b43ef851b073a4c1c48793ad146903b6134804509ca069407682492ade488a078c20f09ca457c83893ad02d61f7c12440ed81da09a40348133008a069412480f1063e04c41338357197601a464c92f1266e068a078c249041a31a431740ed826609a40348045034a0d441a5824901da32c410692230ac60d0c31740ed86460112034c06906a201040d284e504ce09a4099804506ce03b407881b3069608e40a3808d0bda044c21188a909ed03c69f2824903fa086cb1f40ed80b6022c1a58323057501a60768269008a13940348345063e0aec1b381330c6617fa076c269008a03b4034836704ce03c41de93670c2a23ca078c04500d20c7c076826909ca0d1415d8133041e0ebc31984e30f560fd438e8743176a0ea40cc8fce81db09a4099804506ce01a41a2805b09ca0c7c15d808b877629f2034c0ed001e0d9c022813304d2099c2728357011632ec8c9828500d2074ca1282850bae083c8d983af08764c5c07841d399760a14272832303a64f942d684e70c660162034ccbb00b6162c0ef84610976142c0348a7c83bf32ec28d83d11a36125416b90448117138c1ab833b06ce0114099826904ce13940d2808b03be092402d81f706460afa0fbc2b50c2e074c25d93e50a15077e66682f105ea4f940e9408b86ae0cec27286bd01da0d9c022820f026609a413385d70b16148452087df199a23b428d884f08220a1404586a9028612520e9c54304360f84183851b262e0afc65d4199828642e4167907c8287175416b924281e3346c24a85d5240648d41ef924081db1ad405240e39456295c1b18a3080b3188c822404586ce011402d813304d2139402c804106960eec45082c114f901662718058808b011402c826901c603cc1b380f107d6050ca8840e3808a06640768261026609a407183af1b9e068670382d72d163902076c3af0be5038e99b805880f313fc03d80790a46038c26f80ed08410666089804500b2050e271826700820d443e08069a7ca086a022c04500d204cc134836700b24cdc48793ad02d60e741ef87af1fce0b5c8b940e389fe01ec29185e3043501a6022813304d2099c27281a520e2416c7df859300d2016c0a1819901c641320ccc05b20e60ecc83190710a6241942c782cf0f0a417c95881d303ee17ec44541438a460edc0d0818480d309a40998fbf008a016427281a506ce3a04831806908ee050a034d06320de00ac416933720e60b3c82f8ce903be4132022c05904d201a40228143a66e41ca022c13304d201a47df84e5034a01140b382cf19d2417a022c26900d241c4022807f20ce31e41ef9062808b09a403481a500b2099c82d81331f7e066483884e509fe418c0228a351aee33ea022d06306fa186c7408143209a41c4298859303aa41ac2fe80450e5a15544424045a0c601147404199913a4de2034c2690266016499b8068828704046e4847723bd01a60d28f11045e01a46ce80e3913a18ba02cc2c701c604cc1b3826904ce01640a18357064e010430483090a22118c26e821b27ca1f047aa86408287016416380e3026609a4272851f02860c8415d41439f8e1c0c1304059858e038c099836704d2099c272805906a2066428f83bb11420b04317859b028614e20ccc36727ca341c144819880b30d5c193804121fa228442b805912690b1e071813306ce09a413384e5034a0d2c1a2813f026e1c2419382c7069a12ec64e845c869b159c184834d19be0bc4a0d8cbb27ca2df421283bb060d0b1e1848567058e0d3486f87bf250648b41f58955075e137202ec05d08ad07be02e837a803f007c0f7414d803e0532100c01f04010ec602e83b08473)) (q (ReplayFast.packedGroup 6 0x5424353840482eb05d40bec92902fa01040a5884682fb1b84020821326e6523c494882f079e0f2c2e2801d0cde1fb425241758d1e4c0431986e10a0a05d4225820882eb1b84a33858b28f60454316849680db1b5c03640ed8a7e03b208bc1b9022d05a62ce81a8807700ec0f74161802e192200cc019035d057ea4c946681a30344099414d82d213b2075c43105fd01de066816080df006c3094059803617da025c0770612071400d806f064e04cc09683bb07720ecca76804b007601340388e930956235407580592ab2124c1e940598956016c18489e324a2170c11388d100b20012075c547152635c433b405987e61572025c133064e0d5402d86e705122284180805926be012c2a08d5906921b04075404b93c61c7c23a88d1029a089c02581dc80b3007402c8d8080df01dc1aa801b0646090c120858b026e0ee41d9847502be0d2403d94ab0eae18342dc806f09b206420afc15f069201ea0afc1c50cd20532078c26b01e2097a04ec09d0462057cae9416b8be6108c06382db24a22a94ae98a9e82cb360c64a82910c4d05265a68b050c46047209cc437294e216a034c38911f601a430f412988be2342060c437296102fe371939081770594059c19509dd00861a9940705aa3f12007c0bb04ce04cc05d8259001e00843b783568043003c09980bb04b2098401080b32766228416095bd00224f4428882ed1e1502ce05d8261004202cc2ef85e101ae3bf2059c0bb004208ec007c3bb001d00860998259049e0f7425e8395087a122a007c0bb017e04cc12c8357001e0084060859511ee073405940c1826602ec12c837506ee03c417894ab043500860998013090203f4a5c812904060c8401040bf826602ec12c845906ad02ee007813301764f9c99080bf010a0304135817911ed0306007813301764f9c05f80852642139467488f68177003c05d863302664f9413580590a5616ba05dd64502664f944e7800f054e02ec1408283033e02fc358808501820d141bc931921be0d14134933b03c2052409c8321145d05261ca9251154904e6184834502720c84501413997d21f643af82d8818304cc9f289cf04c204e406340bbac8a04cc9f289cf04c2031c0bc81f30176044c1a280c10c0203b418695010c4617748fc40bb82f2003c09982fd040608ac05d819f218902ee0bc8133001e4a3c35880bb27220d5a05dc86f056a07a40dd400f818e04cc0078017003a02ec209825b04160bec9f293e7139e09840a4816b03d61434160834502730304300880501da132ca8086230272177435088d282d704cc05d825b27ce4f940078017003a21d4209885500fe22ec0c841498266005c209801d001e21d499d836710a9050e1dd803a826704cc0a48143069e14b409981490516050c1a7828d046218ec1aa860f069212746ab83710632198c3118153009a321c0afc4ab08fa12c20a4c14306aa0d3c09983a102920a5c110860f06322ddc49e414982860d3c1a483a106aa120c24284d7073e06c449e41438266052414b828d02860d441a58a1904422b240a393ef0741050e0998149051a0a5c0a1815f0a3e28620afc13302920a3414b814302be147c56f415f8286147c0998149052e183c18c816a829304cc0af8175073e05f40a48345073e0c64242862309061b34b12877b102249642df4149829212120bec13306a20e7c18c84830db258943bd881107864964314893c82eb04cc145817502fa0d141a581a682fb050c099828b02ea05f40af851f093a051c2209395074105f61188351070105d6099828b028605d428f823082eb057c09983190286147c0b5d60d0741057e0a1813309120a2c28f83b0828704cc3e0834f06a20d142cd814302be1224147835a82bf14e43118149051e12cc47284068293188c26b88e508f1050e29c86cd05360a3446c81b9159e07d418541338286052409987c08293050c063851f02920d541a4817502d60e840af84b9036211020afc51f028605241aa8175069205ac33180c7074221fc22041499402281c14884bc8287050c28f8148800710ec001414988820464063862902be0e8436b9395098a4e0c0a481472bee1f640b58a890f7a0d2c128847a82eb2a445348291072905ae53c8a5b0522122a0a1c7c106a20d142cd80c70c4617bc4728598826709841a78a01052a12f2098c0c104c1044e15d82bd0032554a078c8c104fa1d32076d40507b9030625e829d140d00fe00d813b0ae1000e2548253007e084c1848003007f17cc1d980c0800717cc2548517284a000c109805b01da155c01f94ab1222415c22f8071095603c403b40ed8be60ecca4984a90426509400185c7009a01242cf80710b0a145c26c83c901da1892078c3a1088235c46699251097103b619382b70b45000e2f983b9027a084c09d801b0606156c2c5930102461c040bd820901860ccc2e080028137124cac440798136205c1c28079070207c436b863d09da194a04ec1f10702069c36c809b102e1f1c1c280790c7a35c432981b50852119c31f409b870a01e43c0809b034e1e0c0f8409b8e4e07c41a78345043e126c161842880f30c3c1c04069837e0b8a01cc6b7097e00e2026c0f1041e013402c843b075e03b4211807900d201141aa81750312060c0be830904d214843a783490146026c0948323013a0d9c089852f02622d6c04a8b591a46) (q (ReplayFast.packedGroup 6 0x54109885f1cb501be2fc804100de005410985c500fa504c2fc804100de005410985c500fa18440a1407d997236dc00a807d02a60c3203ec4e3193a0d5a037c041002a084c2e2806f197201f42a281eb1932353203ec0150082084c2e2806f1972005c8f2845b00de010410980150b8a005c8f28493095632e40ca93cf2c9608d40b5406f80820eec00b8f3480830ee4a9a4035899205c200ec0ab01b9005e0268015003a11cc1b3821326e600d400b8041034a082428984e30006022201ac01502a607143ae80b8803b172403e80350606007201ac06f0149005e00b80150266172403e852b002a04cc00ec8f704ce4f9a00bc0150266172403e80a300dd005600b962104d2005200bc04d002b005c00a8035047a098c9904015802e162c6d685c908b2057c00e8015022a1ca448a806f098e037c394863309c60ff4583401d832a021c13a801704da083c2eb929f000617e420b801d23963db40668748803b09d4043929f23ca005c2c594250006217c24985f9082e065400e820f0bae0df48b6802f075e02747b78f7b1eea15442a587eb0fde1bac35d878d2a7211241c9409d805e162c8b6801d041e175c1fc80cd29c64752043c0170006021c2fc9321006a08f49f381ad04ea162c6d6836105ed021e13a8334806b000c01a8275002e172400a826b04ba0f3c19a4035ac420c2413a80350b162b9400b94670d9636b413694250846007410785d704d6096400185f900c2312468084f12bba0a8439a87331ad61d6437782a309fa15dc06480d52c9a153c2a6877f0eee1ea42048b3900022e32032c5932b39005ea1283b50006005c05e80f501f208f4032801d1a82083c2eb8087079e146c64c809d06920c8c15e813d006245dc4a48688810f02f400b808701061c2a07cc5f904d503d605e80170b1632e42e3958d01065474a1286e102d21c2a05ec0650669005e0329425002e0ed419a4017866202f4370858b212a5474a12800309ea005c77682df02d21e3c1aa962100ca007410785d728660ebc22f959f015e4a846a093cf095603e40be80f481f30d5400e820f0bae13f43f8876b063a05d48639375173d02f6b10809d01f2000cb10833100ca054c39c8149040e006c249959f0c6602f20a4d59f279d03e6b1086e506a24e9c04e40f5918e193475b86a322d10276032959f05ed0196001809d0b165094211806501f205341df83091c1e32e41918d8301ea067c0b28149069201a20a4c3a5103618f43bf8b15065a2b0204ec58b1c1e32e40329425084603e40a6814906ae09d40ad83bf061217c436583230036071404e800303824c5427d818b0faa12ac3198cf30f46494497e86f916b1052607c858b284a01947078cb9029a108c0ad83bf061217c4365834900d213ec3ec87d510221e8c191800325fa28cc0a4960d0d362b7a0adc58b00ca383c65c8b6f15b603d40a683bf01f20c24a12842306460264586863d1aae37f459988150eea1ea4a0a947116ca2d240ad819a829b162c7078cb900ca09d40d4817f0b1601940d482751c1e32e40a6811b0c4618ac5ac414da84a108c2c58e0f0be21b2c13a882f095613cc3ec881100ca06a407c8323061232e45898b75029a04720d4c27501f20c242c58e0f19720194a1284231b0603d40cf86230235067ea7381f082ff21dc08dc633071d03e608d82750b165884032817f1c1e32e40cf80f90352509421184e309b2061c2498b2b127a05342288b5927fa2e9a0bfc58b04ea01947078cb92c42046c0cf817f01f106a6906817f89c6136400d8153092606ba07cc58b04ea383c65c962100ca05fc08d819f212a509400e91e5019e081c00180f90362159c0d441b18c9a0b5413b81e5255e274a07cc1b112d61ba4759876d01f106c60d4896b050906a63768fb507f24a0a0cfc1d9267215140018200823709d4b108e0f105e0764417858b1c1e32e422d811a82ff0ebca12414b84c62e1207cc64d05aa0f9482182051e2503d62288af68133025451d401da84a0ed400e804d0b16026491780f502964e240ed8fb719e649ec3198efd250a033423584ed083902662c580f50296000c00e817f0bf20264135823d264218cc0bf938919e6000c2fc84e3030e0a9449e8f3907f243a4137912481eb50942c580991eb646241fc83828133013400ec099035200741fc94250b160ed48ae81b126fd02660d4801d07f2162ca12838301f20d5400e80030b1606a40bf85f92c42079c10780990c66067a04cc08d1da2447cb2591eb005203340ea8073279a0ca404c80f50871067e07c8c09003a02340a9801b033e06be583925101bd03e60d4801d011a162c0bf80030662081c0a984930e7100762c59621003a09a47bc401d81f20d54604858b035205fcb1081e500de09a40a9801b040e067c00e8f5b160e037c31990b524a103e62c581a902fe58840f281af01f23d6c0d8c14b09c506be03f80a4835358842c581a904d23eda0d4c58b2312052c77e91f7019a548406f815308d2138c93f419fab3e58820ccc2d7087106560ca8ecd03220ed4763404f849a1f9c027419583223b1c21183671395064676981950332064450d8eca83330e343794191871a1bcc13486f31d8e10e40c8819587ea3b3a0c8ce8511ce0b5c76a4163889a225461d81b68223044405d410f821e058a059c4c9012602ccb07418997e2) (ReplayFast.packedGroup 6 0x33634883c6807b0eec01e40cb806638ca055c0cd09d618dc2c340a9812603644a980a90156032c33241f38066211a073c1ef03e6039cacf8eac81cf00240c281f503e607bc073820f267609a41f98f4e81cf09a400481850bb6074c11e959f2186039c7a741f583e607bcacf915c83e706141f5800883df00cc004818507d604f44879337045904be1aa812e83d716ac004411da4b2047453841e995162a9c97083dc81c73a340ec40038006038a03dc00300f5077e00183d883bb000c1eb41db80060ab2083c003020d0766001830a83a7000c13041cf800618c20e3c00303fd06ee0018b1e836f000c1ea41b5800615fa0d9c00303e506c60018602835f000c30041a980060bca053c003014d069600192a68347000c2e9419f8006219a0cdc0030b79064600188a08317000c1804183800614920bfc0030a2105f6001850e82f7000c2854175800613da0b9c0031f3905c600184e682d7000c3734169800612ca0b2c0031685057e0018adc82b7000c527414d80062bca0a5c00316790526001840a8287000c203413180060f8a097c00306b5046e0018b70822b000c5b5411380062bea085c0030595042600182b08207000c15740fd800609c207cc003160503d60018ace81e7000c5d840dd80062bd206ac003144103260018ac2817b000c59240b980062d7a058c003176502960018bbc8147000c593409d80062d12044c00315f901ce0018bc080af000c590821a8067002402b803280cb01cc032403387720d9c04485292b3e0ed41d68f1b038e06147a88e5300660424201408987721a7c2a4408785ae00aa027c04f0012015c1b38f5a809f000c02781e10fce0934130854900ff176c004404fab3e0ed40c2807f0012176c02740838fce0b8203fd59f20dd00160028269001200ac9e7801185aa01f2002c003000a155c12180110d7a22842c682c106ee0d2c373407d9fca01be1fc8f04800b00ac32f82c904d200141fc842e805701bc015800904d2042a03bc265021501be0158921001245841fc804d1ebd00de001872a80570ee40158009107241cc01b918b075a0ed48b4818511be51e2015d18b10724cec75b820f04d200ac1da81851256002404b85db29c60eb48b4406785e2044a02ec0030435012e0018525060218a441c8119008f011c001804b147a0a5c1ad404b85360a641b64047800604c2021c0030366142c2da84e6807f13a42e6403d877200f41348ef500060ee401e82691d26150401f8133270216e201fc3b9007a09a402180711d2602bc023823f0b72010c01f40478006155c1d9805b080253b4099823f01a2167c0978e2705e6142c27381950c523df4871807723ad00f6023803d07660ee402590810265012e01e80130772011c038817b027a3a4c1d985830b12091408184e9026a1db413d826b042a253413c81ce808f099c01e80130772011c3fb830700fe02c405240478fee00f41dc805b0e3e0ecc023804b00ce01f4037805c80fb179c1f4924080df3c042388ef880bb000c9d6805d041e0894113821101fa22840c88ccd1d41019e77085e7240d01769d6822726ed012e1dc810d00ba426a023c03d0772011c1dc805b0e3e0fac1d983b907de3b742f39202808f0fac1f79096807b011c01e805b02f604f414f404780120ee40178cf8808300bc3fb81a303061242017c02f05a6010409e8f4c8083002402b8047005e0b3416981e1279e01040b381cb0a0209aa020c00918f61cc437580411c65011e1dd804b001100be004802f008e015c2ba4047827a00240238057876a012a023c009008e012e1f98184808f00240f0805b0fce31ec39886eb008300241fc802d1d5900be0018033001214d40f08e531ebe016c09e81c71eb609340f182610bb606141da8f4f1ade0ebc7a8402d80060ebc10d915308020eec19f401780120fe419a809b1ead002675a802f002e0d9c00b9071005a01040799189076a0eb40c2800922ce235c2138da6802f000c83880412312005c71983af0436459c2008848802f01040798017027a1fdc12681412309010600b802f20e2016c8c6813d05a6453a017c0172816010200bc047002e462402d918d1fe2001416b9070802f012c0238eb5005e013400b404bab3e41c47f882d7070e14548c640479fe23ad48a78047046e462402d82d52319011e1cb914f0082011c1dc9188808f011c7f88eb500560eb48b395570e0e1fc403392b32319005e00187310dd638cc1d78017043500be7f8804122be41c429d802f03c60b5c6a2805b2319010600180410c8a457c1348335108e086c207804b02e61db2025cff1147211b41b2917e80831914001915f075e0eec28c84010435005e2008d7322cd00561a984d5217d000e0018017002a01044a540158be60ed40018017002a018419a81db026608d46d680170006005486f811a8007000c02585f9002e09aa025c01500de0fec2fc807d02f232ec2e2851f00ae012c293835705f21b84477405780de147c00b801500fa05e42e283fb26760c242f98cb90be2108c0a586cb262a006c23e86330956124c385808300ae021c0b586771ad613cc5ac86f916b5021e00b9077085e0fe432f407d802a16e403e80838106142444f83ce80fb01bc00a83fb267617e49f381330e16126400b884680df005403785f9079a020c9f38e5b04260ed42f9806f0772)))) (q (q (ReplayFast.packedGroup 6 0x1a0a048cf0301a9020e0f580d480ff03543598a18806b0704219809302aa18643eb87e1100e1e04090803500fe05c41a28ad080ff16ac2658686806b044c07a88cb068a057a013c027006a083c03f8133069e020c07e93250911020e107807f068a0d3c01a8027098e04cc0908a170ce60352013c02715ed00d60138083006a2bda041c20f013601fa01ac027006a020c1aa8a228107009c08986db041e10cc09980b2806b2bfc013c20f0266009c01a857301060e6c21886d500fe0d3c1a880b31449020e03f81330156002201ac479041e01fc041820f00fe009c099835101322be2013c0dd041e03f403f834f01aa024c01381330dae10cc0e084c903f213e405d81970fb204343b28595019218f4189816f042a24f2013c20f00fe04cc01380fd01ba1b5c2198035069e0352013c20f0ae601fc099834f012211e450f802706a22be2048c07f069e04cc2188091091206f42648dfb0fb61ffc2f280ab8b56026e1a88484812301fc1a781330fea0e6c1a88a2481070d3c50f407f803a018c041807f0636044a03fc07f01060374219801d026605b2041c133001216ac04181b515f22bfc00e807f037e018c099857306360622047cc1f1279020e03f8355003a018c09983150106287c139893c8107007403f81bf0dba04cc031831506e610d46a187bb15ed01fe00e8063026603f400485ab090a0d5423c8489086221e2031ca630982074c099843700c600740a093fe80ef002c21c406386a20d3c53481330982074c21b8a0105ce0074a64834514b5017e1dc80051241015e5eb8055801623da020c19d03c500f6063801d02b205b4506862903d1005e02b816280272b6c57b805515e1002e239804106a218cc09e834502760de4005801300364abc00b803d06b22f3c041800f00c616ec0d5815d01561bd2020c13d0082005c01e824c808304f401e801700162f3c00e815903a6007401292a30add009614b829d03a5005e0058017027a00940fa8041026500960058017027a02bc9c5804127a600940e9801d061a4a8c6c180ec808300f4125402fa3ae47e42998f7c802f567c00b402da3a647c47bb85cf23e5005e0058013003604ec380812301f604d425b92af112e005c1de8269005a136c02e8c2b0b962252016c82f081e30ba00bc89704d2002c00983af075a017c2b280711d26061c1d683af024658fc20a83a68017005c005826903e5005e09e8017007a09343f381d300fe061401683b5008100b601e813d0fce0934005814120d9005e005803d2306005c09e824d0fce050200bc017007a002c8c18269076a3d6c1fb915c802f0024005803d23060fbc0c2400b805e09a4065802f2b3e02bc1348009007a0724499805d01360ebc0eb8401120a04546a080171d5a3d3c016915922a600a43cd87930c0a03dc2a880530016141c04780910b4a169c0978102802f00f4004802f04d204546a080af1266075c00b83f90c0a394c7a8855100a635cc1d186eb0b4a164c3f5857703b23cf4107846b278a01da08ad15d07f23d6a017c009022a0ed43fb802f20c60fe478d4115807a07bc08a81850fce05fa08ac0e7049903ae0cf854104d5036e0768142818700cc9e740b982b2007204cc6cf086a16ac0bb4027886a083200ec027046600740dc8098803b009c04c8027017203ac5b68b55121208cc053819b16ba18ec0618401022e0cac26785b10b66045440a87c50e2a00742d48093023e036c22481970301045601380eb01722db45ae81730ae6045208bc1730ae61ff44088115863257d2061c233014e045c5a4402781721b6c0cd80eb022a009c118837f16b22d9c256932d0faa4bcc3e48adf024a04b45b08831088e2cdc0c9839904262d3406187b7119e0efc2468a3e842712b499687d50f460f02092c0b9022a2d64118802716ce12b499687d90f862c440928b60822b02e40cd80eb0ae604542068213296e1f643ed88110ffe086c10b81a6843718842d587952231085e08a819b081a084ca5b87d7261e0d541a5836d05861272109c4c3098a069c1aa836c822b03ac05c8573053607040cd8189063203aa01ac1c1006902e60ec811b022a066c075813103820c643148d110171066e109819b0229084e0cd8212842b370c7fa4213886a08ca106c5ab0e4103ae54581d3018e03ac1a4834b140e2a44311869881d729e40e984b9038208341aa80eb1521083653c81d309721b6cb138a068413134478140b5816a48fc2369208840b081498e862b177d081631186291741080e08c82b28403054447b88c0802b0054846819923f505de269817710062094a0640eb8cc603aa08bc1170e2e3eba0ffc2950b6e1d4c40188210bd207b42b4824a80c70d3c0ff401d80c600720ffc00f128507e6049836e83030e8c243408184d6020441e408d8c52042a006ca4711d200341f9846e804f07e45ba8231023607fc51f802719262b7a013c08d03f22dd4118811b16da10dc0ff8a3f17d21f5c3cf84cb02d6091c0a7809307fe2cdc01383bf0cf20fc402e818104ae0cf4a55408d83f22dd4118811b16da10dc0ff8a3f0996023430c847f166e2b7c12c93e5169a17ac20f41ff823607e45ba8b6d06fe221c3eb8807098e0d245878b3683fb04649d841f996da0d5451f834b02361b6c1189627166d07de2e8813283eb098c17240d9859200aa03fc5e100fd) (q (ReplayFast.packedGroup 6 0xfe4024406d800e0784317805b1ff50186005804d001e0ee40f080070e3a3fec01f824880b3001c7604049800e217201fc633007e51f2007c00b00c201246d1800e809315a4030806f0016003c99b806d009a078412481fb239e002c02484e900b2033420d406f8016003c99b804d03e501b6005800f266e01340f0826b105e01c405b8d3f1a0616840408632801f01340074061801607842b4824906ce0184319947d0d22181c1da84e903dd01860f08007008326443d58839059a07447834037800e39ea007c007132207843d588390bfe0b341fc8f06800f018401b80070772078402087e7017e013c1a7800e8083001c1b3800b006e0dd41bb81e1068a16540784037800e0d9c003851500c2001c1dc81e10082013c099826b1c2e096c01b94b902c20212020c061000e0ee40f0800b064e3934304804103a61cc4958806d076a0682036c2df000e0ee40f08f111b3a2ffc3b44061800e0ee40f0824d009a001c1dc81e1049a023c124403783c200541a983b50872213416b83f31ef9009e2ee81d2801b0764034836b077a108c3dd931c800f002c00680070c650036006804d03c201b4006803704ce01fc9d6845f004e05fc9f2805d00e900de0f0807f29fa21340f083eb00290036037808300c207841dd800d041e00dc0488101044e021a048c1e11e2208440c6857a801b4eb404f800c80df020c03081e100de023c0b3824903a604cc0d094ab00b901be004808700dd020e0f080610e3e020c047c2f1157e0bc4135825f04f21c2a041c083094643b416b8fd8810739cc16b8ee280c301fc0f0806100db161c113892080c3078401c853b03c61cdc3c68083275a01b41d780610872163c906408393b2163c1c74061a75a01840f080390a76078c39b878d0e0a086428184530b1e02d4641924280db01b403887af1d25018606780611906278a03fc1e106a60664a03406d80ea0fb4523406383c23c3416282d11fc101560f0858113e1001602d83b90ada001201dc20f2882004c13186b100aa4a3a011c001004e004c00d81c5269e00ec06f80630526008c22a844305ba4b943bd87652c820d242504023838a006c9a78023078a113c38983550709008e0e2801b269e037c011835501be07c431180ee80474b943bd881100da0d5429b802280db1c4c1aa807880c702541b882550462018c406961306aa069a031c7632c820d2424e403b804e004c000803b012a1b6c1aa806d0612018a036c43703820a5405685b71e0604e4607820901820bbc3ec87d50a5200a43b287511042154c028806b0dfa1c1c3a392b10fe234c45ff85791aae59045b1403b8002009c00986dd038a006c9a7803b0612018c48a403b838a006c9a78c4f052a16dc36e85970eee1d44410877d0ffe1dec3e180090b2607541aa81bf015a0d7c41d8391086a0cbc2d482eb2382364493a8bbf0ad6014407483a2804f004c09981d3003a002401380b9034620ec0d2402780260074099800106aa009c211803b05ce02b41aa801d03a61a94507403b818e00741ee84bd2afe10b2013c17f0075004e000834f00260d141a8802700da071c31380ad00fe294c5d78b23177e2d040dc808e80ff0d141a88027001216ac039c1bb014901b60138351068a0d3c03f81bd01060224056806d00e6027405880a3011f051c154830f06b901b60de806d02ca03cc05e81470f32049c070877080db132c0de86230556052c07c830f00d9022608581090206355c0b44083869e0d141a8807f004e5104365832500c601e421881bd2992128424784af061e530a03fc02728821b2c1928003006a018e21b885103fd00d603c83050672355c1a34027839a002c9a74013869e000409981d30b6e0d440098027097a218450a402786a2004c0008133037a074c2db802710ca074a013c57d0729004e00083dd03a62acc1a78c93141d000600080270026120c0af86db00c60d541a58a192c4e023a013c00115b6004e1a280828003000457b807f00c500060448317000220ec01a400180020c5c1b480690112009c23c88b9116a05d450f81570efe1c5436e8435015205140ab877f0e2a1c9436e84350126043c054400180020d540318af880030da4000847902ea004c49e4089927a037404480d52afe044a044c09106aa0222048c67b00c60372041c3510122018e03180828123023c1a7835115f211e406e814f143d023e568808f00c62b32047c08f06aa285a047c351159203d426b808f1599020e0008afe80ff00d40138113117e230c1a88171127a0d5451184c5086e1b6c04987f5022207e2031c063006a000457086b30111018e0008351069e28941a28ad3028e4fbc01ac001090a0d441cf80fd09060c5c01a8881091100d60008355090900060008063037a070c01a406380020e7c07e88870fc21e0421885ab2a02232c01ac489069e120a000c001069e00d456f86b3022500d601a80630002070403f843701063c0c3f087811086054c4668aba810701fc21b81c10612188c688883b15b101fe0af87130299018e000834f00c6596c0af4063800207040138063086e00d40e2801b269e23340be4035869e000601a8a23010601fc06a8437038202443ea80990bba176404d8001068a285a000c6d10cc61874000409b81221f6c3ff8106813302443ed87ff0c46041c3eb88070fb22044368864f0d42) (ReplayFast.packedGroup 6 0x16001800d0486150400280bb04c602aa006c04d00060ee41dd80a2801315040fb40038016000c006800902ce073447b801306f21ac403f400980060024126803b001900260048da300190026001800d068a006405d8df70012248401580d9009e005c04b801104d2098c98c819508723d348a1910b229200c448280530aa207540324019801a000c1a281cd26e623dc862820106f20214131820a800700341a7800d0006006419280ba803300341928003001a0d1400e800d0642004c04081668007007c134801b001a0d1413183510106000c11e81e703ca4f1c00c4003a6760c2419081db0046000c06390df145e37c42ac94b7270a0472001c1db02ce0a6c53b95d90005008e01a852f040601e2001c00303b201cc08c82b303fa051c04e401f801a0c94006801b068a0c84022800d06a218cc1bb837501e21eac38e85dd1f8e074a00dc01b064a003200dc00d06a200341a2801d2676002431980970056437c0b381790036138c859401d86a218cc015862f21be019c0b3401b84d20024018865f085e00ac1c982630f0a1d1c5e180a11fbd006604c80af013601746c0400d801600640068309017209340f3801b015a063c0a980428037003405c8309049a079c00c8009002218cc0c7835500d200a2008c2690612013c008802a8033003400c83090172093400f80df036e077413480370475006600683090172093400f81dd006e061200bc26902290036005801b004e00340f380170c6a4dcc3058505031e00741aa8019032a09a41319337019a4a8404a808b096a00b200dc01d004e09a400683550032010c00b824b0036098c041805d016100760138019002e09a401182630039008e20c89d503b2040c098961d028500763198195075e00bc05a8032803706541da83ad08322754017808d03b1006600b802704d2030a00bc027001a07940f38323047a002c00b801d00320d94a728263019a02540524019804e003411e801d06aa005c00580430132006c131807500323c8a00ec027001a08f400b83230016006c319801d069201ec04c816b04c601d400c86b92b3e158200ec0430039006e00b8027001a08f4211802306aa01a4028801a8047005c0058027001a08f4191863300460d2403d801a804708f4021801a802f002c013800d047a0c8c10780e708460ed400b8355069218cc01580250046006a00bc02704d204fc09b80e703e6005c0e4402583b2366c1ce8629088a0f6c08d80bd0cce059200ec0b306ad006e04c805c801b009c134800d003a0d840e2801b040e0d240d6812b025a23041319337017e02ec06c401d801a009c134800b0872030c02381190315003600e800d00360d543198039004a062c0d7961d01b500e6073802b0846360c102400d804e4cec134800d027a039c025933700e10036013933b003a09a4211800d0306011c012818b2afe029a006c00b0012003403e403784c600ce041805c804f009c01981c500360d540b5803704920c8c04781ef0c66021c1a4827f19da022201bc02700660d5400e803703de060c04381af004a05243898142806f0074013803306aa108c01b8025036218cc46f856e806f006c1da8039075e108c1aa806f00c601540b6803701c611dc3198040804f0654024805900d61fcc126802680670314124832301220d640f78087007a0ef433a8a4104ce00ca01ec367006600fc021403383da09ac0198069007a0424098810b02d20ba4188403d8152035c069803c81230314047c3b5009a023a028c091016e18a4049403780de014401b95570dfa1bac6de805c811f04dc09f835906460924135808f066e13a404f80cd0c65027e2ff809f07f21eaa062c01d018a07bc0c58183008e0094043957f02850316211801d1b06031401280a7814e15ba062c00b076a003402a400181d60002009c26d0025008e1368022818307d400040bf8f4a0002021c26d008502ee136813280f709b403d4007800e10aa00fc01f000102de13681de816b09b40e740b385720002058c43f0001006600c8000815f104c00040ad84da06a2055c19f000102a60038df2814b253c00040a3800e0d0204fc00710b1026e3ab8000813352ac000409584da0342049c26d02f502461368170811718540004087800e373a042cc430001020e9f28000810309b460c407f850e000203bc281000101d6141800080df001c837406d800e4212035c0072115018e003906280c3001c8444059800e423202ac0071f7d01460038e808093001c8304041800e41ca01ec0071c9d00de00390648067096400040298172083c06f81b703ba24540568c0f0b6e3c0c17780c102721f5429480290ea22084028855300d61bf438392b10fe22ffc1878578801b0074034836b08460ebc0b6803d001a04640ad87bb14a1003600e800d153d003e003812902a1001e01980410016003c0f080330fce074c0038055009100ce005803300b60ee400381e1011500ce019800f006e05040e9800703c2016409e933717690166005800f006e074c019800703c2039201bc13d006d00ce019806e80ab01542ee80c48093001c03140378092016c02c8227045200da02cc04900b6001c0f0806d039608bc3bc4049800e078431782271cdd003e0f0800f049a010602d80070d0a264403b400f80160184026800703c2003c02d8040801f003c00392df00b2))) (q (ReplayFast.packedGroup 2 0x64400081cd0b2a4dcc47b81050a3a054400480d88003002c001805b000e00341348263000207940018005036623dc1d9807700ae010c1aa834901fe01ea000c00301760002003c00300b6000c1dc800d000a005400394fd001e21342ef81d8800f00140068003077202e4003818a801b000c002805b00bd) (q (ReplayFast.packedGroup 1 0x1c10780090366004c06040098012001400183b9002a00841dd83eb109900260028001000e00ec00280030772005403683bb07d60182003c0050006) (ReplayFast.packedGroup 0 0x300b6002c0008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35938 : (runProg 6 (evenMask 217) (s35938,get4 s35938 0) p35938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h76 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7106,(R u1 Z3 1)⟩,⟨Z952,Z5058,Z7735,Z952⟩,⟨Z1977,(R Z6002 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2926 49),(R Z6623 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4184 u124 124),(R Z7225 u118 118),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),Z5255,Z7850,(R Z1176 u88 88)⟩,⟨(R Z2210 u44 44),Z6118,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3199 u30 30),(R (R Z6750 u68 68) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4530 u107 107),(R Z7393 u118 118),(R u65 Z446 65)⟩,⟨Z1389,Z5587,Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3353,(R (R Z6883 u68 68) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z713 94),(R Z4780 u112 112),(R Z7556 u88 88),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6446,Z2680,Z2680⟩,⟨Z3619,Z6994,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7136,(R u65 Z30 65)⟩,⟨Z979,Z5099,Z7755,Z979⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨Z2977,Z6660,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z287 86),Z4318,Z7265,(R u86 Z287 86)⟩,⟨(R Z1204 u22 22),(R Z5295 u106 106),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z6777 u68 68) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4628 u107 107),(R Z7432 u118 118),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R (R Z5648 u112 112) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z6907,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R Z4831 u106 106),(R Z7595 u118 118),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),(R (R Z5849 u106 106) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6488 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,Z7016,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,Z7167,(R u65 Z68 65)⟩,⟨Z1005,(R Z5173 u106 106),(R Z7792 u118 118),Z1005⟩,⟨(R u100 Z2075 100),Z6055,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3057 127),(R Z6704 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4362 u124 124),(R Z7308 u88 88),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z5439 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2359 38),Z6194,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3258 127),(R Z6815 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4684 u107 107),(R Z7502 u88 88),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1492,(R Z5704 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2571 113),(R Z6366 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3505,Z6936,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z767 15),Z4854,Z7644,(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R Z5872 u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7040,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4042 u124 124),(R Z7203 u88 88),(R Z139 u68 68)⟩,⟨Z1075,(R Z5215 u106 106),(R Z7817 u118 118),Z1075⟩,⟨(R Z2134 u106 106),Z6087,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6727 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z383,Z4471,(R Z7341 u118 118),Z383⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R (R Z2399 u102 102) u106 106),Z6222,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4751,(R Z7530 u88 88),Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5741 u107 107) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6410,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3570,Z6959,Z3570,Z3570⟩⟩,⟨⟨Z864,(R Z4888 u106 106),Z7669,Z864⟩,⟨(R u38 Z1931 38),(R (R Z5974 u68 68) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2878,Z6591,Z2878,Z2878⟩,⟨Z3764,(R Z7082 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,Z7111,(R u1 Z12 1)⟩,⟨Z966,(R Z5066 u106 106),Z7740,Z966⟩,⟨Z2002,(R Z6008 u68 68),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6631,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4206,Z7231,(R u65 Z239 65)⟩,⟨Z1181,Z5263,Z1181,Z1181⟩,⟨Z2295,Z6135,Z2295,Z2295⟩,⟨Z3209,(R Z6757 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R Z4537 u112 112),(R Z7398 u88 88),(R u65 Z452 65)⟩,⟨Z1394,(R Z5602 u107 107),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6266,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u94 Z717 94),Z4800,(R (R Z7564 u88 88) u118 118),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5832 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),Z6458,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3635,(R Z6999 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7148,(R u1 Z36 1)⟩,⟨Z983,(R Z5123 u112 112),Z7763,Z983⟩,⟨(R u38 Z2034 38),Z6035,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u26 Z2981 26),Z6670,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z302 15),Z4327,Z7272,(R u15 Z302 15)⟩,⟨(R u26 Z1236 26),(R Z5300 u107 107),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2347,(R Z6163 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4636 u112 112),Z7470,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5652 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6338,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z6915 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4836 u124 124),Z7605,(R u79 Z749 79)⟩,⟨(R Z1817 u107 107),(R (R Z5853 u107 107) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u38 Z2765 38),Z6535,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3686,Z7021,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4008,Z7171,(R Z87 u68 68)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5179 u107 107) u112 112),Z7799,(R (R Z1019 u68 68) u88 88)⟩,⟨Z2086,Z6064,Z2086,Z2086⟩,⟨Z3075,(R Z6711 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z359,Z4368,(R Z7316 u88 88),Z359⟩,⟨(R u26 Z1292 26),Z5443,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2363 38),Z6199,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3263 127),(R Z6820 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R Z7506 u88 88),(R u15 Z622 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5728 u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2593 u118 118),(R Z6376 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3519,Z6945,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z787 79),Z4858,Z7649,(R u79 Z787 79)⟩,⟨Z1911,Z5918,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6564 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,Z7045,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z7208 u88 88),(R Z164 u36 36)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z5221,Z7827,(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2143,Z6092,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z6731 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4492 u107 107),Z7359,(R (R Z402 u68 68) u88 88)⟩,⟨Z1363,(R (R Z5490 u106 106) u112 112),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6230,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z6862 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u30 30),Z4757,(R Z7538 u88 88),(R Z695 u30 30)⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨Z2647,Z6416,Z2647,Z2647⟩,⟨Z3579,(R Z6969 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u86 Z909 86),(R (R Z4892 u107 107) u124 124),Z7674,(R u86 Z909 86)⟩,⟨(R u38 Z1935 38),(R Z5980 u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2884,Z6598,Z2884,Z2884⟩,⟨Z3774,(R Z7088 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7116 u118 118),(R u65 Z21 65)⟩,⟨Z971,Z5070,Z7745,Z971⟩,⟨Z2013,(R Z6018 u68 68),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z6642,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4236,Z7249,(R u38 Z256 38)⟩,⟨Z1190,Z5267,Z1190,Z1190⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨(R u94 Z3216 94),(R Z6763 u68 68),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z466,Z4542,(R Z7410 u88 88),Z466⟩,⟨Z1401,(R Z5606 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6282,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,Z6895,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z728 15),(R Z4806 u106 106),Z7569,(R u15 Z728 15)⟩,⟨(R u38 Z1730 38),Z5836,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2706 49),Z6466,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7005,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7152,(R u1 Z40 1)⟩,⟨Z987,Z5135,Z7767,Z987⟩,⟨(R u38 Z2044 38),Z6042,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6691,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4350,Z7277,(R u15 Z320 15)⟩,⟨Z1254,(R (R Z5308 u112 112) u124 124),Z1254,Z1254⟩,⟨Z2351,Z6170,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R Z7488 u118 118),(R u79 Z555 79)⟩,⟨(R Z1468 u30 30),Z5658,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2546 49),Z6346,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),(R Z4843 u107 107),Z7617,(R u79 Z753 79)⟩,⟨(R u100 Z1850 100),(R (R Z5860 u107 107) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2808 63),Z6540,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3694,Z7031,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4026 u107 107),Z7178,(R u1 Z91 1)⟩,⟨Z1037,(R (R Z5188 u112 112) u124 124),Z7804,Z1037⟩,⟨Z2105,Z6070,Z2105,Z2105⟩,⟨Z3093,(R Z6715 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z367,Z4427,Z7325,Z367⟩,⟨(R u26 Z1302 26),(R Z5452 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2367,Z6206,Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z6826 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4712 u112 112),(R Z7511 u88 88),(R u79 Z647 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5732 u106 106) u107 107),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6388 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z6950 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4879 u112 112),Z7653,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5958 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3742,Z7050,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z194,Z4144,(R (R Z7213 u88 88) u118 118),Z194⟩,⟨Z1150,(R Z5241 u107 107),Z7831,Z1150⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z6736 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4504,Z7370,Z406⟩,⟨Z1369,(R (R Z5495 u107 107) u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6868 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z703 94),(R Z4766 u124 124),(R (R Z7544 u88 88) u118 118),(R u94 Z703 94)⟩,⟨(R Z1630 u30 30),(R Z5750 u124 124),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2662,Z6428,Z2662,Z2662⟩,⟨Z3595,Z6974,Z3595,Z3595⟩⟩,⟨⟨Z938,(R Z4896 u124 124),Z7682,Z938⟩,⟨(R u38 Z1939 38),(R Z5990 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6604,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3800,(R (R Z7093 u88 88) u118 118),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7131,(R u65 Z25 65)⟩,⟨Z975,Z5091,Z7750,Z975⟩,⟨Z2024,(R (R Z6024 u68 68) u118 118),Z2024,Z2024⟩,⟨Z2961,(R Z6648 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z276 86),Z4242,Z7254,(R u86 Z276 86)⟩,⟨Z1200,(R Z5290 u124 124),Z1200,Z1200⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z6771 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4550,Z7426,(R u26 Z478 26)⟩,⟨(R u26 Z1409 26),(R (R Z5636 u106 106) u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2533 113),Z6291,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z6900,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R Z4811 u124 124),Z7588,(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5843 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6479,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,Z7157,(R u1 Z44 1)⟩,⟨Z991,Z5143,Z7779,Z991⟩,⟨(R Z2055 u36 36),Z6050,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3018,Z6699,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R Z4355 u112 112),Z7289,(R u79 Z335 79)⟩,⟨Z1280,(R Z5312 u124 124),Z1280,Z1280⟩,⟨Z2355,(R Z6179 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z6806 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4668 u106 106) u124 124),(R Z7497 u88 88),(R u76 Z603 76)⟩,⟨(R u94 Z1478 94),(R Z5683 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2550 49),(R Z6356 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z6929,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z760 15),Z4848,(R Z7630 u118 118),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5868 u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2820 63),Z6548,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3704,Z7035,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u112 112),Z7187,(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z5209,(R Z7813 u118 118),(R u86 Z1051 86)⟩,⟨Z2128,Z6076,Z2128,Z2128⟩,⟨(R Z3097 u44 44),(R Z6721 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z376,(R Z4464 u124 124),Z7335,Z376⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5458 u107 107),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6212,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R Z6841 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4720 u112 112),(R Z7525 u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5736 u106 106) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3547,(R Z6955 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4884 u106 106),Z7660,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1927 38),(R Z5964 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2866,Z6580,Z2866,Z2866⟩,⟨Z3760,Z7058,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4168 u107 107),Z7218,(R u65 Z221 65)⟩,⟨Z1167,Z5247,Z7839,Z1167⟩,⟨(R Z2157 u44 44),Z6106,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6744 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R Z7381 u118 118),(R u65 Z434 65)⟩,⟨Z1376,(R Z5505 u112 112),Z1376,Z1376⟩,⟨Z2478,Z6244,Z2478,Z2478⟩,⟨Z3335,(R (R Z6879 u68 68) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u94 Z707 94),Z4772,(R (R Z7550 u88 88) u118 118),(R u94 Z707 94)⟩,⟨(R Z1657 u88 88),(R Z5818 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),Z6438,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3615,Z6979,Z3615,Z3615⟩⟩,⟨⟨Z948,(R Z4900 u112 112),Z7686,Z948⟩,⟨(R u38 Z1943 38),(R Z5995 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6618,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3823,Z7098,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,Z7108,(R u1 Z5 1)⟩,⟨Z960,Z5060,Z7737,Z960⟩,⟨Z1978,(R Z6003 u68 68),Z1978,Z1978⟩,⟨(R u49 Z2929 49),(R Z6624 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4188,Z7226,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5256 u124 124),(R Z7851 u118 118),(R Z1177 u88 88)⟩,⟨(R Z2211 u44 44),Z6130,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3200 u30 30),(R Z6751 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4532 u107 107),Z7394,(R u65 Z447 65)⟩,⟨Z1390,Z5595,Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6258,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R u94 Z714 94),Z4781,(R Z7561 u88 88),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5823 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2683 100),Z6448,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3620,Z6995,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7141,(R u65 Z32 65)⟩,⟨Z980,(R Z5100 u124 124),Z7756,Z980⟩,⟨Z2030,Z6031,Z2030,Z2030⟩,⟨(R u26 Z2978 26),Z6663,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 Z290 86),Z4322,Z7268,(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),(R (R Z5296 u106 106) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2343,Z6158,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z6778 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4632,Z7446,(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1428 76),(R Z5649 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2538 113),Z6312,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z6909,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z746 79),(R Z4832 u107 107),Z7596,(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R (R Z5850 u106 106) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2750 u118 118),Z6490,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,Z7018,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R Z7168 u118 118),(R u65 Z69 65)⟩,⟨Z1011,(R (R Z5174 u106 106) u112 112),Z7793,Z1011⟩,⟨(R (R Z2080 u102 102) u112 112),Z6056,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3062 127),Z6706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4363 u124 124),(R Z7310 u88 88),(R u79 Z346 79)⟩,⟨Z1287,Z5440,Z1287,Z1287⟩,⟨Z2360,Z6195,Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R (R Z6816 u68 68) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R (R Z4688 u107 107) u124 124),(R Z7503 u88 88),Z618⟩,⟨Z1499,(R Z5705 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6368 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,Z6939,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z768 15),(R Z4855 u112 112),Z7645,(R u15 Z768 15)⟩,⟨(R u38 Z1874 38),(R Z5874 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),Z6560,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,Z7041,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z147,(R Z4044 u124 124),(R Z7205 u88 88),Z147⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5218 u112 112),Z7819,(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2135 u107 107),Z6088,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3128 63),(R Z6728 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z394,Z4472,Z7342,Z394⟩,⟨Z1355,(R Z5484 u112 112),Z1355,Z1355⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6226 u118 118),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z6847 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4753,(R Z7533 u88 88),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5742 u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6411,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z6961,Z3572,Z3572⟩⟩,⟨⟨(R Z887 u22 22),(R Z4889 u107 107),Z7670,(R Z887 u22 22)⟩,⟨(R u38 Z1932 38),(R (R Z5975 u68 68) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2880,(R Z6594 u118 118),Z2880,Z2880⟩,⟨Z3765,(R Z7083 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7112,(R u1 Z18 1)⟩,⟨Z967,(R Z5067 u107 107),Z7741,Z967⟩,⟨Z2004,(R Z6014 u68 68),Z2004,Z2004⟩,⟨(R u113 Z2946 113),Z6632,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z4210,Z7235,Z244⟩,⟨Z1187,(R Z5264 u112 112),Z1187,Z1187⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R u94 Z3210 94),(R Z6760 u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z455,(R Z4538 u112 112),(R Z7399 u88 88),Z455⟩,⟨(R u26 Z1395 26),Z5603,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2526 113),Z6268,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z6891,Z3375,Z3375⟩⟩,⟨⟨Z719,Z4801,(R Z7565 u88 88),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5833 u112 112) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),Z6459,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3637,Z7000,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7149,(R u1 Z37 1)⟩,⟨Z984,Z5124,(R Z7764 u118 118),Z984⟩,⟨Z2038,Z6036,Z2038,Z2038⟩,⟨(R u26 Z2984 26),Z6671,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4328,Z7274,(R u15 Z305 15)⟩,⟨(R u26 Z1238 26),(R Z5303 u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2348,(R Z6164 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4638,Z7473,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,Z5655,Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6342 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z6916,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),Z4837,Z7612,(R u79 Z750 79)⟩,⟨(R u100 Z1845 100),(R (R Z5857 u107 107) u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2767 38),Z6536,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3689,Z7023,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4018,(R Z7172 u118 118),Z88⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5183 u112 112),Z7800,(R (R Z1021 u68 68) u88 88)⟩,⟨Z2087,Z6066,Z2087,Z2087⟩,⟨Z3080,(R Z6712 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z360,Z4424,(R Z7317 u88 88),Z360⟩,⟨(R u26 Z1296 26),(R Z5447 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2364,Z6200,Z2364,Z2364⟩,⟨Z3264,(R Z6821 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z4704 u124 124),(R Z7508 u88 88),(R u15 Z634 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5729,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2594,(R Z6379 u88 88),Z2594,Z2594⟩,⟨Z3521,(R Z6946 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4876 u106 106),(R Z7650 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1918 u102 102),(R Z5954 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6566,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7046,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4124,(R Z7209 u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5235,(R Z7828 u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2144,(R Z6094 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z6732 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4496,(R Z7360 u118 118),(R Z403 u88 88)⟩,⟨Z1364,(R Z5491 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6231,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z6865 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z696 u30 30),(R Z4761 u106 106),(R Z7539 u88 88),(R Z696 u30 30)⟩,⟨(R Z1627 u30 30),(R Z5747 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2652,Z6418,Z2652,Z2652⟩,⟨Z3587,Z6970,Z3587,Z3587⟩⟩,⟨⟨(R Z914 u90 90),(R Z4893 u107 107),Z7675,(R Z914 u90 90)⟩,⟨(R u38 Z1936 38),(R Z5982 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2885,Z6599,Z2885,Z2885⟩,⟨Z3793,(R Z7089 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7117,(R u65 Z22 65)⟩,⟨Z972,(R Z5071 u124 124),(R Z7746 u118 118),Z972⟩,⟨Z2015,(R Z6019 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6643,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4237 u112 112),Z7250,(R u38 Z262 38)⟩,⟨Z1191,(R Z5285 u106 106),Z1191,Z1191⟩,⟨Z2326,Z6142,Z2326,Z2326⟩,⟨(R u94 Z3219 94),(R (R Z6765 u68 68) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u26 Z469 26),Z4544,Z7416,(R u26 Z469 26)⟩,⟨Z1403,Z5607,Z1403,Z1403⟩,⟨(R u113 Z2530 113),(R Z6286 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6897,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z4807 u107 107),Z7571,(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),(R Z5837 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),Z6467,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7007 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7154,(R u1 Z41 1)⟩,⟨Z988,Z5140,(R Z7768 u118 118),Z988⟩,⟨(R u38 Z2045 38),Z6044,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6694 u118 118),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4352,Z7282,(R u79 Z328 79)⟩,⟨Z1273,(R Z5309 u112 112),Z1273,Z1273⟩,⟨Z2352,Z6172,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4656 u106 106),(R Z7489 u88 88),(R u76 Z594 76)⟩,⟨(R Z1469 u30 30),(R Z5659 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2547 49),Z6347,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z6922,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),(R Z4845 u112 112),Z7627,(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5861 u107 107),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2811 63),Z6543,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7032 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4028 u107 107),Z7181,(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R Z5189 u112 112),(R Z7806 u118 118),(R Z1045 u22 22)⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨(R Z3094 u44 44),(R (R Z6717 u68 68) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z369,Z4452,(R Z7330 u118 118),Z369⟩,⟨(R u26 Z1303 26),Z5453,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2368 38),Z6207,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3268 63),(R (R Z6827 u68 68) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4714 u112 112) u124 124),(R Z7522 u88 88),(R u79 Z648 79)⟩,⟨(R u94 Z1542 94),(R Z5733 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2598 49),(R Z6390 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z6951 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4880,Z7656,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5959 u68 68),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6574,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R Z7051 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4148,(R Z7214 u88 88),(R u1 Z200 1)⟩,⟨Z1153,(R Z5243 u112 112),(R Z7832 u118 118),Z1153⟩,⟨Z2154,Z6099,Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R Z6738 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4508 u124 124),(R Z7375 u118 118),(R u1 Z414 1)⟩,⟨Z1370,(R Z5496 u107 107),Z1370,Z1370⟩,⟨(R Z2475 u44 44),(R Z6238 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R (R Z6872 u68 68) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z704,Z4767,(R Z7545 u88 88),Z704⟩,⟨Z1631,Z5751,Z1631,Z1631⟩,⟨Z2665,Z6434,Z2665,Z2665⟩,⟨Z3596,Z6975,Z3596,Z3596⟩⟩,⟨⟨Z939,Z4897,(R Z7683 u118 118),Z939⟩,⟨(R u38 Z1940 38),(R Z5991 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6608,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3810,(R Z7094 u88 88),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7133,(R u65 Z27 65)⟩,⟨Z976,(R Z5095 u106 106),Z7751,Z976⟩,⟨Z2025,(R Z6026 u68 68),Z2025,Z2025⟩,⟨Z2965,Z6650,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z281 86),(R Z4248 u124 124),(R Z7255 u118 118),(R u86 Z281 86)⟩,⟨Z1201,(R (R Z5292 u106 106) u107 107),Z1201,Z1201⟩,⟨Z2331,Z6147,Z2331,Z2331⟩,⟨(R u63 Z3233 63),(R Z6772 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z479 26),Z4552,Z7427,(R u26 Z479 26)⟩,⟨Z1412,(R (R Z5639 u107 107) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z6903 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),Z4812,Z7589,(R u79 Z742 79)⟩,⟨Z1782,(R Z5844 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,Z7013,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,Z7159,(R u1 Z45 1)⟩,⟨Z992,(R Z5144 u112 112),(R Z7780 u118 118),Z992⟩,⟨(R u100 Z2062 100),Z6051,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4356 u112 112),(R Z7290 u118 118),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),Z5432,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2356 38),(R Z6180 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3255 127),(R Z6808 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4672 u106 106),(R Z7498 u88 88),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u94 Z1479 94),(R Z5690 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2551 49),(R Z6362 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z6930 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z761 15),Z4851,Z7631,(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5869 u112 112) u124 124),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2821 63),Z6555,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3708,(R Z7036 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R Z7188 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5210,Z7814,(R u86 Z1052 86)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6079,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3124,(R Z6723 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z377,Z4468,Z7336,Z377⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5460 u112 112),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6218,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3272 63),(R Z6842 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4724 u124 124),(R Z7527 u88 88),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6398 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3550,(R Z6956 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4885 u106 106) u112 112),Z7664,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1928 38),(R Z5966 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2871,Z6587,Z2871,Z2871⟩,⟨Z3761,Z7062,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4172,Z7220,(R u65 Z225 65)⟩,⟨Z1168,(R Z5251 u106 106),(R Z7840 u118 118),Z1168⟩,⟨(R Z2159 u44 44),Z6108,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,(R Z6745 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R Z4525 u106 106),Z7382,(R u65 Z437 65)⟩,⟨Z1381,(R Z5506 u124 124),Z1381,Z1381⟩,⟨(R Z2479 u44 44),Z6246,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3341,(R Z6880 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z708,Z4773,(R Z7551 u88 88),Z708⟩,⟨Z1659,(R (R Z5819 u106 106) u112 112),Z1659,Z1659⟩,⟨(R Z2672 u36 36),(R Z6442 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3616,(R Z6980 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z949,(R Z4901 u124 124),(R Z7687 u118 118),Z949⟩,⟨(R u38 Z1944 38),(R Z5996 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2912,Z6619,Z2912,Z2912⟩,⟨Z3827,Z7100,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,Z7109,(R u1 Z8 1)⟩,⟨Z964,Z5061,Z7738,Z964⟩,⟨Z1989,(R Z6006 u68 68),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6627,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4194,Z7228,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z5260,(R Z7852 u118 118),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),Z6131,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3201 u30 30),(R Z6752 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4534,(R Z7395 u118 118),(R u65 Z449 65)⟩,⟨Z1392,Z5600,Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z6887 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z715,(R Z4782 u124 124),(R (R Z7562 u88 88) u118 118),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5824 u107 107) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),Z6454,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3632,Z6997,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7144,(R u65 Z34 65)⟩,⟨Z981,Z5101,(R Z7757 u118 118),Z981⟩,⟨(R u38 Z2032 38),Z6032,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2979,(R Z6667 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z295 u102 102),Z4325,Z7269,(R Z295 u102 102)⟩,⟨(R Z1208 u22 22),(R Z5297 u106 106),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2344,Z6159,Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6781 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R Z4633 u112 112),Z7450,Z512⟩,⟨(R u76 Z1437 76),(R Z5650 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2540 113),Z6318,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z6910,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),(R Z4834 u112 112),Z7598,(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R Z5851 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2756 38),Z6491,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3682,Z7019,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4005,Z7169,(R u65 Z70 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5175 u106 106),(R Z7794 u118 118),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2083,Z6062,Z2083,Z2083⟩,⟨(R (R Z3068 u107 107) u124 124),Z6707,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z349,(R Z4364 u124 124),(R Z7311 u88 88),Z349⟩,⟨(R u26 Z1290 26),(R Z5441 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2361,Z6196,Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z6817 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4692 u107 107),(R Z7504 u88 88),(R u15 Z619 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5706,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2576 113),(R Z6372 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3510,Z6943,Z3510,Z3510⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4856,Z7646,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1887,Z5890,Z1887,Z1887⟩,⟨(R u127 Z2837 127),(R Z6562 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,Z7043,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4046,(R Z7206 u88 88),(R Z162 u12 12)⟩,⟨(R u86 Z1108 86),Z5219,(R Z7821 u118 118),(R u86 Z1108 86)⟩,⟨Z2141,Z6090,Z2141,Z2141⟩,⟨(R u63 Z3137 63),(R (R Z6729 u68 68) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4484,Z7355,(R (R Z400 u68 68) u88 88)⟩,⟨Z1356,(R Z5486 u124 124),Z1356,Z1356⟩,⟨Z2401,(R Z6227 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3299 127),(R Z6856 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,Z4755,(R Z7535 u88 88),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5743 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6412,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z6964,Z3575,Z3575⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z4890 u107 107) u112 112),(R Z7671 u118 118),(R u86 Z902 86)⟩,⟨(R u38 Z1933 38),(R (R Z5976 u68 68) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2882,(R Z6595 u118 118),Z2882,Z2882⟩,⟨Z3767,(R Z7085 u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7114,(R u65 Z19 65)⟩,⟨Z969,Z5068,Z7742,Z969⟩,⟨Z2006,(R Z6015 u68 68),Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z6639,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R Z4225 u106 106),(R Z7236 u118 118),Z247⟩,⟨Z1188,Z5265,Z1188,Z1188⟩,⟨Z2317,Z6138,Z2317,Z2317⟩,⟨(R u94 Z3213 94),(R Z6761 u68 68),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z459,(R Z4539 u112 112),(R Z7401 u88 88),Z459⟩,⟨(R u26 Z1396 26),(R Z5604 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z726 15),Z4802,(R (R Z7566 u88 88) u118 118),(R u15 Z726 15)⟩,⟨Z1712,(R Z5834 u112 112),Z1712,Z1712⟩,⟨(R Z2695 u124 124),Z6460,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3639,Z7002,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7150 u118 118),(R u1 Z38 1)⟩,⟨Z985,Z5127,Z7765,Z985⟩,⟨Z2039,Z6038,Z2039,Z2039⟩,⟨Z2986,Z6672,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),(R Z4344 u106 106),Z7275,(R u15 Z308 15)⟩,⟨(R u26 Z1242 26),Z5304,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2349,Z6166,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4640,(R Z7484 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5656 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R Z6343 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z6918 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z4838,Z7614,(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2775 u22 22),Z6538,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3690,Z7024,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4020,(R Z7174 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5186,(R Z7801 u118 118),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2095,Z6067,Z2095,Z2095⟩,⟨Z3086,(R Z6713 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z365,Z4425,(R (R Z7318 u88 88) u118 118),Z365⟩,⟨(R u26 Z1297 26),(R Z5450 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2365 38),Z6202,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3265 63),(R Z6822 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R Z7509 u88 88),(R u79 Z645 79)⟩,⟨(R u94 Z1536 94),(R Z5730 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2595 49),(R Z6380 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,(R Z6947 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4877 u107 107),Z7651,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1919 u102 102),(R Z5955 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6567,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3738,Z7047,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4130,(R Z7211 u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z1129,Z5236,Z7829,Z1129⟩,⟨Z2145,(R Z6095 u118 118),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4498 u112 112),Z7361,(R (R Z404 u68 68) u88 88)⟩,⟨Z1366,(R (R Z5492 u106 106) u124 124),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6232,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R Z6866 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z697 u30 30),(R Z4764 u112 112),(R Z7540 u88 88),(R Z697 u30 30)⟩,⟨(R Z1628 u30 30),(R (R Z5748 u112 112) u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2654,Z6423,Z2654,Z2654⟩,⟨Z3589,Z6972,Z3589,Z3589⟩⟩,⟨⟨Z917,(R Z4894 u112 112),(R Z7676 u118 118),Z917⟩,⟨(R u38 Z1937 38),(R Z5983 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2891,Z6600,Z2891,Z2891⟩,⟨Z3794,(R Z7091 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7129,(R u65 Z23 65)⟩,⟨Z973,Z5072,Z7747,Z973⟩,⟨Z2016,(R (R Z6022 u68 68) u118 118),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6644,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4238 u112 112),Z7251,(R Z268 u22 22)⟩,⟨Z1192,(R Z5288 u112 112),Z1192,Z1192⟩,⟨Z2328,Z6143,Z2328,Z2328⟩,⟨(R u94 Z3222 94),(R Z6767 u68 68),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4546 u124 124),(R Z7421 u118 118),(R u26 Z476 26)⟩,⟨(R u26 Z1405 26),(R Z5628 u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2531 113),(R Z6288 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z6898,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4809 u112 112),Z7575,(R u15 Z732 15)⟩,⟨(R u100 Z1754 100),(R (R Z5838 u106 106) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2717 49),Z6470,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3645,Z7008,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3970,Z7155,(R u1 Z42 1)⟩,⟨Z989,(R Z5141 u106 106),Z7772,Z989⟩,⟨(R u38 Z2046 38),(R Z6046 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6695 u118 118),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4353 u112 112),Z7287,(R u79 Z331 79)⟩,⟨Z1274,(R Z5310 u124 124),Z1274,Z1274⟩,⟨(R u38 Z2353 38),Z6174,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3252 127),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4660 u106 106) u112 112),(R Z7491 u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1470 u30 30),Z5660,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6350 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),Z4846,(R Z7628 u118 118),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5865 u112 112),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u63 Z2814 63),Z6544,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,Z7033,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,Z7184,(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z5190 u124 124),Z7807,(R Z1046 u22 22)⟩,⟨Z2108,Z6072,Z2108,Z2108⟩,⟨(R Z3095 u44 44),(R Z6718 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z370,(R Z4454 u112 112),Z7333,Z370⟩,⟨(R u26 Z1304 26),Z5456,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2371,Z6208,Z2371,Z2371⟩,⟨(R u63 Z3269 63),(R Z6828 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4716 u112 112) u124 124),(R Z7523 u88 88),(R u79 Z656 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5734 u106 106) u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2610 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,(R Z6952 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4881 u124 124),(R Z7658 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1925 38),(R Z5962 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2855,Z6575,Z2855,Z2855⟩,⟨Z3758,Z7052,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4160,Z7215,(R u1 Z201 1)⟩,⟨Z1154,Z5244,Z7837,Z1154⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z6741 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4512,Z7379,(R u1 Z415 1)⟩,⟨Z1371,(R Z5503 u112 112),Z1371,Z1371⟩,⟨(R Z2476 u44 44),(R Z6240 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z6873 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z705 94),Z4769,(R Z7548 u88 88),(R u94 Z705 94)⟩,⟨(R u94 Z1644 94),(R Z5752 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2668 u36 36),Z6435,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨Z940,(R Z4898 u112 112),Z7684,Z940⟩,⟨(R u38 Z1941 38),(R Z5992 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6615,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3811,Z7095,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7134,(R u65 Z28 65)⟩,⟨Z977,(R Z5096 u107 107),(R Z7752 u118 118),Z977⟩,⟨Z2027,(R Z6027 u68 68),Z2027,Z2027⟩,⟨Z2968,Z6651,Z2968,Z2968⟩⟩,⟨⟨Z284,Z4250,Z7256,Z284⟩,⟨Z1202,(R Z5293 u106 106),Z1202,Z1202⟩,⟨Z2339,Z6154,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z6775 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4621 u106 106),Z7430,(R Z481 u12 12)⟩,⟨(R Z1419 u12 12),(R Z5640 u107 107),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u113 Z2535 113),Z6298,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z6904,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),Z4826,Z7590,(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5847 u106 106) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6486 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3671,(R Z7014 u118 118),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,Z7160,(R u65 Z66 65)⟩,⟨Z998,Z5145,(R Z7785 u118 118),Z998⟩,⟨(R u100 Z2063 100),Z6052,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3025 63),(R Z6702 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,Z7291,(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z5436 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2357 38),Z6182,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3256 127),(R Z6811 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4676 u107 107),(R (R Z7499 u88 88) u118 118),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u94 Z1480 94),(R Z5695 u107 107),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2569 113),(R Z6363 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R Z6932 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z762 15),(R Z4852 u106 106),(R Z7632 u118 118),(R u15 Z762 15)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5870 u112 112),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u63 Z2823 63),Z6556,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3710,Z7037,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R Z7200 u118 118),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5211,(R Z7815 u118 118),(R u86 Z1053 86)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6080,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3125 63),(R Z6724 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z378,Z4469,Z7339,Z378⟩,⟨(R (R u26 Z1313 26) u30 30),Z5461,(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6219,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6844 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4728,(R Z7528 u88 88),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5739 u107 107) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6399 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,(R (R Z6957 u88 88) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4886 u106 106),(R Z7665 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5968 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2872,Z6588,Z2872,Z2872⟩,⟨Z3762,Z7067,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4176 u112 112),Z7223,(R u65 Z226 65)⟩,⟨Z1171,Z5253,Z7841,Z1171⟩,⟨(R Z2162 u44 44),(R Z6114 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3194,(R Z6747 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),(R Z4527 u106 106),Z7387,(R u65 Z440 65)⟩,⟨Z1382,Z5507,Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6248,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z6881 u68 68) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z711 94),Z4776,(R Z7553 u88 88),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6443 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3617,Z6981,Z3617,Z3617⟩⟩,⟨⟨Z950,Z4902,Z7733,Z950⟩,⟨(R u38 Z1945 38),(R Z5998 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3828,Z7104,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7110,(R u1 Z9 1)⟩,⟨Z965,Z5062,(R Z7739 u118 118),Z965⟩,⟨Z2001,(R Z6007 u68 68),Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z6628,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4204,Z7230,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z5261 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),Z6132,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3203 u30 30),(R Z6754 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4536,Z7396,(R u65 Z450 65)⟩,⟨Z1393,(R Z5601 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z716 94),Z4783,(R Z7563 u88 88),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5828 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6455,Z2686,Z2686⟩,⟨Z3633,Z6998,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7145,Z35⟩,⟨Z982,Z5116,Z7758,Z982⟩,⟨(R u38 Z2033 38),Z6034,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u26 Z2980 26),(R Z6668 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z300,Z4326,(R Z7270 u118 118),Z300⟩,⟨Z1235,(R (R Z5299 u107 107) u112 112),Z1235,Z1235⟩,⟨Z2345,(R Z6162 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R (R Z6791 u68 68) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4634 u112 112),(R Z7451 u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5651,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2541,Z6336,Z2541,Z2541⟩,⟨Z3458,Z6914,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),Z4835,Z7604,(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R (R Z5852 u106 106) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2761 38),Z6534,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3684,(R Z7020 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R Z7170 u118 118),(R u65 Z71 65)⟩,⟨(R Z1018 u88 88),(R Z5177 u106 106),(R Z7796 u118 118),(R Z1018 u88 88)⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨Z3073,(R Z6710 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z353,Z4366,(R Z7313 u88 88),Z353⟩,⟨(R u26 Z1291 26),Z5442,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2362 38),Z6198,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3262 127),(R Z6819 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4696 u112 112),(R Z7505 u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),(R Z5725 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2577 113),(R Z6374 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z6944 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z786 79),(R Z4857 u124 124),Z7648,(R u79 Z786 79)⟩,⟨Z1891,Z5915,Z1891,Z1891⟩,⟨(R u127 Z2840 127),(R Z6563 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,Z7044,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4048,(R Z7207 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5220 u124 124),Z7822,(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2142,Z6091,Z2142,Z2142⟩,⟨(R u63 Z3138 63),(R Z6730 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4488 u106 106),Z7356,(R Z401 u68 68)⟩,⟨Z1362,(R (R Z5488 u106 106) u107 107),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6228 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z6861 u68 68) u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R Z694 u30 30),Z4756,(R (R Z7537 u88 88) u118 118),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5745 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3578,Z6968,Z3578,Z3578⟩⟩,⟨⟨(R u86 Z903 86),(R Z4891 u107 107),Z7672,(R u86 Z903 86)⟩,⟨(R u38 Z1934 38),(R Z5978 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2883,(R Z6596 u118 118),Z2883,Z2883⟩,⟨Z3773,(R Z7087 u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7115,(R u65 Z20 65)⟩,⟨Z970,(R Z5069 u112 112),Z7744,Z970⟩,⟨Z2007,(R Z6016 u68 68),Z2007,Z2007⟩,⟨(R u113 Z2952 113),Z6640,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4226 u106 106),Z7237,(R u38 Z251 38)⟩,⟨Z1189,(R Z5266 u124 124),Z1189,Z1189⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨Z3215,(R (R Z6762 u68 68) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u26 Z465 26),(R Z4540 u112 112),(R Z7404 u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1398 26),Z5605,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2528 113),Z6280,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z6894,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4805,Z7568,(R u15 Z727 15)⟩,⟨(R u38 Z1729 38),(R Z5835 u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2700,Z6462,Z2700,Z2700⟩,⟨Z3641,Z7003,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7151,(R u1 Z39 1)⟩,⟨Z986,(R Z5134 u112 112),(R Z7766 u118 118),Z986⟩,⟨Z2040,Z6040,Z2040,Z2040⟩,⟨(R (R Z3012 u106 106) u124 124),Z6690,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4348 u107 107),(R Z7276 u118 118),(R u15 Z309 15)⟩,⟨Z1248,(R Z5307 u112 112),Z1248,Z1248⟩,⟨(R u38 Z2350 38),Z6168,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4644 u124 124),Z7485,(R u79 Z550 79)⟩,⟨Z1467,(R Z5657 u107 107),Z1467,Z1467⟩,⟨(R u49 Z2545 49),(R Z6344 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z6919,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R Z4842 u106 106),Z7615,(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5859 u107 107) u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2806,Z6539,Z2806,Z2806⟩,⟨Z3691,Z7026,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4024 u106 106),Z7176,(R u1 Z90 1)⟩,⟨Z1023,(R Z5187 u112 112),Z7802,Z1023⟩,⟨Z2104,Z6068,Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R Z6714 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z366,Z4426,(R Z7319 u88 88),Z366⟩,⟨(R u26 Z1298 26),Z5451,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2366 38),Z6204,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3266 63),(R Z6825 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4710 u112 112),(R (R Z7510 u88 88) u118 118),(R u79 Z646 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5731,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2596 49),(R Z6387 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z6949 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z792 79),Z4878,Z7652,(R u79 Z792 79)⟩,⟨(R Z1920 u102 102),(R Z5956 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7049,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4140,(R Z7212 u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z1130,(R Z5240 u106 106),(R Z7830 u118 118),Z1130⟩,⟨Z2146,(R Z6096 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z6735 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4500 u112 112),(R Z7368 u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨Z1367,(R Z5493 u106 106),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6234,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z6867 u68 68) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z702,Z4765,(R Z7542 u88 88),Z702⟩,⟨(R Z1629 u30 30),(R Z5749 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2656,Z6426,Z2656,Z2656⟩,⟨Z3593,Z6973,Z3593,Z3593⟩⟩,⟨⟨Z922,Z4895,Z7677,Z922⟩,⟨(R u38 Z1938 38),(R Z5984 u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2906 u118 118),Z6603,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3799,(R Z7092 u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,Z7130,(R u65 Z24 65)⟩,⟨Z974,Z5090,Z7748,Z974⟩,⟨Z2019,(R (R Z6023 u68 68) u118 118),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6647 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,(R Z4240 u112 112),Z7253,Z275⟩,⟨Z1199,Z5289,Z1199,Z1199⟩,⟨Z2329,Z6144,Z2329,Z2329⟩,⟨(R Z3224 u118 118),(R Z6769 u68 68),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z477,(R Z4548 u124 124),Z7424,Z477⟩,⟨(R u26 Z1407 26),(R Z5635 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z6899 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),Z4810,(R Z7576 u118 118),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5839 u106 106) u107 107) u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7009,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R Z7156 u118 118),(R u1 Z43 1)⟩,⟨Z990,(R Z5142 u107 107),Z7778,Z990⟩,⟨Z2050,(R Z6048 u88 88),Z2050,Z2050⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z6696 u118 118),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4354 u112 112),(R Z7288 u118 118),(R u79 Z334 79)⟩,⟨Z1277,Z5311,Z1277,Z1277⟩,⟨Z2354,(R Z6178 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4664 u106 106),(R Z7494 u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1471 u30 30),(R Z5661 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6354 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z6925,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),(R Z4847 u124 124),Z7629,(R u79 Z757 79)⟩,⟨(R u100 Z1856 100),Z5867,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R Z7034 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u112 112),Z7185,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5191,Z7812,(R Z1048 u22 22)⟩,⟨Z2109,Z6075,Z2109,Z2109⟩,⟨(R Z3096 u44 44),(R Z6719 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z372,(R Z4456 u112 112),Z7334,Z372⟩,⟨(R u26 Z1308 26),(R Z5457 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2384,Z6210,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6840 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4718 u112 112),(R Z7524 u88 88),(R u79 Z657 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5735 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3546,(R Z6953 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4882,Z7659,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1926 38),(R Z5963 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2859,Z6579,Z2859,Z2859⟩,⟨Z3759,(R Z7054 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4164 u106 106),Z7217,(R u1 Z213 1)⟩,⟨Z1155,(R Z5245 u124 124),(R Z7838 u118 118),Z1155⟩,⟨Z2156,Z6102,Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z6742 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4522,Z7380,(R u1 Z426 1)⟩,⟨Z1375,(R (R Z5504 u112 112) u124 124),Z1375,Z1375⟩,⟨(R Z2477 u44 44),Z6242,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R Z6878 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z706,Z4771,(R Z7549 u88 88),Z706⟩,⟨(R u94 Z1645 94),(R (R Z5817 u106 106) u107 107),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2670 u36 36),Z6436,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩,⟨⟨Z941,(R (R Z4899 u112 112) u124 124),(R Z7685 u118 118),Z941⟩,⟨(R u38 Z1942 38),(R Z5994 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2910 u88 88),Z6616,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3813,Z7097,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7135 u118 118),(R u65 Z29 65)⟩,⟨Z978,(R Z5098 u112 112),Z7753,Z978⟩,⟨Z2028,(R Z6028 u68 68),Z2028,Z2028⟩,⟨(R u26 Z2969 26),Z6658,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u86 Z285 86),Z4252,Z7264,(R u86 Z285 86)⟩,⟨(R Z1203 u22 22),(R (R Z5294 u106 106) u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2341,Z6155,Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z6776 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4624 u106 106),Z7431,(R u76 Z486 76)⟩,⟨Z1425,(R Z5647 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2536 113),Z6302,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z4827,Z7594,(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5848 u106 106) u112 112) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6487 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7015,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,Z7162,(R u65 Z67 65)⟩,⟨Z1000,(R Z5146 u124 124),Z7786,Z1000⟩,⟨Z2066,Z6054,Z2066,Z2066⟩,⟨(R u63 Z3037 63),(R Z6703 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4361 u124 124),(R Z7292 u118 118),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z5437 u107 107),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2358,Z6186,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6812 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4680 u107 107) u112 112),(R Z7500 u88 88),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u94 Z1482 94),(R Z5702 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2570 113),(R Z6364 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,Z6934,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z766 15),(R Z4853 u107 107),Z7643,(R u15 Z766 15)⟩,⟨Z1871,(R (R Z5871 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6558,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3713,(R Z7039 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R Z7202 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5214,Z7816,(R u86 Z1057 86)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6086,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3126 63),(R Z6725 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z379,Z4470,Z7340,Z379⟩,⟨Z1341,(R Z5462 u124 124),Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u112 112),Z6220,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R Z6845 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4732 u124 124),(R (R Z7529 u88 88) u118 118),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5740 u107 107),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6402,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,(R Z6958 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4887 u106 106) u124 124),Z7667,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5970 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2875,Z6590,Z2875,Z2875⟩,⟨Z3763,(R Z7068 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4180,Z7224,(R u65 Z227 65)⟩,⟨Z1174,(R Z5254 u112 112),(R Z7849 u118 118),Z1174⟩,⟨Z2203,(R Z6115 u88 88),Z2203,Z2203⟩,⟨Z3198,(R Z6748 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z441 65),(R Z4528 u106 106),Z7392,(R u65 Z441 65)⟩,⟨Z1388,(R Z5508 u124 124),Z1388,Z1388⟩,⟨(R u49 Z2510 49),Z6254,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z6882 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z712,(R Z4777 u106 106),(R (R Z7555 u88 88) u118 118),Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5821 u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),(R Z6444 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3618,Z6993,Z3618,Z3618⟩⟩,⟨⟨Z951,(R Z4903 u124 124),Z7734,Z951⟩,⟨(R u38 Z1948 38),(R Z6000 u68 68),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2921 49),(R Z6622 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,(R Z7105 u118 118),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35938 ok35938)
