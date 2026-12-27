import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s25380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668451377198) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 8264961095818015064110) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003407790235) (lf 120959433171012) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 1044932977064558640) (lf 8658034801) (lf 8658034801))) (node (node (lf 79174032212100) (lf 79173158895632) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 1080980466318344264) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 1098999268914397258) (lf 3244337) (lf 3244337))) (node (node (lf 46731190542357) (lf 1080956277062172696) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 81370235961356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 134148203610124) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 1826971) (lf 1116992771199516700) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 134153237332004) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 111055640805412) (lf 16577880279) (lf 16577880279)) (lf 89619862355984))) (node (node (node (lf 7158066364012550996100) (lf 117658683621434) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237576) (lf 9150512897748741242926) (lf 127555698237576) (lf 127555698237576)) (node (lf 778327) (lf 120959836610634) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1098987168514752560) (lf 3293443) (lf 3293443))) (node (node (lf 1140973579) (lf 783705503892357136) (lf 1140973579) (lf 1140973579)) (node (lf 3825655849) (lf 8265105228598277226574) (lf 3825655849) (lf 3825655849)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 14429642887) (lf 1116992771199516696) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 111063492804620) (lf 1663051) (lf 1663051)) (node (lf 1657395039200722992) (lf 1044943972181000204) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3441009)) (node (node (lf 15100813457) (lf 7895990182247599030312) (lf 15100813457) (lf 15100813457)) (node (lf 14832804051) (lf 107764957872170) (lf 14832804051) (lf 14832804051)) (node (lf 16712114409) (lf 1044942872669356068) (lf 16712114409) (lf 16712114409)) (lf 131954482479128))) (node (node (node (lf 1105927) (lf 13087244360) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1116992771199549494) (lf 3288719401) (lf 3288719401)) (node (lf 876645) (lf 134155385667700) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 7748515317645549535288) (lf 3375385) (lf 3375385))) (node (node (lf 1187857) (lf 954842291477479440) (lf 1187857) (lf 1187857)) (node (lf 1414197357163397146) (lf 9150593986731289870426) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 108807751488355205487591464) (lf 990900778800037896) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424585)) (node (node (lf 3959644171) (lf 1008922871206674456) (lf 3959644171) (lf 3959644171)) (node (lf 22280749124) (lf 860288693830090772) (lf 22280749124) (lf 22280749124)) (node (lf 16846332147) (lf 882786895388868628) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 88859811120685952419553314) (lf 1116985074618155048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1761367) (lf 108858027065392) (lf 1761367) (lf 1761367)) (node (lf 1711438235534573684) (lf 1098969576328527910) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 123158389325852))) (node (node (node (lf 13355901063) (lf 1080987068958376032) (lf 13355901063) (lf 13355901063)) (node (lf 133602945163411) (lf 9150666024534118629430) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925283) (lf 7231790284410349322248) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8560181070686570725444) (lf 3195173) (lf 3195173))) (node (node (lf 3422724115) (lf 92361661317144) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 105012487651336) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 3221520396) (lf 7181262891) (lf 7181262891)) (lf 3539279)) (node (node (lf 778273) (lf 954855485616750620) (lf 778273) (lf 778273)) (node (lf 15101190289) (lf 6375735332) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781798484) (lf 9002893894868871446548) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13086818339)) (node (node (lf 8486322024707295297670) (lf 9150539916047970631720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15034138836) (lf 882806688410271800) (lf 15034138836) (lf 15034138836)) (node (lf 2105591) (lf 9003056034351061729318) (lf 2105591) (lf 2105591)) (lf 1080971124227833896)))) (node (node (node (node (lf 1106053) (lf 107214598111286) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 95662343929902) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224371956933029609626) (lf 1044957722250641476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 945857082320945200) (lf 1056881) (lf 1056881))) (node (node (lf 92368641532036) (lf 79169669267472) (lf 92368641532036) (lf 92368641532036)) (node (lf 101717107957927) (lf 1080981565829988424) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 74770012258312) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 14295408773) (lf 95661404307480) (lf 14295408773) (lf 14295408773)) (node (lf 127007486173319) (lf 91265840758796) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 882806686598234124) (lf 16040943823) (lf 16040943823)) (lf 3514795)) (node (node (lf 1826959) (lf 8322088988) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 860288695038050342) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 111055640854564) (lf 16577650871) (lf 16577650871)) (lf 95668450738200))) (node (node (node (lf 2483101701) (lf 10939760698) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9150539919346505515054) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1044957722653294666) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 120960372588592) (lf 3260681) (lf 3260681))) (node (node (lf 3154239499) (lf 8264925050528321617936) (lf 3154239499) (lf 3154239499)) (node (lf 3825541145) (lf 8855401042256591503444) (lf 3825541145) (lf 3825541145)) (node (lf 57731273269289) (lf 7231952413996934955016) (lf 57731273269289) (lf 57731273269289)) (lf 3522881)) (node (node (lf 31337759301641) (lf 131948912001048) (lf 31337759301641) (lf 31337759301641)) (node (lf 7181393995) (lf 14765514764) (lf 7181393995) (lf 7181393995)) (node (lf 1974511) (lf 127558113624076) (lf 1974511) (lf 1974511)) (lf 3539313)) (node (node (lf 352291) (lf 783718702461075496) (lf 352291) (lf 352291)) (node (lf 121510330785989) (lf 111057050353706) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018041) (lf 120959835652132) (lf 17249018041) (lf 17249018041)) (lf 92369915805724))) (node (node (node (lf 2617368583) (lf 1080977173353726030) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688721) (lf 1080963973643829302) (lf 62125695688721) (lf 62125695688721)) (node (lf 942187) (lf 74769206706184) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7748524324844804292664) (lf 3375389) (lf 3375389))) (node (node (lf 26939175837705) (lf 79173159288848) (lf 26939175837705) (lf 26939175837705)) (node (lf 175925618933792) (lf 1117015861212676192) (lf 175925618933792) (lf 175925618933792)) (node (lf 136904835915945) (lf 9002956938666584981512) (lf 136904835915945) (lf 136904835915945)) (lf 3244363)) (node (node (lf 14698111115) (lf 1008923970718318616) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339946054) (lf 909832138022010900) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 1044916484390125588) (lf 16577880243) (lf 16577880243)) (lf 3441021)) (node (node (lf 96218610196615) (lf 963862685005971496) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430134471) (lf 14765514800) (lf 14430134471) (lf 14430134471)) (node (lf 208915800236148) (lf 8560118003799113007142) (lf 208915800236148) (lf 208915800236148)) (lf 783718705078321192))) (node (node (node (lf 22541666164743) (lf 131954482577520) (lf 22541666164743) (lf 22541666164743)) (node (lf 16443187379) (lf 131948912115770) (lf 16443187379) (lf 16443187379)) (node (lf 1876069) (lf 8559955857719852957704) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 990907379896434756) (lf 3326245) (lf 3326245))) (node (node (lf 10403094675) (lf 116553869918232) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 891817738707189768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 14764245004) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 188431) (lf 1116985074618007580) (lf 188431) (lf 188431)) (node (lf 15034073232) (lf 107764957872164) (lf 15034073232) (lf 15034073232)) (node (lf 16712114405) (lf 8560199058696801173524) (lf 16712114405) (lf 16712114405)) (lf 756694357259911184)) (node (node (lf 22542605918217) (lf 963862687556223016) (lf 22542605918217) (lf 22542605918217)) (node (lf 16644833492) (lf 945860937456959544) (lf 16644833492) (lf 16644833492)) (node (lf 2056431) (lf 120958627545130) (lf 2056431) (lf 2056431)) (lf 878301994572759086)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 95665833590830) (lf 128105521160359) (lf 128105521160359)) (node (lf 123160135155924) (lf 945864786217418822) (lf 123160135155924) (lf 123160135155924)) (node (lf 17248952545) (lf 891820483057057840) (lf 17248952545) (lf 17248952545))) (node (node (lf 5033517067) (lf 756683906128085008) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 1117015860944044104) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257863) (lf 1044909887320309768) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 1677910023) (lf 1080959575597105176) (lf 1677910023) (lf 1677910023)) (node (lf 1035945575395639430) (lf 6375735308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 120958627545100) (lf 16040714415) (lf 16040714415)) (lf 3342691)) (node (node (lf 270365) (lf 1080987063388209180) (lf 270365) (lf 270365)) (node (lf 8929206032956583854226) (lf 945860936248999974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 882806686598234148) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086703640))) (node (node (node (lf 4630618117) (lf 117660831105096) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 8855446057362144362542) (lf 25841409253391) (lf 25841409253391)) (node (lf 1585337444088922144) (lf 1044950575089516626) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293453) (lf 1099005860212703280) (lf 3293453) (lf 3293453))) (node (node (lf 11745239183) (lf 819734300911386640) (lf 11745239183) (lf 11745239183)) (node (lf 16711622839) (lf 9150666041026793046100) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642313) (lf 990893082218528776) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 10330428900450345598996) (lf 117653516124184) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 120410416439435) (lf 127550328922124) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 882786895388770324) (lf 1990771) (lf 1990771)) (lf 3342709)) (node (node (lf 1315073083908046852) (lf 7896026211044618059816) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14832803989) (lf 127556167467050) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 134155183489060) (lf 8389615707) (lf 8389615707)) (lf 107214597963804))) (node (node (node (lf 4765048839) (lf 1008922877850550356) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795094032) (lf 8265096208204882935862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1990885) (lf 882780298318807048) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 990902981044551736) (lf 3490077) (lf 3490077))) (node (node (lf 10035244966473436872716) (lf 8855391997673941401616) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1597507) (lf 105015709261880) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 81366276538380) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457357)) (node (node (lf 10477894764999764770828) (lf 1117015860944044056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13893198023) (lf 120956211945492) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 7453313349478921994260) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 127004935774343) (lf 1116985074618269736) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430036119) (lf 127550328922160) (lf 14430036119) (lf 14430036119)) (node (lf 1056863) (lf 9002893904764476096550) (lf 1056863) (lf 1056863)) (lf 107213658472488))) (node (node (node (lf 40134926016521) (lf 783705503086870544) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515669) (lf 1080980466318344250) (lf 1515669) (lf 1515669)) (node (lf 7852564549) (lf 828737101985251336) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9003056050843736145988) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 783718697226534936) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276495052932) (lf 945830694914506760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108044516) (lf 108856349114380) (lf 16108044516) (lf 16108044516)) (lf 3424599)) (node (node (lf 1319067) (lf 954858784151683100) (lf 1319067) (lf 1319067)) (node (lf 16107962512) (lf 111063492804644) (lf 16107962512) (lf 16107962512)) (node (lf 2023543) (lf 1098999265290518548) (lf 2023543) (lf 2023543)) (lf 89619861815312)) (node (node (lf 57727649128487) (lf 9150593959243499175976) (lf 57727649128487) (lf 57727649128487)) (node (lf 138003542139091) (lf 1044936275599810616) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 1044942872669356074) (lf 1958111) (lf 1958111)) (lf 927848737299611694)))) (node (node (node (node (lf 1597575) (lf 100066497888310) (lf 1597575) (lf 1597575)) (node (lf 127555698237606) (lf 1080959575597318190) (lf 127555698237606) (lf 127555698237606)) (node (lf 15034196180) (lf 1044943978019749958) (lf 15034196180) (lf 15034196180)) (node (lf 3195139) (lf 1098986069003108400) (lf 3195139) (lf 3195139))) (node (node (lf 1946263563) (lf 8855193839290336739344) (lf 1946263563) (lf 1946263563)) (node (lf 9076653869361651925142) (lf 136347764326472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781959) (lf 909801896485978120) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 5838921751) (lf 100060390408216) (lf 5838921751) (lf 5838921751)) (node (lf 57729259970569) (lf 107764957872140) (lf 57729259970569) (lf 57729259970569)) (node (lf 70926084153393) (lf 909834881834975244) (lf 70926084153393) (lf 70926084153393)) (lf 3309929)) (node (node (lf 6509830169) (lf 783718698031890472) (lf 6509830169) (lf 6509830169)) (node (lf 46734814781461) (lf 1044940128051331110) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 1044936275599491108) (lf 16712130793) (lf 16712130793)) (lf 117658683621400))) (node (node (node (lf 10000343173) (lf 131948912115779) (lf 10000343173) (lf 10000343173)) (node (lf 104465350049934) (lf 1080959576402952238) (lf 104465350049934) (lf 104465350049934)) (node (lf 17248821469) (lf 127558114336872) (lf 17248821469) (lf 17248821469)) (node (lf 3522833) (lf 990907378688475186) (lf 3522833) (lf 3522833))) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 8855446079352376918102) (lf 32439015923739) (lf 32439015923739)) (node (lf 108807751488355205487820872) (lf 7748515291257270468616) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260743)) (node (node (lf 1269787) (lf 8322088984) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 105013292859412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 9002758786880050085908) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 819747499480105000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134705007206597) (lf 101161445556272) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 828753594659766310) (lf 16846315739) (lf 16846315739)) (lf 13086818332))) (node (node (node (lf 13355786375) (lf 1008923977362178134) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 8265105215404137693238) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 1044909887320064008) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1098999267706437688) (lf 3440927) (lf 3440927))) (node (node (lf 10805715081) (lf 8855401004873196158992) (lf 10805715081) (lf 10805715081)) (node (lf 680003) (lf 860268901815189512) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 909808493555515404) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408207)) (node (node (lf 1279039888305586188) (lf 136347764326424) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13893165199) (lf 105014500835364) (lf 13893165199) (lf 13893165199)) (node (lf 66528306045013) (lf 9002839851673342902292) (lf 66528306045013) (lf 66528306045013)) (lf 3539327)) (node (node (lf 6715398561535624495238) (lf 8855364989270316662824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16711868629) (lf 945860937054306354) (lf 16711868629) (lf 16711868629)) (node (lf 974959) (lf 9002920926362240368678) (lf 974959) (lf 974959)) (lf 963877533915988008))) (node (node (node (lf 79791760605869319544422404) (lf 954842291477086224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134152768077972) (lf 1117024657037197370) (lf 134152768077972) (lf 134152768077972)) (node (lf 16443580645) (lf 945830694041714696) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 1044956073117417542) (lf 3326251) (lf 3326251))) (node (node (lf 7748434236364146507923) (lf 927833887449874456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47833655336967) (lf 1044940126038065160) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584210991) (lf 107756703318028) (lf 7584210991) (lf 7584210991)) (lf 3391835)) (node (node (lf 1826977) (lf 95665833492508) (lf 1826977) (lf 1826977)) (node (lf 102158438020456222141603906) (lf 14764728356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 882796790993436708) (lf 16712130803) (lf 16712130803)) (lf 963877532305375248)) (node (node (lf 31339370061861) (lf 1116985074887098408) (lf 31339370061861) (lf 31339370061861)) (node (lf 138003542139035) (lf 909834883244310596) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067577) (lf 1044946171204288554) (lf 8658067577) (lf 8658067577)) (lf 1008913530592428078))))) (node (node (node (node (node (lf 548869) (lf 107214061666350) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 8855256906177794457646) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675210) (lf 122610312052804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 882806686598234160) (lf 8658034785) (lf 8658034785))) (node (node (lf 756683911430455428) (lf 756683904920027152) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 65424633258023) (lf 1117009263874179144) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 1044956073922723922) (lf 3162419) (lf 3162419))) (node (node (lf 10182981044251920580612) (lf 1116985074618007576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217821735768159698950) (lf 12818087948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 828760191729549324) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 1237135) (lf 116553870278684) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 134148203995172) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 97859890708516) (lf 16577880247) (lf 16577880247)) (lf 107212048400400))) (node (node (node (lf 1089541) (lf 117660831105082) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 7896161322331974303790) (lf 32438747488267) (lf 32438747488267)) (node (lf 778319) (lf 120959835824202) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 120959835652144) (lf 3350935) (lf 3350935))) (node (node (lf 1140973575) (lf 783705504831881232) (lf 1140973575) (lf 1140973575)) (node (lf 3825655833) (lf 8265123242996786741326) (lf 3825655833) (lf 3825655833)) (node (lf 62129454243913) (lf 7748434226463977652232) (lf 62129454243913) (lf 62129454243913)) (lf 3440961)) (node (node (lf 14429905047) (lf 100063880069144) (lf 14429905047) (lf 14429905047)) (node (lf 6107553867) (lf 111057050353676) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323209264) (lf 120959835652108) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3457393)) (node (node (lf 15033704592) (lf 8264925063722461151272) (lf 15033704592) (lf 15033704592)) (node (lf 14295916741) (lf 107758515421226) (lf 14295916741) (lf 14295916741)) (node (lf 16712114361) (lf 1098986069003108388) (lf 16712114361) (lf 16712114361)) (lf 136352529055768))) (node (node (node (lf 1006706695) (lf 954876383787122766) (lf 1006706695) (lf 1006706695)) (node (lf 26941189333009) (lf 954863182198407222) (lf 26941189333009) (lf 26941189333009)) (node (lf 942181) (lf 1099005865245966440) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 990899682509619256) (lf 3424537) (lf 3424537))) (node (node (lf 9346855575561) (lf 1008885487811231760) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 9150666044325327929434) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205353373736) (lf 9002902895471056437256) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457353)) (node (node (lf 6107127819) (lf 1080980466318344216) (lf 6107127819) (lf 6107127819)) (node (lf 22280749068) (lf 882810540257738772) (lf 22280749068) (lf 22280749068)) (node (lf 16443662547) (lf 891794094777827348) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 92367298707496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12617996332616565440534) (lf 111063492804656) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1711438235534573684) (lf 990889785696862246) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 136352529055772))) (node (node (node (lf 13356032135) (lf 1117015863829921888) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 1080963974449463350) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990851) (lf 7305577260705321746440) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 9002902928456405270596) (lf 3227941) (lf 3227941))) (node (node (lf 5570207763) (lf 95660598853656) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 860285394489851912) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 101158828146700) (lf 1958123) (lf 1958123)) (lf 3162451)) (node (node (lf 221207) (lf 963862685005709340) (lf 221207) (lf 221207)) (node (lf 16174932113) (lf 105015306240036) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250566740) (lf 990900779605344276) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107212047581200)) (node (node (lf 1384489) (lf 954855488301465640) (lf 1384489) (lf 1384489)) (node (lf 136354475983060) (lf 891817741928415288) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105583) (lf 127550328537130) (lf 2105583) (lf 2105583)) (lf 92369916493864)))) (node (node (node (node (lf 1138821) (lf 927848737836482614) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 954858784151781422) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956382669815962) (lf 1098986074036666436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056865) (lf 120958627545136) (lf 1056865) (lf 1056865))) (node (node (lf 2885787659) (lf 1080943082922541072) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 117656066375752) (lf 101717107859607) (lf 101717107859607)) (node (lf 6912794663) (lf 882780298319052808) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 116558232961156) (lf 95662343831576) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575865442498) (lf 12818137100) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 891813885987192844) (lf 16040943791) (lf 16040943791)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 1080977167783411740) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056162730178) (lf 882810541465698342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 14764343332) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107214061027352))) (node (node (node (lf 4630585349) (lf 13087244346) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 954858786836348974) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827023) (lf 1098989367538212938) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 1098993765584617520) (lf 3293449) (lf 3293449))) (node (node (lf 5301985295) (lf 8855220860888101011472) (lf 5301985295) (lf 5301985295)) (node (lf 8120639529) (lf 8265123246295321624660) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642341) (lf 7305739390291907379208) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 31337759285257) (lf 136347495383064) (lf 31337759285257) (lf 31337759285257)) (node (lf 58829979607051) (lf 14764728332) (lf 58829979607051) (lf 58829979607051)) (node (lf 17248952553) (lf 134155183489036) (lf 17248952553) (lf 17248952553)) (lf 3178869)) (node (node (lf 417827) (lf 819747495050919976) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 115455096930346) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712016057) (lf 1044946171204288548) (lf 16712016057) (lf 16712016057)) (lf 107213658325020))) (node (node (node (lf 4764852231) (lf 113262784905294) (lf 4764852231) (lf 4764852231)) (node (lf 3288670225) (lf 1116992771199664182) (lf 3288670225) (lf 3288670225)) (node (lf 106994141370981130044981282) (lf 74769609359368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 990900782021263416) (lf 3391773) (lf 3391773))) (node (node (lf 26940249612297) (lf 9150512881256066826256) (lf 26940249612297) (lf 26940249612297)) (node (lf 175930450837536) (lf 1117024657305698416) (lf 175930450837536) (lf 175930450837536)) (node (lf 136905372803301) (lf 1044956068956667912) (lf 136905372803301) (lf 136905372803301)) (lf 3342667)) (node (node (lf 119857170497674) (lf 1008926169741606936) (lf 119857170497674) (lf 119857170497674)) (node (lf 12322920488879339945998) (lf 909808494965243924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1098959680723877908) (lf 16846315731) (lf 16846315731)) (lf 3473789)) (node (node (lf 127005338443943) (lf 981877083783888936) (lf 127005338443943) (lf 127005338443943)) (node (lf 16577650899) (lf 14764728368) (lf 16577650899) (lf 16577650899)) (node (lf 1056891) (lf 7305793449980110340134) (lf 1056891) (lf 1056891)) (lf 878297596123529256))) (node (node (node (lf 22541666164741) (lf 136352529088632) (lf 22541666164741) (lf 22541666164741)) (node (lf 1466517) (lf 136347495497786) (lf 1466517) (lf 1466517)) (node (lf 7852597349) (lf 9002677715489687502856) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8560235113882099269700) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 123151744991256) (lf 12013707411) (lf 12013707411)) (node (lf 125358554259650) (lf 1004411577682149384) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 127550328438796) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 778263) (lf 92367298560028) (lf 778263) (lf 778263)) (node (lf 16107815056) (lf 107758515421220) (lf 16107815056) (lf 16107815056)) (node (lf 16712114389) (lf 9002920916466635718676) (lf 16712114389) (lf 16712114389)) (lf 878294295977984016)) (node (node (lf 57727112241189) (lf 8855419032465845207080) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794139) (lf 120959098355768) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 891820483057057834) (lf 2056383) (lf 2056383)) (lf 95668450836526)))) (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 954858784151896110) (lf 128104447402121) (lf 128104447402121)) (node (lf 123160135155924) (lf 120959568175174) (lf 123160135155924) (lf 123160135155924)) (node (lf 141303889133792) (lf 945863679390810160) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 13624270987) (lf 756683907067609104) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 123153624596552) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638257831) (lf 828737101985349640) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 3691192343) (lf 1116988373152940056) (lf 3691192343) (lf 3691192343)) (node (lf 57729259987013) (lf 105015306240012) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 1044936275599491084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857)) (node (node (lf 6509830173) (lf 123153624596508) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 120959098208294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 891813885987192868) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086818328))) (node (node (node (lf 2483200005) (lf 123156241842248) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 9150593962542034059310) (lf 61026049777679) (lf 61026049777679)) (node (lf 1585337444088922144) (lf 1044950569250971730) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375377) (lf 7231952437086679138354) (lf 3375377) (lf 3375377))) (node (node (lf 13892722831) (lf 819734301850910736) (lf 13892722831) (lf 13892722831)) (node (lf 136901614297257) (lf 1080980467123880020) (lf 136901614297257) (lf 136901614297257)) (node (lf 66528037642281) (lf 8560117987306438590472) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 10330428896601853558792) (lf 123151745351704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 129206509461643) (lf 127558314950668) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986913395) (lf 120956211462164) (lf 7986913395) (lf 7986913395)) (lf 3252619)) (node (node (lf 1315106069458231330) (lf 8264961092519480180776) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16443416773) (lf 134148203995178) (lf 16443416773) (lf 16443416773)) (node (lf 8389615675) (lf 1099005860212703268) (lf 8389615675) (lf 8389615675)) (lf 10939219996))) (node (node (node (lf 9597689991) (lf 1080980471888609364) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 8855392018564662329398) (lf 1466419) (lf 1466419)) (node (lf 1876163) (lf 891787497707765768) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 990907379091128376) (lf 3522845) (lf 3522845))) (node (node (lf 10035244966473436872712) (lf 9150539902853831098384) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 565315) (lf 127556167467103) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 81367081844748) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490125)) (node (node (lf 1279039888305635348) (lf 123153624596504) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16040714443) (lf 122610311659540) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 7748461254658811691028) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 100617059360903) (lf 92367298822184) (lf 100617059360903) (lf 100617059360903)) (node (lf 16577650839) (lf 134153237332016) (lf 16577650839) (lf 16577650839)) (node (lf 1007735) (lf 8560181054193896308774) (lf 1007735) (lf 1007735)) (lf 107213658587176))) (node (node (node (lf 40134926082057) (lf 819734300642705424) (lf 40134926082057) (lf 40134926082057)) (node (lf 2007225) (lf 1117009263874179130) (lf 2007225) (lf 2007225)) (node (lf 7852564517) (lf 882780298319003656) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 990902981984075846) (lf 3424553) (lf 3424553))) (node (node (lf 12013756563) (lf 819747494782369816) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 120959097962504) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 14764294156) (lf 1957999) (lf 1957999)) (lf 3473751)) (node (node (lf 1319063) (lf 1008901980485435420) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 111057050353700) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 9003056024455457079316) (lf 8121147479) (lf 8121147479)) (lf 107212047974416)) (node (node (lf 31338833174537) (lf 1008898683830009896) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439131) (lf 1098983324787834936) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 1044943972181000234) (lf 1958079) (lf 1958079)) (lf 954870335063883822)))) (node (node (node (node (lf 1204363) (lf 107214598537270) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 1116988373153153070) (lf 127554691580040) (lf 127554691580040)) (node (lf 1826911) (lf 1098987173548294214) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 909835981346619440) (lf 3219847) (lf 3219847))) (node (node (lf 1946296333) (lf 9150341744470226436112) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651826838) (lf 7896161339924160348238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781927) (lf 120955406254088) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 12282159251) (lf 954863182198259736) (lf 12282159251) (lf 12282159251)) (node (lf 1477220814650114056) (lf 107758515421196) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1657395039200723048) (lf 120959432949772) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342697)) (node (node (lf 270353) (lf 783718698971414568) (lf 270353) (lf 270353)) (node (lf 64327135158293) (lf 1098983323579875366) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 1098979471933243428) (lf 136905775456441) (lf 136905775456441)) (lf 117660831105048))) (node (node (node (lf 13221568645) (lf 131954482479176) (lf 13221568645) (lf 13221568645)) (node (lf 130854635823270) (lf 1116988373421981742) (lf 130854635823270) (lf 130854635823270)) (node (lf 2105569) (lf 127558113624159) (lf 2105569) (lf 2105569)) (node (lf 3178773) (lf 1044956071775240242) (lf 3178773) (lf 3178773))) (node (node (lf 13892706439) (lf 819734305340571664) (lf 13892706439) (lf 13892706439)) (node (lf 67623924949035) (lf 9150593984532266614870) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 990899679288393736) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511)) (node (node (lf 3959660571) (lf 1008919572671741976) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 81370236092436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896947) (lf 909808493555695636) (lf 7986896947) (lf 7986896947)) (lf 3506553)) (node (node (lf 1368103) (lf 954855485616898088) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 107764957872176) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 882796790993518630) (lf 16846250203) (lf 16846250203)) (lf 113262784528412))) (node (node (node (lf 11208351879) (lf 1080981571400237142) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 8265123229802647207990) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 666607514057605128) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 87970662170760) (lf 9150666003643397701648) (lf 87970662170760) (lf 87970662170760)) (node (lf 1614019) (lf 105012487553032) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 120956211331084) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 270363) (lf 783718697226534940) (lf 270363) (lf 270363)) (node (lf 16040714383) (lf 12818137124) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681444) (lf 7305793440084505690132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13086515228)) (node (node (lf 8486322024707362447522) (lf 9150512894450206359592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16711950551) (lf 122610311905330) (lf 16711950551) (lf 16711950551)) (node (lf 909407) (lf 8560235097389424853030) (lf 909407) (lf 909407)) (lf 1008898686447255592))) (node (node (node (lf 92918464454791) (lf 1008885487810838544) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 954876376337989704) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 120955406155784) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 1098999268645961798) (lf 3359023) (lf 3359023))) (node (node (lf 1220629) (lf 954855485616750616) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 1098983321566609416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960495) (lf 108856349163532) (lf 7449960495) (lf 7449960495)) (lf 3490139)) (node (node (lf 1269911) (lf 100060390408220) (lf 1269911) (lf 1269911)) (node (lf 102157552558725185994768402) (lf 14967078948) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 909818389160312868) (lf 16712130791) (lf 16712130791)) (lf 1008913528579162128)) (node (node (lf 26940786647049) (lf 819750793585803310) (lf 26940786647049) (lf 26940786647049)) (node (lf 138003407855819) (lf 945863686705791044) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 1098989367538040874) (lf 8658067569) (lf 8658067569)) (lf 1080959579020197934))))) (node (node (node (node (node (lf 155655) (lf 100066497347638) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 9150404811357684154414) (lf 31339370061833) (lf 31339370061833)) (node (lf 8191345281055680184474) (lf 1044942878508122180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 891813885987192880) (lf 1056889) (lf 1056889))) (node (node (lf 92368171745412) (lf 783705503086903312) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437512781245968695318) (lf 116556554731592) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7449944167) (lf 990883186613731336) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 1098999269451268178) (lf 3195187) (lf 3195187))) (node (node (lf 10182981046450943836164) (lf 92367298560024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127008023109831) (lf 6375637004) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 909824986230177804) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 1564823) (lf 123151745351708) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 105014500917286) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 101158828245028) (lf 16577781975) (lf 16577781975)) (lf 13086457880))) (node (node (node (lf 872488965) (lf 123158389325882) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 8265096203806836424750) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 122610312101962) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 1044946171204288560) (lf 3482023) (lf 3482023))) (node (node (lf 3154255887) (lf 7822203192758487072784) (lf 3154255887) (lf 3154255887)) (node (lf 8120639543) (lf 9150666037728258162766) (lf 8120639543) (lf 8120639543)) (node (lf 66527500755017) (lf 990889783683596296) (lf 66527500755017) (lf 66527500755017)) (lf 3473729)) (node (node (lf 963870385950048390) (lf 116553870163992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7181295691) (lf 115461539381260) (lf 7181295691) (lf 7181295691)) (node (lf 1657395039200673840) (lf 1098989367538040844) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3482023)) (node (node (lf 303139) (lf 8855220874082240544808) (lf 303139) (lf 303139)) (node (lf 16443416787) (lf 108858027065386) (lf 16443416787) (lf 16443416787)) (node (lf 17249018089) (lf 120959567183908) (lf 17249018089) (lf 17249018089)) (lf 10939760664))) (node (node (node (lf 2617319431) (lf 963883583041880142) (lf 2617319431) (lf 2617319431)) (node (lf 3288719377) (lf 963870381587365942) (lf 3288719377) (lf 3288719377)) (node (lf 876647) (lf 1099005860212703327) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 8560172056890246201400) (lf 3473689) (lf 3473689))) (node (node (lf 26939175854093) (lf 1080943082922901520) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564847) (lf 9150666047623862812768) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 8560199052099731406856) (lf 136905372803303) (lf 136905372803303)) (lf 3490121)) (node (node (lf 6107389979) (lf 1117009263874179096) (lf 6107389979) (lf 6107389979)) (node (lf 22280699916) (lf 1004410478975811604) (lf 22280699916) (lf 22280699916)) (node (lf 16443662515) (lf 945837291111579668) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 927833887450136616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248672278) (lf 111057050353712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208915800236154) (lf 7231952430489609371686) (lf 208915800236154) (lf 208915800236154)) (lf 10939760668))) (node (node (node (lf 1122313) (lf 1117015865977405536) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 1116992771468492854) (lf 1515699) (lf 1515699)) (node (lf 1990819) (lf 7748299118475156291592) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 990902981849858116) (lf 3260709) (lf 3260709))) (node (node (lf 5570453523) (lf 100059182235672) (lf 5570453523) (lf 5570453523)) (node (lf 5704851525) (lf 860288693024784392) (lf 5704851525) (lf 5704851525)) (node (lf 2056427) (lf 107756703219724) (lf 2056427) (lf 2056427)) (lf 3227987)) (node (node (lf 221199) (lf 1008898681950502940) (lf 221199) (lf 221199)) (node (lf 16175079569) (lf 105015708942372) (lf 16175079569) (lf 16175079569)) (node (lf 16712114419) (lf 8560181044298291658772) (lf 16712114419) (lf 16712114419)) (lf 89619861569552)) (node (node (lf 26940786663461) (lf 8855401018067335692328) (lf 26940786663461) (lf 26940786663461)) (node (lf 16644751572) (lf 891813887665029176) (lf 16644751572) (lf 16644751572)) (node (lf 2105535) (lf 882806686598234154) (lf 2105535) (lf 2105535)) (lf 107213659013160)))) (node (node (node (node (lf 1204357) (lf 954870335600754742) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 1080959575597203502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 123709890978005) (lf 1098986069003329604) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018097) (lf 1044936275599491120) (lf 17249018097) (lf 17249018097))) (node (node (lf 5033271307) (lf 6420223621556246741008) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 1008926169741606984) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040927463) (lf 891787497708011528) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 1237015) (lf 954858784151683096) (lf 1237015) (lf 1237015)) (node (lf 963883583311200390) (lf 6375686156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 909828284765110284) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 2214830105) (lf 1080980466318344220) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 891817740720455718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 127550328537124) (lf 2039929) (lf 2039929)) (lf 107214597963800))) (node (node (node (lf 1409392645) (lf 113262784528456) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 8855401021365870575662) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843297) (lf 120960372695122) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 127558113624112) (lf 3326217) (lf 3326217))) (node (node (lf 9731956875) (lf 9150368766067990708240) (lf 9731956875) (lf 9731956875)) (node (lf 8120639513) (lf 8855446078252865290324) (lf 8120639513) (lf 8120639513)) (node (lf 62129454227529) (lf 7453313342881852227592) (lf 62129454227529) (lf 62129454227529)) (lf 3178821)) (node (node (lf 84626873552489231146975240) (lf 8321974296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99740291233317385788735498) (lf 14967078924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 81367081975828) (lf 1974505) (lf 1974505)) (lf 3277173)) (node (node (lf 1368227) (lf 819747495990444072) (lf 1368227) (lf 1368227)) (node (lf 14832804037) (lf 14764728362) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812360888) (lf 120960372588580) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 95668450738204))) (node (node (node (lf 2617434119) (lf 963886881576763476) (lf 2617434119) (lf 2617434119)) (node (lf 7583703081) (lf 100063880216630) (lf 7583703081) (lf 7583703081)) (node (lf 1892581) (lf 74770012012552) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 8560181064089500958776) (lf 3440925) (lf 3440925))) (node (node (lf 10035172900632860393480) (lf 7896161305839299887120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 175930450772000) (lf 12818571276) (lf 175930450772000) (lf 175930450772000)) (node (lf 136904835899561) (lf 1098999264485212168) (lf 136904835899561) (lf 136904835899561)) (lf 3391821)) (node (node (lf 15944730714125) (lf 1080983764853276696) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920488879339913230) (lf 1004413777510744084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 7231952420594004721684) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 100616656707719) (lf 1008898681950765096) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430134423) (lf 14967078960) (lf 14430134423) (lf 14430134423)) (node (lf 1056887) (lf 7453367402570055188518) (lf 1056887) (lf 1056887)) (lf 878301994170105896))) (node (node (node (lf 22541666230281) (lf 79166716444688) (lf 22541666230281) (lf 22541666230281)) (node (lf 2007219) (lf 8322089018) (lf 2007219) (lf 2007219)) (node (lf 7047258181) (lf 747672307484622856) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1044956072983199812) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 131948911755288) (lf 14161191059) (lf 14161191059)) (node (lf 116561454579844) (lf 909832137216704520) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974507) (lf 91262686642188) (lf 1974507) (lf 1974507)) (lf 3424597)) (node (node (lf 778255) (lf 819750793317302300) (lf 778255) (lf 778255)) (node (lf 131956429406352) (lf 108864469516324) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443547861) (lf 990907376675209236) (lf 16443547861) (lf 16443547861)) (lf 783715955024183312)) (node (node (lf 31339370061863) (lf 9150566937645734903848) (lf 31339370061863) (lf 31339370061863)) (node (lf 12765696389844702937114) (lf 120958627864632) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023663) (lf 909834881834975274) (lf 2023663) (lf 2023663)) (lf 107214061125678)))) (node (node (node (node (lf 1204359) (lf 1080971125167358006) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 963865983540854830) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034196186) (lf 120959567388742) (lf 15034196186) (lf 15034196186)) (node (lf 3162371) (lf 120959432949808) (lf 3162371) (lf 3162371))) (node (node (lf 13624369291) (lf 7822176171160722800656) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 1117024657037197384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911047) (lf 882780298319101960) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 5838675991) (lf 95665833492504) (lf 5838675991) (lf 5838675991)) (node (lf 40136939708425) (lf 105015708942348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 1098979471933243404) (lf 1974385) (lf 1974385)) (lf 3211625)) (node (node (lf 2214797329) (lf 1117024657037197340) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 120957419905062) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 945857082320945188) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 113262784528408))) (node (node (node (lf 4630683653) (lf 123158389325896) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842871013457934) (lf 1008901982364893230) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1585337444088922144) (lf 1098993770618060882) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3457297) (lf 7305793456577180106802) (lf 3457297) (lf 3457297))) (node (node (lf 11745222795) (lf 7822239221555506102288) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 1117009264142909524) (lf 16711622825) (lf 16711622825)) (node (lf 62129453998121) (lf 9002839845076273135624) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 10330428900450345598984) (lf 131948912115736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173398212802) (lf 134153237331980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 1098959680723779604) (lf 8255348851) (lf 8255348851)) (lf 3375481)) (node (node (lf 10773348921001831055364) (lf 8855256902879259574312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295802005) (lf 105015306240048) (lf 14295802005) (lf 14295802005)) (node (lf 8255332411) (lf 909818389160345638) (lf 8255332411) (lf 8255332411)) (lf 13086703644))) (node (node (node (lf 10134560903) (lf 1117009268907638868) (lf 10134560903) (lf 10134560903)) (node (lf 63225878437907) (lf 9150539923744552026166) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876131) (lf 909801896485683208) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 9002956965054864048184) (lf 3359007) (lf 3359007))) (node (node (lf 10035244966473436856328) (lf 954842294161932304) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 581699) (lf 105012487356424) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 828743699054886924) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539277)) (node (node (lf 1279039888305635340) (lf 1117024657037197336) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13893197967) (lf 1044940126843371540) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159701) (lf 990893083023835156) (lf 66528306159701) (lf 66528306159701)) (lf 3408255)) (node (node (lf 127005875364007) (lf 7822347321140702724136) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798001593970114710) (lf 134148203995184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 990902979836592166) (lf 1007727) (lf 1007727)) (lf 927848736896958504))) (node (node (node (lf 79790579942186610048679940) (lf 79168729710608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16443187349) (lf 1080983764853276730) (lf 16443187349) (lf 16443187349)) (node (lf 6778560549) (lf 891787497707962376) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 8560199086184591867974) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 92362869375000) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 120955406639112) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211051) (lf 127550328487948) (lf 7584211051) (lf 7584211051)) (lf 3490135)) (node (node (lf 1319055) (lf 1080959575597105180) (lf 1319055) (lf 1319055)) (node (lf 63227757764691) (lf 115461539381284) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 91262686642212) (lf 8121147447) (lf 8121147447)) (lf 927848735286345744)) (node (node (lf 57728185999399) (lf 9150666016837537234984) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139083) (lf 891820491177246788) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 1098987168514752554) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 963877534318641198)))) (node (node (node (node (lf 1335435) (lf 13086818362) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 95665833705518) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 794719) (lf 1098987168514957382) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 120959567183920) (lf 3260675) (lf 3260675))) (node (node (lf 9887580933094851559428) (lf 756683910557270032) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 8265096221399022469198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 1044909887320358920) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 14429642899) (lf 1008906378532012056) (lf 14429642899) (lf 14429642899)) (node (lf 1477237857281687560) (lf 108864469516300) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13577380161132323209264) (lf 1044942872669356044) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3285391)) (node (node (lf 6509830161) (lf 7600842277067709333544) (lf 6509830161) (lf 6509830161)) (node (lf 64327135043605) (lf 1098969576328912934) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130745) (lf 891820483057057828) (lf 16712130745) (lf 16712130745)) (lf 123156241842200))) (node (node (node (lf 13221666949) (lf 136352529055816) (lf 13221666949) (lf 13221666949)) (node (lf 130854635823246) (lf 954863182198292534) (lf 130854635823246) (lf 130854635823246)) (node (lf 1843361) (lf 134155184103540) (lf 1843361) (lf 1843361)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077))) (node (node (lf 13892968591) (lf 79169669513232) (lf 13892968591) (lf 13892968591)) (node (lf 1414162721943142426) (lf 9150666042126304673878) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108807456308923179341512744) (lf 9002893888271801679880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663)) (node (node (lf 6107144219) (lf 1080977167783411736) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 860278798225293332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1098959680723828756) (lf 7718199347) (lf 7718199347)) (lf 3539321)) (node (node (lf 30239724216359) (lf 1008898681950650408) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470204565) (lf 107758515421232) (lf 134704470204565) (lf 134704470204565)) (node (lf 138004951548122) (lf 891803990382477350) (lf 138004951548122) (lf 138004951548122)) (lf 116561319460892))) (node (node (node (lf 13355835527) (lf 117658683932758) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 1990891) (lf 666607514862911496) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 7748524331441874059332) (lf 3522847) (lf 3522847))) (node (node (lf 1204243) (lf 1080943083728535568) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 860278797419986952) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 1098959680723648524) (lf 7449960491) (lf 7449960491)) (lf 3457359)) (node (node (lf 270359) (lf 92362869375004) (lf 270359) (lf 270359)) (node (lf 8781650092016033906830) (lf 6375686180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681428) (lf 990899680093700116) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 107214597963811)) (node (node (lf 8486285992611741450374) (lf 8265096200508301541416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711950549) (lf 1044940128856637490) (lf 16711950549) (lf 16711950549)) (node (lf 14093889000144529899614) (lf 9002956955159259398182) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 1008913530189774888))) (node (node (node (lf 92918464454789) (lf 1080943082922508304) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339772796967) (lf 963883575726948424) (lf 31339772796967) (lf 31339772796967)) (node (lf 2007269) (lf 1044909887320260616) (lf 2007269) (lf 2007269)) (node (lf 3440943) (lf 9003056051943247773766) (lf 3440943) (lf 3440943))) (node (node (lf 15944596496403) (lf 963862685005709336) (lf 15944596496403) (lf 15944596496403)) (node (lf 98530627489893313900199942) (lf 1098953083654496264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 14764343308) (lf 7449927727) (lf 7449927727)) (lf 3318163)) (node (node (lf 1269903) (lf 954863182198259740) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 127556167467044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 120957419438116) (lf 16712130775) (lf 16712130775)) (lf 1080971122617221136)) (node (node (lf 57727649128485) (lf 819750794525327406) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410684874907) (lf 945863680263340100) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 882803388063301680) (lf 8658067553) (lf 8658067553)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214597996598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 819750798014988334) (lf 57728186064937) (lf 57728186064937)) (node (lf 9224371956933029675162) (lf 1044942872669577284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 909828284765110320) (lf 8657969249) (lf 8657969249))) (node (node (lf 92368641532038) (lf 819734300642738192) (lf 92368641532038) (lf 92368641532038)) (node (lf 11437512781245968597014) (lf 1008923970718318664) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 1099005867192123496) (lf 3277107) (lf 3277107))) (node (node (lf 14295408787) (lf 819750793317302296) (lf 14295408787) (lf 14295408787)) (node (lf 118211393151111) (lf 105014500835340) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 120958224842764) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 1564815) (lf 131948912115740) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 860285396503117862) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 107756703318052) (lf 16577781943) (lf 16577781943)) (lf 107213658325016))) (node (node (node (lf 1409359877) (lf 136352529055802) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 8855392014166615818286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 1044946171204460618) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 1098989367538040880) (lf 3211529) (lf 3211529))) (node (node (lf 5301739535) (lf 7895990169053459496976) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 1117005965608026190) (lf 66524279136281) (lf 66524279136281)) (node (lf 66527500754985) (lf 9002812823478508863496) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 31337759301653) (lf 123151745237016) (lf 31337759301653) (lf 31337759301653)) (node (lf 5302214667) (lf 115455096930316) (lf 5302214667) (lf 5302214667)) (node (lf 16175194345) (lf 120960372588556) (lf 16175194345) (lf 16175194345)) (lf 3506545)) (node (node (lf 319523) (lf 9150368779262130241576) (lf 319523) (lf 319523)) (node (lf 14295916693) (lf 111063492804650) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185273) (lf 1044943972181000228) (lf 141303956185273) (lf 141303956185273)) (lf 13087244312))) (node (node (node (lf 4764803079) (lf 1008919579315667022) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 1008906378532159542) (lf 7583703087) (lf 7583703087)) (node (lf 942183) (lf 666607512983797768) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 9002893914660080746552) (lf 3490073) (lf 3490073))) (node (node (lf 26939175854089) (lf 1116971880478736400) (lf 26939175854089) (lf 26939175854089)) (node (lf 8657510449) (lf 1080987064193646688) (lf 8657510449) (lf 8657510449)) (node (lf 132506789404841) (lf 990907375869902856) (lf 132506789404841) (lf 132506789404841)) (lf 3162443)) (node (node (lf 14698111123) (lf 116556554731544) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 891817739512496148) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 120956211560468) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 100617059377319) (lf 954855485617012776) (lf 100617059377319) (lf 100617059377319)) (node (lf 12618104422856248573974) (lf 115461539381296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 208915598884980) (lf 7305739406784581795878) (lf 208915598884980) (lf 208915598884980)) (lf 13087244316))) (node (node (node (lf 13745036271623) (lf 123158389555296) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416606357) (lf 116553870278714) (lf 12416606357) (lf 12416606357)) (node (lf 8929278100447367282850) (lf 990873291008933896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8560199085085080240196) (lf 3309861) (lf 3309861))) (node (node (lf 10134659219) (lf 4832067608) (lf 10134659219) (lf 10134659219)) (node (lf 4899512325) (lf 882810539452432392) (lf 4899512325) (lf 4899512325)) (node (lf 1925323) (lf 111055640756236) (lf 1925323) (lf 1925323)) (lf 3277139)) (node (node (lf 778267) (lf 1080956277062172700) (lf 778267) (lf 778267)) (node (lf 16107962574) (lf 101161445556260) (lf 16107962574) (lf 16107962574)) (node (lf 16443662549) (lf 9002902902068126203924) (lf 16443662549) (lf 16443662549)) (lf 107212047613968)) (node (node (lf 31338833174565) (lf 9150548923247225389096) (lf 31338833174565) (lf 31338833174565)) (node (lf 16644833494) (lf 909828286174543928) (lf 16644833494) (lf 16644833494)) (node (lf 2056439) (lf 891813885987192874) (lf 2056439) (lf 2056439)) (lf 819750800632234030)))) (node (node (node (node (lf 1335429) (lf 963877534855512118) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 1116988373153038382) (lf 101716168335497) (lf 101716168335497)) (node (lf 123160135155924) (lf 909835989198389318) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249018081) (lf 1098979471933243440) (lf 17249018081) (lf 17249018081))) (node (node (lf 5033287691) (lf 6715371526736136437776) (lf 5033287691) (lf 5033287691)) (node (lf 100617327796375) (lf 1080987063388209224) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577798375) (lf 120955406204936) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 1677910035) (lf 1008901980485435416) (lf 1677910035) (lf 1677910035)) (node (lf 1035941177349128326) (lf 12818186252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 945857082320945164) (lf 16040911023) (lf 16040911023)) (lf 3195235)) (node (node (lf 2214830097) (lf 1080981565829988380) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 909832139229970470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 134148203610148) (lf 66528306077753) (lf 66528306077753)) (lf 10939219992))) (node (node (node (lf 2483134469) (lf 116561319460936) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 9150566940944269787182) (lf 61026184060967) (lf 61026184060967)) (node (lf 193522637217886) (lf 122610312167506) (lf 193522637217886) (lf 193522637217886)) (node (lf 3244301) (lf 134155183489072) (lf 3244301) (lf 3244301))) (node (node (lf 9731956871) (lf 783705508321542160) (lf 9731956871) (lf 9731956871)) (node (lf 12416639145) (lf 1008922873085821012) (lf 12416639145) (lf 12416639145)) (node (lf 66527500738633) (lf 7748461248061741924360) (lf 66527500738633) (lf 66527500738633)) (lf 3195205)) (node (node (lf 10330320810210796666888) (lf 116553870278680) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 129207314800843) (lf 127556167467020) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 828743699055018004) (lf 2105585) (lf 2105585)) (lf 3309941)) (node (node (lf 1466531) (lf 7822239234749645635624) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 14967078954) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 127558113624100) (lf 2056315) (lf 2056315)) (lf 107214061027356))) (node (node (node (lf 4764917767) (lf 981901280086278228) (lf 4764917767) (lf 4764917767)) (node (lf 7583703057) (lf 8265069186607118663734) (lf 7583703057) (lf 7583703057)) (node (lf 1925349) (lf 828737101985054728) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 9002902921859335503928) (lf 3473693) (lf 3473693))) (node (node (lf 10035244958226898321416) (lf 8265096187314162008080) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1441222253261226016) (lf 12818571312) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 136905372803241) (lf 9003056017858387312648) (lf 136905372803241) (lf 136905372803241)) (lf 3440973)) (node (node (lf 18143888187405) (lf 1080987063388209176) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644899552838074382) (lf 945860935041040404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 7305739396888977145876) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 127005875314855) (lf 1080956277062434856) (lf 127005875314855) (lf 127005875314855)) (node (lf 16577650887) (lf 127556167467056) (lf 16577650887) (lf 16577650887)) (node (lf 1056879) (lf 8560172046994641551398) (lf 1056879) (lf 1056879)) (lf 92369915953192))) (node (node (node (lf 40133852274697) (lf 756683904919994384) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443138197) (lf 1008922871206674490) (lf 16443138197) (lf 16443138197)) (node (lf 7047258149) (lf 74770012209160) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1098999268511744068) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 136347495137304) (lf 12013723795) (lf 12013723795)) (node (lf 125357547602052) (lf 945860934235734024) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974501) (lf 1044926379994693644) (lf 1974501) (lf 1974501)) (lf 3359063)) (node (node (lf 10551960966120767406094) (lf 95662343831580) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 131956429406352) (lf 108858027065380) (lf 131956429406352) (lf 131956429406352)) (node (lf 1117027414004498644) (lf 1044956069761974292) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 878297594512916496)) (node (node (lf 26940786663433) (lf 8855446054063609479208) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510733439179) (lf 1044940129259290680) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 120959432949802) (lf 2023615) (lf 2023615)) (lf 107214061240366)))) (node (node (node (node (lf 1335431) (lf 1116999922186387510) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 1008901980485648430) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832845012) (lf 122610312069190) (lf 14832845012) (lf 14832845012)) (node (lf 3187075) (lf 1044942872669356080) (lf 3187075) (lf 3187075))) (node (node (lf 111061010333835) (lf 8264898028930557345808) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651925158) (lf 131949717749832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040911015) (lf 891787497708060680) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 5838659603) (lf 100059450884120) (lf 5838659603) (lf 5838659603)) (node (lf 57729259986953) (lf 101161445556236) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 891820483057057804) (lf 62129856913457) (lf 62129856913457)) (lf 3260777)) (node (node (lf 270361) (lf 6715398561528040243240) (lf 270361) (lf 270361)) (node (lf 64327135158341) (lf 122610311807014) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 120958627545124) (lf 16712130805) (lf 16712130805)) (lf 116561319460888))) (node (node (node (lf 4630814725) (lf 131948912115747) (lf 4630814725) (lf 4630814725)) (node (lf 11142328842871013425166) (lf 9150666020136072118318) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1843421) (lf 1098993765584724050) (lf 1843421) (lf 1843421)) (node (lf 3490065) (lf 990900781618610226) (lf 3490065) (lf 3490065))) (node (node (lf 13892706443) (lf 8855256889685120040976) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475176) (lf 8265123247394833252438) (lf 136351858475176) (lf 136351858475176)) (node (lf 66527500509225) (lf 7305793433487435923464) (lf 66527500509225) (lf 66527500509225)) (lf 3162439)) (node (node (lf 10330428900450345582600) (lf 136347495497752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 981897982089117834) (lf 134148203995148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 747678905225494548) (lf 7852679251) (lf 7852679251)) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 9150404808059149271080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16443416725) (lf 105015708942384) (lf 16443416725) (lf 16443416725)) (node (lf 8255135803) (lf 801731996492890150) (lf 8255135803) (lf 8255135803)) (lf 10939334684))) (node (node (node (lf 11208302727) (lf 116561319788628) (lf 11208302727) (lf 11208302727)) (node (lf 11289668611578869858322) (lf 954863184882860086) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1925351) (lf 120955405959176) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1044956072177893432) (lf 3408159) (lf 3408159))) (node (node (lf 9731956873) (lf 8265105194513416765456) (lf 9731956873) (lf 9731956873)) (node (lf 614467) (lf 74773166129160) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 882786895388639244) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359055)) (node (node (lf 1279038238836817932) (lf 131949717749784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16040714439) (lf 1098983322371915796) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 8560117993903508357140) (lf 68727597867093) (lf 68727597867093)) (lf 3506559)) (node (node (lf 127005875298439) (lf 8265069178910537269288) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101255893) (lf 909832140035276850) (lf 15101255893) (lf 15101255893)) (node (lf 1007711) (lf 8560199068592405823526) (lf 1007711) (lf 1007711)) (lf 954870334661230632))) (node (node (node (lf 79791760605864921497911300) (lf 79169669234704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2007189) (lf 1080987063388209210) (lf 2007189) (lf 2007189)) (node (lf 1908965) (lf 909801896485879816) (lf 1908965) (lf 1908965)) (node (lf 3195179) (lf 990907380030652486) (lf 3195179) (lf 3195179))) (node (node (lf 14161436819) (lf 92363808899096) (lf 14161436819) (lf 14161436819)) (node (lf 56630687899719) (lf 122610311561224) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211023) (lf 101158828245004) (lf 7584211023) (lf 7584211023)) (lf 3359067)) (node (node (lf 1564833) (lf 1116988373152940060) (lf 1564833) (lf 1564833)) (node (lf 63227757748243) (lf 14765514788) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 828753594659684388) (lf 7986667575) (lf 7986667575)) (lf 954870333050617872)) (node (node (lf 57727112241161) (lf 1080956277868068904) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733373595) (lf 909834889686761540) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 120959835652138) (lf 2105473) (lf 2105473)) (lf 1008901984982138926)))) (node (node (node (node (lf 1597587) (lf 116561319460922) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 7822347324439237607470) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 778331) (lf 945866978798223434) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1044943972181000240) (lf 3285391) (lf 3285391))) (node (node (lf 1171471) (lf 6715398548333900709904) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 8855392031758801862734) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266164902) (lf 1098953083654111240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 12282159239) (lf 1080963973643681816) (lf 12282159239) (lf 12282159239)) (node (lf 1477237857281671176) (lf 108858027065356) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1657386792662138928) (lf 120959567183884) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3375473)) (node (node (lf 794657) (lf 7822203205952626606120) (lf 794657) (lf 794657)) (node (lf 1531270608053633044) (lf 12818186282) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018101) (lf 120959432949796) (lf 17249018101) (lf 17249018101)) (lf 123158389325848))) (node (node (node (lf 107762072748165) (lf 8322089027) (lf 107762072748165) (lf 107762072748165)) (node (lf 1071961176664227982) (lf 1080963973643714614) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 843877) (lf 134155183489119) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 7453367412465659838520) (lf 3293461) (lf 3293461))) (node (node (lf 7600842263877932630150) (lf 1080943082922786832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1414197357163462682) (lf 1080981566635507798) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 108807751456828358694338600) (lf 7453376393276635529224) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375433)) (node (node (lf 3959644179) (lf 1117005965339246616) (lf 3959644179) (lf 3959644179)) (node (lf 5033730061) (lf 105013292957716) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 828743699055116308) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 56628540203047) (lf 1080956277062320168) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002017000365523092) (lf 108864469516336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711438235534573684) (lf 1044926379994775590) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 117660831105052))) (node (node (node (lf 11208417415) (lf 117660831416406) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 9150593966940080570422) (lf 16308953267) (lf 16308953267)) (node (lf 1925315) (lf 6789068426640514777096) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 990900782826569796) (lf 3178789) (lf 3178789))) (node (node (lf 1812111379) (lf 1116971880747565072) (lf 1812111379) (lf 1812111379)) (node (lf 1663171) (lf 105012487602184) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 91262015537164) (lf 8255266859) (lf 8255266859)) (lf 3490127)) (node (node (lf 270351) (lf 92363808899100) (lf 270351) (lf 270351)) (node (lf 16175079631) (lf 12818186276) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087124272316500) (lf 8560172037099036901396) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 10939293754)) (node (node (lf 8486322021408760414342) (lf 8855392010868080934952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 136354475983060) (lf 882810542673657912) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105595) (lf 1044956070969933862) (lf 2105595) (lf 2105595)) (lf 1080956280485314600))) (node (node (node (lf 756683911430455428) (lf 1116971880478343184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 65424767508531) (lf 1008922871206674504) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876165) (lf 747672308155727880) (lf 1876165) (lf 1876165)) (node (lf 3506479) (lf 1044956073385853002) (lf 3506479) (lf 3506479))) (node (node (lf 15944596496389) (lf 1008898681950502936) (lf 15944596496389) (lf 15944596496389)) (node (lf 98531217785703672605851654) (lf 105013292728332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 127550328537100) (lf 7449731119) (lf 7449731119)) (lf 3375457)) (node (node (lf 1564827) (lf 1080963973643681820) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 127550328922148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 1044926379994693668) (lf 16712130743) (lf 16712130743)) (lf 1116999919636250640)) (node (node (lf 31338833158153) (lf 7822239238048180518958) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003407855771) (lf 120959433957444) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 945853783786012720) (lf 1056893) (lf 1056893)) (lf 1116988376039227438))))))
set_option maxRecDepth 524288 in
private def p25380 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ca12dc1ab04b50df616c837c85fb0b5417e42ff85aa0bfa181c2d506050de616c837886f70b641bd43ed883e0fb21a5c4230695196635586588d531aac354469b8d561a6a349c6ab0d2518e6355863882df1c240b746518e121942369c7090da51b7e38486de8d8b1c2437d46378e1218da34ec7090d89191e38486468cd31a74334462d8d3a18b2345c69d0d15001e37e80068c631bf431846e98dfa1ba2391c7250e451b7639286dc8d871c9436146ed8e721bb2378c7390de11b0639c86c08e5b1d1c3a246f98e8e1be2366c7470d991a5e3a386968e1b1d4c38646218ea6188237bc7530ded1bbe3a986ee8daf1d4c36b46958ea61a52346c7530d191c7638e872c8d931ccc36446818e661a02317c7330c5d197639f865c8c2b1cfc30a46e38e7e1b8a2eec7590bb91c463aa85dc8e1f1d5c2ee470d8ea21772225c70f08951976386844a8cb71c44225416f8cb605ba32cc65d02dd195632c816e8c4319540b740078c42001a30ec61d000d186630c80068c2b185400343bb807a0eec75443c588420f121e1c42107850f1e21083c6869f108c1a7434988460d221a6c42306990dfe16c837e885f10742174f4f833e10c2178c2db05e13c6e0d68f1a9e3b0b8478e4ee58c163b92780c4e11e013bd62a78ef49e9b016476a42ef85b60bba75dc2c51d753aae23d8eaa8d0b00f4342423b858a08ea1aec42b06b9100e213840285db0b6c17642eb85b60baa19ec2df06790cde16f8336866b0b7c19a429785860a5a14dc2c305350a76161829c87170b841c541df835a077a0edc1ad03b507860d681e087270b841c9438d85c20e320ecc1ad03b10c4616e831087ab10a41ea429585860a5214cc2c30531098e0d78262861f0b74187430b85ba0c2a186c2dd06190ce616f833886770b7c19d439185c20e42205c4270815101e2138406880b109c2024409884e1022769c2c31da53ace0d68eb2877b00f41de4f4b82623d2638186438e72190a32bc65702dd3d1e01a82e88ce71ce433946f58e121bd2347c7390d1d3d160368c928e5f157c17486b30e5d3d0e31f872e9e83126c24985ac9e7f02e405a802085d30b4c1744f2988b600640ee4431883a182c2184eef8c1604047948eef1e753c5678a88f7054626b278ac2a91e293cf616280b11d753cee0c88f398276054a79bc39b1cd139ae1ce839b1cd53cd623b84d49e67064c38581530ca71aac3294f31833e3c8a21ac41d08690bc601d82f09e5f124c26a4f2d8a0614042334f2b8e061cde39c87369e5310740c984309e4f0aac15682a511e53c866b88e6f07323a1278fcf211e3d38ae70c8d4b073238aa792c09b10fd3c8e20e860b08623ba416646798d3a19e2790c2a9054626da78fc9210542240a78ec0ed072101fe008801900fd3c6e02b81de9e33126c24b85f484b306ac12c438f85c203b41c74f1785c20e3a78ac2a1123118ae37e862a9e271f5415487949e23138c2334f0f80720212786c2dd09220c3a363c1ad0926076a33dc6c70cf53c2e0528236847f0b1411f4f0988da12fa783c23b0a17143c2858466844f06a404582269e0b0c6423682e89e07286c12288c69e0306a404882268d671bf43594eff81c600cc1cd8ecd1d86040a31fc6fd0c7d3bf66638ccd072e32ea77dc45708b216f274dc49d1d3508d627c8249014a08d277cc5ff059510ce20e86070865169e33a865e8b37166c2d385f49def024411246838e7e1a0a77ac0f70725189e31386ae84c3008474f826105313bce34f8ef18ea619ea777c7010c971d1c32541dd835a077274dc1ad1d3500762758339066a00742dc84669ddb05940684eeb827a0fb2774c6a70e0f1c243834ee785423b960cf82ce85df00f41774ee3873a038408241b788de06da770c1e91dbf3a4476ec0770e831984313c7410c4d3b6e37787530c813b6630b86ac9daf07f47484ed588a6113418741b9834a06e230fc61f0e5a1582769c58902460a62768c51506d506d601881a908ea06d2295c52b0a4e17d2767c39b01c60412766c47303713b2e0c98ec982de10c432a87530dfd3b1e16c853701c60dfa762c1051d87199431ec71d0c793b0608a8573026a3afe2c98ebd8c8e1c2439d4ebb8a0e08fa75cc1130aea0a1c2c980898d1a1d4c39a4087811200240434eb789a23ad62cc85a50be93ace24982110516017c0ef471f88ce144c2a085f481d303a4073818a847b0b1411e4671885614441ae46238c4619c235dc6fd0d751b1e3a9871e8d6f1cfc36346178c2e1ada758c6b70e7e1c4a368c7250da10ef616d83bc8ceb1cfc33a46e78c3e1b9a001c00300021c5624382fe8c37186c38a46878c3e1a1a342c2db076a0bb2336c66d0e821a12757c7410cd90ef624083bc9d5b0b6c23d82ee877b0ef41784239858a08e233bc66d0e8219da755c3b51d530b6c178466b8e7e19aa753c2db05dd3a9624484be9d471c1431ac7250c693a8608e812100413a7e08f811b00413a76052824501a53a6e03181de9d331a543a987428c4b1c1431287230a413a5e03d807d00413a5668880c919613946721833f1ca13a4e0d6801908b60782748c1a503693a3674687fd048a1df2747c247049e2282746c247049e1dba745c05b00be062a62dc247049e22b2623ce8b188e00940148cd0988f3a2c62d802f188d3a2e013802d00663122744c19f0595) (q (ReplayFast.packedGroup 6 0xee459e83ab08a23c741f78b8f0d0a2e2c583c33f160d0ee61dc839517122e6c1ce839b17162e445c2865f0c2e414c5cc902f08a20bb47e1800d15ba40fc78b502f87722e248178b9a971311f41398b88a0c70c4c5c6905b8792410e02c831097132e245c286610c360ee41ca8b5920862e2c23a83991722150c82d856f173216341009039171a0f2478b80150622120c17284bea087410c1dc448189020baa830c43707c5417e2a1905588fa15ba824c3c9170f10dc1f043b9a0aa2e1432f86830cca1c745ac80330cce18fc082810307722e1c82f8b9a970f064482485610abe17fc15682cb17121a8c132868f170e3ff412c505f972641761d7904487732d645c9846908ea11cc5c583b917352e165ac8033037211a423a8b8b204e2b745ac8b852039156e332871d0ab50ee61dc82eaa0b70e5423c8399172241662d090578a8615ba824c53920922e1a82ac0e301c22e448288b86a0a70e541ce8f5117154146161904f81ee153c131504d89ce13c2825c47b204d412616185310a6e098c07b8b909d5700f4755504782063d0c2af5045886e1062317c62f0cc5410e1ca82eaa08340ac7484ec382063b0c0db503f87820f245c6903d862e121c0238300a07700cc0818ec31d2140e618984871e1140de1e4838ea06b0f24819c491062140c629e80e506f90bc624083b305e140be1ca839d05d62e2a816c1b92057157c814c71d0cc9409e01d8ea6970b07ec5c2502585860b14811c05703b13f8e27c8fe28e1b16cc386468d8d1a1a7a2eec6a90bb915360d6823a8a9315342a450218b66171280fc43706d13cfe79f823ca03b00cc0d8501b8136063c0aa4fb381563eca80cc573022a0f1a3a0c0790e823a427ecc5fd1fb1405e05680af00413da67b482cea02b04ec809c5b3057d40462c3829ca01f067421a500d8aee0464143500b822a15cc1e24e1f9c3e0c5470b500992b23dec495500783fe3632802c47505d1400e80190051b3207ec70650058412080c6c25003992632cc0fe8c70a00316cc7934693886a3ff4349870a9fff3a7c010825d05313e9e1538fa69ffb0a9c0898575050d3fee25b87509ff3048c1ea4ff7833204d27fac5730b213e9e0898fa69fe703d4078818a9fe30e041f34fef807602127f6c35d06cd3fae005801301093e9e3018f9983323e6253ac5b30b6229d27b2c5ff0b623e9a776c06f0df13b2634b86a089b3067c7b24235833608d43048ef10d3e0b3a26bc4d7089a136232ac18f0c6e194477641d38172074c11f412d883a045476440c58276063c7f58151018a032432a864302593fae32686490c861884063812c9fa314447e84fe99eaa0daa7f3c06f02693f962d885c49fc709242904fcd9f9a054a7f0c03901013f7e36e87049fbb04540b74fdb83323f6621a8f070b853f5e1c983be9e4f17f47934fd59e7e08fa7e9c2e105be10127e8c0bd047d3e7e7cf86da9f9f196437046338c66034a7e6c6510d313dee09d85b31ef605527e5c6530b853f2634a8621057e043412982988897186c2254fc7838e08ec11c85ed03060a6a09fc13f057d3d5605e8f549f8b3c1c21a4fc380760bb27e0c6430d460b3a7dfc6f10e053ef636283ec9f770b340aa8f938ca21a9a343cf9305d10446088810f04b21a1c30e4fb981f604c2160c13b05811be608981348db31be436c4f49886a3d2409b4fb78b0217d27dac3231f6713fc1a545498a9217d27d8c4bf1f5f186c3304e239c2a0cfc7114fad8c2a197c0dc4639814a13e431c4fab8bfe0b32160c5b305813ea62ff8fa7859a3e962e28fa38e5a1a827d0c6c30e093e7e37883c69f3b027c11e4f9b833a01bc7ccc4351e9204d27bfc6091efd3e5e03281bb043503460b280d09f2b3a447c9c6690d6916de2db832307d93e46165864702693e3e055834c9f1b04040984f8b89de119a7c4c40b08120e0420c4f8782320f1a7c2c24f1e453e0e053834d062e148a068c2cd1ed203427c0c4f9048e3dfe7b68f5d0a413df62fd813d0b620c8c2e28f5b07d93dee2e286538ca61d3a7bcc05703b93bb677681549eef124c0ee4f7588fe0baa7b9c11502693dc624e83109edf16c41f64f5b8d8a1d322e7cf5b0a41149608081528a3f14942e7851e9edb06447b54ecb9d961a9a7b5c60905993da631b86a69ecf02c411e4f658c160b327b1c0b11ead3d8639185229ebf13dc17a834c9ebb1aa43944f5b9eb210d2323c6470d4d0c7617a831c9eb31c1c39346338dae18ca7abc50704793d56288823c9ea713fc11b4f5188f60baa388c72d0e213c9e21a8f1f8b8a3c1e39687009d473a8c0694f0583ee363277fc6a70e0e3d3a33cc6790cb53bde08a81309dd7014c02a818a8e1f05bc387463981a2148431c87289dcf11c439747338b621cca771cd8708e2363a770c5fd08693b5e1cb8d409d9b1a642fe8ecb8e0e10d275cc0b504713a76283823a8d371a6c3854261858609823acc47d09e11d5e20e8eca8eab0b14783475380523b823a8c2a71d711d1e0158f048e8b3c9c78f473f834a3bfa39cc4e11ded1cce20f8eea8e2b0b5438a472580663b320dbc1a5036d1c263058ee6803b0b7c00e46fd806a3b8a37dc46f1dad095e0d58256836306940d8422583520892196c2d706591aae0cd8e9c85f70b5417d430185aa0c020e2c1a7038907060d381c08387069c0e141b3834a) (ReplayFast.packedGroup 6 0x2b9c014804700ee093c5dd4b5996b21cc25c4c40f17ea121c0d984f10cc2145430d84ba822f0eac208838f081e0b0c162811717122fd46058487062e11f4573902500ae40dc0f181e117be115c22c856f036613c41ca83b7074a199c330851516862fec31f861b097600cc07182ad02052e2620782c3058a0c4c18c8c1b15d211f402b81e108b215bc1d78c12822f0eac208838f022e0e5482f80371711417e20883ab181611f433d86b183c6080c8128ae68cf70eac207841117ea121c0d282c3058a06cc32f86670cc219d4315861b097e12f428a860109e2115c27381e117ee2e8402080570e722b9c27c80290cf601da08bc3ab08220e3c35881170e362d6633481b28d630b0c0f182010406409415b8ae4822f0eac208840f022e2fd424384bd0822302c28a8274878b039430a427588fa15bc22e84f0822f0eac208838f081e00dc74886670d660ba408b8c1b078a09d45a343c588fa0e6482b8c10822f0eac208838f006e3a4433386b305d2197c30b82d3034a0b0c162848720c612f428a86b107322d6414f81170082419208bc60105fe0c0427b85731fea1cec37a86df078a05a408b834b064e001a5acc51507560b0c1628fe320bd1ac628a83ab08220e3c8318487006e3a44333862b0cbe185c16182c50d622d6456c8b5700ae11f45b8cb7103c12d6628a82c3058a2d64833c05720cb07847f1c44d16e3115c2784b5b858603ac1314b5984ea2bea358c601008e414c03b8301032a0ab408a8ff50d5f3af4098467b84923f8c33d8f0a871f103c5b48b7d16da0c4c35886af071e2dc435e86170c5a1ab45ad8b3916b23c7613b8b8096b32d642078b6d0626121c0f19039097a163c5b2903715b62d7c0158047049e01da5b8cb690d622df4357838f081e2db4189848705860b145b88b8108fa15bc22c845d03b613c40f1851509792dc68328b3916d21ac45be86af071e103c5b68313090e0e745b88f1d16c941965b486b116fa1abc1c7840f16da41945b282751702163c81c81e30416409456d5065881e2db45b48b7d0626121c78ed03715b6011c18083c107c92dc6161858f20720a8452a438f96ee103c5b68b7d06261c643598b5b16721c4c1c78b8104eb11f413a438f881e2db4189848720ca185c169839716ea41445b181ab0a7219742078b6d05860b1483381e108b20e3c78e83c107de0bec1928b70a0cf136c020801305fe0d1c192833916e109d616182c504ea15bc22c905f83b6078402b822096b700d41748399073a2dd482f8b808d5f103c5b6831305860b141ca8b5903c61abc56d805703c2113422b8b5b0e321acc832d06705d12d6e1898487097a2cf628a84f08d5f121c0238313072a0b4c3a386ad0c2e0bfc1a386af0c361ad4316802b00ee2cf425e4b5985861d1415b8b648d63103c5b68b7d06260b0c162858d20ca40dc15a8adb03b2076c5c7802b0012004c00a845708b22d8c5ac83950ad60ba45c086b10a721c742af4b5996b606ac0238313090e0b4c83486ad0c2e0bfc180834707820ce478b8b7116ea13845ac506985a61d1c83485a3170141a61ce810b167141962f285ef0b5a15ac832506780622c0a832d06508322dda832c43716ed418e01b8ec31d21414e0238078a09300cc09581ff0e8140fe0648076a06f083c812502f83663b467d784ba9d87198430d9038981f1a1c7484b8f85860b140ec81db002a2e3a5ecc047025601e25ebc43706e12bb620782c3058a07640ed90250082004c22b8ae915da0ce418983470e292e6e20782c3058a120c24381e100ae2ba25ccc029036d104623f841097273ebc25e4b9188ae0ce25c7c45904c510461d582eb08223a9a5c6c46f1f6206da5c5c423015605ba439c2a510e52c1e0708ec28823103c16182c50012002c0068023007a00ec0ec81e103c6115c22c84830926098c5838411075a304a208c41116aa2b6459c846f062e011c748865f0cce198430b862b0c360bfc03b84bd16930d1c59ec0c11da1104620883ad15e51046161826308220cec59e808d17162d2418b83ad18712d260d2804705aa0b0c1318b490c2e185418080e301c20f041c98bd897170eb45bb4b07965e2c7456a8b03160e0c5c0238339036e0d1c32f86170e292e16374866696b314f432e4b498cbe407259ecb49181e2e9c5768b7117ae0b540d4808b008e038456e901c960f2cbc57f8b1d16262c8456a8b0316160b540d580e1008e02440db8add800e199a208c5eb02fe0e8c1d68406881f0b0c16283df893a018c0f043bb806604ac76143b9802607821d5cb9307722cf40c285ef15ba2e641dd8b8b07560ec421b83e107aa41441ef83b9167a0ec478e8b0707de2e3a1efc3b9167a0eec5c583b10bd617bc1ef8551160e2e3c1f7840e87bf06142f785430b420f541ef43ab87722cf420883ab2091104656e8b99086e17ac0bf841108160d442968366877711ec1dd441187722cf41d8843708212b761dc8b3d16b211bc5c28b9105b20ec421b8685171600dc0dc86670d662b741cb827717352b765ac803708de12841dc8b3d0e8e0ba456e8313171a0fa402c8f0f056a08625c4c68703712e165ac846f07722cf45c283bb171600dc0dc865f0c2e0eac0768b89160e2e3c1f78f1d071a11741e083c9066a2e341a38fc3890e0bea5c4c3b9167a0c4c18c8b8d15ba40dc22c9062970b))) (q (q (ReplayFast.packedGroup 6 0x16841d7856e95c700dc828826915e62b4c6188c43011f023c7484ad996aa2d045718ad915e7085416185ab056d2b8e8288b4f04d22d5c1cb80c100ea01145768315168e1d1e2d584910e7711dc35846f380ea079459f807503ca1bcc5e98269176d1bce03a81e5006e41440dc8bc7159e023a313c26b0c4e2d0a047c5370736038c16c8075034e197c33386650dc618fc38e837d06fe3b3c081855f0ac215cc08a85b1027a06342fc85931d821cec02286c502de185404783ec8c53199c332863f0e3a2be4081462780ea2eec0f2803320a22fec748865f0dc6038c313839b0a6e0dfc1f58bff086e1052313c26d1815135629684f088230a941568906875714b42694329842e1352133d05100ea07ac58c8037065209bc5ad853104ce06dc332871d164a2cd458a8397071f163c2af432995fe2c6401b82d300ea12240f59051036e197c33386b3071e0e743a382e906261b8c03a81a7164a2b5458e80e30a6e016432e837d06fe0f04194830d06a22c821c7c03700ea07ac0db86670d660b4c250905103760b0c5928b35073215143a3826315aa003400a8269043202120c2c313177d045e08b802b004a2c6208bcae700622b5203cc487097901d61d582c3058a104408b86c704260e3c03a81850c4e01e401b802b15b501e678e847505860b1424981e100821b1c0f18213081e3a44333862b0c522efc5708bd3062a01e42d086b585460ab4525462988ea0b0c16286c703c63a44333862b05860b1436382130c5209dc57d462985860b1424981e100821b1c0f1840f04ee306c18a807701922cd2313c18500ea09dc605418580ea0e3c24981850d72302a27ac0e30d69061616182c50d8e084c108849303c2005402081e3081e061423a80370c4e2b645a38b3f062a3a44333862b00ee032427a4627806e11d474886670c7e18ac31386290206038407186b50de62b8a314c12b0d722bea313c39507321ad4314812b0c4d1ad6161905104c6151461a4629806e11d474886670c560e641ca86f30c4f2bbc13c847920b1061616182c50d8e084c0f1840f16da2b6c59c8b81062a00ac095847920a618a431e818502060e541cc905916e9061607080e316c641445ba4075871e0b0c162849303c2010436381e30422084c20786b5167a11c403a8b6d15b62ce418a802b02560e74829862705d101d62388553006e3a4433386650d661c7403a818502562d1c18a82e9072e2dc45a7418588e206142f78ad9073a2bcc21b8b8907aa2bbc1f385370b1a157a5c4c55316e3414413c407588e200dc74886670c5618fc5b880c100ea2b641ce810301c2038c571905115dd2dc623880371d22199c31586f315be2bca59ecb6915ce2eec5a18473005204ac74886670c5601d40648b188d6b0b0c162849303c2005400486b517fe0ec40854af9855a157a574c08b17411ad616182c50926078400a804100121b1c0f18213081e2ba435a839502151ad62388af300562be41748aed0d6a19a47488b5f01922c0a57cc31518252ba616182c50d8e084c5744aed80560ba4313807695d3061c0bb80db15bf10dc29683708de701e403a8315177e032458e438f85860b1436381e30422084c2078b6517be2b945f18475006e0c5474886670c560e3a36ec4930d7311e42d086b18a5a134230fc61f0d7119ee27086791e0113d657f8bd916390e3e5f18bb7162a011c81f41178822045c1b6c36d08de11b45b4436d980a11d45be411788220eac207838f022e301460c803706da40dc57c8047062a13d474886670c5601dc5e783ab206e2be40648b2e89eb2be40fd8bce86db103c27a836d030a17bc61c83a1086e15561ea83e689eb17942f785ad0ad60db68228c38822f0eac208838f081e179416185ef058a045c2c684f50b5a11f42aa836d17ea19ec5c4831708ae2b9c02b81e086db155420782c3058a00dc74890630cc2186c358806506da120c11081da8d63103c16182c517362ba425d80570a2a2dc22aac1e30402080c8128ae489eb0eac20884f50b1a103c16182c5206e0ad40ed84830aaa0db410185a315f50db601b836c8aab0b141d582c3056a076c22690370822103c5fa8ae704060c5c33d44f58b1a103c2f282c30bde0b142a985ad206e0ad40ed848309ea2fd45738203062e3ec45cc44f5881e00dc56f836d9d22418c3308ae90c360c647844117875610441c781a5022e1ac4169803715be3a4432f86670cc2185c31586b30c360db418c8747072a0e741cb8aed167a3c2425e85550cba13d45c7804720a60bfc1808077064a029c805834b0dba1bca5c7c3ab081e09c45a34b3d881e0b0c1628b3c95db103c16182c515da2cf6241848703c22d1c004801502152bb618c8f090b1e2f8c5f5804706020f04830436d871e00dc56f8e910cc2186c20782c3058a2e6c1b68057206e07842268457167a12ec25e858f06262f8a1b6cb9b006e3a44330861b0cce1acc32f8617081e061c0bb8ae906260ba425e83950a2a2bcc1f283c105f60d1c06d843706d92b7e01b82d3034a078c1019025171e2e6c571853915be06e432f86170cba138457646b188220eac35881b30756103c2088bf5090e198430d905f097612f42c7831717be40dc573505f8cc2186c1d5840f08222fd424382c3058a145482f84bf062e419c573505f8cce18ac1d5840f17ea163c2588bdf206e) (ReplayFast.packedGroup 6 0x6747c25041823e41023cdc5890f352b3601b8acc9f5706447d54ee183263b8239cc1a90e711c960d287249d13182c744506fa00607e41038c7ca0db0fbc19d448f891a123c2fa506b8aea0a12834c4351fbe0d32833c45b08a61342830c0610619417e271847708cd416624a830ea0a701740c55041839a0a6a81fd003200f08141059006869f02ac27f834ea06f0e746b7502585620ad40ed4ff98912070a7fac319062a374a7f2c07503d207945704fcf832e04c23cdc3a51ff11e663cc879b08cd3ef60c8819b032e21b27c1c4f7014e1a9c35286370dbe1c8c7c180d29f7714242334fb1814e13dc1a643f7812a0fdc19d4f658b623f947b2874d02b63ef27cac17d04793dc60c981529ec30a9415189509e8f180c7fa4f438a720962784c3131e8d3bfe371837c9d8b00cc7628e908e6b1bbc39a4eaf83fa2f32397c1a50e4a169c39c46bb8d76199a1ddc20308de0eec002904889530e6c2af44a7887e111c254872f05d2129c7ca44a9887e111c25284a92081303e8148e9096a715ac1f04b45806e303a316c62d0d791d0602287408e2f157c38b84ba8ea701143a943b596c60ed237dc02f0df50ed61da8b4507623aba5a6c19f0c163bfc1674b45876a2d34784833f16890ed61da8b529e573f3c1a544bf88da0c6410184be985300e41078c0980ae02121dacc251d5e0ed419f8c0297b308040db4b3397b230245b18c29067e2cca78ec53717d23b3a5ecc42508562f641b446e7866a113c813461d8dce1872784c42508520eb41f04ef5872a3abe212842907c1388e0cc8603086a3cac2c94c358a721582618cf4b0869306e0228614983310a42158b4e982311fc605c3ad05d52ffe22e839297f72acc1238a2a97e71cdc2c94b9b849e2e6a5b6c429084e2db25f4cf430ac12f8e14c829b04be2f7e0e7846697b306240bc847f204e036a5cdc60909ee066c5c7cb8f059d2e667ae851a971f3d843524b899f46170a5c0c30d06162dd6004844d1d4d2dc611581c28e2f1c7438b4b6d85c23bd25b1c42708562d6e2738334969f01641864b438bfa1722068c09b031e17ec12780d11f752d061e383170b252cf67118cfc8e7f06b410c46e980c63dc21f6cf75167a008c5a186e908e63dd41ca8b41034a14dc16c87250e7e197c33386650dc618fc38e837f06fa3b3c2b0855f083e04540a7814d0bf216c42b985c50e921d3437886c5078e0fb40468007009605ba5a3c05103852d067ba803b007a2d025a1cf75007a00ec0718b41875a319a59ec03b075a31ea374c03b0dd23dd22cdc52d09e2115c27284e30b361cea374c3ad19991a2637486889673139c19c4b25856a0fa258ec43706cd2c561f4857d07c12c1e1018b9885ff121c18b804705fd2bfe2438317097d2bee1b0830e8c333abc30c4ae58b1a0f92571c5891ff12b66227844d06a20c3c56ac01306712b36017802918a1096e0f28e90846309f458a42239632088c581808f046209e423a803700ea2c4c57f8b1501c209f40f38e910cbe1a0c12c853d074a2c92118cb031632088c1ca808f16262bfc118853901c211d401b807503722c2c587865f0cce199456a81e50d0618fc38e8b0704b61bf42b0855f031a2b92336c7350b25088e1118b188a8711cc29c8e9104b21a0c32f426984d2197c7488443087e096433681c084d319ac341826884472c0c1118afe846309cc59a4223811e2c4c58580e1159a11d401b82d300ea150c1118b1504e62cd429c8ad903d62c1c748865f0cce1994341863f0e3a04142b0818d15c5088e03a81a705860b1413e81e7147a27fc74882b9045608c41118667000e25f452b804d03223eac57cc6210d3d150e0708475006e0e641ce8b2516522cd42a18af904e62c5257cc07504fa079c748865f0cd61a0c35b825904ae112422381c1038a088c0208051163a0f24186838b068e0fac1f7832d16412bbe0c88fba95cb17e47bd4ae384b2096c13e82b902aa3e4c77c4ad988ea00dc03a81a70e4a2b5629c80e10cbe199c33286830c7e1c7412c825b0dfa040c2b0855f04fa0a0c15c818d0bf205542c987370c9923ce07288f295a311d401b81b891e714f41bf474786a20ce2379c6050b220b3c345c6a90e7918a612d86278d16196a2a2c605059d13d6076810a865304ac47942698382111c12c408f811e2c0a133c66b0385023e8288075011e110c234836d08ea11cc5fd8c0b04d209bc2a28bdf1686079c27a901d0cbe1b8c13383950e8d099e1be83c117fe16841d783e4811f414403a82c304d6189c01b8329164a2bfc0718399011e2cd42a2826904c62c54006801503ce3a44333863f020604ac0408ad4811f189c135826715fe4144592839901c62b3401b85370de63a44314808e8de701d40f28b0e865309ac57f83290de6189a3a3c5a10add13d606e84f48de701d401b81e71d22199438e865f0dc6414459280e3073209b459a853706fa157c1e0858d07ce10dc59443298c4e09ac13386f3018200dc8288ad915c60ca4568839d1d22199c35982e915ca30c457783150e8e3042572ce910cbe1b8c071808f0a6e10841be4ad184d203048288075188630d457d8399008a2bb418a874718350ca601b807503762fbc5688be915ca0e64047804515da2fcc18a847917c61684248832895c72b6401b905115c62fbc5688be9011e2fcc23c854517d6)) (q (ReplayFast.packedGroup 6 0x450e14f8e889f33181c88e84e3021a10cc7cc8703053e190c10c812f22860a3c07d84f108fa09e28b7c6090595123e2478513092e08628b4c5ed053244dc10c51498c0a0b2a856c4e30a5242b41b091488b2b12c43008594a15b14a488e8221043606ec14f82af22d242b28b6c2471449459e8b3840aa2d73a2452e5169848e3a244878a330d1a28025f9c60517e5459e2048387083145960238edf80523b7a8b1c2a5123d42be30290aea287017c89b50ada28642b474491618d1a2972820d0411ffd457e24a830aa11705cc845515da2ae25528a3c44d228d456e744913893fb091c4fe4907848e241a8acc2471451455e1238912a2ab091c48551538322065c476824711c545461238a0ea29f253c123890e948b04540898a4484c3410413051498a26123c8a45139a2722a3a8a6c6050c122a528a5c987048e25ba544ca81048e284a50aca89048e28528a4c4970435286e50d82471529447623b911c8be325dc1238994891f17cc2f485f10bc6123c88e9147889e144a8a2c5ff159144de2f985e90be2178c89b51439d122b128a0c4e9067143660c890d8a27f39bc74383131cf544f673c83151cd944ee5628247146544e61238a1680bb017418751379e32078289ac01b021544ce2fc843496830ab45a04f8d855a44aa74cce992041188e31187308deb1bd435346db854e1c8234dc18d1f190af60c9813b08661a6c15e43c385ea04547c786db0c861b04378812f06360e641e15085892a426a7efc2f5086a3f7c7c7408981124212898c1ad042d1a2e0c88ef90d16446a897c45908ba144a5a0c1150ae6065c3028ef91f221a8c37887371681432e0c690cb059544b609183e4a25704040cb8ef921971a8c35386430ca2432a357c1130aea1aba76dcedb201544a6386869e823f0a6414b811f03b9449e21b90d49fb716cc7ed5125835a06bc14b50cba19604c2891c70d0b661d0c2e15121861e2b8a7e6d01502763f3288fc4371aa9447624684d09f7714347dd50f3832a43ca88dc5f90aae164286cc6010aae17247d182ca8cdb19b486c51198bd217b41c185670aa1439625890e4a22f071c159821ea22b097c14c4da79b4e0c546d0466d8ae61bbc3365113835a41fa837c5730b2539d68378205200532fe65f8e750632396a888c5fd085d1b662d985570b8516de36c85b6a21f05ec1ea4f4b8332044c7a54f9f815604647cf46538ca6054a886c5ff221704547c84fc59f8a4082765c2ad1d953e7e17a85771f3d44261d0840aa1f30f9c87c83e8a20f3fd46e7510583fa079464351038bfa3e62880c113217d43fe0718ec4a1fb0e8c1ea50fb896e0c7a87cc38115c543de0cc8b42a1eb08240f781fb1afd424615a9090a1e701bc87346af8d5e1642878c5b31f9143be2828368817f006c00a80be9e973d2c21850ed82460a725a1cfc516853cce79984349363044c08a89b0a1d7071c10c50e98c5a01da840c26304f11c8625890808b2b146c39085949f3f3e7c1a64a61855a0a8c53050e7822a436418ecedb0269057630084b10a36057418e50e5854a4212871c2e51a3543860e390df855e086286cc11521b141ae089906aa1bb102420181471e2d1a4e3018692a1b7191c7e750d985ea15cc1e3469383321a4a86bc607085d112e192844aa1ab0b940808d5c8ea312c43a84d9d86320c5c6ce41218242078283ec4b120f9434e2438b8ca1a303a409250cf8aea0a9c2c9507d8c0e41f421a50cd8c163e62854c0f303153fc67f883e89dbb0eb434283a31ade038c7414ebd80522c1c18b80471db933d609a8ebd0b2133c6091829a8d7f1b5c35f4c4b989633c418b8cf48ea318043a84b47806e3a42133c2670cbd1a7600a808082bb1a74393415b89162d1a0acc1911df1055e85480da826f055c0ad8158826704dc0ae8132a197058c0a950c9861e02e411c50c7a166018c2889058a18b0fa41f383a107a9430e52482a31269430610381ed1afd42fe3028f90a17b42f465981f1190142f610481ef1b9142ee48082a3136942e60858278a16f08140f68c6c9f23065c7c850b580760202859c06303b942c663681f118f9427602f909c9d7f15d475f8eec8d1b18140cb868ca15f065c5f950ad9d12253a661ccc3199e0c4c65e50ab80c20f4418850a983420d9a853c57502261c3a852c05700aa0a72851c603033210d284acd91212a31c2850c1131f3119de33b81c2a13f14441b5509d8516077a84dc35700c60c3a84cc68f201941e60059078a12f0bd418e83c70dde1afa346cffd0d1a0b2a84ac3151b25424e1d18ae2a123178c2f68569099a16b25f9c2cb17e61a8a765c1971d95423e35482caa11b0bd41e34eb986a63ae2845c18301b53a267a78ee91d113b2e3058ecb1d1142267f98392a10f071c14d50858aea164a841c0591e19420630085750a36164c390c7370e4141fe0588238a0fb1c14391851aa0f716ac26b5079802602020b8c17102fa036a75cc5131d720ce283bc035073a14e4773507580b20c3a839c0e11e853d962ff8f649e3b0e6c78e467b85ae19ea79fc54d1e7d3d260cc8f48825b06640964639849218e2130c46304c10e3e235838e894f00dc253506388da418a7edc5fd1fb53bb60ca8eec9f0318247c0505f891a417a838c02f1d213ed60198e909e1311b47844235849e08d22dbc0ab1f6905160a285b69f0b) (ReplayFast.packedGroup 6 0x2b760d281e9008a0d2e56e81b082cb05941a551a192b6091c4b34d278732349a8bdc47f09e13b9e773917aa33f38b470e83131c29467670b8cff067e38928cdc247134d44562c19114a0d70a9c8354f8f89fe3e3a678c58919e142ce24e90b29e57108c7954629835618a22cdc4770b3504460898110a333383470183131c0936fe6df81e71b19431e24b90c6a2ff0d5c82c45278a4e45fa8cbc1eb1b7119ce00680150109083610686730d4545668ac8ab0a2f3003c00b80849cd7016482c4a19a2f209341208a189c5711fc8134647826a191c164414b812a0ff40a54e139cd639c26a2ce131a8a38aa6efc241049a289a4a8c2ab12a11896303862521ad35f605880da990b32146be820303d2377a8cac49703b5147628e916a9dcf09041268a308cf3138433c8738993b3b9c64e519393a20ab447b51919202091c478518f932e091c4da50b1a16245aa8c6cc931c1a07dc6dc50cb8202432a8c5c49506ae144a28ecf5d0a3946268588f6aa30f313c18c8d08a3073834701831919254416039813498a7314c1898c589cfb0c6418a8e7ca1eb12dc25a8ab0a1633d742904c85990a31ec0f58cca9afb36bc0fb8d7c9dcf43d488290b09b67267c12389de8d0f2b4423a80370d0d35662388db29aa735346ac83971aa535fe0ff8c7e99330e5c7734c8799321cbc62e4c6d9afe321c63e8c6d03ea31c2643d1830402079c6435183a30632ca6bfd187041607cc0ff8d7ea30f461c6bb81f71b31461e10181e91b91460e0f58c809e0b07ac5c644f5874e13d2771cee308e611d470c4e559e0a0e741cc8e549e0b391c1cd8e40997b14dc29c8ca2997332e46308c65072e31aa65cccb9073a0e646644cb9997a0e6c65c4c9d9e0a32748c18c6e9e0b461c7828d74a30f080c0f48dbea30b32741008c6e9c2738ac1cd839d1c25460e10181eb18fd460629b8560a2ff12348bec47709a545ee4f782471345387e70f824d04821ff270fc7e1048e1f2a708ce11193a325c1898c949c23387c18b83191c2145e64cd8247139d45de5a68a8e8a9f0adc13290ec81ef153c07b51758c5e06c28b9ce031c0a0c5464950fd82762bba4c0c3e921fa0f9a357c2a70d5d23964728980a2e33fcc1c648e5855a23927b0c19f032e24ca52acf6114aa0ab448e4817832e0644473448f902e123a6b6cd6d072e357251fca3f054624a28b5c609059d205e15688169daf03842a14d459dae35127accf590a3d04be0cb812e9c0f2974151894e99ef380c703833f19ed348618a8d208b9f181c2e7451d8c1214725f1c2af224a2f8a5efc2af224a048c678911517bd1486304852091d7067c0cb819111d50e161f4838507cd194e2d9813b0ca617124c0c981054623ba8b3c197032223ba52fc6cd0e0129567b08a5e948324ac1518a408f47051c8b3448f891e1e8a4a2c94505462952532c2a314c9345665a80c91a29454e2748353066944de12791529eb722e444542c183263b3416041458bfe05147ad90209f73020410d4f9780a207120b5c52902d53c461d883e88adb065c7cb416b82d643c4788913702d6236c1279153055e065474685ed055a09144ba8a0d1f1a289c77c869f0d2a40542b6825301f63ee284bc573022a425a34cc69922d319448aec13b20353ee67698299223a043421080c49e2305ac8789137225205ac0cb88db0c0a0abc7dc888b115622fc1568ef91d923c427dcc16b11b622e4156816b055e236c2f68fb89e2304ec2d984f30bda40541608253045a3b4c14c911d021a10842b9870e8adb17b41579125202a094c14b8279039e15b42b38f109f733a3c2d981970c0a3be4351869f0d42190c34a872d202a094c2e082990aa604347dc82789d333a64160513782d643c40cb88db113e3e5e2ba82a717e6128408982a71f2d227e89b889ea2ab10dc7374f978d1a3e5c85f514f849e453a8a9c2451471453e1228a26a28f234412388a4a2773a3c45f5137849e44da45cc247110903de07b8390916f32d418a8e46913f227c45b487391720ab443948b990fe0a8c45c5137848a280a44fc247113d44a6457824711b9426e127909a826f194409b4c5b98b6231288ed129223a229a894c245049e28b288ec24711b1316e12388a291b7236c62d8245146d236e62d88daa1e343c4127824710e143c643e8245122142b650b82451185426e1228a18a0fb0c4c03c48e5854a2392483c2a5122d205e152878c82d714a40b5448f8546205a0b5d11d09c641f40b583610a26125c86f416ba0fa05ac2718361091e241c4aa891f127a15d421184f322a618148a48957225224a2483d07d09c60d842478906a0fb05ac279914f22ba067c301907d12523f144ab507da0fa4552247c29f091d241e0b584f322aa457439089069f33451c2f8c4e309e105ae271816b06c2451c278416b9f3217c4856911d00f6019484d8219226e0ab42f68ecb158e454c77c90bf0d3e29dc0b4816302d643c284dcf99215a17c4032829f055e44048b54f998be22b14305819914f23f1456545f18be20ab4856807b223a3e6410c913709c6123c28685f10bda426c1a984f108fe0f9c09190c51d9644e42588e511a253e6685685f100ca13cc14f82af1f32091c8808a009f33067c83e8fa713f917c6856807b227617c40cf911d00ca3e648a1916904a644ec21986ff0d2a091c51d9015141d)))) (q (q (ReplayFast.packedGroup 6 0x44c15190cc9cd7464414f90cd02260ac48c747df8a0a39aa3e4c7df048e1f227dbc4e309ca17d27d8c113054e3fda7cfc0ab09fe41a27b2c769048a1f2275ec24d1d793c96285823c9dcb3b944804f019d122ab277ac4e31ecd222e445824512e90c762bb8115063a3e1a772c24b10f93af6437824f12013abe468824b13bd02d616280b5012a062a6bcc241049622923d1c7a3082907c67578d7903e23682757c1fd03ca373a6e4cdc903fa07946eb4dc99b5607c46bd4db988ba1d52675c1f119d535fe1268241049622aa6acc0b3015a0ce26a9cc411aee07c46cc4c4183fa3722617c50702d52d1623a8b44984b02c411f4c178b1243b249fcff307de0e848b8893f079a117460b4377808e0b6430b861506ee40f260bc3f70315301627583f50675300e1a88c5897ef116422884d0866b0fd419a4bf595b20d44753800900162e4418744db8456136a4acc34705fd24fe1f783908c73063c04d863892570a8c12390b082ab04ec0aa46f985461be2477c2031d79135623b84d4885310a47db487f8a92098a13fc27f10fe066c4ac85ff11de3c94804427f9ece2564283895509e609fc481824d22ce462213fc8ef22ce09fc495492188a213c213fc511127e141c4aa8609084613cc81087430e961d3c34a870d0e461aa480a851b22de09fc250829f21d624820afc53701c6411a06aca6112a9033e067815f01a92f6e30086a30d4a1cdc3918ee50b252f36089865895b701d456d81ef16bd2bbe2ff813d15dd18ce0cd824f014e18cc7d84bbb8bf640825d7c1e703d2324a5d0cd7f1b712e5e72a8d5296f706f47fd40f781ee2b8a099c13316db065c7e04b6981ca47825b1c46f03652cce273833a965b065c8e0404f8482013a58cd0d103152bde2f383d495d311d42378e4495cf11b46ac462f805e06e4317809c8e8f0aa44aa446186463d9222ac46108aa13c2373c45f08a613c234bc457089e1342348d0b319e11866161811b2152156e2bf829889b718640e14189891212f208bcbbb00ea2e840c484db15ce01140f78b19022e19dc5b444db9776136c0c48ba100ea2c645b48691005e07945fb87390cea197c0d844db980a2c645748bbb03122e845b486fb0cbe19d411284db0e722fdc03a802f0ab601445fa86630d0207c43738ad90d2d1b9e83c87468d2f0304128851520991a465b4802f15d201d45dd855b00a210ac5fa455b974201d40c481e504cd10ae1a89082883711dc8d143b588e6156c748418980ea08ac5d0417989fe3e7a027c2a1037a36e2003c00716f5012e0d4808b0c29001e0038b3303c614b48be80071666124c5e681e5172d001e0bc8af7084e10ac0c48c03000e1b9c612400782f22bdc0c48c03000e11cc1788c40800f2cb40bc8af70312300c60c8c17076a3bd41788c4117b600bc74886650e3a199c31f865f0cea023416a81a508362db4003903b020a15848168051009e012c0c6814d0cae05bc34b86911ffa150c80a8f01175d0626596833f16c630920bcc065031210940bc842b01b60da2607c473181e46025b6c0e301c22db2599ceaf16652f6e29c853716db2f6c5b68c2e968717f45a151ff88fe413233bc08b04cf099c220843f0cee0892133ce9104ce197c2228675044947f62378203160e3ebc57f426784ce3a428fdd0b3017a31620a3c149028d446e04d8aee8e930ebc55546d98db20a943a4873722351a2e152868aa3f3124482151f799e2296a7e5cfcb0a4947b616f847d23d9051e0a380209d7f0a9c75f4fa59f4a0b2a2ddcf93059516e62dc85bb08cd2b961ca8ae4a3eb139c8f9c095067544d60059134a3e30f241d083ef20da11741c551ef89ca139c20151ed89ce119a8f5c3a31ee947a6211841f012213841964a7d8846108453e51e781c209f47a14379883e108429b83789f87108c2108fc2a3cb08047da51e3883e1084071837aa3c314f412c425b88ea096a7dfc02500ed3e2e2198fbf078d19e60d486789d170b0c2bf85f49be313b47c54c5980c631626f5c57d0b59369e74581e0991737ac6f88317191536766948d1f062e0c4c62b90b51a3531d663a8d9d1b4d316624e830e8b4f31f46628c59192211cc01787390b4e06e263acc7d18e60c4c63a51df98920fb463c502d88e640b22a5c0b903bd151e2a585470be947762c085f50a960f528edc47f1d4d476659c80b50479475e1d48f74a3ab124c0ef51d38a8214fc2fa51d1841e021a108c2111e5d3d4e0558f52a39f11dc26851cd8af615e423351cb859e05a435186431fcd472627c8f0aa38f0ad41104f6983363da28e2c19b00da092c7b4cf6901a5470e127916aa38304542b98605059e1a8c32186f10e6e3f3c805839b0b213f9e0ca8fe6a37b133c110519786620d72772c5d90a452fa61568ee48dfb11c437e853917d1453e8de89a5048a22628a3d14f228d36fe8cb8dbf040207d46ba51a9a352271a8afc30b22be46fe24c85f4a36746cc26b509b8926085a62dd09b18b522de45b8e4ea37b093c123888ca3771ba411f851122bd37260f281f91b9146e62268ea8a36f066c16651b59b4a0c4c6d751b3842e124c26851b188b213420aec4f702b946be22c805ca35b3854717839d1a8d465e70691971b0946ae70a8319193546a64f084b113bd469e5dd8185830a2f3a8d2ce151c520e646a3433589d60cd28d1c49109a5) (q (ReplayFast.packedGroup 6 0x349238accbb19820c4c665470d886e339a37ec19918611b1616e82df1cf1187e235861f0e290c8e27c84f70f1614443ca41c3833244ca0a0c4ff1fbd010e021814103861f020b2c6df0d8a0c8c0b28f6e838705040e186e68cdf17c41ae463b8f2a0454422448f85b60b7416f8cbe8387070c1b2876684670bd473941c38f0a0d7c3dd87b90466070c3e1423387ae1efa0e1c06f032a0ab487341418086050443387a710d60ab430281c30f060d9443483d71082217c258866d06c2212a0e1c6e706be212c3d3884121e60f5c42f4155814e02946fd4141808605041eb81550f2220744138b41104505562ff81550ca21d348104155808605042ff819102aa1b9c810874f0d5205641b28763055a1dfa0a0c5ff03221e7c43282ad05961a8439690211049010e0a086fd008617f40c984350e021cb47659021104d050637e80430bfa064c21a87010e5a40843c840438f0a1f0c02186430e06428a021c6fd05ba0b840218ae31f41010e24781990bfa10d4381873700863ec43d840438d1e0664021813102261ec2021c1990bfa10741ca8027086a1bfc385804301be041431d82d10f6a1d6c3d8814118363ff2021c027072a1ed46ae87b10e1a164c8358bcd1ffa08cc24280e1008607dc0e181050c7e19ba37ec39505b60b7417087a710d606643018dbf086a1c0c321868f0e6e1cac7d08ae310362104153906b1f62433c77f8f4702621bf418b8e5c9dff36fc3018199054e3ec48678f470262009c2358f1c8e571cac09d882a8e571e9c0cc886b0c0610d438187370d1e190c1ca82db05ba0b8479980fd1f420f04571881b10820a9c8358fb1219e12bc7a38539062e0c642b08e5d1dfe1caa7d0c42d07cd3cce0cc86031e6536fe16e82e1022a044c6df4f478c060b7417085911e8e15d46df47f585ba0b843f48ae30fe93e7e16e82e10fb22b8c3e64d5d85ba0b842b985751ab93e5e30585ff10cd3cd63fc824710c13b261b383711cf302cc1ae4e6b85ea3e3a734c609048e148a733c4f709f237ee42385110ff137e627c88488e670c8c3994ded9d9240520c0c1810be92d1e23a8b469baf2d1c1cb902a865715fc14b42f9834a00bc0468fac85ef14dc23981a500661c94071865f0cd21b8c1be837f05ee0be432d832b0c2919de01786769bab1f6417a87d495db11c45764b8f8c121dd43b184f7032e2e3a6e6c48b1f2d37260e382169b7f206c571885e9b6b31046df4dab87c22c541ea4d81851a077a6bdc2dd05c2044c08a881315c621626b4c2dd1cf135763d88ae30f7d354e2d981f09a7734ac66680c91c5d055604d81548a23144416e82df017a0d72693ce431ca60e5c72c476f9a4e092c120876e9a4f1dac12287ca9a4b0b6c1708d251cd20e6c6ae4d2585ba0b8468c83131cee0e646b14d199d060e646b74d059cae0c646584cef85ba0b7c282835c99d70b6c16e8e5e99cf0b9416d82dd1cda32ec66fc3171cbd308616e82e1022604546104cd98646210a338c0bd0ce130864068ae31099047e2bf82971e82047a60cd1fb047901360268059010e02c45d38f5518b12e9e7e89059047d2be62fa83fb0691275623e8f248d7f0ac42ad404d809a021a299c35116710d262a3839084cf09144cd404d8d7e01348598267169e14cc67887451d11099e1b186bf009a099c8c88ecb06911c4624c858920851afe02690b300ca099c35f8b4f0a6633c43a2871106ca46441a49101231d1c463a289f111fe44044d946bf86c20d8c773426784ce01348598c410a662d3c1b083e68a670adc28cc5890a9d145e0c98f328693466c4fa4267809a124479a404d8d7e106c02641f183263c9a026c349009a07c413386bf00b2306403285a9010a3fbc01c85171f6e13c47a683611cd63b9a28bc223067e045a1a4c1f1069101360f8804d06931afc859806523220d245a78cf1231e3f041ed8ee6869307c435f9191216601941b08ee7036a33c47fb41b580b23f8c188404d80b22754610804d1842339c2c68059010a3fbc01c8d1919b2168c692839d205a14e41328d04809b07c40da804c84cf12642be9042836b1afc02c917f2166306417980851fde00e414f858d018228648c88267069201d46e68d7b1b6a06d423a808b0b4616a42ce86670cca0b946ec85f50c621c746ea85630b5e027421b818d1e4e3b9a1a4c58d091208bc1158ba71b0237b45d48d3b0df611bc2d185a90b3a19943308dfb0bea1c7430d839d0ac616bc25d855f0bf61714299871084cf269428b8519032e45bc35387070dbe10d41a489a306c22672026c1f10d7e030485980591bae36ac613829f010a3fbc01c8e671ad2096c33386311bf2022c1158267013a26940268049029e053457c916e83e342cc0f88c211b91310662090c11aa5308602c8351061e115c7f5833893ab008c04241f1a16630844ea81f0984301647f749d783e237244eac33f13aa079467549d599de07f466f46bf86c63d3481383650d7d1b0619f8c208d7f2d3c1ec8feb169e420c859806505e6349c35f899b134626a44cf90091f42444235fc6c1139a275c4ee8f8f0d7e4022360c60b033e3e7c21a89c513aa1c0c36090089a4f2ce46e481f10482411c1e4833f05ca28744858a170bfe0aa420c8d271e91411e120890d1456289415491031aa6044c15889fea0130b9418d4ffb87f60efa7fbd18f1f83) (ReplayFast.packedGroup 6 0xb6c00882dd0d8a18942678e1101020d94798879e8c4b189c09b87a106461ca4312879e8e53189c16d82df085d1c1629b80370ecd1b1631381410032114c16d845b00220b7404286c509a63842362c043026e1e1c150878d0afe0b741708ae30d8a0f842b5829f0c1a1b9e29685ac8d8b117c22d813708a6118c16e82e10f0e0a843c68ae30f3205040088019010a010c16d83dd0f2e1b9c382835f0f2a0bd436247058dce04dc3c3814100220064042845308b6134c3d084b5086e332a373c13708be116c229846305ba0b843c382a10f1a2b8c3cc8141041601c43b183610f2a0bd41b284d3086e35a2362c2e5196d1aae2508e108cff021470846278c4e1aac09b824b0f0d189e313867e8d57189c02181370d56133c14f801900221d3a355c763049e1e8233fc1370ec518ce3c382410f15189e163813708a6117c1e184f0895b14441b343c386ca1e443cf86d90f4d0dd63b9819b0c1610d43e08705105a18d428886ab0fdd05063c98137826e050415487d2828304dc1ba804302820f74229845b0786134c21b82a919ce1f5a1e1c4ad028104de319814106ea0a7c1e18403008620ec1b0884907b6216c17a83dd10a608842d08136880746f402143c38c66010c0cb82a302820d841ed8375053e0f0c40e8809106220b43da811509ee37243f7824701562e2c33f82370376085a1e1c04306ea05041ee829f08c6007c1e18dc904c6100a1e1c63302820d8416d82df07861fc4123842f886e2cf21e1c14100860a8c1ba83dd053e08842d083c30fea1fcc17a8137886e04dc67543c386ea0a7c10b81bb032e0f0a201c043003e004411085a121710f0e1238f531de21a7c7b54141853e118c00f81410806098c1e1819908661c0432582a30eb6201c13c80fb0f6204ec7b8440382821454319829f0086114c22d82dd05c209ec571857f07c215ac0cb82a908061f742698f9f0fa616b421985e30dfe1b1436b8f231e26387c7ce8f5e88070a7c1ba822102820a7c1ba81970806128410b81c7085e091c3f688031aa61eba217cf590865100e41a84030942399c28a8217038e1fe479a87288807010c28a82db05ba445c79a8e1082830a7c02182dd05c2100c571857f07c215ac0a082a910c2128c3ee414183320b74170840315c609ec319829f0552182c31387e11f3e1f4c1b181151baa3c4c0a0842f0f961c0c37f85070de21b5c84685d91f3a0d32313c04305ba0b8457183e10ad615fc37384a38c1a133c2d6440386ea0a7c02182a30f8e46f440a43c38546204a1bac633053e0a8c00c8011010a207c10c83750786100c8708f631029100e0cb80430032116c16e82e103c22b8c2bf8f970eb616b42f1860d0d8a20ec42d88490ffa050443043c386ea207c0088019010a18cc15183c321c20d9440a43c380860f74319836107b60dd40cb8065094612b442d884910a61ff420183c2895b0d9431944a386ca20ea1bac81f053e004400c80850c660a8c40d882300860f741b083db08c6007c16882db05ba0b7c17090e104c620243ae880f1016203417a82e51cba396c7308e3506ea0c9425184ad0c4e2da2411c0430c1e14540088019010a086422f845b03c215fc3ac85ac9037145440f8011003202140cb82a31036204c73390e11e6a462240dc1971036438479182470fda4004401481b854618240cb88071f8a206a3adc04305ba0b842a9856b07c20f04571875b10263f6c40d481f8086004400c8085099e1b9a3e8cdeb07c11f1e15182a90f991f060538ea3201d1e0e5d78ba08c671f1c31982a90ed601bc3e946338c661f1c00c80110102114c16d845b05ba1f042698e1f05521e0a3e0c7c70c663ca400c801101020a7c02182dd05c20a8c154876f0f9a1f4c64b8ae3032637540c18cee8c671f1c00c80110102010c231845f05ba144415182a91e261f343e88f9f0ed61f4c05382f500de2bac31987e10c1a141c7458c97058e1eac2de813b025a1f747ca87c08f8f0a7c00c80110102117c26a82208f8714dc6eb47299cd21ca43548f6a8f7b0c646f947b582761ee23b3c39720591d3e04082208e5713e42e741938afe0a6a09bc2dd05c204dc1cb8e76826f0b7473d40438e9e1d9c0c981370e56010c23184530ade1ed42ab882a8f6b0b7c21b8e808ecf064c09b872b0086118c229874f0ade20ac2ab82db086e1d9a2c8c575054a16423bfce511a211d6e16e82e110462b8c4034193826e010c40f41378326010c09b87bc8db340847838f4e83271cac09b81930eb617e46ae86d90f611d6e0c9872b0aae04dc2318453008615bc16d875b0efe39ba3adc43705ba0b84571875a8eef3a043b3ce6f067e34aa357c1950d5d1d6e02183e288071d6c6fc87f083271f1c09bc7670b66010c201841708c6114c2b7872b026e213c0c9877705be1b9c691835f19b11dde04d86e706ca1dda0c9c7670e5617e4021885103263f1209bc5f905b60b7c17085571d023a1473785c3067e0e6409b874c8ecf010c42b872b0ece1e9a201c74f05be0b843da85e7086e100a3dac74f0f6a1f0621b8fd28f6b0b74170817b07aa010c1f247839c221f4a3bfc2e50f711d9e30282ad21951d6e27b84ff0ff91cae395874f80860fa2395c72b06ca010c42a883d0efe0b6c3e1809b086e438a395c04310aa118c229883d20ce15bc21b801f05b6004416e913f0216))) (q (q (ReplayFast.packedGroup 6 0x4dc0cd91c30d463e0c321863b1fce1e520a0c0690c121df409b8141106a1dec0aa8f6900de1e7a0a0c069026e010c00c82db00220b841ed83dd01020b4420182b5043a16840158793106220bc3b98197022a395486d91c2805704dc021858d05b60b740a088b70a6e0b7c71e8d930056066481642df826e0b6c18a84371c85087620180190022020409b80430b1a0b6c16e821d03760b7c3138c751c8a47f471e42df80d204dc3c987ef0ee6065c27c8f0b1de6470a168c04305b6116c16e83270b560ad415890251c2231fc3e98809037a1fba11bc2f51c7902160f1808501060b6c09b8e0305c238240f180430b1a16847078ee30f863612042c2b5008501fe30386fc80d70c5c71e406980d201fc09b8043056a0214035883b101208840328841046e17fc1b283c3214220d2035c069008601ac03f82b5010a086474982211ec608de00c8011010101ae168823710c20dbc2888e8d00d508de1688085046e010c03482b50c4e04dc00c8011086e020465842d180fe205409b804300d20ad404282370c4e08843d08113219a1d9c1ed8860846f04dc16e82db008601a415a8e3d010a391424381e30b1a3644574902e810b010c03482b5026e0b6c26785a11076021472382370602353416d8043056a04dc1708e4105be38fc16e8e3d05a20bdc6c84301808601a4267823710a6021415a813705b60ec4721423785b6010c03482b5026e0b842d08395172e007c008810a810b010c03485a1056a04dc00f82db00220b84042839502162e5a0ccc13705b60b7445b8397028102160218069099e01fc40a885307b20f7442d88610f4215dc0cc80851f0e1bbc37f8430810b01fc0218069099e20541ec885b02321e841ee8861107604dc18a90cc810704dc021858d05b60b747068e031c0a418c6c2406980320044042807f00d20c0404182370032116c0ef845309a6327211bc01908b6077c11b8e9d0edd08de00c845b03be04dc79e82410fd20d943fc860b214218ca041c377064a0c04034801900fe116c0ef804305b6004416e82370756020c1ba43ab8032116c0ef83631e7a0d941d5806b10250eae22581bd0755112e03587f8875701ac3fc813700860b7417088471ea619f4321868f201a21642be83d50f3e04340cb8134846f04dc02188090ee60d8c79e882d0fde02ac27f81bd046e19f4778868f0d3e4034384883107b620d21bbc45308b6134c41d801905b6004416e867e86eb0c9c2d58e10864f04dc6494325802200640608083060201a409b83250496324c12580430b46004400c80c10106010c00f82db05c20dd441a83dd105e042c65c43258022006406080830602010c16d82dd064a16ac1258e10864b01a400880190182020c22d813708a60b6c16e8ca919560c4c1d58cb2860301a403f87e10f9a0c043b587d3026e010c3c38113032a1d743ee83db06be1f646ea831c86030d943c38113026e43343ee406b826e2d32034c07f026e0b6c16e840300d21b9c03583011c7a14b431343018032116c0ef8f3d06021d8c032814105ba0d8c09b804305b60c5418b8dd51c8a0f6c2d0848f116d0c0609b82db05ba371c18a8dc480d7006422d81df1e7a1f4c404804f0fdd01a6201801900fe116c0ef804305ba168c2d5844b10761f4c3c988091e7a01ac03487ef037a0c046e982091b790c0641d8f3d0fde0d8c416807f101206f43b082db064a0c9c6e7846b06010c9e03f8809037a010c2c682e108e20c043ad8dda860306f409b80430b1a121c25c82090e263d4c30b867d21320c02192c0430b1a0b4416d82df05c237646ee8de11ba20c94193848708da12e438983770cb9112e02185ab0b46006403f845b03be04dc16d82dd05c21ca41b18f3d06ca1d3c3b187870faa1f743e687cb02f21f641ec87d705ca112c7a583171c251d8e039878b037a1e32247c13700861e1c6ea87dd0f9a0f643eb839b1e95112e03280430b560b7400c807f08b6077c16d874f034e168c2c682d105c2123c72e8e611cc614dc0fb848908d61f5422584ba8e9f441c7fa83171b951ca63d080730fc101fe02182b100fd100e20187870e9e1e4a201c4030ee601b43e9440380e601bc3b5407f880601fc373c7e10f4204dc00c845305b6116c00882dd1076021426980730d8a32a203fc40300860b741708ae30dce1ca40c98f290a2201fa3a7c0710ec51ca60c18cef05ba0b84571807f80fe04dc16e87910e521e1c3b587d31baa1d3a394c13705ba092c3bc87630eea1ca43b9479180fe04dc16d82dd22e6324c3b987d300da1e4a373c2dd05c22b8c1b283e1008618342bf856b0dcd1ca603987288eb714dc64c474f80de32aa201c2dd05c22b8c20187a10eb61d9c3a788610efb04dc744474f85ba0b84571885b026e010c00f82db00220f741b0883b10a621240a082f50e9e38f23b3c85b022a065c09b8065026a20ec32086ef0eba21841b08849211a17347c8475d826e43323adc403003200443be808108061e8416e82e115c6216c08a81370eb621843058f9b10751d6e3d081370086007c16d801107ba20ec429814100de32a43a7c3990216447a394c2f51955100e00c80110806020402182dd05c22b8c2bf84a30ad60d941f046c599560c4c6594627826e0b74312c315063239320a0c13705b60b741708e491c820c5465741378c4e050409b80430032) (ReplayFast.packedGroup 6 0xdbe05b80ad06dd1db602f805b03151dae2358ea48d57431c60c90b28a8335b46b8453f9b1e38c41018c9e8a570abc355433786720cdc275840680c315bc030853f0a8214aa030d1b10add001e0038060892b001c24a4141800e05020aac00702a902d600380b48ed3001c7db4767800e2be21a4c00706911d960038b188ec7001c75a4761800e21fa3afc007127d186600386188ebb001c8ee4547800e151a3aac00723a51d06003915e8e6b001c6d3459b800e166a2a4c0070a9118ce0038ff28beb001c77545bb800e3c62295c0070a5515ee0038eb68af3001c31940e9800e03a226dc0070be9062e003818a884f0a7c8038e75230910960c885bb1e7505360038547211104160038061061d037e06f814d020901e6330861b00f107a601481e90e81069e16b81a70122136a003c007084a109c20a44fd8926134a27dcbff06790d36017902c8647006c1c942ed896212d44b442df80663c1215dc57b0af21bba121c2ed05d6002476a41bd87ea3fea0afc5690aca119a069c219010d01c6095815e809f1cd416e834d048606bc0d6807110521d7c3d985ff1f561a7c77880d3100a013c0de827304e236dc6ba8f0b1b8234dc23984fd09f6171a069c1af035a305c410878f022a01b41548f9080e31cd416e834d048602940cd82bb0f8a0c8c353863700e2034a15dc34d03361cd416e824305be1cd416e834d048606b404d8ce119da06f40f382bb0f490d3639a81e3069a1e043b2877103220b7a39ac7550e691d6e2a982788eab115400b81ad001e14b47dc47358ed21ea43f187350f9e3eac8b486a68e6b0b7411487348e9f044c2d3473584823d921a6c34d0ed116de2db873280c30184829465581361952394c0bb004105a60b481348e3f11cc1008b59071d0006000800502050dfe071837e898717b42f185ac869706941a544c18926084c269443f898610fc2604495892a46fa008c0111e491c3e00889d48e1b00447ea4709802236e22dcc0110b71051e00881468dfb00448e646ef802237c2373c01117c51b660088bde8d570044820468d80223eea33fc01120bd19f60088f3e8cf7004480b465d80223ffa285c0110a15191e0088f2c8c7700443aa463380221c7a314c0111d3d16fe0088ea08b63004474b402180220082233c01108cd0b6e0ac8fa305b5059627b85fb0b6205943a685be8c4f00cc164c53920590aee16e81af035a206441487c50f02065c60b813b014a0b2442e82bb0d4d172e0d781ad05620caa2e4c4b317b5171e07085390c51169e0cb86468aef00c4674418182fe060229ec5ff0db10dd60cd83748a4b17fc8db452389f239a2288c34d0f9112e60f28bae84b700dc12d446580ca40fa130c46504c1100e1c18402895b3f9456d448f88ea2b9a240c46f23c911c61d9848088c7066c8e1445f855a458222dc5fd21ed04460d5811088a7063429242618b060982225c60521c9100e22c912087870ab485f41a9835219ea1d5c2a30d190dde3c18d751b0a07cc6374375848a0b3a1a6c24105b90c9e27c824723110c961518e88864717fc8db8fab0ec90c060148adc857710847ee42838bfe4082140c2b905760a04141870e85ef169c66742dd85ba0b8688981ad1fa23a741b542dd85ba0b8417b83650fed0bde40087eb0b6607c43d642e18f5a06443b6809b100217fc7bd87ea85bf16cc7d442dd90021eb416e87fb0fd6064477c85b30d421cb430485c485bb06bc0d6829f0f120ab415187ff06561f9a16dc5c90b96171a168c18d1d9a405211bc2f50dae1bbc1a685d9211908761e486e8833341bc39a901882ab165c2cf85f4828314a429791d2826f11d42368d8c826715ec24f407180e21eda042ccbd194e14f466440839afe453a034ce8913b9010e0918589218900ae757824f049a225200fcebd1dc9006623b84f080230b7422d82db08be114c2318043026e01a400c802b049a004400f83dd06c21e4c3ca87870f2e0ad417283db046e1e6200fc77d003d00463be8011003f01a40158515095a3cd2008c083002200641b0804307ba0f6c034802b049a04dc16e884d10861f5c17a82b5086e392a008c01f00860f74008810b00320d841ed808300d200ac126813705b60b7417080850f7e1eec3d582f5056a353c72483991c79021604181372256040400c836100860f6c034802b049a04dc16e884b10be1f9417a82b51a9d020e3be8137008620d41ee882f0f7244ac420402b8efa01a409b8043005620d41ed83dd10621e4c4178115032e45ac3518643026204043dc402b80d204dc015808322d606443c24083805601a419186090d4a1c8c29184b5010a1e1a015c069026e065c8b586a30c86010c01583dd07b618240418133026a045461081010f7d020e09b802b05b60b74032807322e6010c1ee85ab056a1c343eb402b80d218243be813700860b6c16e8e670f3e065c6bd916b0d461a943218723026a148c039831706321f7415a8e3c80331df40348515026e010c00c801105ba020c1278e8d049a1dec3b985110ed60f6c3ba82b50ef2020411082f50b4200ac655408380d2182409b8043028214440aa8773105a029c5cd87931ed247142508403056a020a0aac1410a2201a4304877d026e05543bd884703363e0c8e1415582821444034813700320b6c00882dd010205543558b8e82ab010c1ed80690c12)) (q (ReplayFast.packedGroup 6 0x2d7a3d4c2a90542246a3d3c85900e9005e29680168f3b3a243ed47418c1a16b22d3c3e7102610a21a7d0bd2319005e00b8179069e14a40bb84270a5e13bc276874507ce23ac3f387a9085216bc4a4434f802e05e43a288eb0b4e36d43f38e89069d169e7b19022869f203c4a44017802e05e421381770a5213bc276860d11d6169c0d686fd0f66136c2a9856b0b5e0d3c7ec8905138625ac77789e28b4f05e429488eb002e109c0bb836309de13b430685a70e82154c2b5834f1d122d0c2c0c7e91209005e0bc852906c613bc276860d002e15ac20c85808b4f04cc6da87a90f6916060bc84ed09de38ac8bc8feb0f6a0ce47b1902310c204ca00bc7b3002e06bc7878278869f20d43d3417986ca05e20edc191129105e60ed8363211605dc0bc852d0a5214bc10d81ad18b20ad445941db89de05e48a182b504e2099413983e907ce076c1a791190c8d0d3e8a1817903b60f9c1f48e2b041e08541a783bf07920e0c43f434f82f208541f3914303b60d8c47583e91c5613bc1078f3d00fa01ec032829f074210540a383f901b2035c1a785850dde16e42c08550869f0bcc3cb8223022e0cfc49d82cb1f221a9c08986df14020d3c52743f992a6249c2d9894883b71e74408856d10c505e615b8f6307f20d8c8458177228614a43de85af0b3a168c2d5829f04e223ac0ed83d902f225242d389f300e62a4a0edc3e108323dd43d38c9d1d36076c1ea8efb07f622da3d3c9f311fe2774895896487f3408c8bc8feb056e16742d5860d228609c42778e2b121e0f641b1852916722d3c09986ef07f221943e643f98f4e0fe40c0490f8b4609c47f58e2b08320d8c59c88b7922610644878b3d127e435448e45a7832e169c45b89498bfe3e920bcc1791265243e47f890f128209048d6493f92e609044b2493b8c0a451249bc5ff17123be248ec9dd04822892489ca17139a090459e48b7946a09044f942db95260b6c4c247db835a32743ed43f987f21052459c4ef09da0f9c3ae84290dde204e2f38812916301f42d885bf0c660f523eecff1077d150679087dd1e6e150243fc5850ddd21ae319834890d307ec6d748678bfa3c7c8884865822e1b041114861809a2cf242fc6c116512176129901490b70c4c72b478381b2035c0c544298852136a07cc5bf01f107be25c8d8518e207bc6bb44b98f0612e40fd81f9190121665db81e516c9215e3b681dc90ab0f9c1f483a715c5214e0c882ce90a3045409a82370c811e461f385891301140e01c86730215140628085030f21213e0dd81db0b7701d42dd484da0c242cc808830a89d7136c3b38547037a13aa425c2a9055624da424c17b012e18a2423c277044505260a485bc908b03947a14843828e47ca420c01b167120f62bf87690fe5169e3a7891d0b4e296241dced1036d20a64148e2c906b23fc15189b290630a8c4d740e981d2042a213c427200520be1568b2c905b205c7d4482b8eaa15ba414cc9b062e387201ac03519a116162c2849e8b4f04542d34827822a0f0a19ed19d062633ec19f8e1a8087010c1f34071812a051c19e4027804e01c2275c4eb0b7920965a689cc823f0ac45a9811e90473cc44f94797800e1e5c0c547418bbe37ac3a0482183b62dd40ec481f822e2b8418c8bce8d6b1ad449b82a5123105e648e893b121e05e44a4481d954e3ecc51d481b8b060a6240cc8c7075622ca40ac4e50b79204e77d8ff107a91f3e44d806f13a11f363aa87cc8f531f3c3f187db1aa61ea2407c9bd0b6627ca406c4e50ec5164e30085929017180c2fc8ac69013243c7d9893a900f099413880f8820f041c0104805856a128a401cf410b5a15fc0f048018c660e4a3ffc1470829047678890c5023a09e23dfc0130f7d1ff676986e8830f151c78b417782ee061c06d47fb8eda07623fcc5bb0e691a2e2ba868a8fef0eb420b47f58b06136a3f9c2b102be16b23f2c7e518a60c6469047f18536099414e47ef9d1227323d1c7a300411fb674d8ba68fd721bc151888e8fd30a8c4dc47e7920a27e476589f28fcb345c68e831718a11f867aa83688fbb15041ce8f208fb321d415188b0885310a42c284668fa31f441f447d7962a0efc1e583e68fab0c6466f47d3887a0f9a3b2c43d086e0f5c3b247cd8a8e0efa3e5c6331e2d1f264a182a314a51f1e24a830e8f8b1f146af8c69062a35923e2c7c506320c4c63147c598c20c5c6ad45879aaa39641cd8e528b07161c2c184668f8713ac26d47c19b2236641898d928f7f006c092476583160f943b281250c660efa1e9c3d309b51ef62ce85a909b51eee6278d09062a342a3dcccf107cd19ee2d8867b012d1ede50282a31225155664585550f7a32322aac313062a32421c2c3850aa91ed6306815f0f671bf42d647b1a30e344a3d7c57f0b591eb624d8d808f5706ec03a854905221da423347a7882a10642dc91088f4b06ec03a818b0c521cd23d0cdf31bce163c6fa45df8bce177c2d6479f824a062a3ccc20f1ef11e5e1e8830c8f2b0abc1ef479389ca15ea3c8c15f09851e3e2dd81e081d703ac010478d8b7e0f523c5c0950315101e0a384068f130f643c3c0ef0249047608e826281ab29848b180d48f0b11cc7da478191460904449477d805e0b223bdc40109d60cf23bcc3ff03011dd610682ce8ee716e4204477188ee413208dc11b01f11dbe8518ee917d1) (ReplayFast.packedGroup 6 0x6164048fe30f3101a62ea8fa8808720240438069008607c40c280d71276139c00c80871fd6202406b818500d2010c0f8893b16720d84826844d11d63d9c7bc8db510c23cc48c484f9134507c62718926830b010c7f588090a6624b459e4043810e01a440484d71fd606140218b3916660d8487c83e90e8a0e5470191990d0e3612021ccf7167a10dc0218744830b01a47f5853319ee2cf421b89230e8901a619e82b10b1a07c47f58b3906a6021c1b08b3312560a7c06c8673101209cc138877d030a16a43de840107f606f43b0904d0bea3514034844d1096243c0ee83f31e0212d46c6477d89ce1352293ca81125e284c2188a42867b3fac0f88b33010e2ce41b0892b05bf43e415b41f1927e1634495808704e624dc2f985270f4e099413882df0efa0cf40f8493790122cf4495808701ae24da49fc92b167a0adc21b804380862cf249dcb3d126f0d7458e493386a22e4483a492b9fd620242998b3d125624b621b8fe320860f6420c492b967a202404382b705861c44491836108723d343b484f092471c44161805922fe021c40486130ed213c422690430246248a493c5270eb2130a491c7f112433d9c85947f585861fd248ec2a90542248a3d1c8b321751e765688627036110260a38409012e1e8a3bec79d19f2361c3be8dfc922725f4474898d086225c2487c26503e21a1c6968d8320ee363a425cfe31e3608ea40dc81b049a46823a3c57f0749015602a8057032636d485d42ab8556212c48042ab85561d1a269c457089e134a43fcddf1b6500d601880348c4f00bc0198cd688272a0412689c687e721fc0f58d491c62189c70042df872a46b46a2843707c20fcc209418580ea2f3c08b818505be2d7a1f9c3cd07e61e0a47dc05922fd22de2f685e90aa21a32459c247132e0a8c47848b19dce182c7a491908a1f130c287815e8fb7091c4d447a98f521f6a2cfc5970b3e1da43ac451185c2144216fc48903d60b7c5c6802f19a521fe69b8dc10c4e36da384c5650e11219e758903890c741347f642ed85da265425b896690c3259c4fb89ef1aa626fa42ccef509e1212e15689f4906b0a3c13c48319096464a40ecf5506cd204e1268247102626744d383d702ba268240dd1a1048225d2409c24d048e46844d489a711e23e344cf4811831a0404329480f9df616ea405c6050e1a279222ec45d1241202600b80868fd3152412f479d8d0e1e746c447a79c32389c19f8d008f3b1a1c19f8ce08f031c3c3438e6c8e1f36a46cf833f19d1009e1cd80268e1b0ab4885401185c20042384c2e10e1d10c60cb84308db3139400c40df805a037a2c8c6050b2115362a6870c8daf113c38446898b121b6231dc2e10c75079e0f387a68cf31804405465d806e40122ddc1bb0b75191e0c68fca8c5317fc7e542f985ae0be2218c4f91255055e00b815688070b5c33c43a5a24a19721b2c3a520ad0b7e24482de84bf13bc00b804f0dde191c24f411f9af2047a0f8ce191bfa361c3138d40823f2254122899e803b092c3c0401786ca07c400b801d04be422c35f401d8a5a005c0f8825f003a45e406b860d058620f415884311da6047a1b1c8f30d122da214cc299224a18a216dc40305b507c6276801703e2422c12f84ef052a0a7c296801d0f3a13b400b81f12116097c277852f0a520d8c1618583053a136c62c82c30da70f9c87c875d0b790a5640d81ad05291a461a08a5f0869169e30a86ad05d107c612f801709da00748bc84ef0b06429429782c30a520d8c7b183e703e2048c60b86ef2166169a325c9e1055a23ea12fc4ef002e06bc276858304ca14b412f826d0e8110c60ea8eba88070aa44a842db93e20ab447f425f9ec609942778017035e13b42c1801d04be191c16d85bd07ce1a4487c42db802e0b0c29784da84c31504034401d802e0abc00e41f187ce100c1f4401d89de13b400b82c303e201f4296873f0b060b6c0e786ef04c202b488a83630a5e14a426d801d10910b6e29690de83e313bc2769131211614a42c1852f10360a6c0e787aa8367102c1d4877282f32a641568938823b390c72583151961005e2968f63002e05e411080d701b214bc1b186d309de005c813807d00f6019427681790e7e06cc10c81bb07be078403a845909361e3c2d783e71162006c0a4818b021a0f3408e855311d619ec19082db11ca29540f884310dfe1b5c40e82ad054a248a16dc8eb1d1224dc3f4411d82f206cc08e83bf11d603ec16d88e514aa10c443387030e02190c325812f1e7624b23f4c95307862b2216dce431c96395c18982da823b04741f346d387d206ce00b8179099e1cfc15d84a303660b1405881410e1d170e1158de48367005c0bc84cf044206cc00b8179099e1cfc15d84a308e213b41b1860d0a0215ac2b2821901b2035c1f081bb18b201d426d88b10b5e05242a98277012e23ac19087e9101e10648cf82c70da61d342e18aaf12a643544c946d38dbe1b4c404881105462942407cb4308621c04366880f10230b941a0480f928e0a8c52b47e991d61fa452382a312651fa65a18a6d127226247778a848367005c0bc84cf0e7e0aec251847109de13b42a983630b1a078c28a87b50ad608642418c5903650b6e7448a931ec225220d9c41905b61f0457481b30cc2186c25d8e5685b73a2416d40f381e6062a3edc83111f5079e03a81e703da))))) (q (q (q (ReplayFast.packedGroup 6 0x207640e8883853e456c44149279cbe23bc65d49238c12109248ec90f0309220e8bb8b4d1105245e7aa80b102ad243e0fe820918f518ee7aa8c590c7646bc11c4603877e2cf40a5860291fb33845a28cf89167086c15987349163354c19e48979fc60772447cfe30e6922360498b3883b342cc0ec919500b60d72441ca171f02261233cc1470299181e33c85fd0c0e2b2a394c0b70e511a363b4918b09b51546346884087070e0c2a8486b81de1d82420c3050b090e2e1c58f1710824372431c4f909ee267231cc9831502284c31c88c08b7f025c2df484b97b61792409c48f08e611bc7384431943a2a5c52684311271203e88784048fd7203c0ee41b98e1e2b3456881b908de39b2317c7e518ea0a5c2aa808b08e618ba3f4d02d059214dc71c46f58dea40623e1ce871cda0e5c74147b9925e271c03688c08f33065c27c90b08d1739b4694833f1cfd052e07a814a819f026c067451f9eba147a2a6c5e70bda17bc2144297998639f473183171ce107b6172811e838716bc7ec413393a226b44e9895f0d16271a035c017009e070c308852d00d613b410f84ef052e0f6c3d986fd07ba0d7c294843702660b0c313875504bd04ce00b804f1e2a1ea40af82e5026632ec70a81ed061a1fac004801500de15343cc429789de14b410f84ed00d6070c3088017009e0d7c29487450586160c14b86270fd1009e2c7846b004d1ec6185830d08ae2b52362c3db061901ae29681c306be1b1421b843d0efe2ce404a80931a0a01aa362c1c30a520d7c296821f002e10dc3bf91d9003a382a312c8130c4a1b12035c1171c8a32a43cb806a8d270f2c3b345f7819232ea280c7c30bed070e00b804f0386183429684ef09da1ecc00b804f0a02057c2b581330b860da2301c3550315170e18283e086eb24e41518a4c869f0aa415089168387085c0e187b90e89070e00b852d0386460c1b487b1069e03246548cb30626212c1a88caa869f14b40e183e719e2087c1a7801706d23f448c1888f113621bc44b888d0aea3e9c3498e230632170a0e1c52d043e0d3c00b889311ee27344e889d30c06070c38586a906d23f441ba899a90970324654833f1959212644b8883113a354c448483d9d12225a409ce4500d632a2405c18310912026049818a90030ec420c42678f3221ba00ec01d04cd1f0e3cc82ad0ed91e9e4e5895f13a6099c57747a18a8e0e2a0f9c5070cf907b60f981ed040a320a0f9cc9503e636ea133c26711251e6612288f08edb09144d3454d8a0e153231cc6090c71160648e85808eaf224c4e28b49139d19ce4e98f7d1395189e62c86268973005c1b44377a3aa07ba15ec2bd031507be1bb81ef097242da325c5830535189e678830b20c2126414d45f790de0ab444d45638b060a5a2aec0ef04c5110e2b184430ab917960cb916a8213011c57641078212041a2e9c76d1eed14661d784188a07105440083be89d31da400c446985be06e2205c147081503ce8c8824d04822442077c0ef01e50fce2f785e50b590e3637d81fd1d850bb60fe8b44857b1de4435423382ba0cea0f8ce8911fd06161f98e6c82bb13a43e1405587de0e32021ce2b101206140ae804305da28648bc8233057a1654620805523220f7443f881b0a06449a02ac08703e2013462080d706ce0d742738759010e035c0f8804d0ce601944318451210203ec78788b11166015215ec2c303260cac08682531fc6165440d883d188217dc30788611dce0cf46a9813b057a26a41168756867b091c4cc42ed810e05740c2880903e23d9a0aec1851012135c021804d00ca057450c823318820bb423e845d0ade0cf43cd874507ae104a176c15d046620240c2804309ae310450c867300ca117419e8cf10e8a420420983d70a0508ce4048fe31ef10576043907f010e08a40c2880909ae010c02680c11fd601946048023007221647b38f550a3211a423e9141086e1c3c0dc865f0cce198c33a86b30d02174c1288627106205741eb864b05ca39b417684b121aa09fa0aec6090f321ce40ae89db0466279a0aec2ad11fa057447c47998f3227e44b48e9913811e6615687a111fa0bd447c46279bd2394439c8d0c8ba707e42e945199012207216fc0370c4d0616404818504e6010c339808705be1464138845d07b60f7478b887f0e1b10dc2a0459589a6006228cc2b11dea13c42268f1b20fd0b7e404829f00860b7c209ce891dcd0b7e40481850562021c77a84f1089a3c6c7e88366830b021c7f5818516720d845998043009a0b7a0c2c0871012135c0218065082606144eb851906c21c3219ec33d0b291c3650c82b704ca305c40985959202202c4fa4519856e14641f34413810e41fc4048087008609cc0268671163a1c3c1b38ef50452135c14f80c100ca30a4604802309e23d9c23484f30372199c33186b30d02174c128860908260f5c2ca870d032245bc35287230a3612c413f910b13cd1c3617688e112d2258c0cb8ec08b2b27244e8870d11ed104e30484130b2a06448b786a50e46146c258827f224e27822cac96912c225ac2ab8594882727444af89d321b2104a2e9c67103fa39b41f9865d0f320f5c12687a70ba609fc565910d1579174e0c88bf30ba615cc4a48abe8f4f263c4ca898b212e23b23ccc24d0beb2acc4c68a710bab16cc0ed43f3a06e3a1a19ec247134e23c44d08b411351) (q (ReplayFast.packedGroup 6 0xabc02141af812a1dea075c1af01d509861df82608a9b17f4810454b80fa19ea293c46b0e2d06ce2dc81b2891f15fc3f94431835a1e92204c1af0f55018623c806087f3065c31443f782f6060c2df43d18bee346a1e5d1f510122cca1bdc1c719e10d6e2c7876a860317842a6426391e20ab44d3421590e6026c47240918c02146a038c1cf04310046608805a801b085402e82b100e2016c23f80110b521674753800d23fe13c422e876904c601d45cf8ae117862cfc5af8bb505ae02441804011842a0ac415a804f00b611fc04184f11fc6117436b854b0021076674d867103b108564c0821500b611fc14f835b00860adc7f1826506d63a9c0048f550106077464e8c170f320c441d6882886e731746a483171a850d6e1b9835b00b50dce7f482af00b611fc753800920c90d6e715821a842b3dd402d40718d0a016e02d8071036b0854021407180b6010c1398070829f46d46cf40f9801a1a72078c813091e368c2358da080e301c402d805d041e11547f184e30bd23ae4078816b1f320d6c07c807d00f60d842048415167903e6217837081e341fc84f407180b603c403d820f184a01f422a8271055e01740da8065053e036406b826500e203e41bd814f077e18cc1b987d706ce184c275835c86f70efc1ca888306e6045c3438b7686e70f5c21d86790ec903e606b807d08aa2c7421b83a106ba0f9c20a84e706620fdc07c85b080e311541f483e5208a0d8421d8373233e0f2c273807107a2244c5fd915906f604340c5814f829e045a1e8c54105ca045c15e43cb90ca0af42a0891317f645641bd868b021a12c40c5814707a10af61e683cb05790dce1f4843b208a0f9421883730a4e0f2c8d688170b5e16cc26d8a6b0aae30f21b9d0450a82149a078c271055e016c02e820f03c606d414f845d1fc601941b8892f06d610ec21e84370c0e0fe41df83d706e6162c31791a7077e2cf430180f109d518be87888db223a065c76d8f7287f30fe48cf460798b623dc8d688fd013625ec3a788e687a329d40ed437b83b60f0c2d98924861f385c5a28d8c836b016c47d827300b60dec02c8fe3061e0d8402d80591fc60c3c22a8043056a06d41e883c900fa0fa413883bf00b20d4420a81471f1217ac3c1440f929223521fcd14711b643c444f863b0bf215d40898557032e33d21bdc05b00b2020401c90790086083c7f18371125e14cc82d8311086e0f5c1ed82750a82451c59e428d950212cc541414f98720c4c609405d856a010a02dc98b00b60a3431c8e1100ba053c1b0830787b60be67f1830a829f18e402d8e11017a01743ae90b30b3a16a414681770d1a327441185af053e23ac4a4405d8c72016c708828d00ba0d840d0817702e23f8c082405d80b618e41468e1100ba0d9c1a88b3c80bb05c41f383c907a23c4458e8455007e02cc1a88307012e201c010405b851a016c0bb859a80b7016c14680c10c7205dc0b882f903420d8449b80db1fc602bc139805d116607743f28c750aaa053c64e8acd01163a443338631013a31d4566814f1d22199438e82970b1a03cc0c68c75159a0a7c1389127088640b429a894885f3016c14682b5053e245c209414f98ea168c40940fd8f861f5477e405b851a030431c840f0fca31d42aa8acd00b60adc138826504e609ec3e2862f052e204c0a787250cbe1a0c839891701e603f417c8c1707ce06841b080db015a2ce421b89ac85f33f8c49f81dd1dce0104303804b05f20b4c348405b8436078c31c840f0fca15540458c75159a0a34060829f04e209cc15781b10f8a18bc32f814f0dc63f8c48b816b03c224ec020801300b60d9c1ae8b3307d63fc41f483e7072a0f0474483f901fa0d2c1bd82d305aa3972207c28d017a103c15b90b304ca3274426881b06c21f9c458cee7116221821efc0bd07bd26be7328e7f062639ca4d6ce370d160c5c652428d851a16ac4d6480f87ce3fc440749ad93020a32207c0bd135d0a3631c840f1fd20a344d68e10939317e4853440f8c720a347088fe9010618e41468e111fd2086c0dd82af11b6227c1d590f0851b3fa41468ad9081e3fa44d7484d982e2132146cfe9209a0a34207cbd701062cf2146c4f106e23fa410d83df081e0a324dec69709e126be3ca821a935310dc4d4463ba26e44a205ecf550c7502e68dd80b9017a0c324d6c2b5010526a68d58e2c8c7718ec62c844d21910c0607083008c73262c31c499d9ad60cfc66e498f87ae3f5a4c5c0190b561a5a4c0c6970031254e4a98d4692b7026c4ad497d991e032467948f7914623147c08888903b25a404d889a8c7309cc31c41a9890e06a231cc81d053e18e449b897d127e23da4bec21b055e24ea40bc81712921d5e54b8247143918e614f8639043632743cc8fd10ead18e64be8fe3213a06ec03a881d04e23fa431c497d9fd206ec03a8fe3103a0abc13881e100be18e631c8c5b06d610dc21e86028c73316c31c8973886e46b24a9cc670192336a40cc81910ed02d659c87bf016925467e8836a851b0a3421d8768927f068406d80af112d24ee0d081bb00ea05c44474937834235f2497cfd1184a0daa495c92b0496093446248f7993a1e6650c88f7139e1e644cd492d9502093c4604927924e39b23aec21b05660f7a090c1bb00ea1164090875c8cdf11747f1847d23da19ba3cac795216524ae449824f139d) (ReplayFast.packedGroup 6 0x13bc27685290a5e145402780bf07ca10a409085bd0dde0fac24181d1028e046c190888d07f6062c386810d030206144c18a6714f62304509818f0276029c27f8f2a830b03c414b87c50fca31d4234865f0dc63b1c3cc80c9198d06067088404823703c459e811b030a06e414b87c5073a0f4208dc11b1182091450940bf98b203c40f18515009e0e541eb87cd077e02fc37783870906126c2758b3d023606e43c0411b8ef61f92042c00d0a5e13b400a80850562167408d836903b20d540c082b103463d5c3fd411b84e2003429480850562005429780c7087a10dc1af83dd02361ef42d7829f167a06440d4867903e50646487868a823747640d74085809e003400a86ab0a5e14a427684ef056e1fd414586d3002a09c4006852f0a52031c15b828b05120a7c21e843706be3164276804f09de1fd42d78583007e046c0c883e507aa0af44468b3d003a06c404287e4836324746bc41918b5e1f341eb83bf06462cf400e868b0fca243c042c69d03e5005613880c7001a086c27784ed0a5214bc14f804f010a0644158859d0f7a16bc27785290a5e013c01f8c9d002a0da40d182610a8e1bbc12f85510b860d6418485030c66051c3cf40158a5214bc1af83dd07b606a43868547030e097c00a86c4835325840ed89e2832313bc276821b056e160c29785290fea06442a783e4832313b4294852f077e1f3412f85bd07923fc43e9835f09da0efc3e683d704be16f418683ff000d021614f804f086e407c20c84150742068c1ca81910b1a0ac42ce87bd07b2127c2d783f505e60d6443588eb188e327441e87ef0d2207c40378603010a0c7481689b3168626e20c8c2b707ce1fd40a2c5bf0b710466120883c818f09c400684ef18163dd41d1839523b6002c276852f053e013c11d81bb028a078c15782b504ca0f7c1338191103206c41b48b3907ae046453e82e31a7625f406580c9018e33a46838d1f1a52348c15c846f0a7206a2065ccc707da315a063c0c70192032c1a286cd0cad06c60dd83df0012302c171835f1eaa0f9c3c781e106020f5477d810d101e0c841a086cf0daa1a3c2e68605050e292a0c8c3df03c63dd41d191db001613bc605852f0a2a0a7459c831b0376008c00483ab0f32204c2fe83ed0f9606c433386630c621a0404e8251032208a44a485af0f1d0a761ef81bb0012302c1af8f550f1e16bc14e831b90260bde06483ed198d0a7647589490755099e1ef81bb10522064120c639013633f20a2c23b04e200342778c0b1eea0e8c1ca91db0016002417185290a5e0a7c02787ad09b616bc13286ab053a09ec158828b15c61e441af8b39048208a40ea86ef0b7214c413382f7028a0c7c0f9833712be0c6c4e94337804601bc3eb84af094a0cdc1f68ca31992319476b8c78866f312c2018c54863f238443789050637181404d862e85ef0bdc10481fd23bd0bde43482f684cf19cc3978d8b04060c6c414846084831fac1f582410636099c00e81f30eda01bc122882713410c6e18d882d13a50c6e1b9831f1c42327c18b8e3084830cdc00e824b0cf609040cb8073022a04d432286c321f60c6c17a88ca866f14fc18f8d2d1a92080c62e431f9b161c9432f86830dc641cc7638dfe853b0adc41083dd0fc108ee00684ef18163dd41d191db00160b8c27685290a5e145414f804f04363274132823b063e0ac43fa8583182e16bc14e83e70fa604340bd818306be1e5c19b81450a4e099c00e81f300de0f0a293c8291126257c04d87a6863f0e5414f82b70b1a0f741ec88eb10921fbc0f889b100de04d404286450d860c6c18f84870a4e3332230c9d308c227121d5c8bb11be0eac44041f3913a3ef44a4411b83e607547ab86ef02fa046a0dccb9303711dee4d7833f07a30f443bd411b8a8e046a409cc571a520c5c68f4809a1662132397ce311c4a35246c6872f1bc517de2fb82b5100f005c4c047f3922a281c2b68a3a8fcf11fc02d479594a62ac42b689428bef005c02d891708fe05c410d87e70bee1e548ff817506ba055a3f3c2af111d090e12183d717010f4e21d83d28faf324463e8cc518d21cbc66747cb9b5e0c5c6d247c38a8e201a3d5c3cd0f9504665228931023224623d2d16d15591e6673b8cc71d0623bc6d64495892a0c423bdc9271b3d0cf619e89be83030d4c0c0440186ba060604a840103010c2e186830b001246e2146d1a921ea0a3207bc0f71da51dae7988a8e8ecb3cc4549440188020cea27dcb8511e50ff64e684b7152103d607a809507fa13ea3aece5719620c5c725474f88e63b7a3a3c4b117b512de25b84b3151d19ce6448c6f190e327a0a6c9c5139e19cc4af40bf829a02fc1c941af909e06bc3fd46d591d6423c36a4137826e361c2378e16864706f4191833a880b101470a43b9a3b2139c1dc8338880b2d146c54337866e101238bc47d10551b5e20e842108462a8234ec24512b51a464b181db13d10e960ca80cc83af075c1d24687837601d429785290c521d82120c24110e119ee12088a68cf334ec4a9839d07a118e67168d8b1c5e38a46a3846b21fd05164f689f913b605144e0462f868a1714368874a893f136c24f85b88c53073c20446078dfa1d02301cc4918ee0cfc639459f8b3e09d22fec08b011a37da247c5cb091d0d6e0fa835a8bef005c2f845e185621d1a2dfc50d1081162e17086d68aaf))) (q (q (ReplayFast.packedGroup 6 0xbec18e82af044212841eb906f14290c764fe8a4885f7005c0e18f8d1512019441383d714290b4600e801703860a1c50d82ad22b50a1e00e80170eae031c89c82870aa6116c0e14287803a005c3ab80c7227217fc0e18a19056a0a1c534898702760b44129827901f6145a143c24712de354c50440c7850e007400b80c701ba286426482fb042d0c062bf852a85f706ec03a80dd0c1e068400b81710e6a15fc27442878b56031e00e801714320ad406341c39216091c49a411b802e3f8a063c60f003a005c50c822100f6086440181bb00ea15ac00b859e803b007414390ac803b316c00e80c7099e013c15d860d033e0ad408d84a30432154c2b484ed0f6a070c2dd40c7850e42b47818ecb018d0a1e14382fb048a287217dc8c9050f007462d804f050e222445e85b302760bec15d82b507ba031c25188c10aa60fe217dc287117a16cc4448f03018e0ab40ed4287848a0bec1438a0885f709141ee8a1d018e284c2ff8a09102225ba143c0c71e06066c12282ad22921a9c328915d12dd099e06e82508113022483541f786020c720f4c4e30a2505fe069821e80ef0d44042404d83d2358403b8d7302fe0c4c6b3826700b6352c18c804d18d505fe03b8d7303d2358469a803708ea0cdc74886610c36199c359865f0c2e19740bf8d67090e07dc1e082fb068e02146b841f795ca40e20bfc1e91ac234d403b8d7302fe31ac1a281f682ff07a46b08d4b00ee099c02d804d809a0d1410c4077850e31ac23b826703d2016c6b08b5700ee0c546b3841b0922085c268908502fd01de1438c6b1a9601dc0648cdc80ef07a46b083371a6a0a1c6358477006e11d474886670c56099c5ab875300ee34e4020804709261b646b3917f0af50cde69a8d4b03f607f419b436786a241d21a4c1e30085099e69a82670a5a35ca133c267069231aa133ce2b1ac20b8c1b38d6700b21f7c66e8017009e14bc13343679a6a35841438d730a2a352c1acc03708de07f40db8faf20f9099e5ab833f1ae235ac56c84e706a20cd413343498a2a01e40fb8d6703d235841a2cc0313390cde6358d73050f0a1c8258d60850f0a1c0f182131a6a352c69c825b0cbe19ac19b8d6700a2122c5b88d3c866f10ac4ce41f79a7206246b081e988fe302c6b8418983ee12240228029036e197c33581c50cc2186c333862b08de0c6425f8077031207a430086ae8647139c1f7906d22a6006c1c8834908a214bc826431f81963a0c18b8e76828b0514214431d8dfa0f9a18dced3081233c212ac8b706b906ae0d583c4827f16d412a813e82132d146388d930212366a184c5f7044100860d680ef051e1e2c01042f78a6e12a2106c609054a15d42ee846283a301cc0cb8609096a08340e842ef86c20fa20ccc4c70441040e29b80e30c7a1c748c081030abe17e4095819885af135c797806a857311cc01481ff1d210a7601c84f48517011c18a8fbe80f311bc1018b07062e01e2144c6e91da60f7a143c0dd010d083e107804284cf10a424a426184863164035425f88f63cba0c5c7ab0315094610c80428483189c571423b805e00a4626422383c6010c213421b8bda1c441ae41f3849e068a0f8c4b906cd07b6157908683a3093415482ce837304547f341b1832e15cc15686f2835f045488241a989ee42c20d3c2ad1095068e0ca806f0c0a0ab48e58f68832338ac02d418f85861d1201ac2df00690376021807d100e133475380dc830b091c2918f5d09b103760218807099a005c8268043002e201c26684c901ba17c43c9801881bb005c06e83670be639e48fc8117100e0f6420c885e830311cc23a8e4682ff203400c41218afa1e3206ec01701ba260204ec02f22ea027206ec043099a005c826804306c2412c3078599002e2c7484181e30e1e2cf4274845502fe01d408b8c130d82152c01b848b00a22c2c59080dd034d046600b90ee810b10dc25c8b1c80c316840304015802a14b40064015802a01d40dd82c3053e0484715847f05de476c1758395043632741398c0b0746021441e811905ee2ca2090c121002a01d40dd82c5053e06040218c9d04e21fbc41e82230d3a207a0c0c12106d2016c00a8075037617ac2f7804f056a2c941f385bf04ca09cc1c186ee8243005408b82c3024210dc0428bc9058a07b400e412180b60d7c00a80750376086c83c8b3904e210dc43240158b360052078d19f0809005607880151c56013c02d83690a5e14a427684ef00ba47441f383e904e216fc21486ef0b7210543e640f184e60054715805b06be41e459c843723a2017427784ed0a5214bc2ab829f009e09c41328e9d0242151c37780f107921612078c04f0dde120c83c8b39010e14545a780f103c62cf4345870f034a1e7432f86610cd219d430d84bd227e26bc16b818109c21ce432d822b0a72370a0c0cdef067e33ca090c087086e013c38683bf07ca10a459e85af02423ef44a482450fe504867de840e802b09cc00a411b943a091446440c79216091443b40bf8ce20d740be817503062bdc3fc408587ba0ada00ac0c704e2003427784ed0a5214bc0278015010a0abc15a803f017e0da41f483e7060210a41ef8f550242046c3ee85bc82370f9c20a90c507ea0fda05fc271018e021401f82b5055e00342978529002a013c05f81cb1eae19f4377817d03061f0a05fc35f18b210dc21e803f03c6) (ReplayFast.packedGroup 6 0x284c03981d1026a07ac0dd810d063a27fa0cfc22f00ea0a0c0cf8017057a250c1548f00857b08bc0d5c24d1e61067e0cf8017155a250415481aa8507010c49b422f80ea267c021822f126e2772117c96113c6354c4dd419f833e065c4a040ad81de09e203ac075015906ae304916f0d4e1a84383872d08662abc8108a6e80eb08e400b81ab0f2a01d4117894711d21754492422f832e45bc35186a10e6e1cb41178283089628f45dd8a568507299c1418a84845f29cc5dd8ab4815b005c16e890d144e18241e580ad078a289430782b507b6088410c8a2300ca01ec08a88031f22165c2b482a313fe0d840e782a5045d02b61778a29002e289c50984b1121a069c0b583cb03e210ec0d0890d002e289c50984b10c120ab450f866d144613dc39089ff002e3dd402d86270482189407b8389015a0af21e5c3c5144a243451583cb055a28a415189ff0afe183c00b834c8797005c5138361143e13dc250860912e22e640ac43c594563d3c380872d0a9a282a11cc0b1038e08e21dac2ff008e43a2180c43d060109a62c783b4809710dc042826900950006000855c86470004191414580020512074c00101d1008600080208613000418443c380020f4a1e0c0010bed01860008060817f000405f43b38002215a1d5c0010e2d0e6e000849e86ff00041e542bd80020af20c3c001030d0df6000868c86db00043d0435b8002174a1a6c00109d108ce000823281df0004077415d800205721a2c0010f050ca60008428860300043cb42f7800213aa162c0010f8d0b0e00087f8820b000408240078002001a0a0c001028105560008154854b00043b4427d80021d9a137c0010ec109a6000875e84b300043aa425780021cd2118c0010a9108be0008578843f000426d41f588ee12440fa418b8002062a0fac00109a216e43b141eb832e1be20d4c19b049e06a20f3c50b1ecd075e24d81d683cb09343ed41c580021d8a0d5cf6721220c020c7cc9b086e106464d417786a21ec2025c04b06b9056e0f180431939050e18a916482330f64822411789ce0d846ac8156820716cc2ff808f053e2522054c2bb1009023e81086530e8603ec34a885d04f1022633f84c280eb251415682a51235012e08c8370809300042cf400596da3f3a000c049000a000403a81bb1c56005410b4049800238ac0bb4005858a00140258083009e0124000847f0a5a13b41d683b3002a181c0c78bea8097010c0bb40499eea0002002c005176e01241398bd2809300040248bc723ae2f22024c07516be012c5e781eb00922cfc01981b70cbe1b8c000853707360dfc1f587f71791012e5af8049167e11cc0198005176e01d4250808f15e61e14570865f0cca19ac371871d00962ed48288bc70a6e038c1cd8c0f05ee0df481d85f9020602246e6404b96be012459f808f0f0a199438e86670c7e197c37186830cd601d40028bb715e62b8402284a108e600cc56780e10a7241cc0258bc70736303c0d5837f20623b3c17b903b0bf2050c081818d068a02a40ad404b80ea00145db8af315c201145af8049167e023c3c2865f000211ec01983a31d522c3c0049035177e0b540258b9e811f000482584ac80931a14000400580020a7c0028bcf009200145e7808f17a6000414f8eab167e163403a8b5f03ce11cc3c2865f0cca1a0c38e82f7178e41448f38bb4811f00145e785a1000a2f3c000829f009301d40dd818f2096085a002c049176a09b42508049176a001459f9051178e2f4c235858f05ee1cc4334848116bd001614f8075037609bc10c80048093000402483bd00ea09f40fa84a1053e06ec1618bd307e6163c10c89b6809301d413e8253053e023c0248278811f2cfc03a81f509420a7c0e2404985e2000603a8001009207045db81f5022e023a0e2c1bb0586087c1948ae0822f045c018800100ea01240e08bb703ea12840dd8b5f036e198430d8251009207045db8117000211b42508075103e2b841ad804520920622024c0490383016c06fc0170029012600084a100ea06ec1288001094201d40dd82c5043e01ac0bb80828003037c00080490efa2b7c43240df8002037c587852d022e0cfc3b88bc281bf0124135811700ea06ec16182c504e214b4041889f042e070423b904d01be1b020e0c07504622c4a06fc0390762042a024c0dd02ed00060008277000201d40dd827104322fbc002c3f3031d000603a8117179e2df412d86650e3a199c31f865f0d0619ac33a81e506da2d54597803115a60714621839d01be2ec4045822b0cee089400280490002111422484dd09be3b140c681c1069a27242b041c580ea2f3c5be81e515a606ec161855304da09cc5ee821917de038413e825704d209644dc822f0a760b1c891408f80ea122408b808f108e2c0c01b81b70cbe2cd4589866b04fa0712085c0f902150e463048852815b037405680430e7e16c2105c58f04162bfa1c3c0c91eb50a2e316828a8707005c480437385a6011c18a85a680ab0f2402a43699122005c4df40558742015400d91f0868b2f3439e90ce866f271c12588c0863b0ac40c941c58a8600140e24301802e216217dc5cb060106ae16c81aa85c711b483e403585c600d2168c0b7232d0a1e27787e6830f1a4c0c341c388aa19ba00ec2d1003a005c50c875703860a1c50d82ad229a065c8a58ef90ada3e343518a890e6e)) (q (ReplayFast.packedGroup 6 0x3c210841d00ee0dc429788d711860ca443d85b900e6212400a8198811b0fb4578407786be413202ac47f204e2b5c5fa8b1f09ce10843428b01160a1c9432f8617207a135459840518062004c3428f75072a01445808b050e4a197c371837907462c9a028c03100263dd41ca868500a22d2c5b987250cbe1b8c1bc83a3183d0146018801302423dd48ed847f204e01441f68af107522bd2028c47f0d0a3dd41ca80510746302c6164051811a108c20f83790dd61b9433486c923d20cb42208051167607ec83840518e4a2d72018c08f02da01440e0809502420cfc0188bed16ce2f9c5f882ed062601dc5f24031811e0144090833f02da025400980311876309c5bf81870cbe1b8c1bc82bb186500c6047805102420cfc04a8013040e163c0cf803116e62de403b8b6e8063081c2c7819f067e00c42eb81670ba2061c38f82c90cbe199422485370cea1c7422185c50e861a5415f8227175a2eac5d480551749023e0b6805103820254090801302c217446038be108d6081c2c78b6b174600bc0c3871f0116197c3328449088e19d438e8225044e02a42218249011e02720b6c52d08ee2604066c4f10b32169415240bf89ca071434b40518242025405f852d035a014424891cf02da14b424891cf083e108420e81d107b22adc06686d683a314b4211841f083a2aac54e80cd86ae07d2028c121012a02fc2968b1b03822c7c066805102db108c21083dd07b62aa454d824f06c22332028c4770846108426b84d103c6120c2498b0900a20c0c0e886bc819b2c7c29684a1162e176c0b0816d0ba2108420e820103f22ae4543851b062a1c9c56b863701ba033446b41f98a5a11dc20f841d07b207e44a584d11582124c15391f6840312842ed816102da174420e8a7f155a0c5428d8ad70e4e037431b80cd119d07e61c083d915c6295205fc1c1162e2c6c0908b31040e02fc2738b23161a47a436581d18cd22d1c58240bf8026025458d81c1162e2cc4090820703a202fc27841d18b1e067c58f844d160a2d1438f83190a6e2b5c82d8b26835b06b416e8b0d04562c2205fcb3103822c5c009858f002e13bc27685290a5e013c3d98b2b083e108420e8437010a2b0405f8aba833f0c4c4338fc2828b0c4c18c8c1503a22bd205fc329028a0fd42dc83f1093a02fa04ac1c10242004c04a819f16360e545f085d70ba22dac5d1802f03f2061c32f86b723d22fe41a084e706461b4426a8bfd0e96301c29b85c504d1067e0098121012a30020c3c47303f241c204ac19f16560e5c616809501da0e5419f8c23040214a4297818684030cfc6118177182a016c5f68201053a2bd2100c20501920a2c1204177879205da0cfc3952089062676c8fc2824304840098b61179630445de818917ae14b45e885150cc2186c23980151772163c100843f09760b94253418998222b445de41218026005c5888b6102422f14273818900b62ef45dc904d0032088c5e8858f20c62b645e04189802e47fa090c33f177a30445e54095873a2d42009cb3700262e0a022c1f1066a10e416240139766022c0d281211856025457e822f181a11d461f82bb186e01140cf809515fa300c2998351173a004c78681891889011616981211856025457e80250732038c1508373008a0a0c60e42bb87420c8a117c1211856025457e80250d0a3dd45fa804d072a307416a8047045e0a868f180e30c39048619f8c0d0d0a3dd40268395187e475c61b91e30dca1b241504095966e02546158e2b067e303204ac121012714cc1a88093012a0c040f84121970630747158c0d084610840908c4508ee14b42608b9d00a2122c18186bd0cd2096c5ea4121983a38ac60683131f86185c356865d024230ac19f8b36824330fc7158c0d072a107c210841d010a10dc1918353150e2a344198c3705a20e641f4804d007204820cfcc1d033e2f52150d1e917650a0e6018b9c8483108c2108047062a0bf2117c3a3186d074683c8932833f00dc211842103f6011c18a8e910d760bf205fcae3017d047e154893881ef005c15482a1123d031e11882788153163c7688bd8805721fc0158229033d01c6038811f00ea229403881d1228e08bc512835f143e029c07b80c7121a01bc0ca82dd056a02a42b4856507b6086427684671446073c42882a313fd08be51580f7056a03dc16e807100ea451c15d81d1114a24340ca87410aa62d0a0e8c07100ea03dc08f84cf228d01c651581d1094201c45138075114a147c29241d1945601c4513860900ea229450585250b661a8439681d10aa617020e8c071144e03dc0e8890d054627fc2bf829f00ea22942d6860f1f0a2892038c0f703a2243415189ff0afe0aa44cf829f05ba133c251856500e21bba0e8c1d1169a28920e8c1d10d46190c03a88a5121a03dc50981b907b6288a0e8c075114a24340ca82cf0bfe28aa0d1d0b302b505a60b48f6881ef28a403a88a51426243407b81f3144d03de1f48a29142601d445281d1143e24340d1811f09de0bac3088c2f055a43cc511860505ba08bc25084c71d7e27fc2c482af0d12189c120843702ba03dc3bc8772845f005411084ed20f20ce421b877e83a30fa40e8835f144d074603a88a5142628a40f9890c80eb067c03a801710fe08bc4868a2703a228a425981a683a3067c03a801710fe08bc48682a9144e17943518643032e) (ReplayFast.packedGroup 6 0x17601c827102de077c02e8bd71d29017607d800902de071c01c827100ba077c0ff803d030207f41b841ff917a222449188c483fb10dc08e4181830202e2040c1e30101077e0b78fbd01f6077c16381fd049e07fc151897f0ca6298a0ffc8ed0ca6255a0fec2c71f7a07f44368653110107f67de82a3110e194c45d41df947e093c3ec4177869e05da0e3c16f04e2002401c803d038e012c11041c7838e254402e41c79d36135c49587450c4905be01c827102be00f40358009001e002c08384ef038e05bc16b8e7503be007485985010c49077e0ea86ef225a44520b7c52d04e2003c27684ef038e160c0b741c7807209c40af803d00d60024007800b020e02048ea81df1d36126c099816f84ee1d02099c7450c4a04ca0afc52d0441042e23b82d681030ddc73a405d8106088410b849303c1014e1a9816e806f38ac0298361038e200401b4053809e01740e380230102010c02c805303fa0d74284850d2122057c08583a704d609520fec08100ae010c3be8218806f00dc68d802f1b3d00de01b857683f33d9c0f041c7988e00d4715802d85be33940168d3082f7422c0c9416791e23e3c47c41438bf6194a048c5d90121049604390b500ae0862084c2210a5a168423c91b281cf163c86940ad9da6156c1f1405f918e093c54a404b83f2473a019c1730dba012c7598183015a017c019852d0dba3acc02581fc80bf0a3c36e804b1d6609e2019c58d01ce1b74025805f1d66060c0b98279051e03bc3c39081209e14c41ed84190b0e011420c81090066365a084cd97205a3962073c6dd0096017c759849301ce20d40ef40e78dba012c759818302e614b40738109038e09e407781fc82131b7408440e78dba012c759849301ce1b74025805f1d66071c3c4827881cf05cc0bd80e68213012c759817302f6124c073c83504ad012e296804b00ff124c8be404b842614b4759818302e6036c0258bd71961012e0b981831d66084c0ff80db03c6124c35c90ab1d56050c03f8d91212a338c0648109072e365c0258d9480ff05cc0c18eb3042607fc06d81e309261ae48558eab0286059c03f874f008e38f45a283971c96012c724407f82ce07fc759805f01ce14b4109849321563aac3dd807f0e76060409281c721e218ec895838683030f6c1b8407f84263acc24990ab03fe017c073852d01f604340dd818110f2234403f88cf228e071c09288b507b61d4446941819d560ec408e416782e6060c75981e3042607fc24986b921563aac0a180c90f76032468480c901822d141cb8d110096059a0a1cd9b196a391c72781811a2a050a0ffc21303c63acc2498d851926060c0b986b921563aac7078ee31c0a380c8b98047168a3b7c1cb80c11c16012c70441fd97ee42020fdc2ad128507e684d84d6817f11ec753800f03f219fc29680bf22f507e6296845c83eb11fc7ba8ea7001207ec23f8ea7001211c4342800f03fa07d40fc835f002e07fc18883e7093200543a041ff83fa005c18285050dde08c400a827883fb3f8c2788311079e0a920fdc52f1fc60c441eb83d90c2507d60fa8f5083f3090c0f841f588f6124475686b100120f6481941e99036145c77341d188ee08820e0c19914810156021833700a906d60fe819f88de20ea022cd55008a30446a640459a7e34bc23a8cd5008a317c064819f067e050c6a880931a9d01167158d4d036a355c0218d3f03c6335419f8d551aa201146a783131a5e0e345a2858d072a447c1f441b581ba14b488f8370835b05f4200419f83f608146974199855a241a0c7c4110f6d062646e88c510fa2d0446c417791ea0a8c4d54019802e05dc2848018830f005c4bf82a311d905de0f881a106c2123406e80171afa07a20aec15d0666183c0f8416f843e16e411941679a1e03247044161849e22e20a2c24b0ed9001e003820c8243001c14040f5800e2f32062c007018902a60038fc8811f001c0b7408d800e188203bc0070cb10186075829880ab1ee40c740519d4e01aa009c5a10a5a2602003c08f086e001c02880a900ee2d440308013182a01543be8c3a8027023c21d805100260d4402c917f169e3d34362825907ae15ba030caf516f202a45a8807708ea02340308bed03fe3ed2046c0a916a2001c02880770cbe185c371824123c630540bb8c2c80c3004c2d18077160e30ec23c82111796096c5ca400780ee03d41cc8c2d000e30540308c3b06263f0c35e8669011a2de437d8bca80c3004c1ca806081eb02a45a84007800e014602880f4811f01dc20f841d011e2a34172841f083a023c555841f083a023c5468121083e1074211808f15460d4403b8013075e107c20e8421156e004c3cd8a5b182a0c4c18a8c3b15ea0f640da8ac112960a9c5f64121811e048407a408f811e01dc20e8161002e061c0b381451309061e00b8077083a230c0a2c0f5028a14b461d4167813602320b0c1f1002603d41978758824301dc009841f083a2a34172874881eb01dc046833f184502a613b8012813b14b400b8015043102561d7815520a901161a88059008901de03b80511801023e28c8012811b0144595407788e2004a02ac31303123c22028d05d002500c61eb89e4800f0f241a8830d0dae03d421e8006802700c423f80510026005c826401380260484018805100aa11fc81384e723b63dd41d1808d0192002c5998b3906a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1284101846f23d63dd41ca83ad009a476c023802b0a6e011415c9029071d01160228d11013243fa026ce591cf60334026402b808e00ac0228d63062e039a015c1a50f0a00ac32f4047863e394c0738e7680570b6407180270c2a011c725401589fa07ba008c00904f1003e0618150801b17d4008801512861f24007800c802b00541f280a9005601dc55982af1da626341298a711bda0562054c7950055016e1578cf080572acc2ff8943032e01dc5408075005600c416780730d461a7c3218695035e2aa402d8ab1051a2dec09a877514a6058c0dd8c1714e2094c809405b95022acc03b802b169a2ab40188943032e17fc16786a30c8606bc02d407792860ab4558801580ee00545564077956617fc03a894322221c2c354898d14e23eac05482c102762aa4116812c802b250c0cb8a8100ea0f6c5548361022a2a7c0558e6b0dc201dc00a898c81533b8474486ff0d2a0a7c3e48ed304a640545384015827629c2006c015228e23440cd8ab30bfe0b3c351864312862a040dc800d00b70f6c554401591a201c4052914703360a7c008898d15663eac3e4869f0afe29c42d9813b015100460fd8ab0801f0a7c1548fc7006100365a68aac8013037c006800903220f02004c015002e0a1c004859d0b52002e15284f08013005c02d8f7500120adc1f381f5212500260988011002e016c7ba83dd02220adc26b804306c20a1c753800b1672003c0048031126e0a7c0b882651fc6422c0d9880903ba05343f88829096215c485780f2826300440218017126e016c1438ea7001241ec44b8c848023005c008410780863842053c52d013f26040b7860f0b320d32018c9f7006222644808195013e277c4b389bf0bfe04047c6813b0b663ce42128111020e192414f90bb01063d542bf89d9014e02a204fc86112ce00c444c809b013e27ac2068cfd1fd2020a04fc031113227dc09e81672036192437b87331eaa2762018c9f710c204c44ef8383013e04444e78b41006104c609889ef013e077c08841318706259c77789be813f027c1ee83db008627944ef89cf07060d8421b89d905ea0b9409890bb0c4e330472f812b0d0a358a098ce4b0616390a04fc043053e0e0c0cb836107b627940b089cf070604544ec8967020204c43208237013e055a0c9c1970dea15120b3c0c1010617fc88d416187ba277a09ccb6315a240746af412782c2222a082ce8f141a091445f40f58ca61d341168127011d036e1ee860f009216b205ecf75008624dc05e8017127d02f600b83dd09ae0eb40fa80bd089e409c49b8c6d03fa20c41558263048e20a205ec01722f502ce00b80bd05e602cc48089a5032e036c1b081a10c4e27644da80ab1f1e1b8407a81391fc6041206dc017016627bc10089f681670bcc05e81672166065c059819323120c9c4318361134502ce17980bd02ce065c02190b3002e091c102862719e202cc1b089a11dce04547c58571053605cc06d4205848e0bcc05e8167002e1e8c4cb8413002e0d8443186db060e04420c9c1971e9e1dbc3958b4d0b9e1c0c08882a30bb21bc44cb819319e204341e389a082cf005c47880f309f2148439387070dbe059c1b090d711fd0806060853d06d107fe00b827483fb1d7400e8e0a83d338ac18441e7802e24441568a3680bb44d402e82fa83bf005c1c189671f1a27da0c0c197020505be06e837081970b840f3403588d6082a016c035005901c603a8070807700ec0654155817e3b720a9c0151fc2015c0b68250811b14b4046414589da13bc296860681a73464736405189ce014419d80d300d607d41af852d0a0a005c02781f70a5e0e6a069c52d002e034a028c017001641e40284133802e013c0aa8606825314bc2dd41118222028a034c069231104464b489f9025204444814129802e20742ff90fd1381043e4b4810f13f1044605180171136051428389690f9e270404d915d0c9e18d47ce83a4814727e44b480a313e2043e6a989c0814727e4051889b06c2028c44d89f51f02269c058804302ad028e06889f48143197c05180a10c29041e7d58f9308a5033618b83ba815b265415688ec810309c401140398ffa0caa011c02308ee00e4040815f2366023623b80cc8103008c01ec52d0b29008e0058023007a00e402e8081084e08840568ce1011a257c087809b112502b6004800f0016041c01e803900ba02b40118039084e00f402e81371d22198430d800b010208844af810f1126026c67f883112be16345c6843f090a3dfa087c039211609ac418855b1e2902b67088533167a10dc5c381191e2102366c38c6f06323632040c4271926361470681b70cbe33dc30b853316722564702405d84e20024007800b020e00e401e802301f6017400b908b04d609dc04681e31cea02042ad84d6811b422c00b80ad003a04cc40d833d005603cc0c6813b02de0d840ab82e5013e054c8aa864d0c921bb4046839f05b214dc0878e3302523282087c113021e150c088809919c905be773860b03d104ce10b8221092607842ad91ce815b422c49b80ad0266088400c8f66826702c43f6813323aa006411f41338266130c7b3405d80720024005800f020e09c40b7805d04d609dc0c08dc9228e43c431d85ff03be09141278975102228320efcf5b102244ea0c0ced3010606048be83e107ca071e30787ae8303113422b81d50ac5) (ReplayFast.packedGroup 6 0x1b3408d81dd015e0102024c36f012d00462f08011007d01060008009044200ec0248037003a15542c68021002e077402081f11d92070c190829706820d0c16982e705ca022c1118c75205a0d2c09f833c8093178c2719195092e123a01dc00901623d9c38484c280730a8c503402182da000401580170b2a002405e803900420d84000801700760aac02381170129011e25884b5022100ee01c802100120d840008017086e011c024857f007501261ee80170f520f741ed845d01b601242f3838b01f9011e1b083db002e0be201cc00906c202f404f40218042007401b80388077165406d40398002045c217403788e2009a017c437004900860d080011af9004604080ea8003035c01d80dd0002010c15a84c3047a01ec03e80d9002e0864401860f1fc611740f881e10c321784023804300f601f400080d70076037415a84c3047a086400b8fe303c2200c30781f1006e07a4008801d0b1a036403a802104f200e407483b1072a1fa40a7402180ea010c03d80d70076037400082b5098608f410c80171fc6078400888030c1e23ac0f4807d01b209ac0108ec90dd204641ec802f0d1615043878bfb0f4a1c7c29a8f2680eb010c03d807d0002035c01d80dd056a130c11e8219002e3f8c0f080111006183c0f4801d01b201d40108ec90dd204643bb407584f200e407483b1227d004606b803b01ba000402182b5098608f42ef873f00f601f406c821903d2200c307858d002e3f8c22e81f103c218642f08011008f087427a8ec905a2011c1bf401180220cc42054011882a38bc6c58e150e0a38a2000c07506c2037402181e3000200440f4820f00ee005c7f1807b15f6021407840758002004410780dd008607a403b80170c26010c008820f01b2035c03e807b0076000406e81e9002e3f8c03a8fc708ba11540f183e71da6048c2c480ef068a0a942d88147029210541be80f080ef00ec021807d01ae036406e8017072a03a44b986130fa101d60f082291eaa07c403b807501d225ca03bc099085d00460048266800300ec021807b01ae036406e80171fc600240f4845d043202a403b801121d63d54000809e802300ec008801714f225545658181132900468ab8247032e28ec4bb8103141d000600b80d503c2000413f801101f623940e0818d02862992054c0dd008607a4004801d21d63d5435a809e80ef037402180090432005c22a845d03d23f8c03d807d01ae01dc25880a902d6078405a880b068a051c40a80ab06c239e410d861306f902ae01d80dd03e241d421b80aa816b010c03d80171fc60374004821900ee12c405481e1007607a403e80d701b20d9c010801101d221541b08b5b081a02ae017858f227d02a606e804303d2002400b90eb1eaa035404fc085005d01de021801708ba00ec06e81e9001201f406b80d900ee43ac7aa800103e20044074809501330f5c05a4095810a1a2a03bc0dd0086002410c801708aa07a47f1807b00fa078403b880b0d160d1421b87fe80ef010c03d80171fc60374004821903c209ec01d807d01ae03641b38021002203a41ca885506c22d6c1f5840d074e3a0c1b18e3a808f09e41479080807709cc23e803b0086037403d80170432011c0ff856701964192023c03b002e09d4021803b01ba08640e790eb04da0a2423e807d0e7e154c03d856708ce47b427184e51cf2202c1a28147012a0374021807d23b62cf4017868b003a011c03b80991f0228bc51081651475026600b81e7154a2b0c2db8aca80ef005c15684b103ce24f44a685b712ad011e00b80ad0962091c4bb403b8ad6005c02440258efe006c017803b004a14b41b583510239009601d801b1a0a009201dc03b00361dfc27381d109e2006c0af803b805e006c3bf8e0b008e0094495851500d6300c01d40478a5a24aa017ce0b0efe139c6ac801b02ae245c1a8811d0039006e3bf84e7008e005c06c80d701ba010c39f807b00fa210c03b83511eaa382c00e80991a1213c40f1844d08a211f472382190f8210c40f08021005e006c198827b1da638cc1c9854301ca390203bc0470efe139c021807b01ba1cfc03e8843068a0364049809f1a1203747228e0303e22d6c59c84e7008601ec39f807d10860d140f180d701b2005c03b80a901560fec3ac8fe31c82391c6c88219005e06dc1dc80210cbe09ec7198683108902ae21d83c3043e1efc14982668153005c2f4816b225e101c1ee818a80ef01dc5ad409f96b61cfc7058099003a01de7b38fc70bd202d41e68406808f1dfc014877f06a2011c04f8e4300ee026642d8e4a80ef1dfc1aa83531c1608f400e404d930e093c44440478a5a14543bf8351008b390c01dce0b1b2e392c1ac8e56805341e459c40258efe34246548025008a00a403585291c06300c06486250076476400e40459a1232a4012877f09ce03046ac8157007732a4722834706a238f431283b50412380a014cca91c8a0dac01486bd0cd22c1c6c84029868e0d4417f8e3c804f30440138f7523b60e8c01d40279eea02fc014868500120e8c1d68d971a6636c46d680271b5d00a605f800908ca47ac0148f74805700241104029875a00a40048045008e00ac05f8e86808f02fc7414045817e395a015c53708e60eb41ca80290d0a0ae4332871d0abe16340158d6f02aa04ac81d402b88fe14b44de4029805238ac34281f50012)) (q (ReplayFast.packedGroup 6 0xeac2c68029234a0092014c02d0022053c0da81391c763a0c06984fa80070024296852f00360d7c01b801702a6013c273802120f20cec28284ef03ee087c011805100a6073c2418c050006015c00e85150052004400b8d9d002e15ac10a4029872a00b40f18025a33e04dc18784bd0e321c6c359866905d206dc6c34023837a1f42001c01b006e0084273835f0a5e14b42828347003a005c0278515001213bc001862520f207dc0128c05043d000e0f180111c06383470282e30e261c6c30b8669000606dc6c240218086006c1af852d003a00dc0148023100200742968029006e006c004802300d60d7c2828017009e10541fa8129004100a6273801b06be14b42828017001213bc01481330bbe16bc2a984271126274c4e6819d1fb100a641880110a5a007428a80091926383470280791b09008e38a87d52279006e00d80230022007428a852d010a362c64d8e2d00f23872011c0370036007428a852d03e231d421b8715227a0c6403c8e5e803738ac00b80090036008c04280291679006e042801a804714a42968e2b002e013c28a80090046054c042802d00521c3c34581b509060082011c043004600ac2c6852d0012086402b8529002e013c7f08021039e09140c7402b8a5a002410c80570a52005c02780328047163429680090432015c2948017009e3f8443981cf00410076004801d18b207d4035908304a1007600e80230a0a127400b80591fc2013c00480208047007404e8042803b0074296802a803b002400e90b3006e01aa00ec505001202e47e883051d3614bc277831a80230004004801100463a7400e4023803a00ec0088039010e0074283804f0c22011c1ed83dd00aa3dd402284c50996004c0e285990b720db401184371a4d008e2838f15082e074c2a08023226a0182022c611008a13b478a81d5091d011e0088039010e20c4022825f0215011628a835f04c210dc01b804480230024025824f003a24ac0cd8047152e01340248fc71492017c09d85ff107220dc0f180112186044c1658d0319c6031435380e1203a03fc050808e80bf026c025c8bd1192013400888c50c12012c2d98811125a040c0ed856b055a017a025c19700210126129813b0d32404a023c24f14d100e60048038808304ec04740398a5a0074283804f0442086402b80339fc2072c010c52f0dde05040634019801213b427782950c52192a008c935049e21da006c0090095000601088eb00660034023801900024004008403380020064006804100662412008c01111ea00ce765810e8023004474481c11e6208e48a840119d963a240cc8f310472091c4844001808e0034000803900923a2414f8f31048e354c0318011042e00cc48482a313f5018e006803900923cc46a98047048e0b74744829f003200dc000899902ee422c35f911504ba09b4031404980720084475800d00320124800895c8093011c0068001056a471c0088217094200cc0c2896d064a238a01cc04700320034000803912d60ad48e38217094200cc0c289788073011c006800100920a7c03991c70022085c2508185006600e448a407380920a7c0068047003200dc0108001120a1f8c2c089c31dde278c2b5882303ca422c88a86bf04ba018e135803f011219f2024ce890019011e00c800d002e00c4023801100c601244ab832514c5018e0c38e888093005c7448d53147d011e00b8e89015a011c6a9801712523b2c53c4047802e255c7658aca8033008400c803b9eaa07c200cc0190356003200cc01902e6003400b804703c600ec03f831d01ee3a2200cc0470076011c0f18021002e134c00c80490d8e42cc1ad857f03e216940d64049809200040f74049808e16ac01d4047802e078c00682ab1d11003600b8041001a165401d400d801a0104024802105b6005c031824d12ca028c0ac86a30d4a1cdc39189cd008e02442c9406380420b6c475801700c6147402383fc80c7008447582db22d613cc27c80631ece28ca031c02105b617243a389cc8093008416d89f313262b2412685c9072100ce0e48032808301040048001042e0884249873a8083000415a82170066018c8e38019099a008400b904d1d9100ce0088001238e006415a8217099207e2008c001056a085c8e384cd006e008400b857f039a0042006c0370042000400b8ac7129e01040398221042e00341568e07158a15fc0e684cd0023422c35f86e702e200440ae8048801b00040108017132201cc10b81bb0442253c0ac86a30d4e1a7c34786510d2a00cc03b8ac500ea29748068ab914ee04ec22983d9001901d603a86be80ef005c0ac869f0d2a253c2c6845f00ee0f9a039c017129e0ad41578ac50ada2972020c02111d6005c0108991158e253c01882a902b21a7c34a86a30c862a3c0208073035e2ae40f58a5d056201de769807590ba29da020c021002e253c0188a8f00e60aa40008ac509ae12dc0048cb28077002401d800102f6010401d815b0002471c01b8021002e01d42888077184a162c2874077802e00048e38021006e00ec0ad804100ea00c40f288b1103501d67088f151049010600091c70076056c004804100ea02cc78a4075a1160c72020c02101661fba01dc001238e00ec84289208077000401b803b1c22008447580170ed601a43b2403b8042000447580170012088401d8ee70c1610d437f87010d2a) (ReplayFast.packedGroup 5 0x137c2e3406d8072005c23186a30c86065404c8a9307b60f745458a8500da3bda032c0170c12287403a8099152600440328a99013600141ee8a8500db04044c44065802e00440d38989002e12ac01c84630d461cdc3478643143a019c03a806d00ca026c34d807d149a15d42c882851ffa30d43118ff8813704340898115149a2a2c2c481ec808300e400b8011056633c41bd81bb23922872007c6510276003c0204099885a0062039c197059e1a8c32181688007000c03940618006018202cc00300b1007e001801e80a7000c029405180060142026c0030099025e0018910812b000c5164093800628da011c003004502460018a0c811f000c518408d800625d2045c003140502060018a38801b000c046800c806b01ac11d8009003210dc2178e0b09ce024c26a81370102109c7488661193638b47178e1d0c3600d2000d04b0001022621b8018810f274c068895e810b0ab40c9408380061172040c0030eb101fe0018fe280fb0abc6e4407b85220b0a00ac0030012005421340198006006202ac00300a900ae1eb802a80f3000c02a80779eaa0086001802080eb24e44e9806d00710006000812480e70004082406b8002054a031c0011f790186000812680bf000407c4059800218ea00fc001003d0156000808280a7000487840518002236a027c00120f10136000887c809700044504049800221d2023c0011109011600088ae807f0004454403b8002220201cc001119100ce000889280630004451402d80022252015c001114d00a600088ac804b00044364023800222aa010c00106d5004e005847d06ca000c21b801323de1d62009c0130012094402b800100060bc40059079166609d4001836b086e004c1eb86e91eaa2cf4345801111b6049c2588d9d01360622005c60f0b2e000c23e800a802f000c00b401d800600c200dc2a91e8900660008370802f2a5c49a8011130e065c2ff82cd0d4e000432a88c48007006c282801d00060d740c1835f0a5e14b400b804f001213bc27681f70032020439480ed070a36ac1db87b28033006c00b80090a0a0074001835d017614b4011817f0ce2013c29781830032078422c835f09da13bc0fb821f0042431440788148043006c01b802d00460024296801d000619c4282835d0306005c05d817f009e14bc00c81e10906078c1af85150b1a051428c80208047006c282803700120074001835d02ea02dc0be8671008601ac1d981d9007e075a010c70f033e1a2a001c0210012057c004801b09de014401b802103c6139c1af852f0a5a141400e8017009e14540a99079067607dc07c83eb005a087c0298c0507f61a1c24180230006))) (q (q (ReplayFast.packedGroup 4 0x12a00dc3dd00e1005e0028011049e066c03440058022011402c800503363dac35389150c6e01bc06789788023020404680970022022c15181590d46190c0118eed002d004600b803b0132023c01c80970bfe008c0cd801b002200940388f8d0202024c02e80350b6604ec7e6864704a61d6a012c097004601bc1ee8093104e009201dc01b055e004201ccfab0d4e195401140359422012c0cd800300d2024200dc1e3003500961eb80948037004400d803700aa0092013c91501a2238a00dc0270022015402180090036242a013c03100aa00dc0088025807a068c08340118132268c0218055006e00f44d4899a801f003c004806b001b0034110400f80f2003c00883bd0069004600780270069003e0448d8a800f012401d802500ee014c7d586a10e5a2eec02640059272001401c819501322a4c00b801114da26240bc811f06ea3db44e986a30d4e1a7c1ee86431de22a14020810115160454007812e800b001401c80170022182403940058072019c00b80110c12118c35186f10e6e01b454c8005000e2a2c0d88085201641bc29b81a90c3d001e0028a8501320f5c549400580da2a64008801700ca13e401c84630d3e3bc478581bb0d461cdc34782350c12029403a8195107e20bc545805b149a1644089906b037e001c2ac80050242) (ReplayFast.packedGroup 3 0xbda008c07f03c1002e02f800b04f2130c30781c704dd001e00b8079000e065c00e8f6b0d4e006c003819700f2004200dc65512d5005e00c801700660f740168079006e0b9421b8e14802f001c0cb801d02220ab400b803300f21d1c7b54017803a001c08881f3010d001e00f800703362414008c069003900160028007004e0042002c01700220114002801a802f001404c80170022008c0688011004600940f9896e804b00144bb4023800a00a401180711f1a011a011c005005200ac5a08030803728ec0f98a1c802f004400b803f03e6285a00bc0991465001604c8017007e006c00b8005008e001c00886091022)) (q (ReplayFast.packedGroup 2 0x1a000c00f00120004053825100ae00840018f550021000e00c8349000e029c005802f21d60014031801300b20184001805300a217e409d8e9901ea4082009d0eb0042013c02f808300261624217893306a60f5c571843b04f9004e128805f086e10ec21e83e5085e004c1df898f06a609e40a583fb00f6) (ReplayFast.packedGroup 1 0x1007a0014000c00f00120004001810904f100160008009084e001a001c2650002000c0f1842708ee0052001c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25380 : (runProg 6 (evenMask 217) (s25380,get4 s25380 0) p25380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4366 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5439,Z985,Z985⟩,⟨Z2341,(R Z6555 u46 46),Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R Z7498 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4750 u76 76) u126 126),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1355,(R Z5771 u100 100),Z1355,Z1355⟩,⟨(R u113 Z2575 113),Z6767,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,(R Z7814 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z472,(R Z4934 u76 76),Z472,Z472⟩,⟨Z1789,(R Z6031 u70 70),Z1789,Z1789⟩,⟨(R u127 Z2834 127),(R (R Z6958 u70 70) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨(R u79 Z750 79),(R Z5125 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R Z6230 u82 82),Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R (R Z7194 u82 82) u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4490 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5486,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6614 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7538 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z302 15),(R Z4801 u93 93),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u32 Z1399 32),Z5824,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u79 Z556 79),(R Z4989 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R Z6070 u70 70),Z1871,Z1871⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z7006 u70 70),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z3828⟩,⟨⟨(R u79 Z793 79),Z5216,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2163 108),(R Z6310 u85 85),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3111 108),(R Z7254 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4588 u100 100) u126 126),Z88,Z88⟩,⟨(R u32 Z1187 32),(R Z5596 u93 93),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u49 Z2510 49),(R Z6700 u46 46),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7646,Z3432,Z3432⟩⟩,⟨⟨Z353,(R Z4861 u100 100),Z353,Z353⟩,⟨(R (R Z1471 u30 30) u31 31),Z5864,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2672,(R Z6852 u46 46),Z2672,Z2672⟩,Z3654⟩,⟨⟨(R u15 Z632 15),(R Z5038 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),Z6122,(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2943 113),(R Z7085 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨Z939,(R Z5256 u93 93),Z939,Z939⟩,⟨Z2189,(R Z6367 u88 88),Z2189,Z2189⟩,⟨(R (R Z3199 u30 30) u54 54),(R Z7319 u88 88),(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4712,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1277,Z5650,Z1277,Z1277⟩,⟨(R u113 Z2536 113),Z6738,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4904 u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5974 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩,⟨⟨(R u15 Z730 15),(R Z5066 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2065 104),(R (R Z6179 u82 82) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u26 26),Z7136,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z3934 u100 100)⟩,⟨⟨Z969,Z5296,Z969,Z969⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6455,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3249 127),Z7396,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z5444 u93 93) u100 100),Z989,Z989⟩,⟨Z2345,Z6560,Z2345,Z2345⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7506 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4758 u78 78) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1369,(R Z5776 u100 100),Z1369,Z1369⟩,⟨(R u49 Z2598 49),(R (R Z6779 u85 85) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨(R u90 Z505 90),(R (R Z4954 u76 76) u93 93),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1810,(R Z6039 u70 70),Z1810,Z1810⟩,⟨(R u127 Z2846 127),(R Z6972 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5156 u78 78) u100 100) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,Z6246,Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4510 u93 93) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6620,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R (R Z7553 u46 46) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z314 15),Z4809,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u32 Z1411 32),Z5840,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2657,Z6819,Z2657,Z2657⟩,Z3619⟩,⟨⟨Z573,(R (R Z4999 u76 76) u93 93),Z573,Z573⟩,⟨(R u38 Z1879 38),(R (R Z6086 u46 46) u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R Z7031 u46 46) u70 70),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5221 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2167,(R Z6319 u85 85),Z2167,Z2167⟩,⟨(R u108 Z3116 108),(R (R Z7268 u46 46) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4640,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R Z5614 u100 100),Z1192,Z1192⟩,⟨(R u49 Z2518 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩,⟨⟨Z365,(R (R Z4867 u100 100) u126 126),Z365,Z365⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5871 u126 126),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2682,Z6873,Z2682,Z2682⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R Z5043 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1998 u40 40),Z6138,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R Z7092 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩,⟨⟨Z949,(R Z5271 u100 100),Z949,Z949⟩,⟨(R u108 Z2217 108),(R (R Z6386 u46 46) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R Z3203 u30 30) u46 46) u54 54),Z7340,(R (R (R Z3203 u30 30) u46 46) u54 54),(R (R (R Z3203 u30 30) u46 46) u54 54)⟩,Z4194⟩⟩,⟨⟨⟨Z149,(R Z4728 u126 126),Z149,Z149⟩,⟨(R u90 Z1318 90),(R (R Z5669 u93 93) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,⟨Z3496,(R Z7755 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4914 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u113 Z2738 113),(R (R (R Z6913 u46 46) u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u15 Z735 15),(R Z5071 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6194 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u90 Z3006 90),Z7149,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3982⟩,⟨⟨Z973,(R Z5302 u126 126),Z973,Z973⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6470,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3254 127),(R (R Z7430 u46 46) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5453 u93 93) u126 126),Z1005,Z1005⟩,⟨(R (R Z2396 u78 78) u102 102),Z6578,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3298 127),(R Z7522 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4772 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R Z5784 u100 100),Z1382,Z1382⟩,⟨(R u113 Z2623 113),(R Z6790 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨(R u15 Z517 15),(R Z4963 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1815 u100 100),(R (R Z6047 u70 70) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z6978 u46 46) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5187 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2134,Z6270,Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R Z7228 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4076 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4568 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z5503,Z1141,Z1141⟩,⟨(R (R Z2477 u44 44) u46 46),Z6662,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3378,(R Z7565 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z334 79),(R Z4826 u93 93),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1424 90),Z5850,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2664,(R Z6825 u46 46),Z2664,Z2664⟩,Z3637⟩,⟨⟨(R Z588 u44 44),(R (R Z5015 u76 76) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1912,(R Z6091 u70 70),Z1912,Z1912⟩,⟨Z2912,(R Z7043 u82 82),Z2912,Z2912⟩,Z3849⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5241,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 Z2175 108),(R Z6338 u85 85),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3127 63),(R (R Z7289 u46 46) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4660,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1205 u22 22),Z5634,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2527 113),(R Z6721 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7663 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z377 u40 40),Z4886,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1659,Z5907,Z1659,Z1659⟩,⟨(R Z2694 u100 100),(R (R Z6884 u70 70) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3675⟩,⟨⟨(R Z692 u30 30),(R Z5052 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2004 104),(R Z6155 u46 46),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,Z7110,Z2961,Z2961⟩,Z3880⟩,⟨⟨Z953,(R Z5275 u100 100),Z953,Z953⟩,⟨(R u108 Z2224 108),(R Z6391 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3235 63),Z7361,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4208 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z4736 u76 76),Z160,Z160⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5690 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2549 49),(R Z6752 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7767,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z447 65),(R Z4922 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1762 u100 100),Z6007,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R Z6937 u70 70) u85 85),(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R u118 (R Z2800 u102 102) 118) u126 126)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),(R Z5095 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6202 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z3018,(R Z7169 u46 46),Z3018,Z3018⟩,(R Z4002 u93 93)⟩,⟨⟨Z977,Z5308,Z977,Z977⟩,⟨Z2327,Z6483,Z2327,Z2327⟩,⟨(R u127 Z3260 127),(R Z7450 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4466 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5470 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6590,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3319,(R Z7530 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u38 Z256 38),Z4781,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1390,(R (R Z5788 u100 100) u126 126),Z1390,Z1390⟩,⟨(R u113 Z2634 113),(R Z6798 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R u15 Z531 15),(R (R Z4981 u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1834,(R Z6062 u70 70),Z1834,Z1834⟩,⟨Z2877,(R Z6993 u70 70),Z2877,Z2877⟩,Z3799⟩,⟨⟨(R u15 Z765 15),(R Z5210 u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2145,Z6282,Z2145,Z2145⟩,⟨(R u108 Z3105 108),(R Z7235 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4579 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1176 u85 85) u88 88),(R Z5507 u126 126),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u104 Z2494 104),(R Z6690 u46 46),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3399,(R Z7619 u46 46),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z343 79),Z4836,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,Z5857,Z1464,Z1464⟩,⟨Z2668,Z6842,Z2668,Z2668⟩,Z3647⟩,⟨⟨Z618,(R (R (R Z5020 u76 76) u100 100) u126 126),Z618,Z618⟩,⟨(R Z1920 u102 102),(R Z6102 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z7067,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5246 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2179,(R Z6355 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3162 127),(R Z7308 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4152 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1259 u26 26),Z5639,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6728 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7684 u46 46),Z3463,Z3463⟩⟩,⟨⟨(R u104 Z397 104),Z4891,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),(R Z6893 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3682⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z5056 u76 76) u126 126),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u104 Z2010 104),(R Z6170 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2979,Z7117,Z2979,Z2979⟩,Z3886⟩,⟨⟨Z964,Z5289,Z964,Z964⟩,⟨(R u108 Z2271 108),Z6426,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3241 63),Z7376,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4232⟩⟩,⟨⟨⟨Z165,(R Z4744 u76 76),Z165,Z165⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5705 u93 93),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2569 113),(R Z6758 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,(R Z7791 u46 46),Z3525,Z3525⟩⟩,⟨⟨Z455,(R Z4929 u76 76),Z455,Z455⟩,⟨Z1774,Z6018,Z1774,Z1774⟩,⟨(R u63 Z2815 63),(R (R Z6949 u70 70) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩,⟨⟨(R u79 Z746 79),(R (R Z5101 u78 78) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2104,(R (R Z6219 u46 46) u82 82),Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z7178 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4028⟩,⟨⟨Z981,(R Z5312 u126 126),Z981,Z981⟩,⟨Z2331,Z6539,Z2331,Z2331⟩,⟨(R u63 Z3265 63),(R Z7465 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4368 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,Z5440,Z986,Z986⟩,⟨Z2342,(R Z6556 u46 46),Z2342,Z2342⟩,⟨(R u63 Z3270 63),(R Z7502 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4751 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1356,(R Z5772 u100 100),Z1356,Z1356⟩,⟨Z2594,Z6769,Z2594,Z2594⟩,⟨Z3553,(R Z7837 u46 46),Z3553,Z3553⟩⟩,⟨⟨(R Z483 u26 26),(R Z4935 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1791,(R (R Z6034 u70 70) u82 82),Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R Z6959 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨(R u79 Z751 79),(R (R Z5150 u78 78) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R Z6231 u82 82),Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨Z35,(R Z4492 u93 93),Z35,Z35⟩,⟨Z1037,Z5488,Z1037,Z1037⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6615 u46 46),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R (R Z7542 u46 46) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z305 15),(R Z4803 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u32 Z1400 32),Z5828,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2653,Z6812,Z2653,Z2653⟩,Z3616⟩,⟨⟨(R u79 Z557 79),(R (R Z4990 u76 76) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1873 38),(R Z6071 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2884 u40 40),(R (R Z7012 u46 46) u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3829⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z5218,(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u108 Z2164 108),(R Z6311 u85 85),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3113 108),(R Z7256 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4624,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1188,(R Z5610 u100 100),Z1188,Z1188⟩,⟨(R u49 Z2511 49),Z6706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z7648 u46 46),Z3434,Z3434⟩⟩,⟨⟨Z354,(R Z4864 u100 100),Z354,Z354⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5866,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2673,Z6855,Z2673,Z2673⟩,Z3656⟩,⟨⟨(R u15 Z633 15),(R Z5039 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z6130,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2946 113),(R Z7086 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨Z940,(R (R Z5257 u93 93) u126 126),Z940,Z940⟩,⟨(R Z2211 u44 44),(R Z6370 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7328 u46 46),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4714,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1287 u93 93),(R Z5651 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2537 113),Z6739,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4906 u76 76) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6905 u70 70) u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),(R Z5067 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2066 104),(R Z6182 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2991 u26 26),(R Z7141 u46 46),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z3976 u76 76)⟩,⟨⟨Z970,(R Z5297 u126 126),Z970,Z970⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6458,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3250 127),(R (R Z7408 u85 85) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z5447 u93 93),Z990,Z990⟩,⟨Z2347,Z6566,Z2347,Z2347⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7508 u46 46) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4765 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R (R Z5778 u100 100) u126 126),Z1375,Z1375⟩,⟨(R u49 Z2610 49),(R Z6783 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4956 u76 76) u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1812 u100 100),(R (R Z6042 u70 70) u85 85),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6973 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩,⟨⟨(R u79 Z757 79),(R Z5169 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2130,Z6254,Z2130,Z2130⟩,⟨Z3068,(R (R (R Z7211 u46 46) u82 82) u88 88),Z3068,Z3068⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4512 u93 93) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R Z5493 u126 126),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6627,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z7556 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z320 15),Z4810,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1412 32),Z5843,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2658,Z6820,Z2658,Z2658⟩,Z3620⟩,⟨⟨Z579,(R (R Z5000 u76 76) u93 93),Z579,Z579⟩,⟨Z1891,(R (R Z6087 u46 46) u70 70),Z1891,Z1891⟩,⟨(R u118 Z2896 118),(R (R Z7033 u46 46) u70 70),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5235 u93 93),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2169,(R Z6327 u85 85),Z2169,Z2169⟩,⟨(R u108 Z3117 108),(R Z7269 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4648 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1199 32),(R Z5615 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2524 49),(R (R Z6716 u70 70) u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7656 u46 46),Z3452,Z3452⟩⟩,⟨⟨Z370,Z4881,Z370,Z370⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R Z5872 u126 126),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2684,(R Z6878 u46 46),Z2684,Z2684⟩,Z3670⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5047 u76 76),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2001 u40 40),Z6139,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7094 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3877⟩,⟨⟨Z950,(R Z5272 u100 100),Z950,Z950⟩,⟨(R u108 Z2218 108),(R (R Z6387 u46 46) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3232 63),Z7353,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4196⟩⟩,⟨⟨⟨Z155,(R Z4732 u126 126),Z155,Z155⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5670 u93 93) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2543 49),Z6747,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7756,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4917 u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5996,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨(R u15 Z737 15),(R (R Z5072 u78 78) u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6195 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u90 Z3007 90),Z7151,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3984⟩,⟨⟨Z974,Z5304,Z974,Z974⟩,⟨Z2295,(R Z6478 u46 46),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z7444 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4322 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5466 u100 100),Z1006,Z1006⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z6586 u46 46),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7525 u88 88),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4774 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R (R Z5785 u100 100) u126 126),Z1387,Z1387⟩,⟨(R u113 Z2624 113),(R Z6794 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨(R u15 Z518 15),(R Z4964 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1821,(R Z6050 u70 70),Z1821,Z1821⟩,⟨Z2855,(R Z6979 u70 70),Z2855,Z2855⟩,Z3793⟩,⟨⟨(R u15 Z762 15),(R (R Z5189 u78 78) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R Z6278 u46 46),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7229 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4574 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5504,Z1148,Z1148⟩,⟨(R (R Z2478 u40 40) u46 46),Z6663,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3392,Z7568,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z335 79),(R Z4828 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1429,(R Z5851 u126 126),Z1429,Z1429⟩,⟨Z2665,Z6826,Z2665,Z2665⟩,Z3639⟩,⟨⟨(R Z589 u44 44),(R (R Z5017 u76 76) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1913,(R Z6092 u70 70),Z1913,Z1913⟩,⟨(R u49 Z2914 49),(R (R Z7049 u46 46) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3854⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5243,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u108 Z2176 108),(R Z6347 u85 85),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3128 63),(R Z7291 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4142 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4664,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,Z5635,Z1235,Z1235⟩,⟨(R u113 Z2528 113),(R Z6722 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7674 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R Z378 u40 40),Z4887,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5943,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z6887 u70 70) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3677⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z5053 u76 76) u126 126),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u104 Z2006 104),(R Z6156 u46 46),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,Z7112,Z2965,Z2965⟩,Z3881⟩,⟨⟨Z960,(R (R Z5276 u100 100) u126 126),Z960,Z960⟩,⟨(R u108 Z2225 108),(R Z6398 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3237 63),Z7367,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4738 u76 76),Z161,Z161⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5691 u93 93),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2550 49),(R Z6754 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,(R Z7772 u46 46),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z449 65),(R Z4924 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R Z6014 u46 46),Z1765,Z1765⟩,⟨Z2806,(R (R (R Z6942 u46 46) u70 70) u85 85),Z2806,Z2806⟩,Z3721⟩,⟨⟨(R u79 Z743 79),(R Z5098 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R Z6203 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7171,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4012 u100 100)⟩,⟨⟨Z978,(R Z5309 u126 126),Z978,Z978⟩,⟨Z2328,Z6490,Z2328,Z2328⟩,⟨(R u127 Z3261 127),(R Z7458 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4468 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5471 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2401,Z6598,Z2401,Z2401⟩,⟨Z3320,(R Z7531 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u38 Z262 38),Z4782,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1392,Z5817,Z1392,Z1392⟩,⟨(R u113 Z2635 113),(R (R Z6802 u46 46) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3596⟩,⟨⟨(R u79 Z550 79),(R Z4984 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6063 u70 70),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6997 u46 46) u70 70),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3800⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5212 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2146,Z6290,Z2146,Z2146⟩,⟨Z3106,(R Z7237 u82 82),Z3106,Z3106⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4580 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1177 u85 85) u88 88),(R Z5508 u126 126),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6691 u46 46),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3412,(R Z7627 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z344 79),(R Z4837 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1465,Z5858,Z1465,Z1465⟩,⟨Z2669,(R Z6844 u46 46),Z2669,Z2669⟩,Z3649⟩,⟨⟨(R u15 Z621 15),(R Z5032 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R Z6103 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2927 49),(R Z7074 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3863⟩,⟨⟨Z917,(R Z5251 u93 93),Z917,Z917⟩,⟨Z2180,(R Z6362 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z7310 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),Z5643,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),(R Z6731 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4901,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R (R Z6897 u46 46) u70 70),Z2700,Z2700⟩,Z3683⟩,⟨⟨(R u15 Z726 15),(R Z5058 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2013 104),(R (R Z6174 u82 82) u85 85),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2987 u26 26),Z7128,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3902 u78 78)⟩,⟨⟨Z965,Z5290,Z965,Z965⟩,⟨(R u108 Z2274 108),(R Z6436 u46 46),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3244 63),Z7385,(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4238⟩⟩,⟨⟨⟨Z173,(R Z4747 u76 76),Z173,Z173⟩,⟨Z1341,(R Z5761 u100 100),Z1341,Z1341⟩,⟨(R u113 Z2570 113),(R (R Z6760 u46 46) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R Z7793 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z459,(R Z4930 u76 76),Z459,Z459⟩,⟨Z1786,Z6026,Z1786,Z1786⟩,⟨(R u63 Z2821 63),(R (R Z6950 u70 70) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3739⟩,⟨⟨(R u79 Z747 79),(R (R Z5117 u78 78) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2105,(R (R Z6220 u46 46) u82 82),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R Z7180 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4036⟩,⟨⟨Z982,(R Z5431 u93 93),Z982,Z982⟩,⟨Z2338,Z6546,Z2338,Z2338⟩,⟨(R u63 Z3266 63),(R Z7467 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4422 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z987,Z5441,Z987,Z987⟩,⟨Z2343,Z6558,Z2343,Z2343⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7503 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4753 u78 78),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1364 u31 31),(R (R Z5773 u100 100) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2595 49),(R Z6775 u46 46),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3555,(R Z7839 u46 46),Z3555,Z3555⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4936 u76 76) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1808,(R (R Z6035 u70 70) u82 82),Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z6963 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩,⟨⟨(R u79 Z752 79),(R (R Z5153 u78 78) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R Z6238 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4500 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z5490,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6616 u46 46),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3335,(R Z7543 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z308 15),Z4806,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1401 32),Z5835,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2655,(R Z6814 u46 46),Z2655,Z2655⟩,Z3617⟩,⟨⟨(R Z562 u76 76),(R (R Z4995 u76 76) u93 93),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1874 38),(R Z6078 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7015 u70 70),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5219,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2165 108),(R Z6315 u85 85),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3114 108),(R (R Z7261 u46 46) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4118 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4628,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1190 32),(R Z5611 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u49 Z2514 49),Z6707,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,Z7649,Z3436,Z3436⟩⟩,⟨⟨Z356,(R Z4865 u100 100),Z356,Z356⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5869,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6860,Z2678,Z2678⟩,Z3658⟩,⟨⟨(R u15 Z634 15),(R Z5040 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z6132,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2947 113),(R Z7089 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨Z941,(R Z5269 u100 100),Z941,Z941⟩,⟨(R Z2212 u44 44),(R Z6371 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3201 u30 30) u46 46) u54 54),Z7333,(R (R (R Z3201 u30 30) u46 46) u54 54),(R (R (R Z3201 u30 30) u46 46) u54 54)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩,⟨⟨⟨Z141,Z4716,Z141,Z141⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5652 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2538 113),Z6742,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7744 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4908 u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u38 Z1723 38),Z5982,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6907 u70 70) u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3701⟩,⟨⟨(R u15 Z732 15),(R Z5069 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2076 104),(R Z6186 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u90 Z2995 90),Z7142,(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z3978 u78 78)⟩,⟨⟨Z971,Z5300,Z971,Z971⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6459,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3252 127),(R Z7424 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4252 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z5451 u93 93),Z995,Z995⟩,⟨Z2375,Z6567,Z2375,Z2375⟩,⟨(R u127 Z3295 127),(R Z7509 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R Z5779 u100 100),Z1376,Z1376⟩,⟨(R u113 Z2621 113),(R Z6784 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩,⟨⟨Z512,(R Z4959 u76 76),Z512,Z512⟩,⟨(R Z1813 u100 100),(R (R Z6043 u70 70) u85 85),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6974 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u15 Z759 15),(R Z5175 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,Z6258,Z2131,Z2131⟩,⟨Z3071,(R (R Z7212 u82 82) u88 88),Z3071,Z3071⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4560 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,Z5496,Z1132,Z1132⟩,⟨Z2454,(R Z6659 u46 46),Z2454,Z2454⟩,⟨Z3359,(R (R Z7561 u46 46) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z328 79),Z4811,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1413 32),Z5847,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2659,Z6821,Z2659,Z2659⟩,Z3632⟩,⟨⟨Z586,(R (R (R Z5001 u76 76) u93 93) u126 126),Z586,Z586⟩,⟨Z1897,(R (R Z6088 u46 46) u70 70),Z1897,Z1897⟩,⟨(R u118 (R u104 Z2897 104) 118),(R (R Z7039 u82 82) u88 88),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5237 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2173 108),(R (R Z6335 u46 46) u85 85),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3119,(R (R Z7279 u46 46) u82 82),Z3119,Z3119⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1200 32),(R (R Z5616 u100 100) u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2525 113),(R (R Z6717 u70 70) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,Z7657,Z3454,Z3454⟩⟩,⟨⟨(R Z375 u40 40),Z4883,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),(R Z5879 u70 70),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨Z2688,(R Z6880 u46 46),Z2688,Z2688⟩,Z3672⟩,⟨⟨Z676,(R Z5048 u76 76),Z676,Z676⟩,⟨(R Z2002 u40 40),Z6140,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z7108,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨Z951,(R Z5273 u100 100),Z951,Z951⟩,⟨(R u108 Z2219 108),(R (R Z6388 u46 46) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3233 63),Z7354,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4204⟩⟩,⟨⟨⟨Z158,(R (R Z4733 u76 76) u78 78),Z158,Z158⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5671 u93 93) u100 100) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2544 49),(R Z6748 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7763 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4918 u76 76) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5998,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6918 u70 70) u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3710⟩,⟨⟨(R u15 Z739 15),(R Z5089 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6198 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z3011 90),(R Z7159 u46 46),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3990⟩,⟨⟨Z975,Z5305,Z975,Z975⟩,⟨(R Z2319 u46 46),(R Z6479 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3257 127),(R Z7445 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4324 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z5467 u100 100),Z1016,Z1016⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6587 u46 46),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3317,(R (R Z7527 u46 46) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z238 65),Z4777,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R Z5786 u100 100),Z1388,Z1388⟩,⟨(R u113 Z2632 113),(R Z6796 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u15 Z519 15),(R (R Z4965 u76 76) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1822,(R Z6054 u70 70),Z1822,Z1822⟩,⟨Z2859,(R Z6981 u70 70),Z2859,Z2859⟩,Z3794⟩,⟨⟨(R u15 Z763 15),(R Z5190 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,(R Z6279 u46 46),Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R Z7232 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4576 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u31 31),(R Z5505 u126 126),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6670,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z340 79),Z4831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1435 90),(R Z5852 u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2666,Z6828,Z2666,Z2666⟩,Z3641⟩,⟨⟨(R Z590 u44 44),(R (R Z5018 u76 76) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1918 u102 102),(R Z6098 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),(R Z7052 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3858⟩,⟨⟨(R Z887 u22 22),Z5244,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 Z2177 108),(R Z6350 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3137 63),(R Z7299 u85 85),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4144 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5636,Z1254,Z1254⟩,⟨(R u113 Z2529 113),(R Z6723 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7677,Z3460,Z3460⟩⟩,⟨⟨(R Z379 u40 40),(R Z4888 u126 126),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R Z6889 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3679⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5054 u76 76),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u104 Z2007 104),Z6158,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2968,(R Z7114 u46 46),Z2968,Z2968⟩,Z3882⟩,⟨⟨Z961,Z5285,Z961,Z961⟩,⟨Z2241,(R Z6399 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7373 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4224⟩⟩,⟨⟨⟨Z162,(R (R Z4739 u76 76) u93 93),Z162,Z162⟩,⟨(R u90 Z1330 90),(R Z5699 u93 93),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2551 49),(R Z6755 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7773,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4925 u76 76) u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,(R Z6015 u46 46),Z1770,Z1770⟩,⟨(R u63 Z2808 63),(R (R Z6943 u70 70) u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3722⟩,⟨⟨(R u79 Z744 79),(R Z5099 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2086,(R Z6210 u82 82),Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4020⟩,⟨⟨Z979,Z5310,Z979,Z979⟩,⟨Z2329,Z6534,Z2329,Z2329⟩,⟨(R u127 Z3263 127),(R Z7460 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4476 u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1020 u82 82),(R (R Z5472 u100 100) u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,(R (R Z7535 u46 46) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z268 u22 22),(R Z4783 u126 126),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,Z5819,Z1393,Z1393⟩,⟨(R u113 Z2636 113),(R Z6803 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u79 Z551 79),(R Z4987 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6066 u70 70),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2881 u54 54),(R Z6998 u70 70),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3823⟩,⟨⟨(R u15 Z767 15),Z5214,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2156,Z6291,Z2156,Z2156⟩,⟨(R u108 Z3107 108),(R Z7248 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4584 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1179 u85 85) u88 88),(R Z5591 u93 93),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6698 u46 46),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3417,Z7643,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4839 u93 93) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1468 u30 30) u31 31),Z5860,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨Z2670,Z6847,Z2670,Z2670⟩,Z3651⟩,⟨⟨(R u15 Z622 15),(R Z5033 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,Z6106,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z7081 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩,⟨⟨Z922,(R Z5254 u93 93),Z922,Z922⟩,⟨Z2182,(R Z6363 u88 88),Z2182,Z2182⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7311 u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4690 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1264 90),Z5647,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2534 113),(R Z6734 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨Z406,(R Z4902 u126 126),Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6900 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3684⟩,⟨⟨(R u15 Z727 15),(R (R Z5061 u78 78) u93 93),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2029,(R (R Z6175 u82 82) u85 85),Z2029,Z2029⟩,⟨(R Z2988 u26 26),(R Z7133 u46 46),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3922⟩,⟨⟨Z966,Z5294,Z966,Z966⟩,⟨(R u108 Z2280 108),Z6438,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7387,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,Z4240⟩⟩,⟨⟨⟨Z179,(R Z4748 u76 76),Z179,Z179⟩,⟨Z1343,(R Z5762 u100 100),Z1343,Z1343⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6761 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3539,Z7795,Z3539,Z3539⟩⟩,⟨⟨Z460,(R Z4931 u76 76),Z460,Z460⟩,⟨Z1787,Z6027,Z1787,Z1787⟩,⟨(R u63 Z2824 63),(R (R (R Z6955 u46 46) u70 70) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R Z5120 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,(R Z6222 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R Z7184 u46 46) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4040⟩,⟨⟨Z983,(R Z5433 u100 100),Z983,Z983⟩,⟨Z2339,Z6547,Z2339,Z2339⟩,⟨(R u63 Z3267 63),(R Z7491 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4424 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R Z5442 u126 126),Z988,Z988⟩,⟨Z2344,Z6559,Z2344,Z2344⟩,⟨(R u63 Z3272 63),(R Z7504 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4755 u78 78),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1366 u31 31),(R Z5775 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R Z7850 u46 46),Z3559,Z3559⟩⟩,⟨⟨(R u90 Z495 90),(R Z4953 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1809,(R Z6038 u70 70),Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R (R Z6967 u46 46) u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R Z5154 u78 78) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,Z6242,Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4508 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z5491,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6619,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z7545 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z309 15),Z4807,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z5837 u126 126),Z1404,Z1404⟩,⟨Z2656,Z6817,Z2656,Z2656⟩,Z3618⟩,⟨⟨Z568,(R (R Z4998 u76 76) u93 93),Z568,Z568⟩,⟨(R u38 Z1875 38),(R Z6079 u70 70),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 Z2886 118),(R (R Z7023 u46 46) u70 70),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5220,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2166 108),(R Z6318 u85 85),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3115,(R Z7262 u82 82),Z3115,Z3115⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4636,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1191 32),(R Z5613 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u49 Z2515 49),(R Z6713 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7651,Z3437,Z3437⟩⟩,⟨⟨Z359,(R Z4866 u100 100),Z359,Z359⟩,⟨(R u32 Z1624 32),(R Z5870 u126 126),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2680,(R Z6870 u46 46),Z2680,Z2680⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R (R Z5041 u76 76) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7091 u46 46) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨Z948,(R Z5270 u100 100),Z948,Z948⟩,⟨(R Z2214 u44 44),(R Z6378 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3202 u30 30) u46 46) u54 54),Z7334,(R (R (R Z3202 u30 30) u46 46) u54 54),(R (R (R Z3202 u30 30) u46 46) u54 54)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨Z146,(R Z4720 u126 126),Z146,Z146⟩,⟨(R u90 Z1317 90),(R (R Z5665 u93 93) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2540 113),(R Z6744 u46 46),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7745,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 Z1725 38),Z5990,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6909 u70 70) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3703⟩,⟨⟨(R u15 Z734 15),(R Z5070 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6187 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u90 Z3001 90),Z7144,(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z3980 u78 78)⟩,⟨⟨Z972,Z5301,Z972,Z972⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6463,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3253 127),(R Z7425 u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z5452 u93 93),Z1004,Z1004⟩,⟨(R (R Z2395 u102 102) u126 126),Z6570,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3296 127),(R Z7511 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4771,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1381,(R Z5783 u100 100),Z1381,Z1381⟩,⟨(R u113 Z2622 113),(R (R Z6789 u46 46) u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨(R u15 Z513 15),(R Z4962 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1814 u100 100),(R (R Z6046 u70 70) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6976 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩,⟨⟨(R u15 Z760 15),(R Z5180 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,Z6262,Z2133,Z2133⟩,⟨Z3086,(R (R Z7214 u82 82) u88 88),Z3086,Z3086⟩,(R (R Z4074 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,Z5501,Z1136,Z1136⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6660 u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3375,(R (R Z7563 u46 46) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z331 79),(R Z4812 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1422 90),(R Z5849 u126 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2661,Z6823,Z2661,Z2661⟩,Z3633⟩,⟨⟨(R Z587 u44 44),(R (R Z5014 u76 76) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1911,(R Z6090 u70 70),Z1911,Z1911⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z7041 u82 82),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5240,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2174 108),(R (R Z6336 u46 46) u85 85),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3124,(R (R Z7287 u46 46) u82 82),Z3124,Z3124⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4656,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1202 32),Z5628,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2526 113),(R Z6719 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z7659,Z3455,Z3455⟩⟩,⟨⟨(R Z376 u40 40),Z4885,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5899 u88 88),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2691,Z6882,Z2691,Z2691⟩,Z3674⟩,⟨⟨Z682,(R Z5051 u76 76),Z682,Z682⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨(R u113 Z2958 113),Z7109,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨Z952,(R Z5274 u100 100),Z952,Z952⟩,⟨(R u108 Z2223 108),(R Z6390 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3234 63),Z7359,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4206 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4734 u76 76),Z159,Z159⟩,⟨(R u90 Z1324 90),(R Z5689 u93 93),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2545 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7765 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4919 u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6006,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6929 u70 70),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3716⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5092 u78 78) u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6199 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3012 u126 126),(R Z7167 u46 46),(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z3992⟩,⟨⟨Z976,Z5307,Z976,Z976⟩,⟨Z2326,Z6482,Z2326,Z2326⟩,⟨(R u127 Z3259 127),(R (R Z7449 u46 46) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5469 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6588 u46 46),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3318,(R Z7528 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4780,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1389,(R (R Z5787 u100 100) u126 126),Z1389,Z1389⟩,⟨(R u113 Z2633 113),(R Z6797 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u15 Z525 15),(R (R Z4979 u76 76) u93 93),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1828,(R Z6055 u70 70),Z1828,Z1828⟩,⟨Z2866,(R Z6992 u70 70),Z2866,Z2866⟩,Z3797⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5209,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2144,(R Z6280 u46 46),Z2144,Z2144⟩,⟨(R u108 Z3100 108),(R (R Z7234 u46 46) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4577 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u31 31),Z5506,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6671,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3397,(R Z7601 u46 46),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z341 79),Z4835,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5853,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2667,Z6839,Z2667,Z2667⟩,Z3642⟩,⟨⟨(R Z591 u44 44),(R (R Z5019 u76 76) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1919 u102 102),(R Z6099 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z7054 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩,⟨⟨(R Z888 u26 26),Z5245,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z2178 108),(R Z6354 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3140 63),(R Z7307 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4150 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4672 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1256 u26 26),(R Z5637 u126 126),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6727 u46 46) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7682 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u104 Z386 104),Z4890,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5955 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),(R Z6891 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3680⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z5055 u76 76) u126 126),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u104 Z2009 104),Z6166,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,Z7115,Z2977,Z2977⟩,Z3885⟩,⟨⟨Z963,Z5288,Z963,Z963⟩,⟨(R u108 Z2269 108),Z6418,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3239 63),Z7374,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4228⟩⟩,⟨⟨⟨Z164,(R (R Z4741 u76 76) u100 100),Z164,Z164⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5702 u93 93),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6756 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3519,(R Z7783 u46 46),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4927 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1773,(R Z6016 u46 46),Z1773,Z1773⟩,⟨(R u63 Z2814 63),(R (R Z6947 u70 70) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩,⟨⟨(R u79 Z745 79),(R Z5100 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2099,(R (R Z6218 u46 46) u82 82),Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R Z7176 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4024⟩,⟨⟨Z980,(R Z5311 u126 126),Z980,Z980⟩,⟨Z2330,Z6538,Z2330,Z2330⟩,⟨Z3264,(R (R Z7464 u46 46) u85 85),Z3264,Z3264⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4488 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),Z5481,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7536 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z300,Z4800,Z300,Z300⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨Z2645,(R Z6805 u88 88),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R u79 Z555 79),(R Z4988 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6067 u70 70),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2882 u40 40) u54 54),(R (R Z7005 u46 46) u70 70),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z3826⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5215,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6294 u85 85) u88 88),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u108 Z3109 108),(R (R Z7253 u46 46) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4587 u100 100) u126 126),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1180 u88 88),(R Z5595 u93 93),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6699 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7644,Z3418,Z3418⟩⟩,⟨⟨Z349,(R Z4846 u93 93),Z349,Z349⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5861 u126 126),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2671,Z6848,Z2671,Z2671⟩,Z3652⟩,⟨⟨(R u15 Z630 15),(R Z5034 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1931 38),(R Z6114 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R Z7083 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨Z935,(R Z5255 u93 93),Z935,Z935⟩,⟨Z2187,(R Z6366 u88 88),Z2187,Z2187⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z7317 u88 88),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4692 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1265 90),Z5648,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2535 113),Z6736,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7737 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z411 1),(R Z4903 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5970 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3686⟩,⟨⟨(R u15 Z728 15),(R (R Z5063 u78 78) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2064 104),(R (R Z6178 u82 82) u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2989 u26 26),Z7134,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z3927 u93 93)⟩,⟨⟨Z967,Z5295,Z967,Z967⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6454,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3248 127),(R Z7392 u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4242⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4749 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1345,(R Z5770 u100 100),Z1345,Z1345⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6765 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3542,(R Z7812 u46 46),Z3542,Z3542⟩⟩,⟨⟨Z470,(R Z4933 u76 76),Z470,Z470⟩,⟨Z1788,(R Z6030 u70 70),Z1788,Z1788⟩,⟨(R u63 Z2826 63),(R (R Z6956 u70 70) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩,⟨⟨(R u79 Z749 79),(R Z5124 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R Z6223 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z7185 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4044⟩,⟨⟨Z984,Z5436,Z984,Z984⟩,⟨Z2340,(R Z6554 u46 46),Z2340,Z2340⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7495 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩,Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25380 ok25380)
