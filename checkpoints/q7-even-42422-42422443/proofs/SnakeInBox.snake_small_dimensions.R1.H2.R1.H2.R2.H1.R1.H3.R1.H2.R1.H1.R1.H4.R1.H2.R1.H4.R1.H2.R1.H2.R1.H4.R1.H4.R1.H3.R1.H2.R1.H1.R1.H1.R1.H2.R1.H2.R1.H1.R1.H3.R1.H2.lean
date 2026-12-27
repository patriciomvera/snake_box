import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s20270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837759151358033948) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 1134992876326453276) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 111063492804656) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1044956066809086000) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 1135012670153392192) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412501) (lf 9298023799943902789678) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 101158828146696) (lf 134704470319253) (lf 134704470319253)) (lf 1007711)) (node (node (lf 14429642899) (lf 819734305072136208) (lf 14429642899) (lf 14429642899)) (node (lf 67623924883483) (lf 954865383637680186) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555702301) (lf 7674692288364302270476) (lf 53332555702301) (lf 53332555702301)) (lf 3211559)) (node (node (lf 4362346525) (lf 864791188308672536) (lf 4362346525) (lf 4362346525)) (node (lf 5704884293) (lf 14965571592) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266164902) (lf 936846584397053988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1080956280485314600) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 7822203205952626606120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965261) (lf 882810542673657912) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513980628) (lf 7674728341350577111096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175837705) (lf 13087211616) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 864791188308672564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1098971775351734280) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658067553)) (node (node (lf 14698127515) (lf 954842292282884112) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 963875881427320896) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 9002758786880050085908) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 1400995) (lf 6443073560) (lf 1400995) (lf 1400995)) (node (lf 5436399685) (lf 134148203995144) (lf 5436399685) (lf 5436399685)) (node (lf 1925291) (lf 1098986069003108388) (lf 1925291) (lf 1925291)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 100066497314868) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 1044942872669577284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 7748569367438147846212) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 1080943082922508304) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 105561169854516) (lf 31339772813353) (lf 31339772813353)) (node (lf 991317) (lf 936852081955274760) (lf 991317) (lf 991317)) (lf 3326211)) (node (node (lf 85837127663781805736230924) (lf 963856087935844376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 1135026961187029068) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 6936804515414115024916) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 100617059377319) (lf 131948912312344) (lf 100617059377319) (lf 100617059377319)) (node (lf 860241) (lf 1098983321835044876) (lf 860241) (lf 860241)) (node (lf 7449731119) (lf 6936777503711955402790) (lf 7449731119) (lf 7449731119)) (lf 819744752043212816))) (node (node (node (lf 13624369291) (lf 1135007172595253302) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 819750793317351470) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 747678904554258440) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658288700)) (node (node (lf 83418980840614172431630340) (lf 783705503489703952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023593) (lf 864791192066850870) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 1098992666072973320) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 221199) (lf 927837185984806936) (lf 221199) (lf 221199)) (node (lf 96718788228421268019740704) (lf 1135024762163822678) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2007269) (lf 936839987327189028) (lf 2007269) (lf 2007269)) (lf 3293523)) (node (node (lf 57727112241189) (lf 85767007666204) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 115461539381284) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074449) (lf 846774590507466800) (lf 132507192074449) (lf 132507192074449)) (lf 105564055535640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667432988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15570641062) (lf 963856090218020892) (lf 15570641062) (lf 15570641062)) (node (lf 8781650092016033906830) (lf 127556167467056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8117414167024857743410) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 138549404860492) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 95665565302830) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 111055640756232) (lf 134704470204565) (lf 134704470204565)) (lf 2105583)) (node (node (lf 31337759285257) (lf 7822284257551779889168) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 981886981401952314) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 765693303332306964) (lf 139103053766869) (lf 139103053766869)) (lf 3326251)) (node (node (lf 6509830169) (lf 102261024309272) (lf 6509830169) (lf 6509830169)) (node (lf 125357547602052) (lf 105015977410568) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404841) (lf 846777889042399268) (lf 132506789404841) (lf 132506789404841)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 819750800632234030) (lf 2483200005) (lf 2483200005)) (node (lf 1548429) (lf 837761893560385576) (lf 1548429) (lf 1548429)) (node (lf 62127843418129) (lf 1044940129259290680) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 8117477220718175928376) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072136) (lf 702640708586242064) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 100063611633716) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 108856349163528) (lf 6510272597) (lf 6510272597)) (lf 8658034753)) (node (node (lf 8043618171440365453450) (lf 981863890047156240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 105561170116672) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 9002776801278559600660) (lf 843877) (lf 843877)) (lf 3277113)) (node (node (lf 10773348921001831055364) (lf 113257751363608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 663623) (lf 860280996711710732) (lf 663623) (lf 663623)) (node (lf 16980517099) (lf 1044946171204288548) (lf 16980517099) (lf 16980517099)) (lf 3539325))) (node (node (node (lf 1677860873) (lf 119857706909748) (lf 1677860873) (lf 1677860873)) (node (lf 62126769446959) (lf 1134999473396219944) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 936859785985917002) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599019) (lf 9003056050843736145988) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 702640711807500304) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 113256140750900) (lf 35737953558553) (lf 35737953558553)) (node (lf 794649) (lf 936856480001851400) (lf 794649) (lf 794649)) (lf 3178765)) (node (node (lf 103914654638229) (lf 1134992876326060056) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 138546787582028) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 9002857866071852417044) (lf 1990851) (lf 1990851)) (lf 3424585)) (node (node (lf 127005875314855) (lf 138546787581976) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530699875680264) (lf 860285395295158292) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 16175194287) (lf 9002857875967457067046) (lf 16175194287) (lf 16175194287)) (lf 927831143100301328))) (node (node (node (lf 9887797105876965343236) (lf 102265520914490) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376620322978) (lf 95663954493486) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820693) (lf 828743699054886920) (lf 6241820693) (lf 6241820693)) (lf 16980599005)) (node (node (lf 117108525670533) (lf 7822203192758487072784) (lf 117108525670533) (lf 117108525670533)) (node (lf 94300641436780481642561560) (lf 963870382258569270) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9224371956382669815962) (lf 1099005860212703240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522845)) (node (node (lf 1319055) (lf 95663954444312) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151800) (lf 119854821277786) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 97859890708516) (lf 7047274567) (lf 7047274567)) (lf 3473755)) (node (node (lf 31338833174537) (lf 819740900531290140) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140421) (lf 860288695038050342) (lf 51132727140421) (lf 51132727140421)) (node (lf 1153054011731804368) (lf 846777889042399280) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 117658683621400)))) (node (node (node (node (lf 1335429) (lf 783718705078321192) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 1080949679992864796) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523155985) (lf 882810542271004722) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434528969722038816768052) (lf 9002902918560800620594) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 1135020366734786638) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 963865985822670894) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098995421161226388) (lf 134148203511816) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056383)) (node (node (lf 84626873552489231146975240) (lf 9298023783451228373008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7010609527555859234970) (lf 927847081589702720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944788) (lf 846758097832935444) (lf 138553297944788) (lf 138553297944788)) (lf 3162419)) (node (node (lf 10805813393) (lf 954868679756480536) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883271) (lf 108858027065352) (lf 56630687883271) (lf 56630687883271)) (node (lf 128108541542568) (lf 936852081955274788) (lf 128108541542568) (lf 128108541542568)) (lf 3277173))) (node (node (node (lf 13221601413) (lf 954858789453594670) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 1134999473396023336) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 945860937725395004) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 8560172059089269456956) (lf 16577781975) (lf 16577781975))) (node (node (lf 114358941237388) (lf 837748699420622864) (lf 114358941237388) (lf 114358941237388)) (node (lf 135801968418983) (lf 954865381221548084) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967255) (lf 134148203610120) (lf 8120967255) (lf 8120967255)) (lf 17249050865)) (node (node (lf 18143888187405) (lf 1134986279256850448) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 1135012667536113728) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 1098959680723877908) (lf 942183) (lf 942183)) (lf 3522875)) (node (node (lf 30239724216359) (lf 1135023662652096536) (lf 30239724216359) (lf 30239724216359)) (node (lf 581641) (lf 860290892316508172) (lf 581641) (lf 581641)) (node (lf 1974501) (lf 1098999263142838308) (lf 1974501) (lf 1974501)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 837769597188259894) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 963862687287787560) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410819158163) (lf 1044956072647655516) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 9003056051943247773766) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 6420223621556246741008) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 116554675683380) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 945864778902454280) (lf 51133398278219) (lf 51133398278219)) (lf 3490065)) (node (node (lf 121508719730829) (lf 864783491727163416) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1080977167783559246) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 9002893894868871446548) (lf 7047258181) (lf 7047258181)) (lf 3342667)) (node (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233316286277107722) (lf 1044940126843371540) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 936842186350526506) (lf 16040911023) (lf 16040911023)) (lf 89619862323216))) (node (node (node (lf 9731940485) (lf 105564055633984) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579237) (lf 819750796135940142) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 909808493555515400) (lf 64327672045637) (lf 64327672045637)) (lf 17249050813)) (node (node (lf 954848892909928580) (lf 9297942718657935556624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 1135007169977974838) (lf 12886417590) (lf 12886417590)) (node (lf 68725987057755) (lf 990868890009763852) (lf 68725987057755) (lf 68725987057755)) (lf 3522847)) (node (node (lf 1564827) (lf 100059182432280) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 138546787582048) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 114354578391076) (lf 16577798375) (lf 16577798375)) (lf 3440993)) (node (node (lf 26940786647049) (lf 9297996768450533867548) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 990896932791222314) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 1044936275599491120) (lf 8255332435) (lf 8255332435)) (lf 131952334995480)))) (node (node (node (node (lf 1335435) (lf 92369916100648) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1134992876326813724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 990896933328093234) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461525) (lf 7674692312553558081592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 117658683899990) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1080959576134516782) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 1044926379994693640) (lf 5839151175) (lf 5839151175)) (lf 1958079)) (node (node (lf 6107389979) (lf 79172890886160) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 927847082797678656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1044916484390027284) (lf 778331) (lf 778331)) (lf 3424565)) (node (node (lf 319523) (lf 1080969471201902616) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 127556167467016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 909834881834975268) (lf 7181262891) (lf 7181262891)) (lf 3449251))) (node (node (node (lf 79187223900077411688054791) (lf 107214061436974) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1071961176664260774) (lf 7822284270745919422504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773392) (lf 891820491177246788) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121131065) (lf 9003002003250161090620) (lf 8121131065) (lf 8121131065))) (node (node (lf 1204243) (lf 954842291477086224) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 105558217064500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 1044936275599491080) (lf 8120885273) (lf 8120885273)) (lf 3162371)) (node (node (lf 51131384569877) (lf 756690501989793816) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1135020364117164108) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 7305712375291212873748) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 56628003266567) (lf 1135024762163740696) (lf 56628003266567) (lf 56628003266567)) (node (lf 5436383241) (lf 936853735249412108) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 846767993437683750) (lf 1957999) (lf 1957999)) (lf 734172510832263184))) (node (node (node (lf 11476770955) (lf 981884785264377910) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 92367030583336) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 891789696731021320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298289549712696230074)) (node (node (lf 15944596496403) (lf 7822176171160722800656) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 8053850164) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357895706) (lf 1044946171204288520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 1134999473395925016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222010417) (lf 116556286394452) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 9003056024455457079316) (lf 6778560549) (lf 6778560549)) (lf 3490127)) (node (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 105015708942372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323012656) (lf 7231970447087142141994) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 95668450738200))) (node (node (node (lf 1171471) (lf 105564055797824) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 7822284274044454305838) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206611) (lf 91262015537160) (lf 134705007206611) (lf 134705007206611)) (lf 16980353213)) (node (node (lf 3691192343) (lf 1134986279256490000) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 927843783054819386) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 7231952416195958210572) (lf 68725718605853) (lf 68725718605853)) (lf 3260709)) (node (node (lf 1564815) (lf 117653515960344) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 105013292728328) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 828760191729549348) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 57727112224777) (lf 9298023790048298139676) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967751) (lf 105015708942384) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 936856480001851440) (lf 16443662547) (lf 16443662547)) (lf 756694358065217564))))) (node (node (node (node (node (lf 155655) (lf 864780749122306076) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 927827291588378652) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 114362027737136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 1098999263142838320) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 119857706909772) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 927837185985052718) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 103358119837704) (lf 134705007206597) (lf 134705007206597)) (lf 115457138689183988937637950)) (node (node (lf 12282159239) (lf 837748700628860944) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 963872581281824826) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 9002857861673805905932) (lf 68725987057693) (lf 68725987057693)) (lf 3162411)) (node (node (lf 6509830173) (lf 100062001020952) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943859833552900) (lf 12818186248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 990889780730806308) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 92369916461096) (lf 2483101701) (lf 2483101701)) (node (lf 12684976269) (lf 783718700582027304) (lf 12684976269) (lf 12684976269)) (node (lf 5436448785) (lf 909832140437930040) (lf 5436448785) (lf 5436448785)) (node (lf 138554908639444) (lf 8117450199120411656248) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 44533509398541) (lf 138549404860512) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 954863182198259764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 97859890708488) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067521)) (node (node (lf 12550627475) (lf 954842293893496848) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 981890278326222912) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 6567806583544469602324) (lf 1827023) (lf 1827023)) (lf 3506487)) (node (node (lf 1466531) (lf 8053686296) (lf 1466531) (lf 1466531)) (node (lf 581701) (lf 134155384815624) (lf 581701) (lf 581701)) (node (lf 16040943819) (lf 1044943972181000228) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 102265520603188) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 981877083783921704) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 1098986074036666436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 8117504248913009967172) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 79172890460176) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 1135012667535654964) (lf 31339772813337) (lf 31339772813337)) (node (lf 696345) (lf 1044938474622779400) (lf 696345) (lf 696345)) (lf 3424519)) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 131948912312396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 7674674278363839266836) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 96218610196615) (lf 8053850136) (lf 96218610196615) (lf 96218610196615)) (node (lf 663561) (lf 105013292859412) (lf 663561) (lf 663561)) (node (lf 16175194347) (lf 9002812839971183280166) (lf 16175194347) (lf 16175194347)) (lf 837759150552727568))) (node (node (node (lf 13624500363) (lf 864793393975787578) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 837765192095268910) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 765693303332175880) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227422780)) (node (node (lf 83418980840616371454885892) (lf 6715398548333900709904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 100062001201206) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1044950569250865160) (lf 138003407855819) (lf 138003407855819)) (lf 3391773)) (node (node (lf 86441664369572614215221262) (lf 954858784151683096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557171361) (lf 1080981566367072342) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876165) (lf 1044926379994693668) (lf 1876165) (lf 1876165)) (lf 3342675)) (node (node (lf 31339370061863) (lf 954848888547082268) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458688581) (lf 120959097602084) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 936846584397054000) (lf 17248952553) (lf 17248952553)) (lf 107215269134360)))) (node (node (node (node (lf 1106053) (lf 1080953531236483100) (lf 1106053) (lf 1106053)) (node (lf 15570763945) (lf 981870487116922908) (lf 15570763945) (lf 15570763945)) (node (lf 1712209) (lf 134153237332016) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 9002857882564526833714) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 981897979403911246) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 927837187193028654) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 114354578292744) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105535)) (node (node (lf 1677893641) (lf 864770299735310352) (lf 1677893641) (lf 1677893641)) (node (lf 103916399648939) (lf 102262635233338) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 81367081975828) (lf 121510733455517) (lf 121510733455517)) (lf 3359023)) (node (node (lf 4362346513) (lf 102262634922008) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 107764957872136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 936849882931986468) (lf 131957033582820) (lf 131957033582820)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 837765199141748782) (lf 4630683653) (lf 4630683653)) (node (lf 12617859212) (lf 864783491727261736) (lf 12617859212) (lf 12617859212)) (node (lf 7584096337) (lf 1098983324787834936) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 8560226100085774745656) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059469) (lf 756683904919994384) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 1135007169977434164) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 114354578391048) (lf 8120885333) (lf 8120885333)) (lf 8657969249)) (node (node (lf 1286173) (lf 981863891657768976) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1135012667535917120) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 801722100888240148) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 1135020364117164056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094343) (lf 105012756086796) (lf 7047094343) (lf 7047094343)) (node (lf 1974507) (lf 1044949469739221028) (lf 1974507) (lf 1974507)) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 10939531316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688721) (lf 954855486422417448) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 990902981514461258) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599003) (lf 8117504250012521594950) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 702640713149677584) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 1080977167783411764) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967193) (lf 1044942872669356040) (lf 8120967193) (lf 8120967193)) (lf 3244301)) (node (node (lf 103914386137229) (lf 783718697226534936) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 954876377143345230) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 7305793440084505690132) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 100617059360903) (lf 756690502795198492) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 860290892853379092) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8117477210822571278374) (lf 16040943823) (lf 16040943823)) (lf 89619862126608))) (node (node (node (lf 9887797112474035109892) (lf 1080966176089964602) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089971177395601554) (lf 1080959575597154350) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852433477) (lf 846758097832804360) (lf 7852433477) (lf 7852433477)) (lf 16980598973)) (node (node (lf 85771907383428) (lf 783705506442493968) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719529) (lf 981884780768084022) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 76969035464716) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 1564833) (lf 1080959575597105176) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595545760) (lf 1135026961187078234) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 101158828245028) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 57728185999399) (lf 9297978754052024352796) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 105014769352746) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 882806686598234160) (lf 1990771) (lf 1990771)) (lf 117660831105048)))) (node (node (node (node (lf 1138823) (lf 819747502097350696) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 85769960816668) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223439) (lf 891817741525762098) (lf 6510223439) (lf 6510223439)) (node (lf 112434676543674628493180980) (lf 9002947954557074407474) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 1080980469741125716) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 1080959575597514798) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 91262686642184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023663)) (node (node (lf 1269787) (lf 927820693310636048) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 105559559340096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 882786895388770324) (lf 138553297944732) (lf 138553297944732)) (lf 3195187)) (node (node (lf 12953329821) (lf 963875879145439256) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 114362027737096) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 990895278289027108) (lf 131957033582760) (lf 131957033582760)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 963865988708352046) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 7084369471799921393704) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595473) (lf 990896933999181884) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781943) (lf 8560181066288524214332) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233932) (lf 864770297587499024) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 963872580610506804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272537) (lf 1098976173398310920) (lf 6510272537) (lf 6510272537)) (lf 17249050817)) (node (node (lf 33537319477269) (lf 1080943083460100112) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187741) (lf 113256140750924) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 6789203541226405904404) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 56627600613383) (lf 117654187327512) (lf 56627600613383) (lf 56627600613383)) (node (lf 7047012361) (lf 882810539720867852) (lf 7047012361) (lf 7047012361)) (node (lf 2072817) (lf 1099005860212703268) (lf 2072817) (lf 2072817)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 981877084186689576) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361377491) (lf 1099005865245966440) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 8560280156475442823248) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 756683905725431824) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 117654187327540) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626206978123) (lf 990900775847247880) (lf 67626206978123) (lf 67626206978123)) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 92365419511832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 113257751511118) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 8560181044298291658772) (lf 7047258149) (lf 7047258149)) (lf 3359055)) (node (node (lf 8486285992611741450374) (lf 783712100559470620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 1098983322371915796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 6936777505910978658346) (lf 16040714415) (lf 16040714415)) (lf 1134996725959720976))) (node (node (node (lf 10537279629) (lf 927847087293972544) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 8855256906177794457646) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 936830091722391560) (lf 51132995510293) (lf 51132995510293)) (lf 16980549853)) (node (node (lf 116558702747780) (lf 864770297587728400) (lf 116558702747780) (lf 116558702747780)) (node (lf 12416630952) (lf 864793388137316410) (lf 12416630952) (lf 12416630952)) (node (lf 53332555816989) (lf 1044912086343516172) (lf 53332555816989) (lf 53332555816989)) (lf 3178789)) (node (node (lf 1826971) (lf 102258474123288) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 134153237332063) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 120952453464100) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 57727649128485) (lf 864776895462899740) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1044940128319766570) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 1098979471933243440) (lf 7718199347) (lf 7718199347)) (lf 10939727896)))) (node (node (node (node (lf 1335443) (lf 963862690173468712) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 783718697629237288) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 1044940128856637490) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754148) (lf 9002857885863061717048) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9346855575561) (lf 1080983768276009050) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 9298239972726016966702) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1098969576328445960) (lf 135804116164807) (lf 135804116164807)) (lf 9445859000902036996286)) (node (node (lf 10537361555) (lf 1134986279256686608) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 927847084408291392) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1098959680723779604) (lf 778327) (lf 778327)) (lf 3506485)) (node (node (lf 352291) (lf 105561169854488) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 127550328922120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958123) (lf 936856480001851428) (lf 1958123) (lf 1958123)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1080959579020197934) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 864783493874843688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 945863686705791044) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121032761) (lf 7674737355146901635140) (lf 8121032761) (lf 8121032761))) (node (node (lf 1812111379) (lf 963849490866044944) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 954868679756480564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794709) (lf 1098979471933243400) (lf 794709) (lf 794709)) (lf 3219847)) (node (node (lf 85835946946058649289785356) (lf 783712100156669976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 117654187327564) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 7674647256766074994708) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 88859811120685952419553314) (lf 119853210615832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 860229) (lf 945860934504169484) (lf 860229) (lf 860229)) (node (lf 7584211023) (lf 936839987327270950) (lf 7584211023) (lf 7584211023)) (lf 756694357259911184))) (node (node (node (lf 13624254603) (lf 100066497658934) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 1134999473396383784) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 936825693675814920) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 29139004497941) (lf 756683908678221840) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119913) (lf 138546787385396) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 1098989367538040840) (lf 138003542139091) (lf 138003542139091)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 95661001654296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241712) (lf 1135023662652391508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908965) (lf 91262686642212) (lf 1908965) (lf 1908965)) (lf 3162451)) (node (node (lf 26940786663461) (lf 819740897712701468) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 105015977410596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991730552880) (lf 8117414162626811232298) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 107214061027352))) (node (node (node (lf 3154255887) (lf 107215269396544) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 864786792409727022) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785941) (lf 93461307228168) (lf 121510330785941) (lf 121510330785941)) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 7084369458605781860368) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 102261024456762) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767885) (lf 8117396131735627300876) (lf 53332555767885) (lf 53332555767885)) (lf 3309861)) (node (node (lf 8191210140627507527822) (lf 6442876952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 81370235961352) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 846774590507466788) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 31339370061833) (lf 981870486714155036) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858267791) (lf 105015977410608) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 1044942872669356080) (lf 16443662515) (lf 16443662515)) (lf 783715955829489692))))) (node (node (node (node (node (lf 155659) (lf 89620667269148) (lf 155659) (lf 155659)) (node (lf 12349415590) (lf 927827293198991388) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297806) (lf 115461539381296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 1099005860212703280) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 10939531340) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 95663954690094) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 107756703219720) (lf 121510330671253) (lf 121510330671253)) (lf 2105595)) (node (node (lf 14429642887) (lf 837748701971038224) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 963872582892437562) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556749) (lf 7674737324360576057356) (lf 68725718556749) (lf 68725718556749)) (lf 3195179)) (node (node (lf 2214797329) (lf 100063611633688) (lf 2214797329) (lf 2214797329)) (node (lf 125358554259650) (lf 105015306240008) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121098345) (lf 1044932977064558628) (lf 8121098345) (lf 8121098345)) (lf 3375473))) (node (node (node (lf 2483134469) (lf 1134999476013858856) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 8855220874082240544808) (lf 1548459) (lf 1548459)) (node (lf 62128917192781) (lf 936853738202202168) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 8560172056890246201400) (lf 2023543) (lf 2023543))) (node (node (lf 82208726765350394861289480) (lf 131952335061104) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855638) (lf 100062001020980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 101158828245000) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034801)) (node (node (lf 14698111123) (lf 963849491537641488) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 981890279936835648) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 6789167512429386874900) (lf 8657838173) (lf 8657838173)) (lf 3522871)) (node (node (lf 10773132748219717271556) (lf 138546787221528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047012421) (lf 860268902083624972) (lf 7047012421) (lf 7047012421)) (node (lf 16846250187) (lf 1098987168514752548) (lf 16846250187) (lf 16846250187)) (lf 3441021))) (node (node (node (lf 891803995751956615) (lf 105564055535668) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 62125695688745) (lf 92365419806760) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 936857586962661446) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 8560226106682844512324) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1134986279256260624) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 6443073588) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120868889) (lf 1098981670956531720) (lf 8120868889) (lf 8120868889)) (lf 3178761)) (node (node (lf 103914386186389) (lf 85768349646872) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 8053850188) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 9002839851673342902292) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 127005338443943) (lf 138546787385368) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094281) (lf 860280997248581652) (lf 7047094281) (lf 7047094281)) (node (lf 16175194343) (lf 6936804525309719674918) (lf 16175194343) (lf 16175194343)) (lf 864780748316999696))) (node (node (node (lf 1155085) (lf 102265520750650) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 864786790262145070) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 81367081844744) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025498824769596)) (node (node (lf 83418980840616371656237060) (lf 7084333429808762830864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279021593) (lf 927841585239539766) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 1044956066809085960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440925)) (node (node (lf 1319067) (lf 963865983540641816) (lf 1319067) (lf 1319067)) (node (lf 141300197728441) (lf 1135024762164019286) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 93461709930532) (lf 16443547845) (lf 16443547845)) (lf 3359067)) (node (node (lf 26940786663433) (lf 85768349843484) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 127556167467044) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145169) (lf 990889780730806320) (lf 16175145169) (lf 16175145169)) (lf 10939367448)))) (node (node (node (node (lf 1138821) (lf 89620667629596) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 981870488727535644) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 860288695843356722) (lf 5436465229) (lf 5436465229)) (node (lf 112434676557187077582389332) (lf 7674728338052042227762) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 113260637192270) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 927837188803641390) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 120952453365768) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056439)) (node (node (lf 3825410069) (lf 8855301925681393827856) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393243) (lf 1135009369001033786) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 801722100888141844) (lf 139103053766813) (lf 139103053766813)) (lf 3211569)) (node (node (lf 6509830161) (lf 105558217064472) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 107758515421192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461608) (lf 1044936275599491108) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 864786796906020910) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 92365419610152) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 882810542942093372) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 9002947957855609290808) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817677) (lf 783705503086870544) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107859607) (lf 864793387331960884) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167513) (lf 120952453464072) (lf 5839167513) (lf 5839167513)) (lf 8657969217)) (node (node (lf 15944730714125) (lf 1080943082923098128) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 1080969471739166784) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 846758097833033748) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 116554675683352) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436399625) (lf 860285394758287372) (lf 5436399625) (lf 5436399625)) (node (lf 2072811) (lf 1098992666072973348) (lf 2072811) (lf 2072811)) (lf 3383707))) (node (node (node (lf 1138699) (lf 131952334995508) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 9298113868637915480104) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211795902611) (lf 1044946177043005514) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980598971) (lf 8560226107782356140102) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 702640714760290320) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 963886874261880884) (lf 31339772715033) (lf 31339772715033)) (node (lf 991257) (lf 1098986069003108360) (lf 991257) (lf 991257)) (lf 3293453)) (node (node (lf 121506572181645) (lf 92362466721816) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 963883576398102606) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 7674728321559367811092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363)) (node (node (lf 127005875364007) (lf 7084306414808068325404) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 882810540257738772) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 8560226090190170095654) (lf 16040943791) (lf 16040943791)) (lf 107212048171024))) (node (node (node (lf 9731940491) (lf 102265521111098) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376418857106) (lf 1135002771930906670) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704818709) (lf 882786895388639240) (lf 5704818709) (lf 5704818709)) (lf 17249050869)) (node (node (lf 116558702747794) (lf 8855220860888101011472) (lf 116558702747794) (lf 116558702747794)) (node (lf 105565532897448) (lf 100063611977782) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 882782497342259212) (lf 53332555817045) (lf 53332555817045)) (lf 3440927)) (node (node (lf 1269911) (lf 95665565057048) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 131949449314400) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 103358119936036) (lf 6912794663) (lf 6912794663)) (lf 3375457)) (node (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 860290894329774122) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 936849882931986480) (lf 7852679251) (lf 7852679251)) (lf 10939531288)))) (node (node (node (node (lf 1335431) (lf 837761900606865448) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 1134992876326617116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965263) (lf 936853737799548978) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187076642734132) (lf 9003001997752602951730) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892968591) (lf 117658683703382) (lf 13892968591) (lf 13892968591)) (node (lf 64324987297813) (lf 95665565466670) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 828753594659684360) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2023615)) (node (node (lf 3959660571) (lf 79171280273424) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1080969471202000960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297895580) (lf 891794094777729044) (lf 138553297895580) (lf 138553297895580)) (lf 3309875)) (node (node (lf 12953329809) (lf 981890277923356696) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 115461539381256) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033566376) (lf 1098981670956531748) (lf 131957033566376) (lf 131957033566376)) (lf 3342709))) (node (node (node (lf 2617319431) (lf 981880387217866798) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 819747499211669544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16107839694) (lf 1044940129527726140) (lf 16107839694) (lf 16107839694)) (node (lf 16577650871) (lf 8560226102284798001212) (lf 16577650871) (lf 16577650871))) (node (node (lf 114359947894926) (lf 79169937670160) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925158) (lf 102261024309300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991319) (lf 882806686598234120) (lf 991319) (lf 991319)) (lf 17248952513)) (node (node (lf 33537050976269) (lf 9298239956233342550032) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 1080977167783411788) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 6936777493816350752788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 30239724199943) (lf 1080981565829988376) (lf 30239724199943) (lf 30239724199943)) (node (lf 663621) (lf 891817738975625228) (lf 663621) (lf 663621)) (node (lf 2072805) (lf 765703199339659302) (lf 2072805) (lf 2072805)) (lf 89619861536784))) (node (node (node (lf 9597722763) (lf 100066497495094) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132681310224) (lf 9298140890235679752232) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361344659) (lf 76969035268104) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250171) (lf 9003002014245277368400) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 7084306408210998558736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 119853210615860) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398212635) (lf 1044943972181000200) (lf 51133398212635) (lf 51133398212635)) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 1080956277062172696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 1135020364117311566) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 9002902902068126203924) (lf 7852564549) (lf 7852564549)) (lf 3408207)) (node (node (lf 8486322021408760414342) (lf 783712103512260636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 105014769303588) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7674647268860702900266) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89620666875928))) (node (node (node (lf 10537246853) (lf 963875884313002048) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 837765194645454894) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1044916484389896200) (lf 64327135043605) (lf 64327135043605)) (lf 16980549821)) (node (node (lf 1237015) (lf 79171280076816) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 864793389479493690) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605901) (lf 1044912086343614476) (lf 68725718605901) (lf 68725718605901)) (lf 3195173)) (node (node (lf 1237135) (lf 105557411659800) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 105012755791880) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 127550328537124) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 31338833158153) (lf 864776896805077020) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 1098983323848310826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 1098981670956531760) (lf 16577896691) (lf 16577896691)) (lf 13087211544)))) (node (node (node (node (lf 7158066364012550996100) (lf 981877088682983464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 7084333443002902364200) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 1098983324385181746) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554908754132) (lf 7305793459875714990136) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 26939175854093) (lf 131952334995552) (lf 26939175854093) (lf 26939175854093)) (node (lf 30239992635415) (lf 1135002771931463726) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 828755793682972680) (lf 118211661586583) (lf 118211661586583)) (lf 8658067577)) (node (node (lf 10537361547) (lf 927820694518611984) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026805) (lf 954868682172563520) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 6567788569145960087572) (lf 778319) (lf 778319)) (lf 3359031)) (node (node (lf 417827) (lf 1135012667535654936) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 134148203733000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056427) (lf 990899676335603748) (lf 2056427) (lf 2056427)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 95668451344430) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 8855301938875533361192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107839632) (lf 990899682979577924) (lf 16107839632) (lf 16107839632)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 981863889643962384) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 105559559241780) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 882808885621522440) (lf 8120967253) (lf 8120967253)) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 864776894657298456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 117655797940300) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 8560090972305744085012) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 88859811084653856798556166) (lf 119854821228568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565257) (lf 990896930777956364) (lf 565257) (lf 565257)) (node (lf 7584210991) (lf 990883183661023270) (lf 7584210991) (lf 7584210991)) (lf 783715955024183312))) (node (node (node (lf 11476787339) (lf 1080963977066709046) (lf 11476787339) (lf 11476787339)) (node (lf 63225878470707) (lf 1080956277599633448) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933445) (lf 1044912086343319560) (lf 5704933445) (lf 5704933445)) (lf 68727329235005)) (node (node (lf 83418980732527781374738436) (lf 8855193839290336739344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 837769592691966006) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 990906273405468680) (lf 121510733439131) (lf 121510733439131)) (lf 3375385)) (node (node (lf 270351) (lf 864786790262095896) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 1080981565830070358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 828753594659684388) (lf 16443580645) (lf 16443580645)) (lf 3227987)) (node (node (lf 31338833174565) (lf 837755296490618908) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 107764957872164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 9002857878166480322602) (lf 16175194345) (lf 16175194345)) (lf 10939170840))) (node (node (node (lf 5301739535) (lf 1080969474624847936) (lf 5301739535) (lf 5301739535)) (node (lf 29140480991253) (lf 8855301942174068244526) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 3221520392) (lf 134704470319301) (lf 134704470319301)) (lf 1007735)) (node (node (lf 5838921751) (lf 819734303461523472) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 927843784262795322) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 8560117989505461846028) (lf 68725987057749) (lf 68725987057749)) (lf 3326245)) (node (node (lf 2214830105) (lf 131948911951896) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 122605478772744) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 882803388063301668) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 57728186064937) (lf 85768350040092) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717255) (lf 103360468844592) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 936857579513495600) (lf 16577880275) (lf 16577880275)) (lf 89620667072540))))) (node (node (node (node (node (lf 286739) (lf 927831143905607708) (lf 286739) (lf 286739)) (node (lf 127555698237606) (lf 954848890963263516) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125265038) (lf 120959097602096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 7674692309255023198258) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 131952334995532) (lf 9731956871) (lf 9731956871)) (node (lf 64325524332597) (lf 1080959575597350958) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 108856349065224) (lf 134705007206549) (lf 134705007206549)) (lf 2105591)) (node (node (lf 14429905047) (lf 864770298393133072) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 981886979791339578) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 747678904554389524) (lf 68725718491165) (lf 68725718491165)) (lf 3309867)) (node (node (lf 4362346521) (lf 864793387331960856) (lf 4362346521) (lf 4362346521)) (node (lf 116561454579844) (lf 105015708942344) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751488355205487820840) (lf 1098976173398310948) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 95668450787374) (lf 4630618117) (lf 4630618117)) (node (lf 1400973) (lf 783718702192640040) (lf 1400973) (lf 1400973)) (node (lf 53331750395921) (lf 990896933730746424) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147479) (lf 8560181064089500958776) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072140) (lf 1135039058432458864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 1080963973643681844) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 107756703318024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785)) (node (node (lf 14698373275) (lf 963849493148254224) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1080969471202164800) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 6936741465019331723284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211577)) (node (node (lf 10773348927599102173218) (lf 113256140750872) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4765294601) (lf 105012755988492) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 990902974870536228) (lf 15772246187) (lf 15772246187)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 10939367476) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622097) (lf 1080956277062467624) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 1044943978019749958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 9002947964452679057476) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 702640710196887568) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 138546787221556) (lf 35737953558569) (lf 35737953558569)) (node (lf 991329) (lf 891820483057057800) (lf 991329) (lf 991329)) (lf 3211529)) (node (node (lf 88521223348365) (lf 85769960259608) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 138546787385420) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 7674692292762348781588) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 100616656707719) (lf 131949449314328) (lf 100616656707719) (lf 100616656707719)) (node (lf 860169) (lf 105013292957716) (lf 860169) (lf 860169)) (node (lf 16175194319) (lf 8117414160427787976742) (lf 16175194319) (lf 16175194319)) (lf 89619861962768))) (node (node (node (lf 42333143965709) (lf 927843788759089210) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598262853778) (lf 954858784151732270) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820741) (lf 801722100888010760) (lf 6241820741) (lf 6241820741)) (lf 16980599029)) (node (node (lf 117108525670547) (lf 783705505100316688) (lf 117108525670547) (lf 117108525670547)) (node (lf 94298575369917379513745432) (lf 954863183003811894) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9224371956933029609626) (lf 1098999263142838280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 1319063) (lf 981880382318559256) (lf 1319063) (lf 1319063)) (node (lf 869299194305118368) (lf 1080983764853325914) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 846770192460890148) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 57727649128487) (lf 1134992876326256668) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688525) (lf 134153237332004) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952529) (lf 1098976173398310960) (lf 17248952529) (lf 17248952529)) (lf 13086851096)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 32438747488267) (lf 9298140883638609985564) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412365) (lf 860290894866645042) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676557187077582258228) (lf 9002893911361545863218) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892706443) (lf 1080977171206242382) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 963865984212058158) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 127550328438792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056431)) (node (node (lf 3825410057) (lf 864770301345923088) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109979) (lf 1135009369001230394) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053717661) (lf 828743699055018004) (lf 139103053717661) (lf 139103053717661)) (lf 3244337)) (node (node (lf 6510092321) (lf 927847081589604376) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 108864469516296) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1098979471933243428) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178869))) (node (node (node (lf 10000375941) (lf 95668450983982) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 1080956277062271016) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965201) (lf 909832140706365500) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 7674728343549600366652) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170764) (lf 79168327057424) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669479) (lf 102259682132020) (lf 135802102669479) (lf 135802102669479)) (node (lf 794711) (lf 127550328537096) (lf 794711) (lf 794711)) (lf 8657838145)) (node (node (lf 33537051025429) (lf 79172891050000) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 9298239982621621616704) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 990873288056373268) (lf 876647) (lf 876647)) (lf 3506491)) (node (node (lf 1368103) (lf 116556286296088) (lf 1368103) (lf 1368103)) (node (lf 860231) (lf 860288693293219852) (lf 860231) (lf 860231)) (node (lf 16980517093) (lf 1044956066809085988) (lf 16980517093) (lf 16980517093)) (lf 3408255))) (node (node (node (lf 2885787659) (lf 138549404860468) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 963862685677174824) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361361107) (lf 1098993770618060882) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315739) (lf 8560235114981610897478) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 9297861653864642740240) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 981901273039798324) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 936857579513495560) (lf 1794139) (lf 1794139)) (lf 3457297)) (node (node (lf 121508719730837) (lf 819747494782369816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 981897974907617358) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 8560172037099036901396) (lf 7852597349) (lf 7852597349)) (lf 3260747)) (node (node (lf 6715398561535624495238) (lf 756690507358601244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 891817739512496148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 846770192460939306) (lf 16040911055) (lf 16040911055)) (lf 1080953530431176720))) (node (node (node (lf 10537246859) (lf 1135009371618508858) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 7084369475098456277038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433429) (lf 891794094777597960) (lf 7852433429) (lf 7852433429)) (lf 17249050845)) (node (node (lf 116558232961156) (lf 783705508053106704) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 1135007169977778230) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817037) (lf 909804095509135372) (lf 53332555817037) (lf 53332555817037)) (lf 3490079)) (node (node (lf 1269903) (lf 1135002771930857496) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 1135039055815114848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 107756703318052) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 31339370061861) (lf 837755297698627612) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 990893079265738800) (lf 7852679219) (lf 7852679219)) (lf 13087014936)))) (node (node (node (node (lf 1204363) (lf 864783498371137576) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 945860937054306354) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 9003056040948131495986) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842263877932630150) (lf 1080981569252753494) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 1135002771931267118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 936839987327189000) (lf 1761367) (lf 1761367)) (lf 1958111)) (node (node (lf 6107144219) (lf 1080943082922934288) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 105561169952832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 936830091722522644) (lf 794719) (lf 794719)) (lf 3375413)) (node (node (lf 303139) (lf 105559559241752) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 120959097602056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 891820483057057828) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 95668451147822) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 864783492532666408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440272) (lf 1098983325056270396) (lf 14027440272) (lf 14027440272)) (node (lf 8121131113) (lf 9002947960054632546364) (lf 8121131113) (lf 8121131113))) (node (node (lf 114359947894924) (lf 927820693310210064) (lf 114359947894924) (lf 114359947894924)) (node (lf 9076653869361651925142) (lf 1135009369000722484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712729) (lf 936849882931986440) (lf 712729) (lf 712729)) (lf 141304157569216)) (node (node (lf 51129237020685) (lf 1134986279257047056) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 113257751363660) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 7231925398996240449556) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 56628540203047) (lf 117655797940248) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094341) (lf 909832137485139980) (lf 7047094341) (lf 7047094341)) (node (lf 138554573144292) (lf 828753594659766310) (lf 138554573144292) (lf 138554573144292)) (lf 107212047581200))) (node (node (node (lf 10403029131) (lf 927841589735833654) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333678120) (lf 1080956277062631464) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929206032956583854226) (lf 828739301008310280) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846119099) (lf 9003056057440805912656) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 756683907336044560) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 131948912312372) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1098987168514752520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277077)) (node (node (lf 8117414157133615939724) (lf 92367030124568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 1135020364117508174) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 9002947938064399990804) (lf 7852564517) (lf 7852564517)) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 783712105122873372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 12818186276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 9002812842170206535722) (lf 1974385) (lf 1974385)) (lf 92369915805720))) (node (node (node (lf 702640716170477700) (lf 981890282822516800) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834789) (lf 864786791067549742) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785989) (lf 1098959680723648520) (lf 121510330785989) (lf 121510330785989)) (lf 139104664395965)) (node (node (lf 1677910023) (lf 1080943082922737680) (lf 1677910023) (lf 1677910023)) (node (lf 12886417576) (lf 9298023806540972556346) (lf 12886417576) (lf 12886417576)) (node (lf 51133398229021) (lf 9002812825677532119052) (lf 51133398229021) (lf 51133398229021)) (lf 3227941)) (node (node (lf 1564823) (lf 116553870114840) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 81368088477704) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 134148203610148) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 57728185999397) (lf 864776898415689756) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300615) (lf 105015306240048) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 891820483057057840) (lf 16846332147) (lf 16846332147)) (lf 138549404860440)))) (node (node (node (node (lf 1089541) (lf 92369916264488) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 783718699239850024) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 860290895269298232) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615636) (lf 7453367412465659838520) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175854089) (lf 10939727968) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258023) (lf 837769590141796404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 936842186350477320) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067569)) (node (node (lf 12550643867) (lf 927820696129224720) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 963875879816708160) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 6936723450620822208532) (lf 1827035) (lf 1827035)) (lf 3408183)) (node (node (lf 1368227) (lf 117653516156952) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 134153237331976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925323) (lf 1044942872669356068) (lf 1925323) (lf 1925323)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1135002774548742190) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 864783495485456424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1044942878508122180) (lf 1728595) (lf 1728595)) (node (lf 8389615723) (lf 9002902928456405270596) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 79171279847440) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1080969471201902644) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 891816085010481160) (lf 6510256153) (lf 6510256153)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 85767007469592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 119853210615884) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 88859811120682653817520134) (lf 1135026961187029016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7046995977) (lf 1044940126306500620) (lf 7046995977) (lf 7046995977)) (node (lf 7449960495) (lf 1044926379994775590) (lf 7449960495) (lf 7449960495)) (lf 89619861766160))) (node (node (node (lf 13624270987) (lf 100066497855542) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1134999473396580392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 81366276538376) (lf 51132995625029) (lf 51132995625029)) (lf 14020102025499227619388)) (node (node (lf 83418980840616371656237074) (lf 756683910288834576) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953443865) (lf 8855301946572114755638) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 1044949469739221000) (lf 138003542139083) (lf 138003542139083)) (lf 3424537)) (node (node (lf 221207) (lf 95662612267032) (lf 221207) (lf 221207)) (node (lf 96718788228421268288176160) (lf 117655798022230) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638241477) (lf 846767993437601828) (lf 15638241477) (lf 15638241477)) (lf 3277139)) (node (node (lf 22542605918217) (lf 864776894657495068) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 108864469516324) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 828760191729549360) (lf 16175194321) (lf 16175194321)) (lf 100066497314840))) (node (node (node (lf 3154239499) (lf 105564055994432) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412517) (lf 864786794020339758) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 97859890610184) (lf 117112149942421) (lf 117112149942421)) (lf 1007727)) (node (node (lf 12282159251) (lf 8855256889685120040976) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 954865382027067450) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057741) (lf 9002839847275296391180) (lf 68725987057741) (lf 68725987057741)) (lf 3162407)) (node (node (lf 2214830097) (lf 8053489688) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 12818087944) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 891810587452260388) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 57727649128457) (lf 85769960652828) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 107764957872176) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 1044949469739221040) (lf 16577880243) (lf 16577880243)) (lf 819744752848519196))))))
set_option maxRecDepth 524288 in
private def p20270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b463bb86d080131ccc00446fd8e661bf235fc76b0d7d1b363b586cc8ec31dac3b047878f121e1a3abc7890ead00e63cc80388e331e6438c47498f321d223c1c7a30f411d9e3d187668e5b1e8c39646f18f5a1bc2360c7ad0d811d963d687648ea71eb43a9472b8f5a1caa38ec7ad0e391dfe3c187908e531e0c394474d8f2e1d32387c7970e1d1b2e3cb86ca8e4f1e74393470d8f3a1c3229ac79b0a691ae63cd86b88eb71e6c3ad46838f661a0a3bec7af0d051dee3d886828de31eac34145358ef614d2377c77f0a691bb63be853482c71bbc0b146eb8de2058a361c6ed02c51b06375816280731b0c01c40098d82002235fc6bf00111ae635c80088dc7060c28b85270ede1e8c3718115027a1e8432186610eda1eb43958281060d3b4e019848507190c0e1a48302860f0d24183430986920c2226bc51909ad0fd628e83f487a30dcc1e8444586ea1112326c3510c993b461a78ed09d7f0d44769445786fa115a759c18d1d7d014e2cc80529d630dec7584e9986e23a6274ac1a31d293aae1a48eaa9d170dec759438986ee0e2273ac3771d1503ce1aa80f28c47143473a423986aa08e211fc355047d10262918408870f0ddc1c3438d86ee0e321c2c37707090f661bd83d88a3f068c31144038a46100a203c523080d0ad61a982b485730d4c15c42bb86a60aea18cc35106310c4e1a8831286230d4418841d5833e07520e8c19f03a1075e0cf81d684cf068c133426b834609aa22cc37d08b1073e0cf81ce873b0de41ce44a78a42129a252c5210949128e29084a285670d4c15942b786a60ada137c1a304dd09a60d1826884db068c1364221834208821cfc379073d0e6e1bc839a872f0de41cb439986f20e621edc37b07b50f761bd83dc893f148424f44a18a4212821b4c34f06d10dae1a7836a86cf0d3c1b344e98a3e13a2272c51f09c9139e28f84e69d8b064c7624e8f8a423a3a753c1a31d4d3a6e1a98e9a891300c42444e87833e3a1a1c5c03307153b8e2ae861a8dbf1e6436f40f1819603c2390c7990e4139fe73f825e9dc3086c1884edf83260db276ec5a90b5e153276dc091011a007276cc355011203ca570c181063e045409e4a338ab61642374c7410dd119363268312930315d42c8494f898a12f425589b2859f17142e1854c85970b3c4c089510596253a4c0c2e305a228ca167c2e5059e0b844c042cd8aea1632163c2cd058d047608e806f02a528d64d1806711850c561a883148e131ccc38442cd859a0b7c1648a34859b28fc1668ae0858f26144ab82c71335115e06584569daf15f42bc869a84bf067412f4ed5849629fa769c64d06293b46359836a8e97067c2ba81d08e171d2c385431786a20c5a767c69d0c161982692c19100e602ca11ec355047932761a7819306cd2b0611c85cd8ba217342a642178336013c10b4aa9993a042c69249719c5225c45608aa105c62aa2560c2c905a22b024b8ce2912fe25c416589749d9b1a7c33040538336014c10b47458ed61d12765c0bf00520a542328e910dae038236cc76b0db13b262b086750c353b1e3a386db8e661b6a738c57f1ce13b1619f8ec38d660db2760c6a306b93afe28b86ab0862149a75ec19506d91e16039806f0f0a00ec00e471180a6085205bc79b0e2102c605b816901612396122824f11c90a961a582a484cb007473b8265056d3aee3d6870a9d731dbc324c7a30dc5191e32486470a993ade0ca808901693ad66b88dbb03be32aa0e9c19f03a53ace02d83da9ce3067c73843d78b4a0f6c1eb80190c9e15321b7c34f06dd1016291809508093ac602d83dc9d5f1cf43bac7770ee93ab60ca80b49d57191408c83069d530d4432a85c30d350e2601983889d4f1814069826a9d4b02240adc195015d05660ac816502b53a8e1408475017a038a750c6f50d8f1e743634e9f805e03aa74ec1f303513a6e31a8107056d3a662aa802b08ea0e0a74bc5e30bba1a6a74ac6030cae09b2749c465017e038a748c557052a06b2747c635020e128a746c0e30daf1be43c186d69d1700c41c44e8982d2059c11e8693057103ce2e4823c81db03cc00780ec9d070dec7414e878aea080c156803f03a93a1674080ea9d07169c03183da9d03031c062817a9cff1c443cd878e9cfb0ddc2b18388880b174c202423b86aa08ea72ec5230ba610223c2c143028e01bc0bd80c5033e01dc00e8143028e39723c0c04100391d7e29184048e971eb43c247138f361d2a1c5c37707151c0e3cd87028d7b1af43af46bb8d761e02380c7010f3a1c4a1c5c565071512261bb855f07110e2e244838a846f0d5411b4e7b86ee0e22382c7010f3a1c1237fc79b0dfd1b3e3b987890d9d39e60808105003939de08180ff00390db61a7836c9ceb192c09084e49ce7156c2f44e71808607521afc34706bd188e064826a8c3b188c29d861c9c53388c71482dd058a2602714ce2315c20b0c4cd4e2385ae0afc16a8984895312fc25e84a9136d387e70f8e2307ca38a270fc3e707da387a59ec9a3168a12cc59e4e6f82d205bc0ab4e6d854e0bc20d4c197035139ae0cf854104c6075a732ce65050e0a0c6bb4e698d161a1408f83149ccf35b413f8de09ccb35ac1488df29cc33984731c421085610545994e61923a2d0c2168916923b107c211840d1239397e01d8e5d807e05ea72dc24904a623ba72cc18f06b9) (ReplayFast.packedGroup 6 0x2dd65df8bb507662dd27f5c35306aa3fa62bf804303ad3f9e7f3863b0c72314a7f3cc290c6e30aa7f2c01303ad3f8e2cf8eb09fc3157c1c44fdf80a21bec366806a9fbb18dc23786109fb70d441a980d30c0a09ba7ecc59f0b6d3f5e32d85b69fab10cc05a4fd3957e091c5354fd18bf609a255bc31f156d3f3e027806a8d971b2c37b49df8bf219cc31049dd93be277419089e69f9b19e41a14fcb869e3f261a982f09f8f00a407086d703553f162b9839c9f870d4c1a789709f83032c0774be986a60d3c178897117d13efe0d686111f7b1dfc37c4fbb8cb604ac1a144578bf2115a7dcc353069e0bb23d5c4330f553ede19587909f6b1d1c0d44fb38342067c11c4f3f8c063cfa7d8c6430cc5350e6a18e2d052a362a7afc01d1db63d7a7d7c02903493eb6033817f027d3eae2b28e74843f185c30c85cc838b08ec11e821f038a15327d4c1690ebd3e9e0b684e89e83020c7a048e589e2190435081831e620cbc47247819d4206aa066c17b019a1e027d2c1270cae1392042c085010e00727d1c1150c860c1a7d0c33b06d93e7e281813e9f3b272477d898a9aeb07d46ba4f9b8a063bee1938efa9b1b3e6c7ce8d8d03e237c27cec1ff03f235aa7cdcca5197207cc640430983060c227cccf9513863e5e25a89b29f2b12dc2668b5e8977131c25d89ae936f13244db4f93820e129a4a4c4f1129126de26384af136d03462658b3c819b0344066817a9f2311442894a0f89fe14042778a0e9f1f112424f493f9f1e13fc281893e9f1f269428089489f1b061c19586a305aa0d727c5cf8b125e103c48f4f8b884e10445a94f89823e0c5a739c6850ca21954739854c9f0f243c20d8b1a9ecb24dc20d8b569e97174c04a84069dcf03f47b246e58e5a1cda370c18f1dcd1b3e08f8ebe8613045432284f306123d8409f45938b2614dc2ca40a78d9e029a360c6ab031a3d2a09dc0fd0c56058c39182a4813f1124251409d822a0d240bf809f0276027405086c30dbe044204fc6e50dc21b7c360809f02213dd67ba812504cd3e162b0861a9ecf174c7b34f83846e05d415d4f759d4e3dd41344f81827a057c0884f7f81b605f409e4f7d8c82198a7bdcf6102793de613f8cb09eef3ddc509850716893dde28184ff13fd3dd630184e49ee70fcc3b9c7570ee53aae12d8eaa9edb03f47b64f718192099a7b7c1070949239647286609edb146c1a4862b04b63dae15287250d05072e03e807b1519070e11e81c303960bca7b4cedb04793d9e04a823c9ecb18ac1524f5b85d60dbc34386891eb53d8e374813e9ec31b9c3974efb822a190c77d813e8dc7140c3714f5f843a08ea7aec3490e561b0418380f504b20ada7acc1c1047208dc3498f589eb7070411e8f5982ea0ae27abc4491d1d3cae1988f2a9cb3025472c4f5582de02d2765c18f1d953d4e66f8c8b03c2325a79ac5270d9e3cd27a8c7670edd3d3e1af813f1e9b1b9c39e4f4b8b7601f43694f2b9e5e086c1b6816502d23caa7a4c6b51d793d1e03980ae9e5304541938f289d8706547614f2d8242055a08dc11b01ce0552775c6a306423baa165c11f05963cb40aa80c91db53d16316869a9e870f347a0c5c107e53cfe2ff869a9e7b064c79dc6b506d93cb608f8f2c9e7301ec2de86d29e6f0cb4351835e9e6b01ec12380a69e673a9c2744f318a061a842934f2f84361a14344831702de3c02796c21b1e573c0434783169e53190c1844f2789d23a9c18a4f238d463c8a792c6b50bd13c8e1af8f218cc63c7e3c187369e3b01cc04480ae9e37058477547478dfa1d1a78cc645079a136278bc07101613c5673b82b89e2716c42a64f1180e201b400e4f0f89d2139c22485149e1b08e40e089709e1701f41fa83b30bb53c26123807b1dd70d7c77580a69e0f08a40584f05810e02d277fc5bd04923bfa781c0891e03086c11d4eff9dde3bf63c685d89df7198c374c6e90f5134960448d249df315d40e94ef78ac60e1277ac12109cd3bce2bf839c9dcb060c7724ef18d261292777c1811ddb1ab41af4eeb8da21cf2311c5210892188a774c08904753b9e357835e9dcb3acc75c813e9dc302247444ecb8d5e0d7c757ceaf0a4d3b0609f8eb90a4d3a8e32584e68f1b1cfc3c64ad980ce05024bfcad912fd3a7629387750f153a46044821b1d13172411d4e598ba608ea56cc4c915b12b06198826c89af190426b48e58f061dba3d9c1ed1ae91ec638486ee8f5f156c2c647ad82c61dea369c0a70bb21b4c3c647ab8b8e101a3d1c5c904711e8639887788f3b034c302826c8f371e0c3324785805e1e12132c35304c91e661aa8ac085970d4477042c785960b1a3cbc25111c91e461a38ec08f13065c76547118b321c423bbc16b1d111dae0148e9087af0dec1eb475980563a8a1e9c5531d3906960cb81a486c30d1c1b042198336086210ac19b04290dce1b983d28a4f145c29341bf833206fa0ddc199037506f60cc81bc846b0d3411a43cf86e60f3a151c34b05450a861a582a0860b0d2418241ab832e06aa0d3c197034d084e0cd8212835b065c0d64261833a09823a0c3471cb10d761a3835c86b70d1c1ad438386e20e0a221c375088511061ba8440888f0dd422344d98a3213621f9c51d07e51bae3a086ea8e7f1d0439f47318e821cc2392c7410e491b4e3a086d282c71ddc0b146e78eee1b9a399c7770eb1)) (q (ReplayFast.packedGroup 6 0x303c14781ad0df61b640974133899a284a097c45b02ee0d4434a834f025e04e460c8479182e128c05f8133156612dc0704133863e2af4263897e825f0d4c1a7825d181903661a8816b02e20d4c1a7812e80ff1564016845b06a205ac0b88353069e06dc249807f181e30740d686fb0df21b643bf80d9025f276c54f8aa102aa143c1908aaa81b30364607845b069e04bc193831f0c2a131c55e412f9792116c1a780e5025e132455e412f86a60d3c09740d99792116c1a8834f155a04cc06c80e509922ad206ccbc906a203644b9413386a60d3c070812f8592303203fc559005a0dc422d81cf06a20d141aa834f08d22f4c61b8b73017a06b437986fb0dfa1b643a280e3070604ac09c8133025e276c14e86ef155a298c0da807f0dd62ad43bc841f0d5e149a377c12b13b60bec3778bf488d3073c1a8835508d22f2c6228bc505f62b3c53144698bde156401681cf06a60d3c05e846913c61bcc05b825f05360bc460f4469817a17bc2ac802d08d206b2249c1b70ab200b45d68ba517622f0405e81ad0bde11a637986fb0df202dc36c877f04c21d641938612837705440268ff708ca3f2c2ac802d045206ea12ec45b021a0392107c3bd170d06ee22d81cf175a2e945d780bd04fa07740d590130df506de4ef8bc9052a30720a8c04d1fee11945d98c11039e2f340a8829b1f9630820a8c1cf17fe02f413e802904ba310c0a88c2d034a02f422d86f30df602dc36c825f01c617cc09c8c3b08f230f20a8c02904fa02f40e7820f037501367fb804d036e054212ec5570bde06ac12f8223816e1bca0ddc2230de606ac296852904be1c040dd42238dfe02dc249420f8446401a0a8cbb308ca30445e6827d06aa0544533822317de3fac0e74151979a11bc2348c4302a230f20dbc04d1fee08a45d2846d08ca2eb41078ba9017a09f42ac802d06e2073c1a8835306aa2a8c5588a6704ba06c40d586f30dfa06da107c0bd04fa11b40e7835106a60d545518ab1041e299a55dc1811e9d083e10781b493bf09fc13e8bd2836b15640168371033206c40da8fec8ef7156401683710ef5118e06184628ef706b410886f282a30d441a7815108e719dc1a144638be61112026cff708ca01346168463176109be137877a88c700b42ac8c0f179609f44f186f306e231145f6821108c611cc23a8c311866277c61b4211839e06641a8835306aa2a8c5588a6704ba08424f1c1cf0356076c5fd404d9fee11940b5817115762ecc5d68ba502a600b42ac8277035a1bcc37e804c836f073c0cc835106aa06da026c0bd06e2276c4f1804d05f61bbc5d4404d86e2073c0cc835106aa298c0da86b9009a2e2a377c1cf03320d441aa834f04ba0c7c53281b7836e06d437786b90b2e013411049e388da278a55dcff708ca2aec2328c1104ee073c1a88355188a2fbc17d8feb14c52b3e1178bc695770d445678abb179209dc55882fb17852aee2ac802d06a20d3c1478ab115760c7c0d686fb0db22b4426480e4959f2b3c2368bc8959f2b3c2368bc293bf15844ef4bc3988a2f12567c27705f60d441c08aae94db134456749db86a20d4c1a78a9f15420c7c4ed453183163baa249c1bb0a62097a232c46509262e9a4e9c1e32015124e7ed835106a6099c7b88269002e17ec11483510a8a0d541108bd517ce2f845ee8bc308c6073c5ed8293092608bc5eb449386a20d541a78a6714c629942498321063e29b428789d2a0271b645f44c478dfe06f2232c25908ca15642ab8c46a01f003c00b807688cb3f0c807900d202600b47ed9017203211945cac3bd1729406660983bd173d119614a84650355405e1de8b789fff156c7ff5013839e076c0ec8353069e0bb45fc500fa01a3f6c12c81cf18762f340149013201e11940d58bff83b62ffa232c5ed08ca02fc80ac6f30df61be43ad86d90efe110c07084b90c21404e14a8c46a023184425c8442a01f0964623500d86a20d4c7b84211836e084429a500b845e0d6412a5009839e06bc102500797de3fae1178bfe988b0d441aa85a100b130e626883d097d304340704b3d97522cf45db4b8f87620f0c6224b8b86a20d5480241cf97d2073c5c78feb18720ec45c546c78d8e1bd40d24b8f9fd60ef41d18b8ea00b08ac2d08220a0071794800c6791fb13ffe2f2858a8f6316643d88052987f30fc2a9855117b930fe61f855917c93ff639086c29ff714fc2db4ff98a8a16da745c59f1d153fde1a9834f1fe325c47f84ff586a60d3c4b882f118413fce2a2861a9fe30bc45ec4c4786a20d4c6218fd11821016602c82209733013c0344b3d86a20d544cfc5a700c608820e7cbe9039e157c7f5899f07620f1c623499f971e0ebc5cc40d1967a2cec068899e9fdf094c1258a76981b0bc46064fed8d721bcc0d54ea1920e239c1248916967b125c59e84b1097226820e7cbe9070a073c73d4c1386a20d4c7e84bdf8a9e0a047f64bcf937a13bc4e14b978aae09fc0d54b858972132c4924927924e230c259892e96eb3a840d4426f8a3a020c0b141cf88b63fac1a8835306aa002c007801f006600c40e781d703b215042ba826f16ea2e146238b8f179e2f7c6098553017a09f40d486fb0db2042c0704b85970a2f441d98b78970b0d441a9826f08b60ec45bf8b99170a154c05e827d034a1bec37c86d90efe038c09b8b9709062e7c7f6c5ef1fb9) (q (ReplayFast.packedGroup 6 0x14d42ab845b0df21dfc30986110c721a7431f85670dfe2ddc5bd863718ea15d46308c6503b6002209ac22504da09ac6318c6505f20a9c109822f18c100260de81bf0b7e18a47b54007807217b477b845b0ac600cc00f800f00160dd42cb853f0a8a167c0048007000a030c05f8c6718be31c42ab81350de61be438187130a6a1dfc0ce86130c22196c31b863918ea31a42c8820318c215b4637839b07de0f3c1f0812918e50676148826d18d60be4185821718c504d62ab8545035a0a2c1358c69054e31840d480dd83b63192004cef70072167c2a285970bda116c019801f001e002c1ba800918be31c40cb855700a2037437981ad01ee0a44145826d04d631ac63482f906160a9c6318c61042e06a43d8870703661afa06ec53f0b2e0dd43ad85350d72110c24b83910925002677b80390b3e14fc2cb85ed08b6158c00f800b00120a0406e8c8900a201a41e887630eba1d6c64686db0e9a1e3c23c8c8317be323c33c812919160f841f883ce81bb00e42ab8ef700120a040ce85ed08b60dc2004c135001209740048557052a17b422d87630f2a110c30884b90f11002609a859f0a7e165c2f6845b0ac6007c007800b06ea322463f85a100a231ec03487630eba1d8436d870900121d3423c8c83034a323406e86ed037232041468be8837315142cb826d04d60be41538219037231e206ec6790b3a2dfc5c085450a7e116c2a78c8f041e133c06e810d190209ac2c582ab1d2d037606e812b0a25083e29f859706e60fc40948c8a834b01441f38c3880d3116c0058069088504d60cb819b0b4231ea098c77d025b1cb41834069892e126403440f781ee09fc1408c5e81ef319c14a8c7e80d30e7464340398072336c648803318ee02fc77b845b003e003c006859f07ba133c03487030eb6111423185330a5a17ac6598457198a0894650821705f209b2034cef7001a00e466d859f07ba133c6488197006631dc05f8b9f1746116c2b1801f0022003c005837706ea1bcc034827d051e32cc6628e95044a117c1078ca119d214b402784450ec60024375854d0bfe020674b858a80d31bcc36a859f173e2e8c22d80e3026a04dc6628ce70cf2137c2db845f034a33a40ec8e970ae228ca01cc03318ee02fc6488ef708b6158c00f800f001601a41e88ce7007233a404086c90daa038c09a8cc50cf208940948ca119c20f84239408180a2065c05f83750eb61ae437580810a5a0842040c37500a202fc0cb86b90e060f4467384b7173a2e8422b81ad198a1bec33c82250db2328407180e1042e1c44098812d01ee02040b1872f025211a467083e10b2912de295859908ae32841128cc487a3014405f813707ce134407186d50e261d6c1e88533088900e605f855308ae33140288197173a2e841ba822508be328437986fb0b321c0c35c86d9042e1c4407180e1010204c409680f702c61b0c39784690a6a12dc2b4803888d317c42f9830680d301446488197006631dc05f8563003e003c005837504fa0a3c1448cb3198a32ec03483e707c2339c6708679044a32842cc812919d2154c22f86f30e06085c17c826d04ce17ac15384b7193504a62f285b70a7e3ffa034c00d192200cc63b827d19660a3c6628289197601440cb80bf1dee116c2b1801f001e002c094845f041e33a4295852d00d2165436440698016003c00f85631dee00cc63b8c91001a09f4659828f198a065c1448cbb0252083c296852b08be33a402880bf08b60dd403484690ea21d3c00486bd0dd60846221849709320842234c09900a20f3c1f786ef08d23382377c5e5087116561ba87130eb61ae41e784430dd60fbc24c839b19ad04a60288b9f17461bcc37d87030e261b340358069025604dc04c8ce70cf208946508599042e1c441e783d105f208b41f784cf04ce0d0c094809705520d8c0bd420f84fa32cc5cf8ba308be06a467481d90b2a17742f18f3f1962083c0ed8c9a8dd715d42b98c9b006e335a2d3c573073512de2cc87030d7214d40dc871087e30fbc1f8839b190d124e1ce8c6e88f30a4c09a8e9286e31e241b8876a88e72e64234c0a31961117e2a981ad035209f414481d903c232cc65d8c9b054e083c2a081d488af0a3c09a8e8d03590f7e2cf83da86e31bcc37c875b0efe40421a2c5a707b9098609084e884bb1bf43b54223854e0752108c39d19ad083e144826b054e32ea0ddc6351f2506de01681ac8273030c13b8261044606b203fcbad00fe09dc5d880d9177a04e45dd85f91d9106d62ac802d035104e62ac802d0272156401681cf175605460ed81a88273030c2f984670de61bec3ad874508c6110c1c184d109320fa41dd8bb7176a2ee45df83f70bca10d203fc13909022eec06185f300fe2ec406c845b177a156401681ad0de61bec3ad874508c6110c1c184ef096e25ea09cc07f176203645de8139167a119c3bd4139977a1a440b883cb09ce115c5dd845f14d903661a8834f029e11ca03fc07f016f13044bf407f805a15640d686f3016e1bec3a2807f06e2084406c412f85362eba06cc02d0ab20e0c5d48b3d07c60f7c5de8bb90ac219cc2d085b70bca0eec5df407f88b61204243838317762ef42f980c307c6098417d8b3c809b3fdc232804d02a206ec03f812f01b209dc13e8bca81b303641de8b8881b304bc0e78353069e036414d82f1041d04be2ac802d1792) (ReplayFast.packedGroup 6 0x2db44e386e389662d8a36dc03f03a9078e0fd81e318f11b5e6d28d15050235fa36ac6d507860ed464246d59b360ef464546c994ae13244aa46c3850225fa360c4bf16391afe09383188d7b010c0e941e798f2079c64746bb81ee324235cccd719d20e9466644bb899212ea332c4cb118118fe3218f6c8c23132c4bf460d92ba132c53d436386c62d620dec705037917fe021839a8be7053c07645f182ea02ba2f5c19506dd172e04482368b7f05940b780ae8b333a9c2514597832202ba217c19f0f090f3e01183ce815310bc05441398be604e22cacfb31ebd07162e681c48277146c09d45878d1e39ca0e1c091038515261258f3884cb1524132407f88ca01fa2b5c41d0d8115a60c18f9e8acf1ab477f453583163c22299c3250dc5110e2b7844286ef033c1bb42ab929e0aaa0d2c5590349086627982188a4700940d4421185020842270c0831e85135608c8f1889a71ad41b743ad82060eb2268c3271f4512de0c08f36895b060c79844998d5e1d02249c08b0f5511e623c849310de0c7c407449386420cb4400447990c62204193880288e7240c57d841b15f107f66c681ef03fa323a234c6351edd118e2b785710d35117e0c98fa088af142c22b42a58c520a9222dc5270ee60fd222bc449088b0484272439980820e62221c59b0ab61532216c5770735105e01e817a880324742008915082e2cca200c42d0826244a1e9c3d3085a10ac20f891687a70f4c496842112290f4e217842316850eb60e382b8875707ec1008d74874310041d083d307660eb21d0c401074233241d58cca8803110c1e984010759110e1d08cc688030f4c1e28e3a875b0eb472243d387720f4a1f8c3f104fa0a5470943f19aae09fc69d43ef87de09fc13e8d5487df34e414a8e1087c30f8470b82951a790f8613f827d1ab10f4e1df83a71c990eb61e283ad1c790e861d08cdf074a333a1d0c3b7074233521e8c1cf03c2077461443cf83be2dd4025407f80fe2eca1c8c1cf03be076c5c1437782e605c479f826c86eb148c045817a86e7067c1bc857f0c8d0dc63f487eb0a990d960c0818b030e22a21b1cf951f2d0c2e44c84b3113d0be60c7818713850aae25489c3095212b45af42a984b60a5a054c5bb00fa1cf439d86d10e661e1c78580a884bf0cf4761425d8b961532111c06109c20f720d2c02d0349086608b8212842f060c09e4213830604fa108c0bd0bde39fc5ef40e18dae0382107c41315ad06fe7de81aa81c300a407040c1837e03044bd41bf8962132c4bc41b98ac639d20dbc4d509a61eb20d9c5fb035b032413641a587061d1c0db419d9e3e197a0cdc02d1f6a0e0a0ccc9c512f6182c4e14007800e06644dd8503137d066627984f91389065e2fd861a826f39d405740dd845e06f2061c673090e1872060c4b915a501a614a81aa80a71a8433240398a0e10a4033817f0d3e0cb41298f1b1e9d00c632b8127062d00260218ef2800f250c4a48944800b00140198c5f00723bdc0038009051a32041498c8301ee02fc5bf8b810bda116c007800d001610fc247803119120f6c1ee84cf09c2142c26f8509088a1d8c384805305f20c2c63d804f042631f472c822f18f20a9c735826a80a7099c1a182ab05520d8c1b2817b08021a6a018c03318be00241468c810526320c07b800f00621d8c384822518f6066c029871118fa0be41178267054e31e2018c03318be00241498c8301ee02fc2f6845b001e0dd422180c100d2126463c85410ace321c0cc826d0ae60be41858c8f18f6153c3d840098066317c05f8b7f170217b422d85630062007c008800d06ee00243c980c319120f7426784450ec61b6c74980e1026e323428484df0b6e31f406e8c8f0bca3a5c2b88c8b01621534051862d026b2e1449340c380121e4c0198c5f017e17b422d801f0186320c23c86d50eb6110c0348499190e15cc64780dd8a9e3f72061c7150e0e00cc62f80bf0bda116c00f800b06ea089463d819b0b321c4463e822d045e31e406087630db603840868c810186075c14c82a704be31fa061c5670aea1bb42a78c8e818300cc62f80bf08b6110c03484990afe321a004c03318be02fc2f6845b003e1b643b084791d261114641812b026e133c64686790a25001600f80050072155c77b845b00120a540cb85ed202a1daa01bc0370379002600280390aae17b477b845b0066007c005800901ee06b437986f90eb61dfc2218611092e126431b8c6f1f8a31d2004c0390aae17b477b845b0066007c0048c69051606b437c877f0c721842004c033000e001401c85570bda3bdc22d8563003e003c005800903521bcc37c86f50eb61dfc35d8443092e1264637839d0ace15cc63a86370b0e18342eb8fd6801307640608223001103062a0826b054e002606e8c60800b00e4019801f0016030c05f8c67000a1bcc2ab81ad051631a40d481d918ca0f4c0ed8c7518c215d41114005817e00cc01c8ef7000e0024145829118d6030c002843f018219e424740c1806631a43818b7d16f2319c2ab8563003e003c00585b7044a04d42eb8c6318ca15042ff86031d2e31d41e981f30dea1aec06086370b0d0306297856b042a318411682a703ad002601980bf0186319c5be8b790182000c2ab81970bda116c2b1801f00220ddc1ba81ad0df21dfc30986110cb616dc31b8c750bba178c79f854d0ace)))) (q (q (ReplayFast.packedGroup 6 0x1a843d584ff14fe2c6c293876d0ea61384592812109ce142c3604599884e106c59b43ef831225fc28b868f0d121a4c06d83ef15e203e404e8b0f12ca0cc41b6816502ce166418a47638d5e1d8a544cb17048e2a224fbc9f7048e275a54eca9d048e2cc25edc4cd117d2cbe5f68bdb12652b7e8078e9e92e70b8c123897295032a0456f890f05ba22ca56fc2d505ae230a540c97f11e60b8c4574a6f94de2b7a47fca51094d23ee597824b1501238e47d88e311fd29be1258a6e97d32fa4195832d118d2fa6467832911f12f86123818b136a24ec196896e8fc71f2c3e682ce8fb71f8c12387da962b1f3c12487c494e7091c53948e38492238a1cacb1511c101161ca804496db3f4c129824b14c92c5647b824911e52a1e54a824b16d924d65438247162923c6478824912691e4e3058792973b17745ce492d925a2ffc1298be8925b2f844964c0d932e091c4b44bef952a091c5944bdf9336091c4b6460d97be2fbc30684c717ff2c9c1238a928c1b094c125860c97df2fbc332c66512592fbe2638be097bf2f7c5f78b2d048e2a625f7ce5b1da92f7e5ef893297db271c4b6824b11852fa61258a7a97cf25a44e0824b117d2f86475824912152f7e72d890e97bb124424a84490a252f6e26684c9152a092c4974a91951e2a542598a90951f132c25c8a8e80ef004400c807696e724bc49b850311992526347869312912bae12d8a6693d327a45528aef16e62baa5eac69d16552f4e12f85b68f27036c3218792977315842db4ba5898e25ea5ccc9e514d22b6c5648aa517322ad25b9c17d16e52e86356835c973305f41a681150c8618a428e826e9707128c1b14b81898e1fb2452c8a510fe092441e4b5d820e0d8a4dac6a906b9268670982771b591a5e6c88e0704fe38da2ffc59b0d321a242ff8ebd032a08a405885bf0be2177c1ba8b988bff1a6434786970d262ee42e385c51d2e177c55583630bfe1292375c6eb134226d44e049a1899612e45ae4965896628241f78b648dc725943718b81136a2682371c96517061b8c5d2496597422e044d084b1132609244b24b81899612e45c04ba197062e942598ba0873f15dc1cf4bcd84922a5a5e4cbc909d12f2e2fd826a9793139c2288514978b063c0c1818912792f0e5e183bb078e32f25e1ce31077a330a5e0c37508692ee65dc84c9098e2e925dec44d177712ec5dccb83099a26825c5cb8b13e92ede0c88f46976b11a41b14bb38aee0e5a2f8c1670be12e965d289c697530054009800b038e39dc0224ba5933609244b649a19382265c1248968923b24744d04265875a09924f8c31d06520cac4f84aab82ce2aaa5d1c99702fa27d25cfc4a506c726dc7cc42ab855612ec1b14b998baa2e645cf4ba1952209245904b8197022a3a0a0c329163a3d340a04b9f8af208225cec55b0add2e2e5c58a1097331a6434786970d12118c2b785390ba92e2e12489d49613045c08a8b08967f141c27c8b3e96fb1a6434786970d122df25c4c5a307b52e16045843497072db4594824915292e065ae8249163d015e02b805502f5294601e839a895f29642578a5096fb3b5c0eb437189620dc25bdc1651ea92de624684950bf2186a5bbc2dd14552dd60b7831896e7036c3204aa382ce2a8a5b1c38f094d1ba607a82ba8c83190427c81170dd126d625889b494c7142c5314b59857a081259ec1a1033e068c7c14b33992e07c46b04b1d83020ca41ae4af9833e081256bc4530c0d1e4e07c82a904b61e4c38b4acf89d23a0c18c46e9827a1ba47674ab3865a190c32f4ab1856e0ad408181d2955705d405a4aa382ea02ca04ec32301392a7e22584a294db1e747474a6789a20c9c08a8f7a8adf15bc2c5425d8b9e0972531c44f0889281e251849f020a0e6a4f1c10705763a3c1bec1a306fa18142a6477785d63d6c0e0877693bf368c1d38d9e93b706840cf85ca83fb07f40fd8d8c92f313fc1958eaf0f211d8e0c783290ec525ce16b895a898313044e1494f85aa25fa4a4c4e902da129a261c4c3099213345ac4943899a2962493c4c7134524762668b4492270f2c274490383e6076c64c48998d3a3e34195860b0e891fae0ff81e503e2358a3d8c3a10bff17fc10447ab8d5e061c27f8eaf1f1914362868ef48f373e2c48c47958f2a2a142088a8a8f2b106c2138a8287df036c1f747938e3a1cac150822f06091bf608382ba87df0cbc37e43e187c20fbc1d980f68daf070410346bb942612fc50343e187c21b5c3c98db287e30fc46d68d170502360207bc0f70d751e4e14082951b091e3e26484cd16d91e1e4cb84cd16511e161c784688f03367c0f88cca8ed71dac0ff81f319151dee0b682ba8ee703e4152476b9b5607c466f47638a021d8a3b3c6af0ec73abc24c46d787c234621f7c3ef0dad1d8610481c10ebb0bc41054759877e0ecc6cb47519916366c1df8daa8e9f1e04025474d9382131c4e34747898e266a3a2c79b0e6d1d0610481c105e11cee1d18cce8e2b041c15c456d988e1bca01bc56d006d1c4e1d88e4c8e23347413f8d208e1b1c3437a81a88e13060419687908e0f10d405847058ece1cda365c02517321b2c0d44701822e3d8c7be40f781ee31dc13e8cb28dbf05fc28184ad0dfa1dc43b780a10dbe19247c046fd8a0612b475c81408ddf1a8429940918736024411b46ed8d7a010c2e9842c8dd7) (ReplayFast.packedGroup 6 0x2b245348aa506360cc40b3851d069a03ea04ec99d0282020c01882190f56171c5458111030a1a242dc869303120d9406d860b065e12e404e82eb06d20dbc1988167056e09643ce82970e361c5c399872b07ea13441c781bb160502764ce8141010600c410c87ab0b8e2a2c088818503120d9406d84b9065e147434983ef0662116c4f48ae915ba027407a84a308921314573445b830a036c197864109721a3c34984c5025a116c57f8b03160e05b422484e5120a13ac3aa8afb0c922b621f7c99d0282020c01882190f56171c5458111030a06241b280db0c1612e419786890d1e1a4c1b6816502ce0fbc18a845b13d22ba404f84bf81da18746a4445b830a036c1978641097213140968aff1606027c58343ef8b721a4c12c8ea7052e1c6c38b87330e3a0fd43b9838f094e2ba21b2c51d0d3a1a242dc869314d20d341b282eb06d20dbc18d833102ce03ee55a82b7022a190c12c879d060e1cbc399816307ea03ec1c781bb15a50d96534834d0a3a1a3c34485b9154a03e45cc833106da059418a82591d4e1dcc391873302c60fcc08b83cb09d22b520c4c1850d121a3c56480db065e12e43208b4d169e0d9457282eb06d20dbc74d833102ca09643ce818915f90d960c280db065e19045a784b9169a1a2434984c5025a2d2c57e809f06622cda088c1850b8e284c5a98365022210445a2436592fe036c34786890d260af4161836906de2bb4198816502ce2c2c15b82590f3a299c27584f909ca2da2088c5c716a61474344897f065e036c0c2869302220bac1b4836f0662059c58582b7022a190c04e82590f3a0c1c07d8a670e5e2d7c27c8733120a2da2088c5c716a614744bf80db030a1a3c3448aed01f20274585833106da05940b3831504b23a9c1b286dd022202842ef8d0086cb16e4349871d0ea63b9c1fa8b6316bd08662e38b71142a2b6c5aa82dd0a3a086456d80db05ba1a3c344869315de03e404e8b0d06620db40b28167062a3a9c25c84a316c108665aa851d142a1a2456d80db0d260bac1b4836f0662059c58682b7013a1e7407d8e8f16c100c60418141133a171c2ff868f125e24c447a88cb05ba036c197817d0c8212e44948925043223f43c98331024e00c47418f0e843305f406d86890d1e0bac1b4836f1d360cc40b282590f3a1a040c4ca6709d61392041c1410312020c1b284c7133a171c2ff8599128e25b44d48a3504310d96041818d133a171c4e4896f06ca01ec35385c7135616e434984b1097a26e44d8893f134a116c293838f0eda3e3c3a984e1137d020e4ce85c70bfe22a445688af1186231445b860b0d4e020c4888689115e1a3c2dc84ad0a6623943b688b1117a1d4c198812707e60da418a83cb05d63cca0c4c4cb03110d96213841b167106261b28141133a171c4bf81cb07de166425f89d70b8e281435081890b721a4c25986bb14123ddc4ff852708b61db41c787531f1e138450644bf81b60cbc28186a103121a243498533095a1b7c3b782bd0c920da41b784b3097e04f41988167160a2c0404f8b0887df171c0e5868912fe1eac2ff86931eca0fbc15e82c306d20dbc578833102ce0adc3ce84b31d1e2d921f7ca190f0a12cc25f852516ca2d6c5a4806707de0bac7ab851319f51e164bf8a190b8e2d5c0c485b91692019c28083ef08b61e144b2436589960d923cdc79d03750d964ce85ff119a23bc49b8b730b8e247c04186a1031216e434984bf124604d448c879b095a116c3b6838f0ea63e3c270892a828326742e385ff0d1e0d940a08c0d0bfe26742e3868f06ca05042668bee920b16e41fa83f3071e0f2c4a441418d1e17fc4ce85c706ca16e40a086a7120a1ec449d898f127a25d403e841b0c1614cc25688e5130e1db44ca8753024e0fcc1e584b11e1e264a49dc973048e2f8449d89610e7a106c3ba84ac920b16e42ff899d0b8e1a3c1b284cb02832f144bf8bdf13ee2a740e580db065e1a84281814116363e1c22d86df071e25c425984691641050628186a1065e036c16a814101461b7a1b2ca8114de242c49788bf0d5224c447a88cb06ca2fa44da860b0972036c26287390e6e249432089210e321e0c4948297089209645598905024e2b3a537ca81178a29bc45988a9115e231445b8fb70e7a1dd448884ac94ff132c4874a6f899629fc4bf471f9656091c54b468189962412096c0db01f20b4412d8115013a1dcc340812d0e3d1e4e4988905119623ac3c988f4933b17fc58784c70bfe2fb459784c9150d238e53788e290f70c8c19289f88f6325bc123899c8f572e743d585b10bbe171c2e287b090731f2c43c8247106d1f363e68839048e21ea3d8ce750f612f5655e824714d11aa63548bd4951701f403d8a8a97cf2fbc4974b3782ce0db20a0c0db02812cc610582ad04112c961478d568f571eac2ff8b0f961e13345f34a9b91f6091c54d4aeb81b62baa58bc50712292c462cd85b6961f2a1c4974a83884e106c54182471621244620788b491e323c448847ab898e1eaa539c5b50a9929be537825314e525e6487893712321e6c0c786af12f129fe487893716e6063c3578fb70e7a1dd43cd85268f5701942ff84c911862fb44b68bdf0b8e16644d482190b66272210cc68908be251c4bf868f0d420cbc29984ad13161db43b783310ea619241b4836d1e820864175816507963c9c4de46c18312)) (q (ReplayFast.packedGroup 6 0x18c42524745818225fa398cd13050235f2134cf3f04d11cb61d18ca88e4b04547948f611f591c8e25a8acc8e3f155c7df45fd8c0217f434d470d8c5a1a6c30084a6811b0f7c741808d047511de23b8ef684af1c3412b471b8aea07522fac5f70bea1a6a38bc0e701d23b6a15fc2bf04b6126437283048e2b156c2c5470b8b5a29ca24ec49d00820e7236ec6dd144a23741238a3c8ddb15ec34d46df88c6162a360c6c10b250e565b683948dbb1b74129824911a11b7650e824b11a91b3e51f88df04a6297211fc19f047d1b1e0c586128153062c35680a906bd0d962de82350e161a941b246c1840a15d42c546bd8a82294201ec39d007a1d7a1c3c033070d0d6e5368e9a81cb1ab477e835a81bf0284363804a8003039400080de8b1f15cc2c746bb8ac616da257cb6716de13e450844a9895e12a2078c14d01e1192e3168a9e85a30b443b9450d8c96143231dc6350e2915e62bf86bc86730ce436741b78a3206da066c37901990b2e19a82ca8253156c09444138af21bb21b8c6390c763812185c37106161fca1b8c3710fda12e444a437189960dc2206c6bb1cc610342098b34842338047018de5042234ba35dce63081a2d0a354c42114ad1036731841f081a2d42353c16d09c91a062ef80b08bb30b844e144af895e09041278a9283cf1aac74e85d883c3079c0f04641816216fc2f88bc0895312a451d463f92aa2544124894a8c3b170c15245d58aee0fe42ea46138b863bb22ffcc57077e33e22e2c3bf074e39422e1c78d052d079e3f5890303cd16663c48ce28b0b15546d94533848a093c41645258fae206c259881e89c307d464944c58bde184a078c02f08f603c20f0c4c5195e078463e44c5898a1ecc6ad44c583f2077c6df44c3995e07dc63e41e183f2078464944c18bda184a25fc4bf07860ed465344bf99560ef46fc44bb848a2572257cb27048a29ea254ca570492288a05acaab16f602d41ba8a50879f00d41e74473895e12d42638a4e83db07b47a9445b9c4232dc1df8e2a88a7103c227c4c70992255a207c94312a507b620781ed03f23582207cdab03be37321f7c3ef198632f41db8cc087df0fbc1e283bf1c5d0fbe71883b91c690dbe1b78caf077a37ea1b7c3c70776329a10cc219178a2e8a1b2c5850bb50d860c387ec869312ec26184c113590a963568360852f1ab42ec42618f1a3bb210ccbc5030e06044a241cb8436047c19a8316833301941154189886a34920a0c4ad0f423ca2092c125179104ee227851482230cac0888b1c826715840cb4131869218a4162825b0d061c94398812d854a057c18340fb9536094c47d409d8e5e028c37382128107063409640318d1200c422f899d0b8e17142e1868f0b6616c409980830f622f7c07d87db0d3a02743f0895d132e26342a6818d150613fc293876d0ea613847a089950796098422784530952264204ec68908be03ec03e8bdf0d3a1f6c34785b9048e062c3ec89690f2a257c2a684ff0a4e1db43a983f307960f344b38261089e114c2548962810704cc4ce85b10b661a24018845f0b8e17142e185ff0d1e02740418be70f9a20e438f86a9162629ec58c854d08222f54098860b09722bd458f83250c86197c3d3873309c23d0459183cb08a6098204ec133133a16cc344803108be17fc0418be70f9a1c7c3548bd502620272041c133133a16cc0414133933a16c42d986890062117c2e385c50b8617fc3478133116a231445988bf0f6e22b446188b70f6a13fc34e818f081e1534293876d0ea63d0427083cb117a09845318453095222e2099c6890062117c2ff813314fe242a099c99d0b6216cc344803108be171c2ff868f150204cc09d893111ea24543f18899098a13d44908a63125104ee2ff899d0b8e1a24018845f0b662a042658132826326742d885dd0d1200c422f85c50b861eac347811f066a0c5407a854d04c61d7204ec60b048e3e341958a750e6e190c3c1865e8107132c0c286890062117c4ce85c70bfe1a3c2dc8be70b32020c04e81cb151204c435084ff07963dcc293413397ce25e44bf413197ce1664041897f0d822a22018c99d0b6600c2096c0670a023b02088c5070e8903ee4b08247131d03d60d0822a813b247c54682471635020e54e8936806326742e387ab0bfe1a3c3448141010600c44e1897b117e25144d389c5033225a4545817f065e14741a680f506620da41b68165062a03ec15e809c81f7028c2d881971a0503d64bd89c5128a0cbc34786890b721a4c4c481150c8603d44c182eb06de3d740b281670f3e0adc767879d09d6139400340f58c861a74314825b0efa1cb4268409d869a14744bd832f0d3a1a3c34485b906d20db4175816502ce260c314809d136603d4753831513120454321825b026103d634984a2813b260c4bd868f0b72027418a863f131102764c1868f0b7209647538ee702761c8c08b87331376244c1f94031810605044ce85c70f5600c454582190222027407d82dd01ea280c20889fc81f72b242088ac481eb267404e85b10062028c0a0808304321eac2e38a8b022217fc0c48411158a036c305832f097203d41988b3b01f60bac67f81971d3503ee239812d15c503d6344869306da12fc68181670c362a7c068409d810604cc3d5899d0282020c01885c71516086408881850d1216e4349809d057a0b74168836906de) (q (ReplayFast.packedGroup 6 0x72e04e899b027a230c1268957039604f446189c3012a26a420d809d13360be44e484370595072e0ae823d04763c04106898b02bf0a8c4bf413d9386268c20f89c913860afc04e899b027a0be435085270ece1db43b7872b0f060574044823b041a3c0c4c58643060a198413a897e827b05741908f03131502ce3258348814701942b4409d813a230c05189c913860574044823b041a25fc0ca8f0313160c945db89470a0612b4794811508161cbc05986e700ca084a051c09d118602240518bb7128d028e3b6872b02ba02744618089047608344e48f291e56262a04ec9c913861a840c68f2b1316190c04e876d0ede1cac32487830146251c2818327022a134409e86c30cc1028e795898b0c860574274833b193a271c15e897f04a20c944ab8777130a096c0af409d9e56270c051894709d2271c4bf8251013a255c3bb8984814706344e486a10a0612b40518f9c813b27244e18f2b13160c9412d809d128e13a44e382bf1d65027628184ad022a0274268415f8ee21db4390872b060e0c140af820d054206bc11c415d82ba270a0c4c53b0b6d05760ae89c903120afc0e5418982ba27240c485c9138e174c4d484190d120c6c39c899b0662117c4c58587128d072e0c485c9138e174c4d484190d1216e40f38183031e251c76f899a82bb06242e489c70ba626a420c85b904b2072c0f3818d031e230c761899a82330f34322811909aa13643b4815d0eae0fca0e5c2590396251c34786890fea1fcc275867b0ac2087c2e689af07aa13b44de42598396251c0c4831b067e1ce44cd41cb8b92271c2e989a90832060c0e581890b72079a0e5c501134506260e589c9031219f44cd8ec5134614044a341cb8b92271c2e989a90832072c4a382591186094c4cd8f2b0ddd09660e589470b92271c2e989a9083209644ab87650ddf262c2c3c6ef12fd09662e489c70ba626a420c81cb128e05042e584ad0ef21cfc3b7878303061aac0e0825913163cac2c3899a84b3140c1938fb08283083410d81411315072e2e489c70ba626a420c86ab0d1e1a2422f81cb1336262c17c824f0cfa0c84321852712ae1d9c3b6876f0ef20af439587830e7e3b344bf858704ea3d641068304831317244e385d3138609644a38ec51336094c0c488c284b3174c4d485c9138e106435581830a4e1db43bc872b0e7e0964461825313363cac4c5897f022a0c8c51a8ee484b317244e3869304be266c4bf824f06522e847148957057a07047ac82b5041a086c12c898b022a0c0a33ec5c9138e094c461824f12ae270c2e989a908320d5c33e85cb038225fc4b889a303121d8c4a347399386174c4d485c9138e10642dc82f90c2519f64e1821d0cfa0afc4e4467d8ba6270c1ef89a30a022f3c28689468547270c0d781c10546261215fc4ff13450a8e12d831d05f21abc71182bf06ba19f439c872105451d96795899b049e09344e38e91118513a60c984e88b0f0d5c4bf89711f6d0b2e4d189a9138613fc35085270eda1dbc3b287830596266c0c9833b1e76271c125896d1e5625fc4c583250f6d0b2e27f8357049a094c1238957138e25b4165858706361d9c4b882bd044a3d622c3c5b10fea1fcc2c3898b09aa26f441cc50b0691161e2e481cb1e5e086c2c386510bd215d43cc42cb8b921fd43f9883913163c0419a81691cde01d416548398d42206e1908fb08fd7041c31a8e9b05761f9e0e082f68fcb073c5bf81e517ad13662938f5109b1020e21380828f270cf43c947db850235da3dbc69f1f6117ae35a85ea825b0c9409647b383ba077c65244e189c236da3d8c7e70fca00723d0c59f07b901fe03f8ba68f1b0fac1f28c488e071a3425345858e62383c13e8d508aa315442c2456d8ae61c52297c55b0b6e14fc29c858c8a57150c29e858c86ef151c29e85b6861f14fc29c858a847f068411f42c588d215e431d4215861e0dda0dfc557037e13020dec4250f19013e02782c50a5614a40de8214858b06a416286f30a5e1c0c10a42c58ada06a2096c2c504b6190c34e860b025a1e7c32f471d86760552096c71d0e5604b22fcc579012a1dca2e8c3550ba21a6a0abc19100e6055a2fbc2cf0bd114662b983968907120c1cd44e986763cea269c19506cd11160b484d287ab17dc2fc8444862b049c32b8314873715941c2437b86f615843db437986f20ea41e18b9086f30de41e085730f610de61bc87b307aa0e6a1bcc36306f21464224834886f30de41b143d5801639ec3d043798a32102c3f583790d261a3c1fe8fa709450de61bc87b30a2e102c3d08e75154624742118bdb125d0de620587eb07260de428c87b309461a3431684e90ebe0f542a680111cf61f6c20587eb0f66128c28c83d506f2145c3eb889f0a2e13343f644e982de0ffc27447eb8942127c0ba8693080d146628c851716d213344dd47e39e420d723edc3c1076a3102329c4291109193e32786530a99018603083dc8faf15c4316854c8f9b0e2424747b78b3e15323d9c7a10abe0f043d8c3c317351eae23a829500011e861da83c31719016e02a805b0ebd1e562b183888f271acc1b441518ab205423c6c6ab0a4d1d9e0c787668f0b15847fc8ec88efb16ac789434580c60d123b9c0430ee51d7672f81d68e631cc414a827f1a6d1d663ae875913bd1dce2bf839a8ebb323c64283a5190d1d561d18cd48ea7) (ReplayFast.packedGroup 6 0x94c356818b1bc637446dd82fd053b0bfc14e829f0f5910760cf81a10f45106643c835d8fc212cc43a42c3822602541ae82c30f950d7608980950862107444642c388321f2211fc1a303420c44189816f0d1e08fa150c845109e0c844214095812a174c11f4113822620b40d082c30ff606041ae82a1107e1a8c196822b02be019441a882f024e087c41542a18b660a820afc1a1045601940af435d85420d74161865b107e1fec0898827068618840938834858720dc16182a1105e13fc1aec5b3107d0b0e183882b05860c6c1a0883f104e190c28587370f063b3c41e42c3860e20ac1508113105a05943de818b106e1abc41784270a4e1dbc3c185b3103620fa150c83b06ee0d74415882f0542209c1618113105a0c7441b84250ecd0b5671c8d9304fe3822150c83706ee0a843fd882f05aa20c427788350c4620cc258883c85ab13ec41b42a1904e0a841bb835d05aa20aa1aec1a303420cdc32642d5822620b44138329030220ec35682d506ba1cf43738ae111ae20da0b9c0d7050205ca310c113105a045c27c87f50fb10b56089882d05aa1f622e0c54b0a7a186a285c113105a3e343ec43078346068419a88b4855310942808eca82cb01cc07a4113822620fc2d9883b02ca1aac41b416582ca20ac15487fb022a044c41f825f0f7a239441b8083105d0aa60898ec5107d044e16188e9105223942e081651056152c0d1853d0cb6190c39287fb03260cec79d883b0d3e197c3d2879f0e321cac413825b05523aac705830701ae20d431081130a160552392c725104d0b0e474882905861f62392c7d902fa23a4414816510561c9457548fb8342239c03b822a85870b0c41348ed833e36e2474c7d90346067c1ea8833097220f22e0c5c111cb0594415882706460c94472883e91cf097c7a483768b83209c2e0883f0c1620f22e0c5c111cb3b143fd45c1904e1f642e0883f0256006c00880db01d6239419e8d1091cb068c19e82a291af140441747258a0620da2e0c83d0c16209a0b2c1a3034217043fd882702ca0a8606d87d882e7068c1508d9482cb068c0d085c106621934188816502de05cc472883f0e4a1fec413832f11ad23961a780111d09235e2a5853d0c363522392c7fb104e0cbc0d1801b00221f6407580db05463442093c1270e4923560458fd48e77235c46a83b50e75237646e83b10786392a46eccdd0752334a46bc8d5198e0ea466448d587620f0c1de8e3a864f0c9c56147258346068432b83188dbb01dc07a45658aca1b72390c7210e4923462ad85b68e4f06342a4c4310a9113863d984e08deb1c9c37a48cd83223c72450cd091a4609fc69445c1866622d216cc2d905ca25fa137c5c104dd176e35682490bb51fbe3f784c9099a22823fac32d1efe3d347c641e78b7a092421281e68fdf1fd426387ee916f05cc34d48b5823e0c420cdc559033519de45b88b4809f0094027448d892219dc246414f829e124245cc3331171231615182a09183064c19f8ed0823313bc08c48bd812a397245cce691dbd17e67388f66847717e411d48b7865a04f245ac13d13e22ada459ce2d1b5a0a0c71b48b191620a4415048b19162346c13d8d0c916309e41498d86915328b4264894c913319bc334869a87ef25fc2668ba487bf0fdc1ef45878b0e29dc12189068f2f1e5c46b48218ae628ca3cdc79b14ad20461dd8ff48cb3136c32c47eb87da0f94625473189fe13ec52643038e620c0a3dbc7b714551eee41088110492205a3dbca2f0492286a3cdc8db0496288a2cdc59b0b3a1a6a3cbca37048e287a3bcc8170f76091c40847779456234c1238a1a8edb252c12588aa8ed3297c52d84cb12b11d9629b8ffa8c6b18d44f146ef8eca1bba390c72104a2093c45946ef957e1bbc47b47658eca23cc1288a2a8ecb093c12988d28ec717342a685a104751d5e747837d0fd51c96392895484733d9c5c482388e7314e47f940d381a63a3a11cce8304711c96460824d13311c86455895104a62552380c33b19391bf619881b28ddf093451746cf8d9e1bbc128824f121d1bbe499824d16591b961978af68d87273c26589388cfb289c12588de8c8b24d448b45f38be6090c12089088be729e412688e88b0b3e4428a4125824a144a243c4870be515963cb85850ac9161e126824111cd1616121824112191596476824d14f913b62e4803089b31a1c34985e8873f171c1cf44d58116171c219875e87b3109428081e687ab18d437e43059bce09f469843038b0a368217cc5a509be0f72168c3451cb20f62165c5410a76162a15fc5651cf50a8e13f8291052a34d2150c2a104fa0a3c70542a19a9209dc69f425981f23ff4168421f8a0e3bea109c31f1ddd072e16482490c39057e27c870082bb1e6c74d413d93ba27c443d89ec813b053c7e640898426072c109815d027a271c04e8ec313363c0c4c58089047608f41278957041a057a109c13d138e0274461825313363b147958947131625fc4d18a35022a0c8c4e185011dc9072e04e825f02ba022411e809d027a271c0e589570382261418d823b041a266c3568f030682262c4bf8971128e096c58e81150dca0c0a0e5c24f067a266a0a0c5211e8904f62d9809d82ba27244e1809d133604f4461824d12ae072c4a38503065a084c04a89a90836050478687668427140c0ae823b1e0208344c587251345))))) (q (q (q (ReplayFast.packedGroup 6 0x60c28081bd0ede192409f80a586462112051c06500f2067c0c7807b063e202c40285bd049210945ac861c80f7005403c853d034200446e782491016221c18485011136376c33985091bba224c1c6846b1bb1014e0d181a1002a193440088690346068400a864d10c6060c0d181a1002a193403c85b310ca21ac28081e6802b00540298af90036004403d884f0146203c19480eb0fee036c08f40a3909e03d403c830700e621bc3e9831d048e029407e407b8152028c183807b06560a8203dc0f5014601cc183812b0d460af4032807b014a0444321865f0f521cfc0538790822303d4039830700f21f0c12380fd8b8237d2052c07700f2068c0cf81a1022101ee03c88430f7e211c03d82470a62109c42540a38d460af407a806501fa028c0c0815f014a21240938843043e211a052c077034201e40d1819f014a0446733827f1ace08bc6af40a58e121cdc3c186a30222029432f411f80f2067c0d08d2d1a4e08bc68f40a381fa1ff403c854b0a7a067c0d0861b0146203207ec32b065a1ff2053c18b030e1ed403987d4814b068c0d0863d0c860c4c432405380a602a4422888100f2152c29e819f034221fc30d80a38c1637d46e4822f1bb901de03c81a3033e06846e98de1045e3702029c0f50152220402987c500e6200c197884480a702a4440807700a6218a03bc09901ea0c1c03b4053864a2112023c6250dd10056029811f015200540528173008e228c1908868808f029402380a309fe21bc18e884e814722241908864808f029405484790342059411586af031e01e403280470642028c79a87c2808f01e43e9888900f6011a052c0a908f2068440b888110f21a8407e822b00f201cc05282430f89005602980a900f2005440b8881100621e407e80a7048603d403987c481fb13fc43840a78152220435081a10456029603c806500e621c43e2807b031a011e21380a70a4d00560298015101e228c07a80650d5e01e403988890fa6109c29a40158152014c0b98079033e1a8c0b0873d0e6e1b443c1813101fa03d4032818500e600543e5807b031602946dc81df1ad9005603c801b002a0064008818f09fe1f1c03d80a5008e1ec20c2c80909fe201207ec0fd103d05ce03c822d04821de407a80730ff105861af86e106c104c63518053023e198c03c81a10c862054434880104823b2c11580a380e6219421387c280a7047c0548079025611e4098805302c20454431881510d2028c12085030e6a3aec0b9867f046a06c404a885082e706dc03c40538152047c09584790262006c00880530e5e1cf43d380a310c621e432184d10d42140c3308173108a09fc11f417385022112051c0790d46060425b824101ea205440f80651f35014e37380a9023e04ac23c81310342014c43c81990ad1014e37381a3014612dc39b8783030a21a4281821701ae014c3048843054605cc6bd41858dce0614051c079048203d4051881e830b06142818507110908fe0758d10830b12dc39b87830d46206a098c0a9023e04ac23c886f026204540548881104a01e412081a111461abc0cc8aba8263228c2808888823f0614412813110c2068c0d08311023e203c03c81b101522204120819f1b720ca4427418583460684188811f0152061411f880306561ff2129c0271f9d08fe03c80a903460684188811f030a08fc09882530362049c196887709f208ac093887700f2067c7f185131b9636f412182450f8a21f426a8871079a21ca129c853065a1ffa11fc817065a1fe20c2c0a900f2094c0c281b1047d094e0d181a10622047c189863d0262049c03c885310b2204c3ff8241030213e47914185833e04c4054823f030a0b041768dc4847f068c0d08311023e049c40b881d0ff21a8c0c0815e830b068c0d08311023e1ff40cf81a103460c4408f8127030a144c6e341b7848206047914185824e141c27c88828153239c05441318346067c0d0831306221a343bd40a981520dda08cc1a3033e0bac15a82b30d0e059c1b5411383263cb207ec4ff103102a635a845f0db901e6089819f0342172c03c40958346067c1ea854b0a7a151c2a1830a80fb067c0f0407980f2044c04a841d087501e6089813100f2276c161823f083610743e740798262044c03c89db0f6a132c3e84079822604c403c807d09921f8203ecfb30342067c11b81690d120db403e86110fb901f6344854b0346006c29e801108be0cf4075861b07e101e60988517022602540cf81a1030a01f407e80a91f6608dc34985b900f22cf414f885681fb044c098818500fa094c0d181a11bc60bec6e8407d8d5e025411f841d00fa0c6c190831f114e202c07a8fb31d16221c2dc850d0232226a03ec07d031a067c0d08fb3046e1a4c2dc868f02de05d459e885d01fa0b243f840fd8d5e0d1c24c87670e7a13ac39983f507e60e3c1e584a509ce225c44d862b01fa06da0c2c113026206140d1819f03423ecc3d182370d1e2dd4435423f812a067c0d087a3111d061604a81a304a6061476580a910ce049c44584f309e2201c19c88908153094c0544185812a0c6c11f886701ea01942b5413182260254446841d113a16ec28e81a3033e06844ed8fb3046e1f2c16186930d121a3c03c816f02d22cf418c885b10d20d2c14f887906da0c6c3f6889f10960614352813104b637541808258853f0d2c0d1819f0342) (ReplayFast.packedGroup 6 0x11f41cd4379837202c207fc0ff01a90a8646282a11a2108d62b1823486c3156c2c7403f807e00ec0bd423b882608ec2bc41018946040407742c9986e09fc60740418592010211fc2c9047d0206164808084d30b24134435f8592166a1aec2c911310d2e16485d0868f0b24386433f85921b7a02bc2c900ad0ce616485fc86670b242fa432585921d72189c2c908c50c461648f3e819b0b24066430d85923b5a0b1c2c902c50c2e1648ea886130b24742430785923a02180c2c90d3505ee164817a85fb0af41d581fd09850a8e50782a285bb150416e42ed897a12ac56942dd8a761632164c52106c50b0e45f88bb0962230a154c55704fe1312152ca4909e2290a151c29d140213c44fd429d89e6140c5a0426594b6182c52c42138b62084c2c481e6823f0f4408f4197857a17ac16341278af211a206dc29d0202128203cc55d032d006e151819f003609940f08823098e207a00dc2c305ba2be417882ed054a2e040248af9059201e40d1801b0342004415482fd01d61ee406d88a1045e049a17ec01506660cfc17e42a58592068c00d801105490bb600882c90346006c3f983010fa10b0e183819f03460f5416482ed058601243f984b50fd10b0e03c82c3048e1062183c2eb15f10b7616481a3003600443e082dd0fbe0c0602482a581ee0a9407542dd80f2217c429824705e20b7217fc2951a650aa600a82eb0f820aa419e87d285530b240d1801b002204b430587c31aee22e415442fd8fa604b43e142ed8fa21ed426587ca85bb0bb416b82dd0fc10b0e0d182c285db068c6f98d6b04fe377a167c4f9022d0b2600a854b1d910b0e63e8f7919450ad66988d2b04fe342a154c0eb06090a9619d8014854725fc26687dc8083010420b42a19b2a0a046bd429f8126007208bc11709ae1c1438440818b3e158c2b98e7b001600341ce83dd042e087c040429d893e11a4316826a84cb150c29e859084bb0c341a1425b8506069a12cc34102b108fe2bb86ec846b1fbc3b142338fde1c2a118c7ef1ed1087e3f7864e842f1fbc3eb42138fde17da0f5c7ef0e2d07a63f78f1483cf1fbc3be41df8fde2ea20eec7ef04b907163f78442836f1fbc2ca40858fde02120c6c7ef038906163f785cc83071fbc78841818fde3b720b9c7ef059d05963f7879882c71fbc21741618fde191a0afc7ef1ced05463f78e78803b1fbc00e413f8fde1532098c7db1ad1049e0d1819f0e22341a08fc1cf17ca07ac5ec41198d1e17a2088c171116d03f62de85da81eb0d5c33b407b80f61eea054c31b1161029e0ed87b2814b00b40a840778a9601da04ac3910fc901f62ac855080ef18bc1324053863a21ea023c4e11ab635ac0f48c7c802b01f40528053002a3b14023807900ee091c125887c80ef2c5403c4047834208ac04a8079033e373c6dc8233008e1f3c3e287c700ee184c21287ca80ef063c3e54047808e06340c58878808f067c04a8db90342373c03b8bfd00ca011c05386ab0d5a21e2053c87d0d5e2272023c0790462029c17f823305fa02541a6829d015221f442e8047113902a603c85490ca61b4a053c1a303420054326805310ca02943e1809500f216cc4358ec50b7a092c21486c710c5025604a80a582ca014a051c08b0ebd025603e8053002a3b140518079045a029418e884b0f7e21341ca818f086216f42e182a5012a210416487dc814b028c0d181a1002a193403c87c310d6210c4348247031616f421885c3054a0b5c43640a380f21f1443e80f500ca21e4355872680f701e4120824510f9014e47d80530346068400a864d00f6200c052886280f7014c0d181a1002a193403d8801063a1ff203dc1a3034200543268053063e0ca44214053802a01ec05180530ffe23ec2d9885300f2217412482a910a9014e05181a30342005432680531002029c47d8862814f068c0d080150c9a01e403e886b04920aa443240538346067c0548dc100a60bf4051811101fa00542d986dd01ea026447380650232200c053887d027e3ae40de411990e2239c3e341118346067c0548dc104b623b403c824900fa2132054c053014603f403b8079046208cc28b8015069a0bf412d829d0b6602a207ec18f031a060c40188e70f7102a6355884c814701ec02981a3034200543268079069a067c434880910b6045403b86dd11ce01f443c889d0ace060435685bd04920de46dc8231053901ee02981a303420054326807900f6028c43c8869101201f444e85bd04921ab4109873f0346067c1ea88950a36068400a864d10d201e41a6889f0c4e1a0c17f8076814701ec0d1819f07aa00542d9835d00f6068c0cf83d5014603f405480d081fb01e411688a5049212c444b40a98346067c1ea82a90dd5028e0c78079101620142de82490145029e401850110e1028e212861280fb16cc00a407b8346067c1ea8015023216cc295807d0a49011e28b8079069a068c0cf86af0dc21cf439a8163008e1bc2029c01500a63b0c36e40538146005403c822d0b66014c401881710f221f443881830a6616f41ec4053802a06842d980f500ca028c0298079033e029c03d818f063e202c40281730ff216f42128d651b6a077430e40a78146014c03c822d03422024254831f1b9d028e029801500f20684051887910120c7c6e785b304922272051c053002a03d403285b30146200c43e8871022a)) (q (ReplayFast.packedGroup 6 0x2552208c5a308c50f9e523842b14890b5e39c8bb884f709ec1488d8085a70b4c16b84a916ee28fa15ac2b5145e234c1258a1a856b0ad4121825114d50ad647b824511c1035e06b82b485c33bc417043a387ce38941d18e2687cf0ebc1dd8e1c87c70d4c258431584720c521a2c5f91e950c561a28315133d03de59380f716dd0f462d088d0869b05ac0a9423d869a08f21b8c3711be218dc6f9434d869a091412888ee869b2a641218932847b19f452e4185830a08f20c4c545031108d611a834d1b3a0f9c676434d87c60f94678423599de36641f68da683970d3411a4187830e072a06fc1f101bd0a76280829c84633ecc118418d869a06320b2c165069b276c00d430d835e0c320e5c5bd0395037e01180de866301dc38341738b6201dc00d81e702e61602172c411084e3e2c4d384b916990b7e2c3879685670a3c1488d44824f17cc0938a38842b0f446a1412791b2091c51040c3869a1154195832d13c902d6148827b1b0501de05a8215018601dc1138ee1024e0d8a158c2df05c5085605a80c3056202c20d1c50b033e0aca0aecf2505ed045665b81f11b15030e06182291e92089c77080b500da068c038815f0b6216ac161807706a60bdc15c815d022a179c2ef84b3042a0c020aec5dd0bc615d42924115816a030c03681a300e2057c2d885ab058601dc1148f4905ee0ae41138ee10af2045417e815d08e5030e06184330161030e06185b1016a068c2d582c30be20cc415c42df8a420b7c1728b2885c728ec52c82e312a5115655e832f13e90d3650a8b2b06522b6a061c53b016a01dc15381e108a501de05a8077069a13e400a851d0866135428b85b100e201b40af85ab1fc60b0c15d81c9038e2dec0f3821f0306115427280ff0186181a28bc0150a2d137628a851309ba124228ec0b509f2005403b851b0a2f0bac1a98e6d041216242ee85e30622079a27cc229069912367478362869b02d403b82eb016217940f480b1016a0ac6219851a83d339b41044077816a16ac2d882b100e201b41148077002a079c16181c903d10ac615880b486631dcc5da42b18b6216ac57c80b10be21a0416185e70a160ae40e482b0862f0cdc3ce848c82fb24742648926816b05f405a807100da08a400a853c816b02c42f280b4832f0ce425140b582fa02d4105417d82fa065c1138ee0832f065c18b417d8a7605f218bc17d016a1d2c134c3a508a506761518766822b046408a417d816a04b617e84528247048c0c1411596f60c5a07cc187065603de35187e2816b152c179819d0a2e1224038807304063b642c4853505e20d3c35a8ebd032a0cc446a812d069a02d42f080ab09f209a418480f712f62b245528adb12fe279455a851d01f21a74314817d0c86045228bc53b03390d1e27482f0833b145c11485f105e608240cf8346822f1a8c0ce8790800f27144a289bb000e045a096ca9714e22a54534812d14e9153610f86068a97097c1784327864e2ab2029c0530dc914f61b18151068f0d8c1a4864b03ce16241a3853d0ea515267f482088a8f054425145358a6a145a29ec773041114d611485350a7717940584535816217c426182f30b5616c434082250bce3b84104819f1fd20b844db453389921d1a298c1f11b5d06067fa87eb009905862d786b1030205840a044e19e0a169a254c2e3129d04c6254830081af035c09840b5816a1cea1d2c0a71ad632040f28d5c84df1d641d2828f1785029e27080a703e207bc64a4115822a09ba249ccc3075e32fa186c1cf0619049e09383d480ff01fc02640cf86a6057c00e817b019e0aea1a3c39309250bf617e8d8c85c30d1c3a9813e85a70b6417082d305b6266a170c2e112fd14ae3188580829f144c0a7851085c30b9417089748a4f008c3a7445b88b6149c1e283b91c49149e65a83b7197114961a9813f05860c4455845218bb2265a28dc363176a1dcc1ea42d7929a254416b89568a2f3d24178441b8ea6075a1e8c41b07a20a2c6ab450d940e05d43af450b85860ada181c1751d0e08f207bc0f7077a12241814509976a0bc2279c4f3040904ee09d851289f725a45478a9488f306541a7864086330c64328847889f31574199861a89e715d419244f186660ce424840d381a63a6a255c5730ea50c2e1a88301061612aa252c69502ee1292273c69502ee2e7a26bc78f0e99134632b86be898b0ccc7c244c382d605e405741198d0a0462257c2a3095d12f615189d5150a141c54b44b7861a0c92259c0ad015605ea258c2c306010a066c78d790502343a06dcea701b512ae328813e89530504318813e8933140c4f044798caa04fa1d3c21f15ad0e961d28d4f18ea0e9c6a943a588f20efc1d28c6e88f331b41d98d4a858718cc317813e826b04d416144638b4a0c0222fc97f12ee132c56844438b4204fa218c66b0ce20c02217c5ff19f90ac60d781cf06220ac41af813e885306bc0e7817b02be0c92212c751084a32141e28d9e884b0edc1dc8c8e883b000c071441b87a2345a20cc2891f8d105e3f382f0882b386c14a8d4087eb03241d543cb879638da1f9c66d06650f661468d94860b0c340eb4131860a04c2070c0e11f5d0f46144828d1b590936121824d14c90c1614a830480d3155c0148068879b054425043cb852a351a1d5c31104d5083e1d58415041d0eae565842b15910e462ad8fd8871b) (q (ReplayFast.packedGroup 6 0x80610081f51b550c865148a31064228aa1b4c93f12890a7630b86670cda142a135c29d04d50d9e03b8bd286cb173c28b43038b3a1392159c1a108850a1e1b483670d123ea2134c6871dbd03a607480e70039018603082690f4102de05b845e82c706bc0e78162850b0acc181828507b23442142c287050a346a159c41505270acc6c782931a1d0cc634383ca82a30544459828705163642023c2fd059a011a0a8c8b30952362a067c54702a2033a181c28905060a2c6a4426b967e13da0a9c5630712054a11cc1b9092a1aea06ac01701aa11441ee41859caa18dc729409b85ee001c04d82c50ac639ec1c2800d001e10f42c585710ae6150418788d1173a080c00d83d309ce0d74218848f05ca06141ca8cab076237f20c2c18504720c0c0b78ea30a7a116204dc2f704121d041628007035e06e417882a70c1a035c4bf826b099a0f1c457895b12fa33d41e1809b06c90c5624682f085df1dcc202825885af18b408041b7836e075a162c795000d09ae6588637195d0976218876484970624135407d886e01f46d0854f1b3d0866047840682db023c21d4135862a08aa091c35104cd033e34384f8818f13ec09a824b0dd503161a1835104b9030e19a879c808b11ac7fa4007800e0efc2b6836f000f001c1db8327000f001c02281290772156c11484c30cd619c419f4045800e14ec1dc825f002a001c2ad83730b26162c2b985710a6a01b403880ad0156152c17840078772001c022822908f101ee3b281fe808b0ee4003825f1d7a1a1c344807b044e01cc0368071069e0b5c21a8ee901561d940ca80c501860bcc5da80150af2033c02280c70555030e0ff850f02da2e7a03dc3b908f2001e28482f70186089404883b90452130c18d807b08160af41048e6d02461dcc157808b0d6e165c28e83430c7a134412c843f000e0b12025c0230095048e0488fe881870bdc1dc80c3015602b4038806d00f61d941bd8015041210a41048073002a2f0c1788053038e048a061c2f700f62f0c17880c308d212bc1d9874481872f0c1dc82090ee6022c2cb80c3098e132425d407b8a1216b42da8219044a19ac338809105de067c104807a84330bdc10c8015041215fc00482590466112c5dd42198b6a0ee410c82270662105c7b343bf877e0ef439643bf994e0ec46fb437384060b3212ec17b04ba0c02177c5d506e60f8c10482ee8773154421e83b78ab6162c2b9873a827b0efc09e83b7077233a207dc0fb11e10dce2ea8fe906e60f8a048ce5904321dcc29b80908aa310f4193454b83be033a123c147048d152619d81568a7b12ac38a44f7968e13dc5b544fb89f62a44263896c83cb07940ed8c8a8a770c3c46845358be21c54299c5730ae22e7a22ac6670cda0cfa192c3e305e10a3e22a828f04ee34ea0ffc34f05d60c9410441f383fe07cc646452d84f60fda295c2190af1143e175854889bb09441218a92897b3afc80244b383fe07cc64244af977212562d0822a86f71d0417b42a19ade37ec0fc8ca6819b06243b2856106f62c4420440c7892a124426e80cc818b3a7c56f80c5018e12ca12cc0091d1e3fa211bcbcd16dd086672c877302ca1af411b419d838208220a9c50f04b103e60b7816902a503de10482f6800f08640ce82a1000e2e2c25780f9179a03da257c4bd0ace12ba292c3fb087514863b58d711bfe07e465543c19ae638040fc8cac864f0f0419383bb078b0f1c6644327878239141de8cde853f133425a894084f30d3c1a88052827b33341e28e4881eb09e468b4053853e04f407a8052853f03d4193813c811f023c14f451d86be175418045198076101a191cab913e60c8c57941dd83ba145a1dfce571c8e0efc6704517872614aa285c30d04650ece1d982910eb103962de80e489f30f2c251427b84f61a5a1e0c3c3076a0f0466544e58cd2180432c44d58ae20d7225dc99b13920cb44a3445d88d6117462744459ee2147c3018f88886f01f42ab85531c910b5634382d488473a3c15542d58d1a1a4c09840b5816a0b5213dc27b134102d605a8db104ee38521e5c68d0d261a5409840618b3e0182172c2e5079636b41498d1687671ae42e28e3f0766392216fc38105bd107e1638bf8812714641ce801301261e843af410594760cac52d4045820a011218ac0630629011604980448583108c20f88da84d3017c0bd424781ce050c020801c81e7091c10280f2848f081413440f386c603cc1604217848e22aa0cbc4ab027e085c0cb424792a2091c4a542ed947e091c51341fb83de07ec645403d807a14620f1c97f05da078a174c2e90dea06aa15cc77305710e961e38cc6873315cc20442db80ee10da16cce6505b20b6c6fa43978e36011a0f1c72312fd029e6b88cab03ea37b2023c047074a029c0f142cf862604fa15cc63b072e0e642bd82b881a30b3c06840f38c7603cc22282c689731854296860e896338ac65b81f91b1512a61488e18894311ec231ce8f1ce2127c250857d0db5105620a8d8885b70a2c6b642d99cca37a2162c5330f0d0b061b1845307ee0b1416c82db05811156703827d1a8d0f2e1488b2485cb0f2c6c842cf85ca04d2150c9e515aa2af41678ada815302a415044338cda199c1f14307883e1aa2127c63f049e25ac120899881df0c1c077424f849e12ea215cbb505e5104620883dc85830b044c244278eda) (ReplayFast.packedGroup 6 0x3762b0820f08a902860508a5b09ea2912050c4ef0549024e03d82f680c31acc030408180f6082a030c19506d500f6191803d13de0c744f0403d863e0ca4557401986c603742c480a10bc6177403b801b012601dc00d80dd0b12079c03085dd00ee006c06e85890142058400c82030bca178c2ad854506220ccc0a0862d01be087c040803d1fc6053c09a40618bba01dc00d80dd0b1202842f1806101270ce40f340618bba01dc00d80dd0b1202840b085e30ab60d24262808c803303742c480a10bca178c2ee855b00ee006c2d5821306720c441998061011a0aac16a83a701be00f42088019040902363e6848a80c3042c04980dd00c216242f285dd024e023410241278b1208140048f4b0381042e2d58093044617742f180a10bca037403b801b04260ccc188833900c216242ad82d5032e0e9c2088a0702ce00647b383b8812702842ee85e30bca037403b801b04260ce42d5855b06c60b5401e849e80c3024c06e8589014217942f185dd0ab601dc00d85ab04260b0c1f1833906220adc1d6821f1d1e059c7e28060812701dc00d85dd01ba162405085e50bc6156c10185ab04260b0c1f1863506220aec10f816701260186030851a81bf0b5424f40dd81ba1794410873a81bb156c73d800b00ee208477b80a10bca178c2ee801b0b560d8c23482e105aa3e3c38d816700c210040f284528143028406e809508e5037603b80a10bca05dc2ee801b094a12ac0f3864b01023fd409383b5180502862c485e50bba01dc00d81e701422e4c1de8b8f01023fd2050c077003616240f385e502f21774200840701020ed47fa403d8ae600f42868196810315cc2ad8e7b1dee002c2d3839d0c9605d40bb80810ebd012e2c9898101e500de2ab8023051607d40d54035996608e46f382111b8600d401b822f044e375a01bc2111b8602842f28d870096383c05286f30dfe076c01b8e1106c2001c10240a180960974707404b837200d667b80a10322383c3ca82111b8632cc01a8d8703b634fc08583cf01be012c29480a90d8a1bfc06e82251bad02860508cb284230844659425d8776385a108c211078e385a108ccb3042208e61e18e12842315d47ff41f78aea1c520c8c3bd1965054e0a9832f065a28aa0a9c9cb06562732088c1110b66054c003820b0b6606441e981530222001c21e81f708a5055621182f0822316cc1a080150b6a16b410886730cda199c11c843d07a6054c0c288c10e2a2e7419f8571069610cc088816b06a2073c61281550366300c60a829b11c508e60398e6f176d08461088191832201cc05742118b660d0421e83d302a606140a883f682a7054c77b417182e20d320a9c1b902a500960128fdf0a45083e358855d0cce16a42ee83f3059d07fe7538fa51ee907960f28eb483f70b6c21a41f98066001a0f4c34f06a60b1a07ec24904c203f20ebcff503363fda0dbcdeb1ad637bc6f984710335017e5d783ed184d00662ad80190b3e15d409f805f00c6005c009800d0bca17742f18e89036e0ce41f1825904320f5a030c403080e05d403041c19fd214640eb412786aa0d3c09341858b66001a0b7c3bb077a1d52093c2df024d05a645e840902de05a40ba8703096d060e1b2821e82e733ac62a81f919e901ee03d8077058903fe18082af0609035e1e68362816f032c18a407b80f602dc05885f10a663ffa06ac2e507ed02de03d80770912001a051c15f05e1021e1a48bdd06c501ee04380b100e6082403d825f1cda01ec12f80870412067c5bd8f1705e2071c0e082af030603fc051807701ae2ef437140a3816e07ec3a2407b810e2dec05181951d6e01ea051c1e9045202a400a808700ee08245bd80d505e20a640ce81c7055e060c07f86b702e616140c2821100620c0405185a509c63ac206ac08715562dec78b80a9002a01dc0ca836d1d6e3ab40ff837502e61a14042853f01aa06164bf820f0309056e03b8379000d048e2b18006810f021c03b80070412048c12f82f11cda06740dc8e7d0b7e003425e412380ee08e40034087844a08240cf82290b7e17c403b8007067a021c0e48563054e0c6415782eb015e06441a186710cd610c428e80311de2048c3a2408780ee08a412e808702b60bc212ecb7d03ae15f412e433d833a3a94178407b80ee097c03d4237846e2caa0f2c1e516650a8619e82a0860f0c1c1f343bf8af20e821dcc4f3041500760cf804300390eae1938fc50e7505ce1dc817307550ee6563849915890ece270873a815f01dc05780b083e707cc1d943b783e236a21d5c9e70a022b6a147c07708f102be5c280ae800b001414783b119d231d42cc8c8e800b0ebc1e38cd1000a3162147ce511c9e354c3c48da281eb0a3c6c080f51b210e7e24983c7076238ca120c14b15bd080612082008363240447781b111bd0cf6259878083f7005c226854681b711a406d41239cda035a08ac12307550236046859f1fca0f6a081c69307aa0aec081839e812f015404b40a7814e07ec08a424d9eee09345a441258b660cf206ac51501aa04921d9c53119c90dce281850112350cf619e867501350a8e46588c909fe233a082c105145909ae13582a313fa285427a8a0a849b3ddc50c850116e105ce27f850713c9058e0e4817281cf039c0b14241849a1dda100c8d311e60904470413b8a2604ec2a641f78962080466f81f71915)))) (q (q (ReplayFast.packedGroup 6 0x25401281cf06aa3ee426681e9144e08bc55440259f863f2c5fc401790223fd41a88355002e0094015804d177e0f940138c4c805701340158025002e3fd41a8835517560f940138c00805700ac02684c3004a005c7fa835102f20d54115899f0ab600643c680c5087100ae02684c300560d541a78465174e2eb413b803d80320e52015c04d002e00947fa835106aa2ec41f28c2f004f267c1154025802e00ac013804517e601345df835506a2267c6268c35069e02545f28c3f004a04ac01e4045809a130c1aa834f008901360328210804f00ac00b8beb06aa0d444cf8c011fea01340168bab004e0144027812b00d61b3437d8ff5012a0272027cbfb06a20d3c01e404d97f60d441a7803d02e20194026402b8056083400b8199009900ae1068017005a08aa00bc04f00fe00ac00b8355069e013403284c3008b00640294017805601fc027804d00ca130c7fa83e5039e0d4c1aa834f0ab600a400b801911c60a6c02f90011845005e0268ff507d60fb400b81810f1a19e409440178ab6005c60c90031829005e2ad86990d160d4c08a80170f4207fc33c80d8805701fc027802b009a3fd41f58c030bca0292015c07f178e02f47fa8351069e3f6c6098c05008a302c05f85551d321d0c3bf80e300563eec26040e3852a2f5a05ecff517ee2f5c13e8201034902760da8bd680ff013c7fa802d00fe2eac0138bd7012a15640d486fb0d9a089400c8beb014a1b2c129817f013902967fa83ed07ca301c6008679072102767fa83b5009e01fc1128beb005a2eac7fa8bd70ab2025401381a90df61b34129812b003240345fb831b06a20d3c1a1809d01fa001c33a81b680ff006403f802d098640347fa835306aa0d3c47180bd07da001c05240bd805a130c1a7835500a502960e7812f175901fe00c807f005a130c0e7835306aa0d3c1ca88e3014a0a6c0a0827f013a2f8a052d00d183202761a8834f013901fe7fa81cf090e01fc05e8be3014a1bec36680e306a20d3c112867517e20d0c095825281c715743f5867501b300647ec40bd9fea01fc04a8353069e0fb405e819b1fe102f62338ff4809f3fd4109804f017a036462883ed17ca0254233819a817b2f94629804f201a306c60481cf035e0d541a781db04fe3f2c0ce404f839e3fd46048be5014a1bec36c81db17a2084c0d7835106aa0d3c0278c531826306c05e827d0216081c07181850685038e7fa802702560804071404f839e3fd46048be5014a1bec36c81db17a2084c01381af06a20d541a7829508ea042c1038225030a2fcc1a1822f02561074027421384222efa03fc07f042300b402640fd839e0a6c138835306aa0d3c5308aa101fa2a9a107c4e905ed08062368ff48053006400340218052345c0108c8a8007149c00180e083ef40341fa41e5833e0a72091c5b10245011e03b804683af143c10541c1805e091a066c377019906fe25282e0836301dc023822a835700642f441a18b8e07ea0cec2070215065e2e3817780ee10020b9cc5d02e607c4679404782ee168411380470b6e234409182fd09860204229404782ee089c02384c3010201ec0c8c1f70409011e12f85b508a60bdc02341878c960aca0a9c153148228c419489d082ef05dc0d08187044e130c06e418787a205de0bb818385fa082c22941778ac216840d0800706ce2ee41c2829d01ed058600c8592829f06e40034029804600a46394139800a2de209ac13502c2354209ac1390abe053c09a83b118ed04e609c8c7682c30ef463b414f98ee006409cc3c71ab104d66aa85730b15049e0c18130823f156c5ce858b09aa1d92078c4ed1e49001600c83270b5616c400c80f100ee006c0dc8477090a120c73d800f023e037c00284c91f29047e00c820909b2046403b801b0afe0bbc12c877303ce0ff41ff819d0c0e3c0413340fb80320c9a078c68b0d3217a2062c56f0732162a05acfe90835014e7508fef0c8901166058461180900b6032813508ca3fd409381770d3205e4345816b0d2a0d3c05a814d008a3fdc016805301e21174062865b18162fdc04a8c0504fe06fa029c0b5023e05dc34a8355069e1b8c07884a2808b02d407881cf008a04d47fa80651fee029437c877f0de61d6c2ac802d016a0534232812700a603ec01a8c3702720bec6228bf481f71564016846101f60a4416440fb8bda130438f865b0a26133c25a844080a704d45ca8ff4808b049c6058053026a0112029cff7024e302c032813508ca2fdc05a814d026a3fd40168351069e02545fd8b970df21dfc154865b00a502d6032813508ca3fd409380951fee00b405a8c0b17ee301c2388b970df21dfc15482290cba2fea05ac229024e03ec09a811f00ca119405a8355069e0e540398c330d161a4433d827881f71a2c09386910cf604d47fb80951fea047c1aa834f01f605840a7823700e6141c5c5414f826a3fd40b083e9069e0d5408f80951fee1a2c09386910cf603ec1a9814f0a0201cc1b489eb13b227e40c38a1682c304d47fa809508ce075a07dc92d01f6053e27e84ff033505060038c2a826b0e1c0bb869508fe2e0a08fc34f0032047c7e481cf035e081a08fc019024e3ee408f8077039e0d4c1aa834f1fce06c4176841e824f049c1a9834f05ea049c1c58ff5077a07a45c3412786a60d3c17890088217080403b87b6805700ac0718ec70705) (q (ReplayFast.packedGroup 6 0xec0a58015028e00bc02a812b02f21494077405580b200bc02a82f080b301bc03980410076052c00a814d028e00bc08d80e905e2077c0bc816c80ab3f04211404180e6083c21e803b8266052c00a80790a1200ec0358203005e052c0a3814d0266046c1b68689046204441758f3d002a03f409482cb01be147c45c80590082086473080548083052c00a8143028e04ac02d804080f301bc095406b807604cc073820880ab1114296403b8296051c0a681330236005401780d700d601540f5808f010a04ac01d8079018207b4454827b01b611ca03cc0790266052c00a806b005e051c0a6811b010a023c79d8e6081830bcc23480d080f3052c00a802f028e0534099811b00d602140f580550256035c060827b01b63cf406380788183052c00a813300d6015409582f312fe11a4060406b828e050c0358b5d05e5035e0a38143029600bc06b806b002a0bcc037815e81af04cc240814b002a00bc02a812b01ad04ce01781019f820554155814b005e09a408041158a860452097c023027d039612480e4822b14dc0ee40fb84ea0a346864035826a00d4139812680fb08ec0f04053889e2962025c43d0139011608a83e0806719d43c2402d81fa0bc200fc01f0066001c008801906dd00a61b185c708f6144c18a86b5002d007e00f804b0052007e019836f002300b4022812f002205e417b401180fa04bc01685e5008a0dec016801f055a004409785ab02460b0c03e85e70bbe00cc0c28045005e003407d81c903ce0c2c0529005068605140a4806b00a60d8a07dc033001603ea097c1f9005903ee77c8579026501160168033000e00b400f82eb00fa00cc017800d0bca04cc1ef817d08a60a841dd804480fb00cc01680fb000d00b6016801f0c7601f40fe819908e500b60168199003e04bc2bc80091e560d6a097c12f00fb06640b0402d8332012c019813d01e601f40cc83bf006604ec09e80f300fa16ac2d88199003e00b40be85b303fa00bc0588011039a079c160826302a206741d0415182a20c841f7413d827600bc03e80b1033200cc377856502ca0e8422d842501220a2c10d81b3027905960cc82dd035a156c10d82cd02c904ee03e801f0066002c74d83aa80fb066400f8033005e003400582d3009601f429b81a102fa03b41d1842f07be0e7470f84a10c7501f6019819900960b4c00f81a101da0e8c15c8363020e18ec1c981870a55012e2ad804a805300640c8401f834606942768029002216cc2eb819b006600bc00f800d05e21ad427481ab021a048c2d581f701da07ec03e812f806604ca03ec17d00fa08240eb857f00120f7c1fd818d08960cc409d835704120764097823503ae08b412b41a58066001c0cd4029806600a40cdc1a3033308141058575033606620d1c00b05e6114c1cb81fc83430044006800b02e703a41a4416f81fa0bda0a7c11f087900c603b80070061047e07e84d2821b1ad42d980d881fb065403b814f015d037e1658ee2817b15740cc40a1821a106204ec4bf19560f1c6ff855f076202846fe40799fc212fa030c16f00f100c603b809d0cf2018400a86730b5a16d408f80df017a0b4c4b886d700620dc416c897e81bf0b0c4b8409d8cde19a406f855b0139037e33c867301be116c77b848502e5037e2da85ad0cf2005433980fd074611dc76980df073e0a4c3a240fd8b6a16b433c80150cde19a40fd83f901fa0d8a0a0c6cf099a1c82094c53f0a72066204ec09d033102862b98198804f17940a0855f1cf6004405081c50bca122411985710252009a050c5e50595025e0508a43012e29520cfc73114b61414525419d844a14aa0cdc55b0415066600c858a83030024102417f86fa068a0bdc019041505e600c8208826f01dc09b87ae812f13fc529403b8076025a0bbc17718b60ea462c417787860ec4682417586920d8c229801903c20bf4231844b05e62ed42bf80770036079a0b9c28507ed05c61518373162e24c2029c4a707f6014a07bce6d01ed05be0b783371fa105be0b8816f0c320aaa0b7c16f0bf6187c19b81b3062d05c674783370f3905be2fd833704da003c15f416b861a074a0b4c57300321c5206ec0dd0a75050618786ba802f03f400b84df043e136c2bf812e827f07c40d4412f837604ba09bc0770372001c0c8413382de04cc1d883af199504ce1d28e3c826313b40d540418082169a06ec675002a0372093c281024e04d413e8034824f09fc17f4017802e049a077c01701dd020600b80808127005c04940dd802e037208fc017023d037e00b80de80f7005c03d412f802e05a207fc01701fd04ae00b81c08253005c21840fd802e04c2071c01709e1036600b84c4807f005c01f4041802e0102062c017047d02fe00b835e817b005c1ae4057802e015a052c0170671027e00b8374813b005c1894095802e0c4203fc017061101ae00b817a80cb0f1c389405f813e1124353405382ea23fa028c3270b1e1cea027c17708190116150804507ca05ca026c19f061a0f8c0ea81c303a101161db8cd8805b15840cf85fb026604fc333866d061900ae235846d0269009e0d8843c804b068421e4017839e06bc00b8fcb0409005e1aa8025069e00ac2b2801706a216ac73e8795001a08841aa834f004a0254013821680570d541a78025002e0d440bc816b00ee130c09b824f005a01b429c8221004f) (ReplayFast.packedGroup 6 0x140238f07196e029c64f8cc1013a0d6412d86f70e1e274c12a8c97045a002c2ba81368017082c1df40078162000e00280030ab601dc3604003800e01c4114804703f63964002820b05fa047c03980ab015a01fc001803b06de09bc08540078016001c14782d2800f002c023800500060e8c03e8005000600ec1d14003800603f40498007071a1232003c02d0007009c0c14001813a00046648d9b03e2114a000c017002a0af40c0800f0036396410e8405002a004c664809d057a08146cd800d025e1bcc3ad8573092e02f47238001003a02e400180c90196383472085ef088e133c1684003857a0814007801b1cb2087400a8001003a02e40098d9b0ae602f4723828b03b23534001800701c1000600a80130ae602f415e8019013a004400180008037005415e87730409003e00b8d9b0026003c145828304e2391c71780611c19003e04e8013001e00f400b82bd1b360054007809d003e006c6cd809d002e07bc00f8013001a069c37c872900420d5c15e8015199208140248fe905320b9a010cd9b002e007c15e87010f260d5c04e81ef0026160c00a838f001e23e446388f5095a00343b887490792008c08784c705d1007e1458289050609c47238d4d1c5e1bf4706401b8af203cc15a4017800a3882009c3c51c8900362ab800c801f0014058806d001e332400981671e2e027410582050aea00540c0801d017a010c7108e4701a6043c31c80890169005666483b11c75004e0078aab16f6027c00283b30415003e04e80b102fa01cc6cd8cc903e200bc721800f045200c40a98e2e801f03f401f400d80ae391a005c0050415001e0158e4708de3532001ccc902123532000c021042a05f436a80010702000c65b80a719c218e463980690df61be436c877f0f5612e432d8507000e3372001c17d077a00067108e471a9a332431c803703ea155c23786fb0df2000c17480a10db21dfc05d8001097200e4351832d01062702003c0071072021a003c0050a22124428983f7050a030c01a40058016001c00284e9003203dc28d82f08017001c03b800d000a005400780250b8e006c115800b002605ca005c007001601dc006801f000a05e400b85e70b8e13a400d857f0012079c052803305ad00360038005004a00342748033069100360038077000a13a400d800d0052059c08e80a2801b001c2d580050b8e01dc00b85e709d2048c00d800d00ea056407c840905f20c92014c123000e39ec2d580770036005c2f381bf000a171c005801909d2044406c802903ce0bc416181628053038c02a40258692001c2e3800f044a396400b85e7001605e407f8005066a13a408880250246001c03b801b0016036417881c9011a02940f34025800e001427483030629005e00b8363000e01dc00d802503ce041c05940258016005c0038019009a0d8a00bc0070b8e006479282f0801f003c003800b038e05e2007c005068e001a002c00f000a007c05b80ea801f00140038077024616ac2d9801b0016006435a80ed001e00a4002801f000e002c07680eb01961ad400785c7021a048c046400f83f6013c098809c800b0d240078025037205f4002809d002e0bc40198bb4800b002c003801900ee16cc00280f109b2046401988dd02ee09ac0b8824d00be019c14f4033800e002c0bc807700360064004857f03ce1d842258258804b003c1a480070b66048c09c800a802f001c00c81971e49003e01280070bbe39f4007800b02f2179c2d980d9069201dc00d8019002e123c05281e7039215fc02283f6802f001c2ef81fb0bce16cc2d5812300ee006c00c8016804b001c2f385b30bbe036404340078066001c1cd8033000e11f401283148067016404d802587ee001c2b1800b05d639ec007838900b20f4c02d8033004a092c1f8403380160bac0198bcb01e9016e21e80598016011c0ad81fb0116396402c8057000e0e6c1c6820903ca0964066405980f6002a026c54103920452012c1850ac603f41c485b307a610f409280d4801705bc005816100b210f4290845280170bdc0b7800b004a048c2f385ab02c2114c0f0804d03f616cc00d84e905e6005c02d826b043e15fc5da40178a26005c1b1405b83e60f02005c161001501660b783d30032013c0b783d30816171c0ae401380ba018c204400b825a002c2d8815d0d12172402c805a801716c42d5800b0af239c420980090afe3c943ab400b81e616c42d5811900ee006c17b82f30d6a3c9408180c50b8e10b45d9837d0016004c067405b885603ca02cc1190af205ac0058e7b0741015e00c80dc80ab025405481e2807f3c1c269403b8076134c0ca8229015d00ee03b86c9008e024401d840b00ee252c12789510b7a0a5c3c5877502fa254c01f818f0379010603b84d6806b049c01a828b01f500fe0178111033e00bc020803f09d6025c09081930e3a015400a82411939015619d8112808300bc04b80550c7a010202ac76909fe0414516803f1476236c0c5826505c6045a020c45708e500fe3b48097005e13ac27f8041024200fa020c077060e295c0908549056228ec07288cd144500fe18d8156805f00bc207403b899a014a017c5010d8500560a3814300aa00fc0a58015007600bc0748100807700ec02080550406051c02b8b3105e100ee01d814b1e7a052c0a740558076052c02a84e9029d015603780730082))) (q (ReplayFast.packedGroup 3 0x2424e8e9b01a6126c0bf8605017e16b42cf80030d6e2b04143401182d22ed2007c00d001e006400b8011048a0052008c0110996004a00cc01704a2090c4b584cb09b9003e00680530036132c00c40018002003a00fc0010281007600083d280370004213401980021e6a00bc001047900560008664802700044754011915a00060be800108420102007c3d30095000e001843c801b00140bd817480170014096400780ca333c1d78cde8003000c058800b000e003400183bd000100367d584890101002e00180770372002c2da8050801714bc1934007800e000c00581b90001002e00180b10006322c2ac837f0132) (q (ReplayFast.packedGroup 1 0x24002800f003e1e4c00e80030eca06241938007068a29440e5400980220034004856300060c9a004cbb50022003400282b90016081c36b81c904b2) (ReplayFast.packedGroup 0 0x503320034000800d0b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20270 : (runProg 6 (evenMask 217) (s20270,get4 s20270 0) p20270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5164 u102 102),Z990,Z990⟩,⟨Z2019,(R Z6370 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7561 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4550,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1298,Z5463,Z1298,Z1298⟩,⟨Z2172,(R (R Z6752 u68 68) u82 82),Z2172,Z2172⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z551 79),(R Z4836 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1467,(R Z5691 u124 124),Z1467,Z1467⟩,⟨Z2363,Z6985,Z2363,Z2363⟩,Z3500⟩,⟨⟨(R u15 Z761 15),(R Z4980 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1723 36),(R (R Z5964 u68 68) u82 82),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2645,(R Z7220 u82 82),Z2645,Z2645⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4242,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5215,Z1075,Z1075⟩,⟨(R u36 Z2042 36),Z6454,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3016 u90 90),Z7645,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z365,(R (R Z4716 u112 112) u124 124),Z365,Z365⟩,⟨Z1362,(R Z5510 u90 90),Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R Z6792 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z648 79),(R Z4885 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5741 u124 124),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7067,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1819 36),(R Z6027 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7256 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4370 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5267,Z1187,Z1187⟩,⟨Z2104,Z6559,Z2104,Z2104⟩,⟨(R u63 Z3127 63),Z7748,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4748 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R (R Z5540 u90 90) u124 124),Z1396,Z1396⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6832 u68 68),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3327⟩,⟨⟨Z697,(R Z4915 u76 76),Z697,Z697⟩,⟨(R u86 Z1546 86),(R Z5810 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),Z7107,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨Z948,(R (R Z5051 u76 76) u112 112),Z948,Z948⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6098,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u63 Z2826 63),Z7321,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4466,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R Z5418 u90 90),Z1260,Z1260⟩,⟨Z2144,(R Z6732 u68 68),Z2144,Z2144⟩,Z3200⟩,⟨⟨Z483,(R Z4799 u90 90),Z483,Z483⟩,⟨Z1412,(R Z5606 u124 124),Z1412,Z1412⟩,⟨Z2330,(R Z6868 u68 68),Z2330,Z2330⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R Z4958 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1631,(R Z5859 u112 112),Z1631,Z1631⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7181 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3704⟩,⟨⟨Z974,(R (R Z5106 u90 90) u102 102),Z974,Z974⟩,⟨Z1928,(R Z6210 u82 82),Z1928,Z1928⟩,⟨Z2891,(R Z7490 u88 88),Z2891,Z2891⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4174 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5181 u124 124),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2029,(R Z6390 u88 88),Z2029,Z2029⟩,⟨Z2965,Z7584,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4618 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1302,(R (R Z5479 u102 102) u124 124),Z1302,Z1302⟩,⟨Z2182,(R (R Z6756 u68 68) u82 82),Z2182,Z2182⟩,(R u127 Z3250 127)⟩,⟨⟨Z579,Z4852,Z579,Z579⟩,⟨Z1471,(R Z5700 u124 124),Z1471,Z1471⟩,⟨Z2380,(R Z7038 u82 82),Z2380,Z2380⟩,Z3525⟩,⟨⟨(R u15 Z765 15),(R (R Z4998 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5986 u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2680,(R Z7227 u82 82),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5223 u90 90),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2046,Z6482,Z2046,Z2046⟩,⟨(R u63 Z3025 63),Z7663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z378,(R Z4733 u76 76),Z378,Z378⟩,⟨Z1370,(R (R Z5519 u90 90) u124 124),Z1370,Z1370⟩,⟨(R u44 Z2243 44),(R (R Z6797 u68 68) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3271 63)⟩,⟨⟨Z669,(R Z4894 u112 112),Z669,Z669⟩,⟨Z1512,(R (R Z5748 u112 112) u124 124),Z1512,Z1512⟩,⟨(R u49 Z2509 49),Z7081,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3585⟩,⟨⟨(R Z887 u22 22),(R (R Z5034 u76 76) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6042,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u118 Z2781 118),(R Z7269 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4402 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1191,(R Z5284 u102 102),Z1191,Z1191⟩,⟨Z2110,Z6602,Z2110,Z2110⟩,⟨(R u127 Z3152 127),Z7767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4759 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z5562 u90 90) u112 112),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6841 u68 68),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3372⟩,⟨⟨Z709,(R Z4920 u76 76),Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5816 u102 102) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z7127,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3654⟩,⟨⟨Z952,(R (R Z5056 u76 76) u124 124),Z952,Z952⟩,⟨(R u36 Z1841 36),Z6118,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u127 Z2841 127),Z7352,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4018⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4498 u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1283 u90 90),(R (R Z5427 u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2149 44),(R Z6736 u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u118 Z3211 118)⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨Z1420,(R Z5639 u112 112),Z1420,Z1420⟩,⟨Z2347,(R Z6882 u68 68),Z2347,Z2347⟩,Z3458⟩,⟨⟨(R u79 Z744 79),(R (R Z4962 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1654 u88 88),(R (R Z5864 u112 112) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2597 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3738⟩,⟨⟨Z978,(R Z5123 u112 112),Z978,Z978⟩,⟨Z1935,Z6246,Z1935,Z1935⟩,⟨(R Z2910 u88 88),(R Z7501 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R Z5187 u112 112),Z1038,Z1038⟩,⟨Z2034,Z6410,Z2034,Z2034⟩,⟨Z2989,Z7604,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z4646,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1306,(R Z5497 u124 124),Z1306,Z1306⟩,⟨(R Z2186 u108 108),(R (R Z6763 u68 68) u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z586,Z4858,Z586,Z586⟩,⟨Z1494,(R Z5717 u102 102),Z1494,Z1494⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7042 u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3553⟩,⟨⟨(R u79 Z786 79),(R Z5005 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1785,(R Z5995 u68 68),Z1785,Z1785⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7241 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z5234 u90 90),Z1141,Z1141⟩,⟨Z2050,Z6510,Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z7694,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4739 u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1382,(R Z5525 u90 90),Z1382,Z1382⟩,⟨(R u44 Z2248 44),(R (R Z6805 u68 68) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z682,(R Z4900 u112 112),Z682,Z682⟩,⟨(R u86 Z1528 86),(R Z5752 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2515 49),(R Z7094 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3596⟩,⟨⟨Z922,(R Z5041 u76 76),Z922,Z922⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6058,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7289 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4422,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R Z5301 u124 124),Z1201,Z1201⟩,⟨Z2116,Z6690,Z2116,Z2116⟩,⟨(R u127 Z3163 127),Z7795,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4769,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5568 u90 90) u112 112),Z1404,Z1404⟩,⟨Z2300,(R Z6850 u68 68),Z2300,Z2300⟩,Z3397⟩,⟨⟨Z717,(R Z4926 u76 76),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5832 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z7136,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3670⟩,⟨⟨Z965,Z5072,Z965,Z965⟩,⟨Z1896,Z6158,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z7404 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R Z4518 u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1290,(R Z5439 u112 112),Z1290,Z1290⟩,⟨Z2153,(R Z6740 u68 68),Z2153,Z2153⟩,(R u118 Z3218 118)⟩,⟨⟨(R Z510 u90 90),Z4812,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5652 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2351,(R Z6913 u82 82),Z2351,Z2351⟩,Z3467⟩,⟨⟨(R u79 Z749 79),(R (R Z4966 u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5871 u112 112) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3760⟩,⟨⟨Z982,Z5137,Z982,Z982⟩,⟨Z1978,Z6334,Z1978,Z1978⟩,⟨(R u49 Z2929 49),(R Z7509 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4218 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5192 u124 124),Z1049,Z1049⟩,⟨Z2038,Z6434,Z2038,Z2038⟩,⟨Z3008,Z7636,Z3008,Z3008⟩⟩,⟨⟨Z353,(R Z4686 u124 124),Z353,Z353⟩,⟨Z1341,(R Z5506 u124 124),Z1341,Z1341⟩,⟨(R u44 Z2191 44),(R Z6776 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4874 u102 102) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5728 u112 112),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7050 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z6018 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7249 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861⟩⟩,⟨⟨⟨Z113,(R Z4356 u112 112),Z113,Z113⟩,⟨(R Z1177 u88 88),Z5261,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6534,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u44 Z3087 44),Z7729,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z406,(R Z4744 u76 76),Z406,Z406⟩,⟨Z1392,(R (R Z5533 u90 90) u102 102),Z1392,Z1392⟩,⟨(R u44 Z2252 44),(R Z6826 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3317⟩,⟨⟨Z690,(R Z4904 u76 76),Z690,Z690⟩,⟨Z1536,(R Z5795 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z7098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨Z936,(R Z5046 u76 76),Z936,Z936⟩,⟨(R u36 Z1831 36),Z6074,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,(R Z7309 u88 88),Z2806,Z2806⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4450,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R Z5308 u112 112) u124 124),Z1235,Z1235⟩,⟨Z2135,(R Z6722 u68 68),Z2135,Z2135⟩,Z3175⟩,⟨⟨Z460,Z4777,Z460,Z460⟩,⟨Z1408,(R (R (R Z5582 u90 90) u112 112) u124 124),Z1408,Z1408⟩,⟨Z2319,(R Z6860 u68 68),Z2319,Z2319⟩,Z3418⟩,⟨⟨Z722,(R Z4936 u76 76),Z722,Z722⟩,⟨Z1617,(R (R Z5848 u112 112) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2551 49),Z7171,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3686⟩,⟨⟨Z970,Z5101,Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z6186 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u54 54),Z7434,(R Z2883 u54 54),(R Z2883 u54 54)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z4538 u112 112),Z300,Z300⟩,⟨Z1294,Z5457,Z1294,Z1294⟩,⟨Z2168,(R (R Z6748 u68 68) u82 82),Z2168,Z2168⟩,(R u118 Z3223 118)⟩,⟨⟨(R u15 Z518 15),(R Z4825 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z5672 u102 102),Z1447,Z1447⟩,⟨Z2358,Z6972,Z2358,Z2358⟩,Z3493⟩,⟨⟨(R u79 Z754 79),(R (R Z4973 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7215 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3764⟩,⟨⟨Z986,Z5147,Z986,Z986⟩,⟨Z2009,(R Z6354 u88 88),Z2009,Z2009⟩,⟨(R u113 Z2946 113),(R Z7524 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,(R Z5168 u112 112),Z1005,Z1005⟩,⟨Z2024,(R Z6374 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z7563 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4602 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1299,(R Z5473 u102 102),Z1299,Z1299⟩,⟨Z2179,(R (R Z6753 u68 68) u82 82),Z2179,Z2179⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z555 79),(R Z4840 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R Z5694 u112 112),Z1468,Z1468⟩,⟨Z2364,Z6991,Z2364,Z2364⟩,Z3517⟩,⟨⟨(R u15 Z762 15),(R (R Z4987 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1737,(R (R Z5974 u68 68) u88 88),Z1737,Z1737⟩,⟨Z2647,(R Z7223 u82 82),Z2647,Z2647⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4246 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1110 86),(R Z5218 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2043 36),Z6462,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7648,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z369,(R Z4718 u112 112),Z369,Z369⟩,⟨Z1363,(R Z5514 u90 90),Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z6793 u68 68) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z656 79),(R Z4887 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R Z5743 u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7069,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6028 u68 68),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2738 113),(R Z7262 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4374 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R Z5280 u102 102),Z1188,Z1188⟩,⟨Z2107,Z6566,Z2107,Z2107⟩,⟨(R u63 Z3128 63),Z7750,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4749 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5541 u90 90),Z1397,Z1397⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6836 u68 68),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3343⟩,⟨⟨Z702,(R Z4916 u76 76),Z702,Z702⟩,⟨(R Z1549 u90 90),(R (R Z5811 u102 102) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2533 113),Z7111,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨Z949,(R (R (R Z5052 u76 76) u112 112) u124 124),Z949,Z949⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u127 Z2834 127),Z7331,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4470,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5419 u90 90),Z1274,Z1274⟩,⟨Z2145,(R Z6733 u68 68),Z2145,Z2145⟩,(R Z3201 u54 54)⟩,⟨⟨Z484,Z4800,Z484,Z484⟩,⟨Z1413,(R (R Z5621 u102 102) u112 112),Z1413,Z1413⟩,⟨Z2338,(R Z6871 u68 68),Z2338,Z2338⟩,Z3452⟩,⟨⟨(R u15 Z741 15),(R Z4959 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1644,(R Z5860 u124 124),Z1644,Z1644⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7185 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3706⟩,⟨⟨Z975,(R Z5108 u90 90),Z975,Z975⟩,⟨Z1929,(R Z6218 u82 82),Z1929,Z1929⟩,⟨(R u118 Z2896 118),(R Z7494 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5183 u112 112),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2030,(R Z6398 u88 88),Z2030,Z2030⟩,⟨Z2978,Z7587,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4630,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1303,(R Z5484 u112 112),Z1303,Z1303⟩,⟨(R Z2183 u108 108),(R (R Z6757 u68 68) u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u44 Z580 44),(R Z4855 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1478,(R (R Z5703 u112 112) u124 124),Z1478,Z1478⟩,⟨Z2381,(R (R Z7039 u82 82) u88 88),Z2381,Z2381⟩,Z3536⟩,⟨⟨(R u15 Z766 15),(R (R Z5000 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1762 u100 100),(R Z5990 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7231 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5224 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2047 36),Z6490,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3037 63),Z7670,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z383,(R Z4734 u76 76),Z383,Z383⟩,⟨Z1371,(R Z5520 u90 90),Z1371,Z1371⟩,⟨(R u44 Z2245 44),(R (R Z6799 u68 68) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z671,(R Z4896 u124 124),Z671,Z671⟩,⟨Z1513,(R Z5749 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2510 49),(R Z7082 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨Z888,(R Z5035 u76 76),Z888,Z888⟩,⟨(R u36 Z1824 36),(R Z6046 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7275 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3880⟩⟩,⟨⟨⟨Z162,(R (R Z4406 u90 90) u112 112),Z162,Z162⟩,⟨Z1192,(R Z5294 u112 112),Z1192,Z1192⟩,⟨Z2112,Z6614,Z2112,Z2112⟩,⟨(R u127 Z3153 127),Z7778,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4764 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5563 u90 90),Z1401,Z1401⟩,⟨(R u44 Z2261 44),(R Z6845 u68 68),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3375⟩,⟨⟨Z714,(R Z4922 u76 76),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5819 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z7128,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨Z960,(R Z5059 u90 90),Z960,Z960⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z7373,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4502,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5428 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2150 44),(R Z6737 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u118 Z3212 118)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4809 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,(R Z5643 u112 112),Z1425,Z1425⟩,⟨Z2348,(R (R Z6903 u82 82) u88 88),Z2348,Z2348⟩,Z3460⟩,⟨⟨(R u79 Z745 79),(R Z4963 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1655,(R Z5865 u112 112),Z1655,Z1655⟩,⟨(R u49 Z2598 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3756⟩,⟨⟨Z979,Z5126,Z979,Z979⟩,⟨Z1937,(R Z6294 u88 88),Z1937,Z1937⟩,⟨Z2912,(R Z7502 u88 88),Z2912,Z2912⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),(R (R Z5188 u112 112) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z2035 36),Z6414,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2990,Z7617,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),Z4662,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,(R Z5503 u112 112),Z1307,Z1307⟩,⟨Z2187,(R (R Z6765 u68 68) u88 88),Z2187,Z2187⟩,(R u127 Z3257 127)⟩,⟨⟨Z618,(R Z4868 u102 102),Z618,Z618⟩,⟨Z1495,(R (R Z5721 u102 102) u112 112),Z1495,Z1495⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7043 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3555⟩,⟨⟨(R u79 Z787 79),(R Z5006 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R Z6002 u68 68),Z1808,Z1808⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7244 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨Z2066,Z6518,Z2066,Z2066⟩,⟨(R u127 Z3062 127),Z7702,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4740 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1388,(R Z5526 u90 90),Z1388,Z1388⟩,⟨(R u44 Z2249 44),(R Z6817 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z683,(R Z4901 u124 124),Z683,Z683⟩,⟨Z1529,(R (R Z5792 u102 102) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2518 49),Z7095,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨Z927,(R (R Z5043 u76 76) u112 112),Z927,Z927⟩,⟨(R u36 Z1828 36),Z6062,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z7291 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1202,(R Z5303 u112 112),Z1202,Z1202⟩,⟨Z2121,Z6706,Z2121,Z2121⟩,⟨(R u127 Z3164 127),Z7827,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4770 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,(R (R Z5573 u90 90) u112 112),Z1405,Z1405⟩,⟨Z2303,(R Z6852 u68 68),Z2303,Z2303⟩,Z3399⟩,⟨⟨Z718,(R (R Z4933 u76 76) u112 112),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5833 u112 112) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z7142,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3680⟩,⟨⟨Z966,(R Z5088 u90 90),Z966,Z966⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z7412,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4522,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,Z5440,Z1291,Z1291⟩,⟨Z2154,(R Z6741 u68 68),Z2154,Z2154⟩,(R u118 Z3220 118)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4815 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5654 u102 102),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2352,(R Z6914 u82 82),Z2352,Z2352⟩,Z3488⟩,⟨⟨(R u79 Z750 79),(R (R Z4967 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5951,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3761⟩,⟨⟨Z983,(R Z5139 u102 102),Z983,Z983⟩,⟨Z2001,Z6338,Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z7511 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),(R Z5208 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2039,Z6438,Z2039,Z2039⟩,⟨(R (R Z3013 u90 90) u124 124),Z7642,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z354,Z4698,Z354,Z354⟩,⟨Z1343,Z5507,Z1343,Z1343⟩,⟨Z2229,(R Z6778 u68 68),Z2229,Z2229⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z645 79),(R Z4875 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z5730 u124 124),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7052 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3569⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5010 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z6019 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7250 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4358,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z5264 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6546,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u44 Z3091 44),Z7734,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4745 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1393,(R Z5535 u90 90),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6828 u68 68),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3320⟩,⟨⟨Z692,(R Z4906 u76 76),Z692,Z692⟩,⟨(R u86 Z1540 86),(R (R Z5803 u102 102) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2527 113),Z7100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨Z939,(R (R Z5047 u76 76) u112 112),Z939,Z939⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6078,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u63 Z2814 63),(R Z7313 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4454 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,(R Z5309 u112 112),Z1236,Z1236⟩,⟨Z2136,(R Z6724 u68 68),Z2136,Z2136⟩,Z3177⟩,⟨⟨Z471,(R Z4780 u112 112),Z471,Z471⟩,⟨Z1409,(R (R Z5583 u90 90) u112 112),Z1409,Z1409⟩,⟨Z2327,(R Z6862 u68 68),Z2327,Z2327⟩,Z3420⟩,⟨⟨Z723,(R (R Z4952 u76 76) u90 90),Z723,Z723⟩,⟨Z1628,(R Z5852 u124 124),Z1628,Z1628⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z7174 u82 82) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3697⟩,⟨⟨Z971,(R Z5102 u90 90),Z971,Z971⟩,⟨(R Z1920 u102 102),(R Z6190 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2884,Z7440,Z2884,Z2884⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4540 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,(R Z5460 u112 112),Z1295,Z1295⟩,⟨Z2169,(R (R Z6749 u68 68) u82 82),Z2169,Z2169⟩,Z3226⟩,⟨⟨(R u15 Z519 15),Z4827,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5676 u102 102) u112 112),Z1452,Z1452⟩,⟨Z2359,Z6978,Z2359,Z2359⟩,Z3495⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5959 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7216 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3765⟩,⟨⟨Z987,(R Z5160 u102 102),Z987,Z987⟩,⟨Z2010,(R Z6358 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2947 113),(R Z7528 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4154 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5170 u124 124),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2027,(R Z6378 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R Z7565 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4606 u102 102) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1300,(R (R Z5477 u102 102) u112 112),Z1300,Z1300⟩,⟨Z2180,(R (R Z6754 u68 68) u82 82),Z2180,Z2180⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z556 79),(R Z4845 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,(R Z5696 u124 124),Z1469,Z1469⟩,⟨Z2365,Z7002,Z2365,Z2365⟩,Z3519⟩,⟨⟨(R u15 Z763 15),(R (R Z4989 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5978 u68 68),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u36 Z2664 36),(R Z7224 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5219,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨Z3018,Z7649,Z3018,Z3018⟩⟩,⟨⟨Z374,(R Z4722 u124 124),Z374,Z374⟩,⟨Z1364,(R (R Z5517 u90 90) u112 112),Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R (R Z6794 u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z657 79),(R Z4890 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,(R Z5745 u124 124),Z1507,Z1507⟩,⟨(R u44 Z2466 44),Z7070,(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3579⟩,⟨⟨(R Z885 u22 22),(R (R Z5028 u76 76) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u36 Z1821 36),Z6030,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2743 113),(R Z7264 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3876⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4378 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1189,(R (R Z5281 u102 102) u112 112),Z1189,Z1189⟩,⟨Z2108,Z6574,Z2108,Z2108⟩,⟨(R u63 Z3140 63),Z7751,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4750 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1398,Z1398⟩,⟨(R u44 Z2258 44),(R Z6838 u68 68),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3351⟩,⟨⟨Z703,(R (R Z4917 u76 76) u112 112),Z703,Z703⟩,⟨Z1553,(R (R (R Z5812 u102 102) u112 112) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z7117,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨Z950,(R (R Z5053 u76 76) u112 112),Z950,Z950⟩,⟨(R u36 Z1837 36),Z6110,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2837 127),Z7332,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4006⟩⟩,⟨⟨⟨Z247,(R Z4478 u102 102),Z247,Z247⟩,⟨Z1277,(R Z5420 u90 90),Z1277,Z1277⟩,⟨Z2146,(R (R Z6734 u68 68) u88 88),Z2146,Z2146⟩,(R Z3203 u54 54)⟩,⟨⟨Z485,Z4802,Z485,Z485⟩,⟨Z1414,(R Z5628 u112 112),Z1414,Z1414⟩,⟨Z2344,(R Z6878 u68 68),Z2344,Z2344⟩,Z3454⟩,⟨⟨(R u79 Z742 79),(R Z4960 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1645,(R Z5862 u124 124),Z1645,Z1645⟩,⟨(R u113 Z2575 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3733⟩,⟨⟨Z976,(R (R Z5111 u90 90) u112 112),Z976,Z976⟩,⟨Z1931,(R Z6222 u82 82),Z1931,Z1931⟩,⟨(R u118 Z2897 118),(R Z7497 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5185 u124 124),Z1023,Z1023⟩,⟨(R u36 Z2031 36),Z6402,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2986,Z7590,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),(R Z4634 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,(R Z5486 u124 124),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R (R Z6760 u68 68) u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u44 Z581 44),Z4856,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1483,(R Z5704 u112 112),Z1483,Z1483⟩,⟨Z2384,(R Z7040 u82 82),Z2384,Z2384⟩,Z3546⟩,⟨⟨(R u15 Z767 15),(R (R Z5003 u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),(R Z5991 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2695 u124 124),(R Z7235 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5231 u90 90) u112 112),Z1129,Z1129⟩,⟨(R u36 Z2048 36),Z6494,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3056 127),Z7672,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z394,(R Z4736 u76 76),Z394,Z394⟩,⟨Z1375,(R Z5521 u90 90),Z1375,Z1375⟩,⟨(R u44 Z2246 44),(R (R Z6802 u68 68) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3273 63)⟩,⟨⟨Z676,(R Z4898 u112 112),Z676,Z676⟩,⟨Z1516,(R Z5750 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z7084 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R Z889 u22 22),(R (R Z5038 u76 76) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z1825 36),Z6050,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z7277 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R Z4410 u90 90),Z194,Z194⟩,⟨Z1199,Z5297,Z1199,Z1199⟩,⟨Z2113,Z6618,Z2113,Z2113⟩,⟨(R u127 Z3154 127),Z7779,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4766 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z5566 u90 90),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6847 u68 68),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3378⟩,⟨⟨Z715,(R (R Z4923 u76 76) u90 90),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5824 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z7130,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3665⟩,⟨⟨Z961,Z5062,Z961,Z961⟩,⟨Z1873,Z6130,Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z7380,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4506 u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1286 u90 90),(R Z5430 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2151 44),(R Z6738 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u118 Z3214 118)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4810,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5648 u112 112) u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,(R Z6907 u82 82),Z2349,Z2349⟩,Z3463⟩,⟨⟨(R u79 Z747 79),(R (R Z4964 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R Z5869 u112 112) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3758⟩,⟨⟨Z980,Z5127,Z980,Z980⟩,⟨Z1942,Z6306,Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R Z7505 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),(R Z5189 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2036 36),Z6422,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2991,Z7629,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z346 79),(R Z4678 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1308,(R (R Z5504 u112 112) u124 124),Z1308,Z1308⟩,⟨(R Z2188 u108 108),(R Z6767 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z4872 u102 102) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R Z5722 u102 102),Z1496,Z1496⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7044 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3560⟩,⟨⟨(R u79 Z792 79),(R Z5007 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R Z6006 u68 68),Z1809,Z1809⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7247 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R Z5245 u124 124),Z1154,Z1154⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6522,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3063 127),Z7715,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4742 u76 76) u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1389,(R (R Z5528 u90 90) u112 112),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6819 u68 68),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z688,Z4902,Z688,Z688⟩,⟨(R u86 Z1534 86),(R Z5793 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),Z7096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨Z934,(R Z5044 u76 76),Z934,Z934⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6066,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z7293 u88 88),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4434 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1203 u22 22),Z5306,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2128,(R (R Z6717 u68 68) u88 88),Z2128,Z2128⟩,⟨(R u127 Z3165 127),Z7829,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨Z1406,(R (R Z5577 u90 90) u112 112),Z1406,Z1406⟩,⟨Z2304,(R Z6853 u68 68),Z2304,Z2304⟩,Z3412⟩,⟨⟨Z720,(R Z4934 u76 76),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z7144,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3682⟩,⟨⟨Z967,(R Z5098 u112 112),Z967,Z967⟩,⟨Z1911,(R Z6174 u82 82),Z1911,Z1911⟩,⟨Z2855,Z7416,Z2855,Z2855⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4530,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1292,(R Z5450 u112 112),Z1292,Z1292⟩,⟨Z2156,(R Z6745 u68 68),Z2156,Z2156⟩,(R u118 Z3221 118)⟩,⟨⟨Z512,(R (R Z4822 u90 90) u112 112),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5659 u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2356,(R Z6956 u88 88),Z2356,Z2356⟩,Z3489⟩,⟨⟨(R u79 Z751 79),(R (R Z4968 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5954 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3762⟩,⟨⟨Z984,(R Z5144 u112 112),Z984,Z984⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z7521 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),Z5211,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2040,Z6446,Z2040,Z2040⟩,⟨(R (R Z3014 u90 90) u124 124),Z7643,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z356,(R Z4710 u112 112),Z356,Z356⟩,⟨Z1355,(R Z5508 u124 124),Z1355,Z1355⟩,⟨Z2230,(R Z6781 u68 68),Z2230,Z2230⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z646 79),(R Z4879 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1501,(R Z5736 u124 124),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7055,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z6025 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7253 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5265,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6554,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3124,Z7738,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4746 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5538 u90 90) u112 112),Z1394,Z1394⟩,⟨(R u44 Z2254 44),(R Z6829 u68 68),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3324⟩,⟨⟨Z694,(R Z4910 u76 76),Z694,Z694⟩,⟨(R u86 Z1541 86),(R (R Z5805 u102 102) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2529 113),Z7104,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3618⟩,⟨⟨Z940,(R (R Z5049 u76 76) u124 124),Z940,Z940⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6086,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u63 Z2815 63),(R Z7316 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1248,(R Z5310 u124 124),Z1248,Z1248⟩,⟨(R u44 Z2138 44),(R Z6728 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3196⟩,⟨⟨Z481,Z4781,Z481,Z481⟩,⟨Z1410,(R Z5594 u112 112),Z1410,Z1410⟩,⟨Z2328,(R Z6865 u68 68),Z2328,Z2328⟩,Z3432⟩,⟨⟨(R u15 Z728 15),(R Z4955 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,(R Z5857 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R Z7176 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3701⟩,⟨⟨Z972,(R Z5103 u90 90),Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z6194 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2886 118),Z7443,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4542,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1296,Z5461,Z1296,Z1296⟩,⟨Z2170,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2170,Z2170⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z531 15),(R Z4834 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R Z5683 u112 112),Z1464,Z1464⟩,⟨Z2360,Z6979,Z2360,Z2360⟩,Z3496⟩,⟨⟨(R u15 Z759 15),(R (R Z4976 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5960 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7217 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3773⟩,⟨⟨Z988,(R (R Z5161 u102 102) u112 112),Z988,Z988⟩,⟨Z2015,(R Z6359 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z7532 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4134 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5176 u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2028,(R Z6386 u88 88),Z2028,Z2028⟩,⟨Z2961,Z7581,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4610 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1301,(R Z5478 u102 102),Z1301,Z1301⟩,⟨Z2181,(R (R Z6755 u68 68) u82 82),Z2181,Z2181⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z557 79),(R Z4850 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z5698 u112 112),Z1470,Z1470⟩,⟨Z2368,(R Z7037 u82 82),Z2368,Z2368⟩,Z3524⟩,⟨⟨(R u15 Z764 15),(R Z4991 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5982 u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2669,(R Z7226 u82 82),Z2669,Z2669⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4314 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5220 u124 124),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2045,Z6478,Z2045,Z2045⟩,⟨(R u63 Z3024 63),Z7657,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z377,Z4726,Z377,Z377⟩,⟨Z1369,(R Z5518 u90 90),Z1369,Z1369⟩,⟨Z2241,(R (R Z6796 u68 68) u88 88),Z2241,Z2241⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z660 79),(R Z4892 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z5747 u112 112),Z1510,Z1510⟩,⟨Z2478,Z7071,Z2478,Z2478⟩,Z3582⟩,⟨⟨(R Z886 u22 22),(R (R Z5032 u76 76) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u36 Z1822 36),(R Z6034 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R Z7268 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R (R Z4386 u90 90) u102 102),Z158,Z158⟩,⟨Z1190,(R Z5282 u102 102),Z1190,Z1190⟩,⟨Z2109,Z6590,Z2109,Z2109⟩,⟨(R u127 Z3151 127),Z7753,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4754 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R Z5558 u90 90) u102 102),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6839 u68 68),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3352⟩,⟨⟨Z708,(R (R Z4919 u76 76) u124 124),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5813 u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z7121,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨Z951,(R (R Z5054 u76 76) u124 124),Z951,Z951⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6114 u88 88),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u127 Z2840 127),Z7349,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨Z262,Z4482,Z262,Z262⟩,⟨(R Z1282 u90 90),(R Z5424 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2147 44),(R Z6735 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u118 Z3208 118)⟩,⟨⟨Z492,(R Z4804 u102 102),Z492,Z492⟩,⟨Z1415,(R Z5634 u112 112),Z1415,Z1415⟩,⟨Z2345,(R Z6880 u68 68),Z2345,Z2345⟩,Z3456⟩,⟨⟨(R u79 Z743 79),(R Z4961 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1653 u88 88),(R Z5863 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,(R Z7191 u82 82),Z2594,Z2594⟩,Z3735⟩,⟨⟨Z977,(R Z5114 u90 90),Z977,Z977⟩,⟨Z1933,(R Z6230 u82 82),Z1933,Z1933⟩,⟨(R u118 Z2899 118),(R Z7500 u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5186,Z1037,Z1037⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨Z2988,Z7596,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z341 79),Z4638,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1305,(R Z5495 u112 112),Z1305,Z1305⟩,⟨(R Z2185 u108 108),(R (R Z6761 u68 68) u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u44 Z585 44),(R Z4857 u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1492,(R Z5707 u124 124),Z1492,Z1492⟩,⟨Z2393,(R Z7041 u82 82),Z2393,Z2393⟩,Z3547⟩,⟨⟨(R u15 Z768 15),(R Z5004 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,(R Z5994 u68 68),Z1765,Z1765⟩,⟨(R Z2696 u100 100),(R Z7237 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4334 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1130,(R Z5232 u90 90),Z1130,Z1130⟩,⟨(R u36 Z2049 36),Z6502,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3057 127),Z7690,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4737 u76 76) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1376,(R (R Z5523 u90 90) u102 102),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z6803 u68 68) u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z677,(R (R Z4899 u112 112) u124 124),Z677,Z677⟩,⟨Z1519,Z5751,Z1519,Z1519⟩,⟨(R u49 Z2514 49),(R Z7091 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3595⟩,⟨⟨Z917,(R (R Z5040 u76 76) u124 124),Z917,Z917⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6054,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u118 Z2790 118),(R Z7287 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4418 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R Z5299 u112 112),Z1200,Z1200⟩,⟨Z2115,Z6670,Z2115,Z2115⟩,⟨(R u127 Z3162 127),Z7784,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R Z5567 u90 90),Z1403,Z1403⟩,⟨Z2295,(R Z6849 u68 68),Z2295,Z2295⟩,Z3395⟩,⟨⟨Z716,(R Z4924 u76 76),Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5828 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z7134,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3666⟩,⟨⟨Z964,(R Z5071 u124 124),Z964,Z964⟩,⟨Z1894,Z6134,Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R Z7400 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4510,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1287,Z5432,Z1287,Z1287⟩,⟨(R u44 Z2152 44),(R Z6739 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u118 Z3217 118)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4811 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5649 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2350,(R Z6909 u82 82),Z2350,Z2350⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R Z4965 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R Z5870 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3759⟩,⟨⟨Z981,(R Z5129 u102 102),Z981,Z981⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z7508 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5191,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2037 36),Z6426,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2997,Z7631,Z2997,Z2997⟩⟩,⟨⟨Z349,Z4682,Z349,Z349⟩,⟨Z1311,(R Z5505 u112 112),Z1311,Z1311⟩,⟨Z2189,(R Z6772 u68 68),Z2189,Z2189⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z622 15),(R Z4873 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R (R Z5723 u102 102) u124 124),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7046 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5008 u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z6014 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z7248 u82 82),Z2700,Z2700⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5259 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6530,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u44 Z3085 44),Z7717,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4743 u76 76),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1390,(R Z5531 u90 90),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6822 u68 68),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z689,(R Z4903 u124 124),Z689,Z689⟩,⟨(R u86 Z1535 86),(R (R Z5794 u102 102) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z7097,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨Z935,(R (R Z5045 u76 76) u124 124),Z935,Z935⟩,⟨(R u36 Z1830 36),Z6070,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z7308 u88 88),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4438,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1204 u22 22),(R Z5307 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2134,(R Z6719 u68 68),Z2134,Z2134⟩,⟨(R u127 Z3166 127),Z7831,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,(R Z4775 u102 102),Z459,Z459⟩,⟨Z1407,(R (R Z5581 u90 90) u112 112),Z1407,Z1407⟩,⟨Z2318,(R Z6855 u68 68),Z2318,Z2318⟩,Z3417⟩,⟨⟨Z721,(R (R Z4935 u76 76) u124 124),Z721,Z721⟩,⟨Z1606,(R Z5837 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z7157,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3684⟩,⟨⟨Z969,(R Z5100 u124 124),Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z6178 u82 82) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z7422,Z2859,Z2859⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4534,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1293,(R Z5455 u102 102),Z1293,Z1293⟩,⟨Z2167,(R Z6747 u68 68),Z2167,Z2167⟩,Z3222⟩,⟨⟨(R u15 Z517 15),(R Z4823 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5662,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2357,Z6970,Z2357,Z2357⟩,Z3491⟩,⟨⟨(R u79 Z752 79),(R (R Z4972 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5957 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3763⟩,⟨⟨Z985,(R Z5146 u124 124),Z985,Z985⟩,⟨Z2004,(R Z6350 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2943 113),(R Z7522 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4238 u112 112),Z35,Z35⟩,⟨(R u86 Z1053 86),(R Z5213 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2041 36),Z6450,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7644,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z359,(R (R Z4714 u112 112) u124 124),Z359,Z359⟩,⟨Z1356,(R Z5509 u90 90),Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R Z6786 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z647 79),(R Z4881 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5739 u112 112),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7057,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5023 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z6026 u68 68),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7254 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4366,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R Z5266 u124 124),Z1181,Z1181⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨(R u63 Z3126 63),Z7740,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4747 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5539 u90 90),Z1395,Z1395⟩,⟨(R u44 Z2255 44),(R Z6830 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3325⟩,⟨⟨Z695,(R (R Z4912 u76 76) u102 102),Z695,Z695⟩,⟨Z1542,(R (R Z5807 u102 102) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z7106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619⟩,⟨⟨Z941,(R Z5050 u76 76),Z941,Z941⟩,⟨(R u36 Z1834 36),Z6090,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2821 63),(R Z7317 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4462 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R Z5312 u124 124),Z1259,Z1259⟩,⟨Z2141,(R (R Z6731 u68 68) u82 82),Z2141,Z2141⟩,(R Z3199 u54 54)⟩,⟨⟨Z482,(R Z4782 u124 124),Z482,Z482⟩,⟨Z1411,Z5605,Z1411,Z1411⟩,⟨Z2329,(R Z6866 u68 68),Z2329,Z2329⟩,Z3434⟩,⟨⟨(R u15 Z731 15),(R (R Z4957 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1630,(R (R Z5858 u112 112) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2570 113),(R Z7177 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3703⟩,⟨⟨Z973,(R Z5104 u90 90),Z973,Z973⟩,⟨Z1925,(R Z6198 u82 82),Z1925,Z1925⟩,⟨(R u118 Z2888 118),(R Z7489 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z4546 u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1297,(R Z5462 u124 124),Z1297,Z1297⟩,⟨Z2171,(R (R Z6751 u68 68) u82 82),Z2171,Z2171⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z550 79),Z4835,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5689 u112 112),Z1465,Z1465⟩,⟨Z2362,Z6981,Z2362,Z2362⟩,Z3498⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R (R Z5962 u68 68) u82 82),Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z7218 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3774⟩,⟨⟨Z989,(R (R Z5163 u102 102) u124 124),Z989,Z989⟩,⟨Z2016,(R Z6362 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z7549 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20270 ok20270)
