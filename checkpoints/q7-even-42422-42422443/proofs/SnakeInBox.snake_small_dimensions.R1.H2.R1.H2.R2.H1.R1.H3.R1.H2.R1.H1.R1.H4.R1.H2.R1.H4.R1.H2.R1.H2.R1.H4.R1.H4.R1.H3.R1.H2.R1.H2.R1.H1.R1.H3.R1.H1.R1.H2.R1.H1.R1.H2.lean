import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28672 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 702640712344371216) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 963883575726997582) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 7305793440084505690132) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119755) (lf 927831143100301328) (lf 11611119755) (lf 11611119755)) (node (lf 91277957943849737030778894) (lf 774704905868115996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 945837291984273428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 129753513033766) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 8855364989270316662824) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 972880879981101116) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 118760409858116) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 107214866645050) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 972880879511273532) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 9297933711458680799248) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 8117540251321749930004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 774708756574732316) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 9298023790048298139676) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034163414) (lf 129749620613156) (lf 15034163414) (lf 15034163414)) (node (lf 16980599027) (lf 101166478721066) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458889) (lf 878304193596047406) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311917) (lf 102266124582956) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 15570108496) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 1135012670153392192) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 13825114190) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 7231925392399170682888) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 8117459212916736180292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 58827831894059) (lf 864770298930003984) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610195) (lf 8855446081551400173658) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 14496235556) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 981891931620196380) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957911) (lf 6715389554328785485864) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 12617244732) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 103366038880306) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 1335380) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 8265069181109560524844) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 122609640030288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 134156257230956) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 119859854393428) (lf 10805813393) (lf 10805813393)) (node (lf 7047159817) (lf 123159932829786) (lf 7047159817) (lf 7047159817)) (node (lf 13429788193594314408036) (lf 7748524298456525225992) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 945864778902536262) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9731907717) (lf 3539327) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 945860934235734024) (lf 64327672045589) (lf 64327672045589)) (node (lf 16913441010) (lf 118753162035236) (lf 16913441010) (lf 16913441010))) (node (node (lf 1220629) (lf 864783498371137576) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331240) (lf 117659019165736) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14832853149) (lf 15570821224) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 127555697705016) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164998020239958036) (lf 927841589735833654) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 1062977062656868447) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8117450199120411656248) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 1080983768276009050) (lf 1466531) (lf 1466531)) (node (lf 1810635) (lf 864793391090106426) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 103364025614356) (lf 16980484325) (lf 16980484325)) (node (lf 3277139) (lf 1044956066809086032) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 92368640737296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 113257751412814) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286289) (lf 963859940119330832) (lf 1286289) (lf 1286289)) (node (lf 131403384938639) (lf 10469670940) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1062954525352886292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 7453331373773036159014) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10134659209) (lf 107213927120940) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 1134999473396285480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 909834889686761540) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 134153572876356) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 765686708812726280) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 7969939299124273365052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 105562780467216) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 119854821228628) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 846767993437601828) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 9298086840443081441308) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 882810541734133802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 11409162282) (lf 16846315739) (lf 16846315739))) (node (node (lf 828750302433935496) (lf 981891932828155950) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115557187757) (lf 119858310889516) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 1004421477447696454) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 120960372670546) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 963883583041880142) (lf 1564823) (lf 1564823)) (node (lf 7047159879) (lf 13825409102) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 945863679390908484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 8265069165716397735952) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995624981) (lf 1135030259722158176) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 16375513124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 1080971123422527516) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 774711500521963560) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 13289119814) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 118759201898546) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 14631067738) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 94566053740588) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 972892974609006674) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 8560172053591711318066) (lf 3375377) (lf 3375377))) (node (node (lf 1581217) (lf 131954482479188) (lf 1581217) (lf 1581217)) (node (lf 12175328519692063694914) (lf 131956428636256) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 972852292208951304) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457353) (lf 7969939304621831503942) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033517067) (lf 119857706909763) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723173) (lf 9298239956233342550032) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 1044909887320743944) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 93469628776486) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 107213658685480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526441) (lf 11275272232) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 16376127604) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 108864268189756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684861595) (lf 963877534855512118) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151800) (lf 123156980039726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9003002001051137835064) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 1080987066810892384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941701) (lf 9298167921729048674362) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 8117540285406610391122) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 8855193839290336739344) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 9298122896727891165262) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 9002902902068126203924) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1417349) (lf 1008895936393117712) (lf 1417349) (lf 1417349)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288983) (lf 1564708) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445145505848) (lf 8707745999584586399782) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563860617) (lf 1008900885470511148) (lf 14563860617) (lf 14563860617)) (node (lf 1548349) (lf 8855446054063609479208) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 945863680263340100) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023663) (lf 129755660517446) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 1080971125435793466) (lf 778255) (lf 778255)) (node (lf 1035945575865442498) (lf 113262583201856) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 108860778528776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506479) (lf 8560280145480326545468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 119856431841296) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 1135030259721961556) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 93463857414180) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1134992876326518812) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 990896932791222314) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 127554758180906) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320429704) (lf 12215148598) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 139100906021037) (lf 138550008840236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 122609103142986) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 127557845188696) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 1008919579315667022) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 15033172052) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 8560136001704948105224) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 7969939303522319876164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 981863889644453904) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 74773166325768) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867093) (lf 103359462211620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 774711502937882664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1826896) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 103366441533496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 16107462768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 9298122878036193493036) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1062964973599031378) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 846777890384609336) (lf 3178773) (lf 3178773))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 9932406804) (lf 16980484331) (lf 16980484331)) (node (lf 3342667) (lf 9003056051943247773766) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 878297594512916496) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 756690504942682140) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748167) (lf 12819005460) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 101166210285606) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 1080971124227833896) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 7084387486198430908456) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 945860937054306354) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 118759872987196) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 1008913531129298998) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 837765193840148526) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 747672307484622856) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8117450201319434911804) (lf 3260709) (lf 3260709))) (node (node (lf 56628540153895) (lf 1135030264486920288) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523139655) (lf 8265069192104676802624) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 134150351650836) (lf 7584210991) (lf 7584210991)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 7600833256674315042832) (lf 31338833174537) (lf 31338833174537)) (node (lf 7584096337) (lf 1008919574282502222) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323209296) (lf 1098959680724140052) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 9297996768450533867548) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769429) (lf 115455096930340) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615723) (lf 972868784883367974) (lf 8389615723) (lf 8389615723))) (node (node (lf 14563942549) (lf 1135001675037114412) (lf 14563942549) (lf 14563942549)) (node (lf 33539064438813) (lf 1134999473396580392) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564909216) (lf 1044942872669577284) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445859000902036996286) (lf 134153975529546) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 927847087293972544) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 123158187999296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 120955406614536) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227955) (lf 9003074060844199149628) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 981902374564741206) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 13153894436) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728584) (lf 107212853379100) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633258007) (lf 1008892086491807772) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 1098983323848310826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 8707709972986590625834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 12886237248) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 837764094328520748) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 129757136912476) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 7046995977) (lf 123159664394326) (lf 7046995977) (lf 7046995977)) (node (lf 1941613) (lf 7969876220142187741192) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 8560262135479863541828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 1134986279256752144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 891787499385962504) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 1098981670956531748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 819747502097350696) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 102265856147496) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305051) (lf 14496292952) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 12348686392) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478020867438799962132) (lf 16912769148) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 990910671653404760) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 8707709980683172020280) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 1135024764781297750) (lf 352291) (lf 352291)) (node (lf 14832722117) (lf 8265069186607118663734) (lf 14832722117) (lf 14832722117)) (node (lf 132507057823917) (lf 9002758786880050085908) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490127) (lf 990910671452045392) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624369291) (lf 878301992559493136) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 9297915703657241051164) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 882810540257738772) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 115459861659686) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237127) (lf 1135014319756378152) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 864783495485456424) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 1062954527366152242) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 134153036005436) (lf 974959) (lf 974959))) (node (node (lf 14832345237) (lf 864793393975787578) (lf 14832345237) (lf 14832345237)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 74772159692808) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 9002902924058358759484) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 1135039060579942512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 1135012667535818816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 8117396136133673811988) (lf 16175194343) (lf 16175194343)) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998051014) (lf 981897974504915022) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 882786896194338836) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286283) (lf 927848735286345744) (lf 1286283) (lf 1286283)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 1004418175557320724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 134151559610406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1008898681950863400) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 990895278490615868) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105583) (lf 120959433146436) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 963872585778118714) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 105565599039546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274537) (lf 9002758780282980319240) (lf 7047274537) (lf 7047274537)) (node (lf 3309867) (lf 990895278289190972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 95667175669776) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1008923970718318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 9003001981259928535060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 927827290783072284) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 103365502009386) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942537) (lf 927848737299611694) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311901) (lf 105564659515436) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 122608834707526) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 15838576720) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 113260637093966) (lf 1564827) (lf 1564827)) (node (lf 5973352519) (lf 117661569302606) (lf 5973352519) (lf 5973352519)) (node (lf 7315742795) (lf 801715505831755784) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 8265006115321614434320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369429) (lf 9298167939321234718810) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 14764703780) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 6862963506918730334248) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 13154902084) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 107764085456946) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1597524) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 8855364991469339918380) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 127556167467088) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8117414167024857743410) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 123156241842260) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098593296392) (lf 131956025983066) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13429734148749317144620) (lf 7969885227341442498568) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260741) (lf 972886377069412422) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11342520453) (lf 1335363) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898341) (lf 1008885489422041104) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 945830694914506760) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654372) (lf 120952453726244) (lf 16443654372) (lf 16443654372))) (node (node (lf 1243008891726479364) (lf 878307491728326696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766813) (lf 15571083368) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 129754720993336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361557) (lf 927848737836482614) (lf 10537361557) (lf 10537361557)) (node (lf 106115557171361) (lf 105564793733166) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 1099005860212703295) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9002893914660080746552) (lf 3359007) (lf 3359007))) (node (node (lf 10773348923201055662114) (lf 1080983770423492698) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1941707) (lf 9298023806540972556346) (lf 1941707) (lf 1941707)) (node (lf 139104127590573) (lf 107762072190996) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342675) (lf 1062970465587003472) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 7600815242275805528080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 1135020364117213262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9002893894868871446548) (lf 1974385) (lf 1974385))) (node (node (lf 1417361) (lf 963877532305375248) (lf 1417361) (lf 1417361)) (node (lf 855780147877691534) (lf 117658213859356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 1098983322371915796) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 8117414160427787976742) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416376981) (lf 963864889196724268) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 8265105207707556298792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 909834883244310596) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 13288210502) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1008908582051905594) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 123157785346106) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 101164197019656) (lf 7584161833) (lf 7584161833)) (node (lf 3359023) (lf 8117540273311982485564) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 113259361976336) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 1135026961187029076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663525096) (lf 1044926379994693668) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 981870486714220572) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 882798991828877354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 115460130095146) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490509791368) (lf 1008913530592428078) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557187741) (lf 123156845821996) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 990900776048754758) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 129756465823826) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 981897979403911246) (lf 1564815) (lf 1564815)) (node (lf 5973270537) (lf 138552290541646) (lf 5973270537) (lf 5973270537)) (node (lf 16846266603) (lf 7305757404690416893960) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 972885277557784644) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 8855364976076177129488) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158341) (lf 115461539487826) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 846777889042399268) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 89620667629596) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 7895981175048344272936) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 655423) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 120958225186866) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 14631329882) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1135001672419541036) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1004421478253002834) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 1044932977064804402) (lf 3457297) (lf 3457297))) (node (node (lf 1843361) (lf 13087211604) (lf 1843361) (lf 1843361)) (node (lf 12175328513094792527882) (lf 15033368672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 1044909887320621064) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 9002956972751445442630) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1171595) (lf 734172510832263184) (lf 1171595) (lf 1171595)) (node (lf 1351139265865949226) (lf 6346436651858344083484) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48934106587207) (lf 1062924286098661384) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 6936741474914936373286) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243039678521843716) (lf 981877088682983464) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105565532897448) (lf 138549740404776) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 16375513183) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 111063291478076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832345243) (lf 981884785264377910) (lf 14832345243) (lf 14832345243)) (node (lf 9445602264933595545760) (lf 11677925422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 7748299118475156291592) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 7305793462074738245692) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 1941725) (lf 1135009369001230394) (lf 1941725) (lf 1941725)) (node (lf 7584211051) (lf 120956211920916) (lf 7584211051) (lf 7584211051)) (node (lf 3473751) (lf 9002984000946279481426) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 756683910288834576) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192783) (lf 8265123242996786741326) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242088) (lf 945837291111841812) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1417373) (lf 1008913528579162128) (lf 1417373) (lf 1417373)) (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 103360468844580) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 9002893904764476096550) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139159) (lf 1080958479508570156) (lf 14564139159) (lf 14564139159)) (node (lf 35738222026797) (lf 1008898683561574440) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714764448) (lf 1004418178778546244) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023615) (lf 134153707094086) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 102265521111098) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 12885590080) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 9127460872) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522863) (lf 9003002003250161090620) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122437) (lf 3309941) (lf 1122437) (lf 1122437)) (node (lf 127555698237606) (lf 123154966773776) (lf 127555698237606) (lf 127555698237606)) (node (lf 1089990970954113218) (lf 131949449314388) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 11945787428) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 927831143905607708) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 8265123215508996046876) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 990885382885965866) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 129753781469226) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320413320) (lf 13087719478) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139100906021021) (lf 7084369473998944649260) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 945866978798223434) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 129756868477016) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 1080977171206242382) (lf 2214830097) (lf 2214830097)) (node (lf 5436383241) (lf 16107044948) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 7305793433487435923464) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 8117513256112264724548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 1008885487811330064) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672078421) (lf 12818907144) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250681444) (lf 972880879511109668) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9297933724652820332584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 14094426194) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 107764488110136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 8265123224305089069100) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1062964968028889170) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7969840217733447778360) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1080981569252753494) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 16912449656) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 91269397528596) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 1098989367538090058) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 15906349229) (lf 8043537106642709839900) (lf 15906349229) (lf 15906349229)) (node (lf 135804250415315) (lf 14966489108) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 103365233573926) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 92369916461096) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 837761895305265192) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 972882534818578482) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 120958896275516) (lf 1056863) (lf 1056863))) (node (node (lf 12684894365) (lf 1080963977066709046) (lf 12684894365) (lf 12684894365)) (node (lf 565315) (lf 102266795671606) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 9127100424) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 8560172059089269456956) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 131952335061104) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806795) (lf 1008911876090396736) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927727) (lf 7231952420594004721684) (lf 7449927727) (lf 7449927727)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 774698306382430224) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223377) (lf 9298167932724164952142) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132188991568) (lf 7969939277134040809492) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301739535) (lf 1135014318145765392) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 864776895999770652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 118753631862820) (lf 8120901717) (lf 8120901717)) (node (lf 8389615707) (lf 9002956955159259398182) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416360585) (lf 11678277678) (lf 12416360585) (lf 12416360585)) (node (lf 68723570860077) (lf 95669054717996) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 1062957277017636932) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 14093533264) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1564833) (lf 1564833)) (node (lf 5436399685) (lf 131954281152576) (lf 5436399685) (lf 5436399685)) (node (lf 128108541542568) (lf 127552476479496) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326259) (lf 891820483728162884) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 7084387473004291375120) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 9298140915524447191126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 13288128548) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023081257508872) (lf 963859940924637212) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 93696104730989123407855638) (lf 9298167905236374257692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 12819251250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 9002857878166480322602) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 13087801408) (lf 3959644179) (lf 3959644179)) (node (lf 139100905906333) (lf 864785692092792876) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 1062960575552520266) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 134155183489116) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830161) (lf 117658683621460) (lf 6509830161) (lf 6509830161)) (node (lf 7047159889) (lf 131955757547606) (lf 7047159889) (lf 7047159889)) (node (lf 68727060930667) (lf 8560172030501967134728) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 9002983993249698086980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751602697) (lf 3441023) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 8265105194513416765456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 1004411577682149384) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250566740) (lf 107757508788260) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 878301994170105896) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 105564391079976) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 14967046232) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 115461069619256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 1080958476622889004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 1044953867785855064) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 9002857885863061717048) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 15906463941) (lf 100063611879478) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 93468420816916) (lf 16980517101) (lf 16980517101)) (node (lf 3539279) (lf 1044953867785797712) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13624500363) (lf 837759150552727568) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 94568469331996) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 882786897200971796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 118758396592166) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499287) (lf 11544059948) (lf 1499287) (lf 1499287)) (node (lf 138001394393267) (lf 9298023796645367906344) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 1098983324385181746) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 108864805060676) (lf 974943) (lf 974943))) (node (node (lf 121508719730837) (lf 927843788759089210) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1044909887320260616) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 8117477222917199183932) (lf 3375401) (lf 3375401))) (node (node (lf 100617059377319) (lf 85771570872336) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 1008911877701107776) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 9002839851673342902292) (lf 16175194319) (lf 16175194319)) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 100617059360903) (lf 9297861653864642740240) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 1008919572671791182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279621) (lf 89619862028304) (lf 10537279621) (lf 10537279621)) (node (lf 131403384971431) (lf 102265050841116) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 972858889748545556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 8560118003799113007142) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1080956277062533160) (lf 138001260109995) (lf 138001260109995)) (node (lf 106389051217826615441096736) (lf 1044938474623066172) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105567) (lf 127556503011396) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 113262180548666) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642341) (lf 93467615510536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 1044938474622943292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 100065222246416) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 1008926169741606996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 11140382756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 10940022812) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 8043708243428550230044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978123) (lf 12819185706) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 107763548586026) (lf 16980599003) (lf 16980599003))) (node (node (lf 14564139169) (lf 107214061338670) (lf 14564139169) (lf 14564139169)) (node (lf 68723570745373) (lf 113261241024556) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 16375513168) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 113262784577614) (lf 1826971) (lf 1826971)) (node (lf 7047094343) (lf 123159127523406) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 8560090965708674318344) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 9002902928456405270596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 9298023783451228373008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995625029) (lf 1080987063925211232) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 15570108452) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 7084324435803647606824) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 13154115652) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 11946033202) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 14362632278) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429847708) (lf 1008900880974118956) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315726437) (lf 134148203872319) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 882803388868755506) (lf 3293443) (lf 3293443))) (node (node (lf 15100813469) (lf 123158389325908) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 14630715482) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 8560181037701221892104) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293509) (lf 1044943972181082182) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342585993) (lf 107214866432035) (lf 11342585993) (lf 11342585993)) (node (lf 59926403964965) (lf 9298167898639304491024) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 972852292678778888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138554908754148) (lf 127550328799268) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1243039678521843730) (lf 927848736896958504) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12953526455) (lf 123156577386536) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 15839256684) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 134152767569976) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 100066497560630) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 11677630510) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1099008064269221996) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1098979471933440056) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 1135026963804553306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906611397) (lf 8043708259921224646714) (lf 15906611397) (lf 15906611397)) (node (lf 16980484269) (lf 9932767252) (lf 16980484269) (lf 16980484269)) (node (lf 3424597) (lf 1098999263142838352) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 756683907872915472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 8265105228598277226574) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 891794095449096212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611119749) (lf 981874338628845584) (lf 11611119749) (lf 11611119749)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348821) (lf 1099000914557960212) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 8707709970787567370278) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563860629) (lf 981879287706239020) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 963862687287787560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345474265) (lf 122608700489796) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056415) (lf 118760544075846) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 1008913531397734458) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 12483231802) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 103363220307976) (lf 8121032745) (lf 8121032745)) (node (lf 3408175) (lf 8560262131081817030716) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 9664364560) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 1080987063388209236) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1062940778772611108) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1008892084881096732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 909832139498405930) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 118758665027626) (lf 16846250203) (lf 16846250203))) (node (node (lf 972878685320429716) (lf 1080971124630487086) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 139101174472891) (lf 131952938975276) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 134154512400466) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 981897981551394894) (lf 1826959) (lf 1826959)) (node (lf 7047012361) (lf 14362001492) (lf 7047012361) (lf 7047012361)) (node (lf 15906726091) (lf 846751502105542664) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 1044942872669454404) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 927820696129224720) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734814781461) (lf 118760074371160) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 990893079265738788) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8264916056523206393896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 1564752) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 127555295051826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 15033720928) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8265105209906579554348) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 990907373118521426) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 9003001997752602951730) (lf 3490065) (lf 3490065))) (node (node (lf 12953329809) (lf 138551552344148) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 138553498501216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 9002956938666584981512) (lf 16175177963) (lf 16175177963)) (node (lf 3260747) (lf 8560262136579375169606) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1269899) (lf 756694357259911184) (lf 1269899) (lf 1269899)) (node (lf 12684992683) (lf 6715371533333206204444) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215151126) (lf 81370236092436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 8707628905994274553894) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1008898686447255592) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 819747496795750440) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 860288695843356722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 12617121852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10805813397) (lf 981891933365026870) (lf 10805813397) (lf 10805813397)) (node (lf 1153027620231151776) (lf 138550143057966) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 8117233999950018412552) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 882808886426894396) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 123158389522528) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 927847081992372288) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211047) (lf 127553281785876) (lf 7584211047) (lf 7584211047)) (node (lf 3490135) (lf 9003002015344788996178) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 94567664025616) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 9298140911126400680014) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 990873288056635412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774704907479498884) (lf 1080953530431176720) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 107758515421220) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 7969885243834116915238) (lf 2056315) (lf 2056315))) (node (node (lf 10805747849) (lf 94568939716652) (lf 10805747849) (lf 10805747849)) (node (lf 35738222026781) (lf 9298167911833444024360) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 972885278027612228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958111) (lf 13556645962) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 1135009371618508858) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 117660629778496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 115457848393736) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 8707908141265799938108) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 131951059927056) (lf 127554691580040) (lf 127554691580040)) (node (lf 981902380672499858) (lf 138546787582036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 12348489764) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 927848736091652124) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1044928579018416170) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 134151828045866) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 12483584058) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 819749695819005996) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990891) (lf 972888576562495562) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 134154915053656) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 1080977173353726030) (lf 4362346525) (lf 4362346525)) (node (lf 7047159877) (lf 983124) (lf 7047159877) (lf 7047159877)) (node (lf 15772246187) (lf 882780299124572168) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 1080943082922999824) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 860285394489851912) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936103172250681428) (lf 990895278289027108) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 95668786282536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 14966997074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 108863999754296) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537319477269) (lf 1335416) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 8855446056262632734764) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1098993765584617535) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 8117414170323392626744) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 1080981571400237142) (lf 303139) (lf 303139)) (node (lf 15772377291) (lf 837769591886659638) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 7231871355800711905300) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440975) (lf 990907372917112912) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 129754989961386) (lf 8264898035527627112476) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441748119) (lf 860285395295158292) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 107763280150566) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 107213658980392) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 864783493069537320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 990896933328093234) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 127555966140476) (lf 1007727) (lf 1007727))) (node (node (lf 14832378013) (lf 1080971125167358006) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 828737101985251336) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 891816085681651772) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 131954482544752) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 1080969471202066496) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 828743700665794580) (lf 7449731119) (lf 7449731119)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 8264916043329066860560) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 1080977168320561230) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 8117513229723985657876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 8265006121918684200988) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 120952655151140) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 9002983976757023670310) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563844233) (lf 13087653934) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860061) (lf 783720898799976492) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1062957271447494724) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 14496235600) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 1008911880586788928) (lf 1826977) (lf 1826977)) (node (lf 5973270597) (lf 12885884992) (lf 5973270597) (lf 5973270597)) (node (lf 131957033582760) (lf 129751499767816) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359031) (lf 7748524331441874059332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270539) (lf 9297996761853464100880) (lf 32438613270539) (lf 32438613270539)) (node (lf 51133264076883) (lf 8855446079352376918102) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662515) (lf 655396) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 963877533110681628) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 1134992876326813724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 12819300408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 9003001993354556440618) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 13825761358) (lf 6107389979) (lf 6107389979)) (node (lf 864795044787617948) (lf 8265006130714777223212) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990819) (lf 1098989372571549770) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 129757942218856) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6510092321) (lf 117660831105108) (lf 6510092321) (lf 6510092321)) (node (lf 5973352457) (lf 14362280022) (lf 5973352457) (lf 5973352457)) (node (lf 68727060930661) (lf 9002893888271801679880) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 9003002007648207601732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 8265123208911926280208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 909801897895477256) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754148) (lf 1044942872669356068) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161436819) (lf 837761900606865448) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 113260972589096) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 14765514844) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 118759604551736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164998020239958042) (lf 837769597188259894) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788228421268288241696) (lf 1135001672419835948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 1062968266563772504) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 882806687403638840) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 1008926174237950042) (lf 1368227) (lf 1368227)) (node (lf 1663173) (lf 864793388674187322) (lf 1663173) (lf 1663173)) (node (lf 139104396091565) (lf 97866467393556) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162451) (lf 1062968266563715152) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10537279627) (lf 878304191582781456) (lf 10537279627) (lf 10537279627)) (node (lf 11142328850567594852366) (lf 774704903452196892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 1004410478975811604) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 120957419880486) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1761431) (lf 13087637548) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 927833887852838952) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 882806688410271800) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 13153992772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832607389) (lf 927848738104918074) (lf 14832607389) (lf 14832607389)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 9002920938456868274236) (lf 3424553) (lf 3424553))) (node (node (lf 96218610196615) (lf 6862891436130552741904) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 9298167925027583557696) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 846758099175309332) (lf 16175194287) (lf 16175194287)) (lf 3293533))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 6346436645261274316816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 1080977167783460942) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 7969876226739257507860) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187973) (lf 107212048072720) (lf 1187973) (lf 1187973)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061472918) (lf 1044916484390510612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 7231970444888118886438) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 927836092177694764) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 92367030485032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 891820484734795844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 129755526299716) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 981886984287633466) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 12482936890) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121098345) (lf 6936741458422261956616) (lf 8121098345) (lf 8121098345)) (node (lf 3375405) (lf 1098981670956695612) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 102264245534736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438002440724053245970) (lf 1080983764853276756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 828753594659684388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8265069172313467502620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398212635) (lf 860285396771553322) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 108863060230186) (lf 16980598971) (lf 16980598971))) (node (node (lf 14564139145) (lf 963877534318641198) (lf 14564139145) (lf 14564139145)) (node (lf 11658900734477227884572) (lf 11543412780) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990885) (lf 972886377539240006) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 118761349382226) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 963883580894396494) (lf 1237135) (lf 1237135)) (node (lf 5436399625) (lf 131955220676686) (lf 5436399625) (lf 5436399625)) (node (lf 7181262891) (lf 8560117987306438590472) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 9002920942854914785348) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 927820693713305616) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045651) (lf 9298240000213807661152) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 15838576676) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 7600833269868454576168) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 14966882372) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 115460666966066) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 14362894422) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898615964) (lf 1080958476085788716) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852597349) (lf 134155384815696) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7748515314347014651954) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 131952334995540) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 138553095848026) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590572) (lf 9002902895471056437256) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 1098987168514834502) (lf 3342661) (lf 3342661)))) (node (node (node (lf 756683911430455428) (lf 117658683621443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723179) (lf 1080943083460100112) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762974726248130400632852) (lf 990866691188293640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16913440996) (lf 1099005860212703268) (lf 16913440996) (lf 16913440996))) (node (node (lf 1243039678052057092) (lf 92369916166184) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639145) (lf 131952670539816) (lf 12416639145) (lf 12416639145)) (node (lf 15101304989) (lf 15838576735) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 107764756545596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 107214598209590) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 117659421818926) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 81372987424776) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 9002956965054864048184) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 1135026965952036954) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810629) (lf 8265069188806141919290) (lf 1810629) (lf 1810629)) (node (lf 9298240007368016167084) (lf 115458653700116) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408215) (lf 1099005860212703312) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 963883578008715342) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 7748524305053594992660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286277) (lf 981891930814890000) (lf 1286277) (lf 1286277)) (node (lf 1071961176664260750) (lf 10469965852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401685) (lf 93464864047140) (lf 5973401685) (lf 5973401685)) (node (lf 113643491687329514818043960) (lf 7748515307749944885286) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416376969) (lf 981891932693938220) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 8265123222106065813544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 945863686705791044) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056383) (lf 127556637229126) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 1080966176089964602) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 138550948364346) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 107761266884616) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 9002983988851651575868) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 117657408552976) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 123153356161108) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 11408850980) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 85769960718364) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 945860936517435434) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 120957688315946) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878684649324680) (lf 1135014320159031342) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103916399599773) (lf 11543707692) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 120960775323736) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 1008919577168183374) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973352517) (lf 14630469716) (lf 5973352517) (lf 5973352517)) (node (lf 15906726059) (lf 7969840191345168711688) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1098986069003206724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 9298086833846011674640) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 666607518017028104) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867109) (lf 1044936275599491108) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8855211866882985787432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 778320) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 129754318340146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 15033983072) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 963864886311043116) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1044950569250971730) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 7453331383668640809016) (lf 3522833) (lf 3522833))) (node (node (lf 15100813457) (lf 981902379597906006) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 16107110512) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 8560262102494514708488) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293515) (lf 9002983994349209714758) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 774708755769425936) (lf 1400971) (lf 1400971)) (node (lf 130304812884139) (lf 7084306414808068325404) (lf 130304812884139) (lf 130304812884139)) (node (lf 103367511432038939215052822) (lf 860280997248581652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 97867675353126) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 1080956280485314600) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 115461338054716) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638229) (lf 1008906383028650038) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 819750795330633774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 9002677715489687502856) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 7969876248729490063420) (lf 3227941) (lf 3227941))) (node (node (lf 30239321546759) (lf 1135030262339436640) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695823) (lf 8043708263219759530048) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 129752305074196) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 9003002018643323879512) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 7084324422609508073488) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 1044916484390387732) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171471) (lf 1080971122617221136) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 837755300651417628) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288981) (lf 108858027065380) (lf 6510288981) (lf 6510288981)) (node (lf 8389615731) (lf 8707773021182350671910) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416458901) (lf 107213927415852) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311931) (lf 1080956277599633448) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 990899676537126980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 118760812511306) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 119859653066816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 118756383326216) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195187) (lf 9003056046445689634876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 127555698237576) (lf 9664659472) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089988771729391762) (lf 8265123247394833252438) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 12616957988) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023081257508878) (lf 89620667334684) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 65424633258023) (lf 8855446047466539712540) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1062954526829281322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 8117414162626811232298) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472877) (lf 819749698234925100) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 127558113624156) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 1135020366734786638) (lf 6509830173) (lf 6509830173)) (node (lf 5973254153) (lf 16912449620) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 7748515291257270468616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 8117540277710028996676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 79172890951696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610181) (lf 882780300131205128) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272316500) (lf 1044938474622779428) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 100066832859176) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 14497079384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 111063023042616) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 1597560) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1008900882584829996) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1098993770618060882) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8560136028093227171896) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 117660831383638) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 864791189650931766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 7748380189865518874644) (lf 16175177957) (lf 16175177957)) (node (lf 3457359) (lf 1098993765584617552) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476885643) (lf 819744752043212816) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 756690507358601244) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 846758100181942292) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 11140726822) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237139) (lf 1134999476013858856) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 8265006128515753967656) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1044940128856637490) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 129754989428796) (lf 1007711) (lf 1007711))) (node (node (lf 12684861589) (lf 1135007172595253302) (lf 12684861589) (lf 12684861589)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 882780298319003656) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7969885255928744820796) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 1135039058432458864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 105561170018368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 7748461254658811691028) (lf 16175194347) (lf 16175194347)) (lf 3539291)))) (node (node (node (node (lf 1597579) (lf 3342701) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 8855211853688846254096) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192721) (lf 9298239990318203011150) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 9002956945263654748180) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 864776898415689756) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 127550328922148) (lf 15101272279) (lf 15101272279)) (node (lf 8255135803) (lf 8707854085975643488294) (lf 8255135803) (lf 8255135803))) (node (node (lf 14564139157) (lf 878301994572759086) (lf 14564139157) (lf 14564139157)) (node (lf 35738221912093) (lf 100067101294636) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 1098986074036666436) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 14764703824) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1269911) (lf 1269911)) (node (lf 7047012421) (lf 138551351017536) (lf 7047012421) (lf 7047012421)) (node (lf 131957033566376) (lf 134149546344456) (lf 131957033566376) (lf 131957033566376)) (node (lf 3178809) (lf 7969885260326791331908) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 7600923328666862616592) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369477) (lf 9298167937122211463254) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 14093533220) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 981874339434151964) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 94569274638376) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 12819333180) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 101167015591986) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 13826023502) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730668) (lf 864785694508711980) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1597603) (lf 115461539381328) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 134155988795496) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 119857706909780) (lf 1319069) (lf 1319069)) (node (lf 7047094281) (lf 138552827412566) (lf 7047094281) (lf 7047094281)) (node (lf 68727060930605) (lf 891787498379329544) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 122604673957896) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 1098986069003108388) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 11274977320) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 14967079004) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 120958627840056) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020038606868) (lf 864791194952532022) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601568) (lf 100067235512366) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 1044956066809110620) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7748515317645549535288) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 1008926176385433690) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 8265006138411358617658) (lf 15906611403) (lf 15906611403)) (node (lf 16175177901) (lf 101165002326036) (lf 16175177901) (lf 16175177901)) (node (lf 3227987) (lf 1098997064119550032) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1187979) (lf 864780748316999696) (lf 1187979) (lf 1187979)) (node (lf 11142328850567594819598) (lf 8264916049926136627228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164759) (lf 891794096455729172) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 127554489745446) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8265069178910537269288) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 882808887433527356) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 115461874925636) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 102265520816186) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 12214796342) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 945859281344397372) (lf 3162411) (lf 3162411))) (node (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 1135012667536113728) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 7969840197942238478356) (lf 16040943823) (lf 16040943823)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p28672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x822107c1dd041d09760ef825c854b078415242a983c20aa221dc37f087510d61bf8434840f0774103439786f60e5a244c4fd0911121e27e8486890b13f424242cd86aa0b32168c35505a1199e1a98666855b078415642a783c20a9a155c1e10555097e0ef825e87330dec1cc439586f60e521c8c37b07210e4e1bd839288730dfc21c448189fa1202241c4fd09050da61a8836886d70d441b5436786a20d9a28ac4f90a29435e2fd9002897b13ec25e44b989f612e225bc4fb096d12ee27d84ba8a2713e4289451189f2144228bc4f90a2d43361bf90cca163077c858453f8a7e435a848c1c3212140be27e902ea0b7078482d503786aa40da2e2c1dd0b8944662ad865ea22f0304026820aa22b116c724428f840e08342ba828e8eab1ffc3aa80e6a22714bc32f477d907a1df23f6c80b0fd9444602681aea037406c14c4dd99bb2195a887c5fd0c4544360e380c09bb31f144194dd59baa37623bdd0850ef5442e0e4836ca21342844195107809a440410551058b9617542a051038e320a240d751018156029c01250ff8a6200641054e8f89e21cbc2834dd79bae110422d84571c09386e18a90fe9baf375c227844b1c0d375e70d84631f6110de1bf84369bab37546eb84631d1d3756227844b1ba943fe26790daa1fb39e42258e74a1f70d5c0519024a1f3113c7d950f7829a027c0d750f58e4e13d487884230fde1fc442b884b10021f9c84c818308d943ce2ac859a8ec31ef43b050db837a436a878c13d0d3e108c25450ef8d4e0c22285c4f10a150e1e01b8386a1db13f427c84a0a1d715c42cd50e98bf217dc2a050e786aa03ec16650e5827e0092871c805107720f441d50e18ae2165a86fce231f7a11347f64e9b8e021c2437144378c8e10da749c7310bba1b926eccdd91d36113474950dd9e1237c42268f2c886f037421b50db89e21cbc283906706bd43661be85b50a81435e298801904190c2e1a9830a8f0b1ebc3c250d5a18e434e0df819f02fd43460698438a19f012410650cd89f613f421950cb8af215d438c50c9848e0c2214cc1db0531431e0df8128a18b0dfc0698436a1871a9c185505f8e62417a860c73506d542fe1bf8436a17b071c09850bb81f60b4a85cc37b0ade0e5285bcf131e320fc47924fa79f4a3e9c1f88fae902f07742b882088f17205c3c550b5813209fa186c353061942ce1a986a7061942c62da807b04b90a461ab8290a15f0d440e18366a15b0a34855c6050c0215027dcd0ab1f720eb47cf50ab87720e847e6436f8e760dba854c0fd09090f2e1ba85a70796429e0ec80690489153e2a783828f8b1ffc3e250a5832a067c09850a3818e00b42279031205740ac07350a18ffe1d5284fc6df0cc11d5e3d78756a13b071438686ff09ce145a84dc52d0a5e1aca802c57b2009426624c8506880f13e40528406a12f0d4439d81d106d51fae27a87d30fae215c41487490fd602dc0c1846ea12b1cec0e8836ca12717c41a7809904f9424619c908f8e6a0db2846c5f10b7e185a845c72306b94226278872b083e1422843c1cd06d9414e2a6802920a51f862a687e08f2b1dfc3b547518c66116c06280e7053214643a841338e7604ca121c069048514664218794826713e40e88518825f04bc0cb813285770d3415d506586924192150c02501fe0a84168508590ae1e2a841c8030eb7212c3ad5081839241fe07e8130a0fb1a8c3508540a0f7028c06050799c7a39dc10a8d9284170774105500583ba401283bc35106dd41d62ad8596a0e7062c05b50718d4a138c374506f827212aa836c5f10c3141ae2f881ed04fd406627f80af203141a627881bd20ca1424833c7b91013202c4045065837a0d82831c039019a0092830c3530d5e417e2fb8718a0bb07441b7505b8c8e037415450598c6e198a82bc54b03cd41562fe8626a0a70754828c26903d1413e3538718a09b1cc4371504b90361dba824c6b908c21962823c60f208b168c2e15043837e04b2820c09502c605b40d7503f85fa06ba81ec7c1103720dc40d503b82e602fc04a50398d76196281bc67b020e0b4208ac115021206ba81ac553005e118c1c15033889e031c07450318aaa07a2817c67b020e1212816c0e920571dc43a9c8210ea540a62fd8626a04f06640cb82910e220b4a812c5fd0521408e348879d10ae20e2810c6a50971407e03780948b9313e428c45c58ae208ac16280510419146e2e4851b0b8918ae08b810b035d189631287030c5540762d185c6819b033c06681aea0371e54421882ea033181c20346ed86ae0a3a375c6eb0dfe1bb2800c1e12001405e27f8406a02b1bf430c8855102f215c41147cb90861f2a3bfc8430efd1f8635d85c68f0703f40d747438e861f823a0c741102d0f2e1e587470f051f3e3e5884310311de6422877885170d5c14547478e8e1f3a3bbc8430eed1e661bc83868f031e6441b8780a02702ec808c8070e9720a43a5500f8202041401240ff820603fc012500d81f203dc012436d86a20db2805c6a5028a12e2804c0990171401e31385590c51401602a820ca00713ec1e784068ccf0cac0e1836c86bf0d241af46618cce149c330500181a218f41544fff837e03ec0984ffd873e0ee41da8dc283cb07540f24ffb8e0e1bfc0a1830a9ff31c1c3828ff7809a01440d74ff5807203c27f9c26704d238ba7f8c1bd06b9) (ReplayFast.packedGroup 6 0x107c837c089146d213e5e78bd30e3e0c44547884f20de2f2c26881b70a12458c8bd8b9d230b16fc8998b2ea0df213c5748bcf17a61c7c1889185165e0d1c2df81d10b16185441288310a2e12fc26c906f0d8946164278a8f15d22f3c5e9871f062246145ce917d0f721edc3d788270b1641b430c8b6b0dea17bc5d49019078a0f3c5e28139099612aa8c2cae903a2022c51b805b20ee04cc0938d92a30720ac30c5181824e41da427ca8f15d22f3c5e98311081e162c20c841d17522f2c51b81cf0a2e12fc26c8bc50272213c2df808b165d213e34d871f0d8a214442787af104e12ac30983c50bd2101a8bfc14f0d6212ea30dc711090d185630d86f10c2945f60da9178a2f7200c4038831104e1b1437a8616a2f31cb41af5177883e45d602d80baa2e71d343dc517181461bb28b7c72f06bd45b62678bb4a2d34224841d08302b9440e20a841f22d10d8e1b19103179638f48b5c419081a45a65e78ba922cf176c8145165814644fa8b1c72f06be45868338508a2bf026c1fb515d814a435a8adc55b0b3545664138618a2af40a45d4515589ca145a8a9c5ef07160fe288fd11f016d20b63dd882ca2a3073c28b5149a282142a1b1d14917a60d8c5e5914f899a2ed28a6c1c50a2d0d8e1b1911d837e44728a5c18b05e945261b1817d1c8544f60238066a263049c2e4436397a62a3c89e8a8f17a60d8c5ce83470e4606d4898514782721a6c8a2c423095144c6188835f0f72202485d8bcb2207072c8819130a2871fd405c8b6b012e026c12386ed0c0e2ea2898c5c90a2e427c5da849f1ae6392408e8dd1089e118c71f8e39070e149c26c8432a2070164898436386c6440a8a0c809105544fe2fe86eca133181c3764363951e2f4c1b18b9d068e44f418881b505ae2f4c391835d0f72202484c8bcb217742ec2845099a132049c898c1cb226235ca84cc1cb226239046b9811b21310d8e5478bd306c644f62698bb4a27717d413f436386c62f2c89d811f1c86374484f8e49176a118c1f38e38a277390489cc497176942ee20c840d217544de2ae91358ade166a899c8030eb60c441948b8d026e05726ebcdd721b90d8e1b191311ae6049c08d8e41213342646e8513195d2016402d8a370b92127c71e80c1074e029405083931c7544be3a5875ca25b1d0c3e1512b8d3612a2894c1a70261449e36291259062200a891d0110171448610e8e4486df0d441b7511f81362ea288ec4e70a2d210e2fd90d71086405a3c2c7850ed144564088800808f011402381ae800f001c3b351078ab2165a881c1c920ed404e20f9013211143de0c98814a1eb02dc30b874f105943c62fd840890872f141e2869b1085432604d80b8a1772ea45e790b58bbe40a2856c72109a2141a851c44b1bc542663309115176942362ef9054a11717f4146506f8d362f12834c0dd0c8e0aaa82fc009002a03c282ec3572205410601c904085430d54150428f83ba0a3a82bc66d21e941261aa90ba8ea30d5c85641db83b61d4281dc1dd220d40e63939098a0631c7c84650278a9a4122804c55520713fc61a4906890c313ec87b485f89e643c242ec6a320bd0f2e03483ca90b70d3c85a485786ae4322425c349211521260ea90a28a9f0dcc2a742438b4e090a422c7390c4d210e279906e907b066c81348378e6e4172414c02d2061202e0ea90568fff00cc81d436186920d8213ec34f04f909160ec82448feb06e4804450989e2142215ec34d057907e60eb81f883ef075c0fb427f869e09fa140c34f0501079e0ea81e683c707540f141e983aa07a214dc1db05351ef61a48ff086bb0d241ae435b86920d6a1c1c3730705109e1bb8426884b0ddc212442b86ee10aa255c4f309550fde27b83f68ec71ef43b147bb8f7a1eea3c9c7bd0f251d3e3de874e8327202c0c9475f90161d7a3ecc80b0fb11ebe40587f48e9b202c3a647758f5e1dd23cdc7af0f35001e3ff80068ffb1ffc3fe48279052209a3ebc8290fad1f2641487c88f1f20a43c7478990521e223f2c83d0fc91fa641e87e89063212c42447f190961fc23d2c84b0f49204642b88108e8b215c3a247ef90ae1fba3e9c8570fa51e8e42b87a28f3b215c3ce4821904220c23fdc8210ff51eb641087ac8ff320dc3fc47a1908a1e82407c843101d1cfe421873e8fbb210c3ee46fd90ba1bf242cc8610df9215642c86fc902b217c37e481390b61bf2408c8550df914864088520901f203c2904769902a14823b3c8130a41064e3b381928ecb1d940c947638ed2064a3a2c7630325001e3a280068e7f1cfc003505183aa153482842f586960bd2254c4f3095111b627a846c88df13d423743f989ee0fe21e6c37507990f261ba83c888530ddc214450789e2141a281c4f10a05141627885049d1f06f474750ef86a643ba1c3c379070d408627d9020a1830d44860436f83a20dba867c1dd219d42a627e90a8a1b3077c86c50c386a6430a868c37f21a142260dd9088a0cb1cbc83250a78b4e429a81ac373206940961ab9024a23715743cc500b89c6402a146c35705190a4e1ab8292881713fc205425783be095a12dc1df04b509660ef8258896b13ec25a43d786fa0f5a202c4ff0809100e27f8402881313fc20442cf86aa0b3a169c35505a50b561aa82d488670dfc219430f86a60c3a184c35306110c1e1a98306841b0774106420983ba)) (q (ReplayFast.packedGroup 6 0xd8c8de8bcaa3831c8c8dd4363a2ea0d8a8dfc7390c510d8e5da84a906c646f639b911ca3770d7c36291b790621eca3e4c7c9100d44e607780ed00490d8e51b8bcb06c62e7439781bb062244e48b74363976a468c1b151038fd211ba837c49f20fd2ed6254906f176a10745e74bb5a20612a45da84e98e6613a25dac4a92206139c0e28bd30a2e1bfc3308bb51e3e3c9426386b908ba2f147918efd028a0f6c25d5103979e2f2c39584190952440c19c8b9d037a0c448bc91398f72202489c850aa2d71a948a4c1452319440e88180890951449e8a48616a2072f4c5e78bcb062228dc0dd9103173a453c8af510389520c4419a832b165e2e342df869d229e1cac8939088895312a4881916b231f46bc5e5516b8952463c8db8bcf0e6245aa8dbc419231d46d614582910c0209728c7ca8f036e0c448c791b7236946e60d09020a36f2a3c0db84a906221cd48c7d18f1739440e2549103234e2f2a881ca37095246dc5e78731220628dc25491b7179e1cc42ed90291752026c25491b7179e1cc454781b306c60c4405b874b0f6e45bc8c58b9ca36f2a3c188916d22d146d68c58362a367026411d80b7212642143a451b1834e04a25dec731177946be39981cf22a946b607f82d2a3570b5c09451a9813a0fe28d3c733177945ee2689168a17706d4268915e89532f4c547836309522f2c85d8b2f068e45ec5e791a38e72462a8cbc6b10979462e0e4918aa2f7106418884d10b7e1c840db917b0a1145a60db841f211245a4403818b22671d2c05b50bb811644cc5478bd309522f2c26881b7146e42ec5ce83110836458a85dcbcf09a21c840db83110e720ca45c6917d217546562ef8624a2fb04dc26881b7210544ce5478bd309522f2c26881b72266106418891631739457e20f9162a26744cc0458a36a26713440db9133211120de07d82d089532f4c54783630952457c5e791950e6e0c442ef862720aa1c5c5b58837173a1c8c0da808b233e28da41bc83706c5457e1b1915f23420d1a8afcbd30e3e12a4547831123462e741a081b5011628dc8be87b90f661ebc3ec875f1062056c78f84cb178a1ac40a7919709762ea41e285ef22bd469604d83f9075a18628d1c36323431cec0e8918aa33f02648cec35f233745cc05b51938d56051c151830ea313091c37644a986c6464c51b9189179e1cdc25485df232946662088ba8a313464c8c45197879e053c25d5195868e0d4441bc2e9106d464e0e7836301160d1c39d918b85d241da8abc6c520e71d844294ae9827a1a7c17a482582ba44bc05b4363904a41cc398836322ae176c5748a8f06660cec8c54ae995d22f2c8b68ae9179606dc83988250bb6455c39883630622458c5ce8337065a462e5978f2320aa189c13285f704b23aa28abc82520e61cc4574916b179541ce8ab8ae9179641cc5ce81bd17a60c448c5515795d22f2c8ab808922e9455e839834715d22f2c0459174a28706640d3812aa0e72f4c8ab907315d22f2c0be914f1e3d41ce8ab8ae917962f4c54784d120e628dc78f8ae917962f4c8ab8a8f036e1c842688509104a1ce41b19133165e200484291431752464c5b5809d0bea09f413283eb1e45464e39c83eb20a9461e024820aa2af2ba45e5915722eb106c51b5157904a1ce45748bcb2286452e2068ba8a28717ec052902907c6405a89ac5e90c4d41ce5748bcb03761c8418884d10a12200c403875b0e9641cc0ae4ae9904a1cdc5de88250e6e44745e98ae9173a1c8c412873706222a3c0da835f0f721ecc3d7875f1062056c5bf50fd8ae2082a5dec4e516ff072c28b44e9838a13a428b44a98822455a0adc4bf09b22f145da81390d3612a40ad844f0d852ba6412873703a2145c84f81d10e6e41dc28b8bb509b22f140998ae907d64154312862716d617e42cd85270aba127c1728bbd08662dfc10484231e5a07b487e484f8bf602943149007226a1022412cae906222f3c427871b22862f2c4128b9d037a0d7c3dc874d22ea02248a54825a296450c5e5884f0e362f3c57483110e6a0cd41958bd3165e2e342df869d230e162c30a88251062453c3625191828a12ea8a5d14317962f3c1888a8f036e452c8c88b9ca30b17bc1fb514ba2862f2c54781b7109e1c6c5e7873517a6134420c8509230a452a8a1c84f0e362ba4188873b173a450c8c98089146e06e402d835f0f721d3405d5193a2862f3c20e906ea2872f3c574884f0e762e743998bd30e060c445478347068206d48be87b90e9a464c0458a3700b6450a8c9d189151e2e748be87b90f5e103c5d48407078a0f3c5e291778272132c8a6c69b0955452e188917a909f2ba41888bcf109e452c19c84eb173a45343968bcb037a0d7c3dc874d011245d68bb8a36a2972f3c1888a8f22962e740da91751796464620c918fa2da458a8c6c3cf097545d61888bcf15d2213c547914b173a45f43dc874d036a13948c6915122ea28da8c6c517039e462620e8a36a2972a3c8c4914aa2d306dc8b4514b979e0c44427832d171a452c5e5916d036e1cac09b90830a1146264278bcf229610645e5514b89ca074428b484f86222f4c427911d1796452c5ce81bd2312462e8a79162a313461c5e7514b95d22f3c5e9884f223a2f2c19a8b2f0b7e461c2c5861510561d340448a37037645d2818c69d206217c411d8823210a1e8c8a5827ca30f) (ReplayFast.packedGroup 6 0xd4c0a181ae94cf050c1864a4d949a104420e8c1c949b299c2078a4ca46305141ea84baa45f1bfc35586af200e1502604cc09082a295a88fc25b0bfe447a916c607015e1022915c31315d308ec574522985ea489c1af516f84760c4c34f813d22de0bd4913c7a50f651e2603787878b5e096a135c5f1062608ec13587870f1242143db827d030a45e28ffc33323fd48960de916ea2d7137c8b552238286430a900c63d0cc52f4e34f8bd28b3f2044900459d8b3a148c2cf5221813606cc20a913323a9453e39581bb229d487e055820505211d963b280b6a43b00cc04a518f8c0e463a90dc28b034e0b5290cc5b304b9483e34d86c48faf1f5c403520381a20a928f8c107090d474607e8486a24b141c89286c2a397440414851c986fe0df425b518f815e0a425e9c23b21262f4c17a5157a03242c44215103879e455a87ac71f036616fc87a47d5a2061f528bac0f50ce243da8b6c149035d458e39d8516a2af1bfc38184bb2297068480b509985c641dc5c6c7010e062e32839d07302b92f4e3d2878c979f04dc34e915702b92f2e01c901e978b00e404a4ba984921bb25cec1a109752cbe0fd828d05161c445974b8d83f60a44597c1a705a52a3e2bd8055072d28de19491d0908702bc84c46a1a39608c211cc55b0f31056e4218a37151e08e40ad86a1241e07148e14a8f979e458c51b88438112056a350c15b0112056c2738bcb22ea08e2203c35323e10d8e01a80470049056e547916d173a1a845e5884302b6073c28b873317a60c8c39b8bcf0e060d8c779823909962f142078ba9079e101a350d14b17a6210c0ad8a8f22da2e740da836301162cbc18f916f0f721d7c3508bcf0e62176c37491c90d4e477c5c6514ba2da2e744218a8f06c6480a421c15b1086452c8c75199834203028a5d16d173a1cbc42184bf02b62a3c0da84df01162f145978139063e255a88fc5b5202d210e547916d173a06d45e991dd0f721ebc19184bf02b608e488f8bcb0d422f3c8a580a510851a8620c823882b7056c8cc8a3706c6458c5e787310bb61ba4375870b0d421884908c55b0cc54636352918ca333056c8cc8a36a3cb1774313519984721394907415b97a628dc0ad921117962a3c8b68b9d0646458c5e787370a2e06648f2823909962f1486b9198a3cb0d8c779415ba4222f2c547916d173a06d48ee87b310621ee43af87af0e460c8c0ad516d86c6479411c916d06c6483420c8bcea2db45b451b5211883608e28b6c23922da0744907c41b179545b68b18bcf0e720d8c1b65163883a08e2882c1bd22c508e611c808922da441459751e78a4a14d43315105a20a2a3c11c8363211e3bb418f8b9ca20b44145e951cb818208dc0508591041e150433a82a0849b0934907516d811608e2882ca8f04720d8c0459104a23f477439187b90f661ebc3af883102b5441659783251dd93c563f8880299a30b9484b495786be05744aac75f0f71190604d80b684730d8c4ab8955223e2e7411c8b2f19a23334776831f06420c4c5478bd3171a050c35390b3218601bc78a825b22da17f439890550c521c64320856d220945b611c911f173a28dc5e78363165e3bb418f8a8f06262e340a1832117a642cc0378f1504b613a45e5872f23ce42342dc83e320322ea48a7c5ef013643d2846cb6b1dd93c562d78b6b9e4609a471e4239812608e2300c73721190f1e39885dd20a908e65478261223e2e7451b91e706c63bb4191831517a62e3411c8b6b048e3aa485981a1029e052c3768bc50bd217f43008607179e0f5c5d4872d1e2a026c1e390a7016e43d43bf874d103220ac2e385450c3108e651b8a8f223e2e741b18eed06462f4c18a8b8d0d4e479c8ec874b100e453c5e5873304722f3c2ee91caa29f1cbc8b68508a23f28dc1b19095179648440e1909123da0db45e98bcf0dfe024c597914f0b7e3bb45b58f2306362e340a1830d04a6179c2af8f250d7a447a908d21106c62f3c909c739221548465478363146e48445978eed064a484a90bc70b231148560cc836ca427474c5e95211951e484c5b58363212a2f2c88f84d117a61794908511fa3ce422478f880707c21d2c80c911ea4270d8c84a8bcb0e56479c04c80b723c21d2c2dc8807211247545e992118e6a4722907c29d0049483639c9086a41707fc2ca51c5826e4712904c13f02820092903c147035d471618e91c4a40b0174012508f839a423a901c4d106463bca3b2c74b0ec948064118616a3ff050c85951fd8ac6198a8a7c1bb23f6453c84451fb813244ce8998806a3f31c0438486e8a3ef08ec75151f58ce61c628f9c5f507ed47c6355830b23df190438c51ed838647ae39c836c8edb17d413e47418e821db28f4c7b91012142a8f3c363037206ec5ce91e5a12a2f2a8f1c6af0619478604c85f121e9477e09b831502b94776191872306bd08e61b19095173a1cb40d980990be2467c8ec90f5063e1d242dc8b2f210a424c11c8274a3b706cc8ea917d863a45f28ecc099016d475e3888292a3ab13443908508a3a71cd488551d1a216473e12386ff0e060c340d09188a39b201c413874b1002421404c85f120da216c10e80b8a397139437450bb864642ea8e4c363097e131437486a51789471e09b91c58d3a0bd28e1c7370a2d12a62d7825886c712a40448362976b158c3cc478389fa1e0a1b1cbb50952))) (q (q (ReplayFast.packedGroup 6 0x2ac42618aaa97ab1c8c34d91ba96e307741194b6f89e21334328903921c61a324abc731209d1cfe17382d28b8f15c411e44298d4a12d21b9c25b0a5a082a11fc125022606ba11ec2bf041907d633d923280d3032c14d806903d107ce896838283e31dcc3e281558062155c1c14007800e330a034c5190ed5001e0aa8c9118c201a400341ef8c76198a034cc7108be118c03441d7836a255a034cce908523372003c007194a09b49524007997631c4003806919d1001e062855700620dcc65181d706a60d5c3198ca91052079c1308b6f03de07c40f68b71047a08fc00340698aae00c41a983510b8e01a41c187c70eea31bc1308265067e1b74644406980d2328c1ab8c5518ea03140fa8b6f16ca155c018837303ae07b40f9873e96df0d4c1aa835717aa2dbc11d8b3498eb0d4c1a88c7919f1171e63a85570062322c2e38d3a99170d4c1a88c7898eb31541f18ce483eb155c018837304c207d22e3c2650b8d0a5e065829698df155c01881e898ab099442041f583d207d43b548418aae00c42e3442986a60d440be86df06810a5e31a842882ab055465f41f59946075c1a9835506ae2ddc5c38b65052e07d20aacc9118c2055466145c7995207a20aac15506a60d445c38b9306260c545938093151105560aa8c75089a118c22c8cf119f633cc31d85c719da198c093855b18aa0ee467b45c798ea118c67d844d08be33d42ab80311946084c0f3876f1036210413186610d6a1b6c67c85a50b8d210667d8cf10c76329c65792a5255e33e413085a10a4a355c332415582aa2104226846308be32bc2ab8031195a322c13481e90ede206c6374cb1862e2c8a657d2b9197232bc658855f2529322e6b28d51196e18ec64592ae98df168c6374cad995a4aec95791e71a7932b665883e11959322e292866298df171c35a8c6f0cc232e2637c5c70d6a4abc29285350cca33a2420c557006231bc95292b9255e098464485a10a4a14d40f4876f10361f842e3929d191505562ab803104c607a43b990a118e20bbc1a9835516e6328c15b82b1018a1164231835306a22e0c071815b02aa1ca434683610f371eec42047698f361da2962c72906c1480e2dc82749aaf1ad42e340e981d21d4c3e183829a7f1d5c0734cef81a63fd263cc6dd04e60cfa630cc61192107de3bb81f698c30a5463085570aaa33ba630ccc3240631e46388ce1255231842268463259a355a630cc611a7e346e0188d1a9a7f4b146514c6198c24b346744c6186aa0d4417580312552084411792cf18c20ecc69f52d199520792967d02b03cd4b361a98355254140ae22780c72055480e1a98355240507d60fa8241101d4b161098cbca55f0d4c1ab92bc9a3732a40f34d0f994607ac1184c7986a60d549018c789a131a0c32b4c7998e231e40188ca3042e202c3b987c5206a00c4651821710164aa41a983551a124a846ab4d098ee61f14226838299534abc3b94c79a552343c1bb8ca30aca085c0eb835306aa0d5c1529203054e006c63c862d0a6a00b412f880b19521dac40785a50b4e346c1f18d08a5730d4c1ab85af257933260f185c3a096170a651cca32572332496283a519991e061778780a58b4b1467052cb99860fa467252c98c7642fa962c35519460d5c40b822d18a64b2465192b9258a330a964cca306aa0d5c2b8820f0012446a963c1a9033604c2962c3a119914b0e2d38785214d4ad61a9835506ae096495a8256a58303441564bdb85b22f6a949c55f25251d06341815a8b1f1d042c752bf86a60d541ab8d1f854e0a942978015041d33be1a983551a3e4a8467752bd80de097a95dc35306ae16d403d825e8e7f1cfc3b581e6a55b151c31992aca5730d541ab92b78af6015410752b58a5a004c10752b388e24ac60258396879b01a42d383cca55f1f141c152ad8d02116c32b46538ee2208432952ab8c761972954c35306aa037432382aca54f00f488d47818002000c122878105351e4e3c98858a54b0d4c1ab928ca5470d4c1ab84a8a35706a40cd91aaa54318f4153529f862a2e3a94ec6b50cc94a6e01e8bb4a53318ec908529782f23fd294ac63b25271b6c3325291950e2a1418b8a90a51f1a040ad528d80de095a943c0c7250d4a160169284a18b11c4862528b88e215bc1cb52898c6a032c2135287805a1554942d02b03cd4a0e0f492818cae20843b8527f807a1e6293ec563070d49ee3198656a4f315741c352778c76434293ac35506ae49ce0248206a4e30d2c34e8810a4df1cb4936c1b9233947be297839523dd49ae0ef81dd051947be21884888c8b19148f752698d3a1b125d4c02522022ea2933c1b302b9499639b9150a4c7072c07e85150e02121a930c5f1083a186292fc1cf24bb1cdc2e4525b833e12f28f9c09d23e5496607e812aa4af1c043888622a4ab07241b35253829e1ac425c51258e424492928c09f01420092927c141027e48160309204a2ab1ccc8aa5173a2e60d828b1c1d122c5493633c82d4a4971c842618508a4931cbc9215247866a0db27fcc7031ff20a42922c1bb082a1902921c1bb0836142a15ec67101ea0af28e3c3250476471a920c4d102b948fe2688b08a47b087c7224bcf863a2f3a91dcd8b1dc2088c71a523981ae0092831c06f03be418a91bc4cb099230c291ac1b702721314841d0830a0d48ce083848881af036c06b81ae983b) (ReplayFast.packedGroup 6 0x137c25d4a19881a28629b5c48726d612029c3c07304b54e167ed8fab073e3f0a9c1c4bd033e12229c0c09d0fab03d41c586710fa94dfe1918a7e9f8b3f147df83a51f494df63288b26a22f461c88b44e389c646429bdc5d70c494de600d801501614dde08382d4a6eb07448aa537381ea11b2998d33123694dc63938b168fab1f541fc536f839617229b6c4d106464caa9b5c10108713ebe7e28faea2c3067c16a4fb9897612d40a490be8c23161c0de86109ccb1cbc8b087bc9cb71cac2854db99f7236e26bccd791cb60ee47325339a67206ba308c49d0c214da601883828c231cac308850aa6cf03640d752d98a5614a496c5365829e051c21c5363820e0b4a9b0c03103cd07de0fb876aa26328d42088ba6a047072c89842bda0460af29afc17d25b94d760da832310954d6e06b8438a41f104c5664161827241cc907415f82be06040b0485989e221649205359872a02ac145530fa6960154987535782fa0d1a9aaca1114164d4e2098a0ea6a30144106534180da4d021ffc3ff07d94d3e337872719f54d3626f86e2a6970154105533d80a24cf2998c0a726614d26381918a86bb0d743cd8690a68f05f404a4b6f8cde2dba6dccdcf1ffa36e299cc1a126720a2a9a2c14f028a0d129a1c05308f20e5a996c70b0e064cb265cc00919714d060b48094a67f08bc2ce533d858a083299dc127021e121a994c1bd26514cde99b8ac68f931f24285533985fa01dc8da533787162b2a99ac1bd19f54cce0db8cfaa66301bc145532f871611ba996c4e50dc54cae74790670f794ca639791e90f794c9e0e69076a64b1a7c88a532381120d1a990c0d7087533ee24e8cfb0a154c7e0fd873ea63b19bc348531b809642e25a1c41516854c660a1830aa62f028c1454611900e209c308530ba6162b3a98ac0a303820302989c04b07294c4628c829aa61f181c7cd530d95f60c94537530b8b0e2b42919c2bf246608f2961c13f01bd469620e91a49993154466440698c6a01a21bac37525852ea69358ba8a45f1c2c91742a18a760a82684c5471a111416260850496df1c745b7514f882e453a920c1b7248140c618d9030a33f06e48cf50578926415a976c1b725d944ce0dd91329e2b131478a51bb8a9646ea823c02d03cd255e1a989568a8b15148235237898a48da7fcc0ab1ff145ee192917aa2a7103c8a9515f8376457a8a3c4c9228d41ae1a7906aa6131ce483b4dbf820636fa39fc0fb0e7d498e24f9262a463138491851dd836a47728eac1b723a9463626f918ca0df072c837514989c24522121c1d9048520a60ea88288f7b1cbc3de478984e21e22878c0a521e1402e27d900aa60f4c1c9848995062a2332984c317064622b2983c97913420c74458530583c2077c19f9303868e4c060a1830e995f113c657417b82f603c297fc0cd01e14bf61e980a9080947c633d91f0a5f715ac2b68718a48f070c9234b6f89322dba15dc66f05754be6037806b0dd94bde0a284b8a5eb071428952f38e221c2c32490e8a47b14c42948594982f1aa460b51ef80a60e4a7e8cfd107660e9c7cf4fd19b860e6c6dc4c17828a10b427084b894c3005408091ee9497292c5308411083a305a530ca4b1492103c5304a4b883610642068a4a9f5b138421c4f9b8ae60e526e5c7170e2213f408284871b8b013c0d74dbf84020b4a6ddc225247936d62088bf09b6736cc6da8dcb075a37126dacdb31b7e36d41d28dba9b6736cc6e58f9b1b8936ce6df8db29f37372c1df8f9a9b8b37147d64dcb8766372a7e2cfc5073e0e6c7f34fc59fa20ec47e34fa3818a40b26e5c3b907423f126e2c3bf074e3e8a6dfcdc51b960e7c6df4dc587620e6c6e24c539946085462952f18c8a0aaa977c4ff014a06ba976c4c50a0d1f7e3fc87dea34b17bc04d87b90f6e1d343ec8827234a02e2975c337211d4ba62ff8540a5cf13641e792e5a206145c0ca819909761c2c80b51338132107c89990889fe31cbc7f852e38136105c2f783f8a5c3074439d8514a5bf01bc12e52dd8e061c2c3714861838e2184902916d89f645b296dc1c306d54b6680681289e2b04e496b4505891a217c78a8504a5af06dc0ae51df836a477a96ac80d0f764192657c02d195d4b4e3198298a5131b741a3446b88d64a22968c17700de09b45e252cf8c7a197a816c02d205a079a556d27f18e52aae5558aaca577301c616841514a9406e062863320364ab295cc4550892352a957c3330dcd4a7606880f0a52b07a4071c7732142038a949c177178948ce00a82a8a377088c0f3519d903617028acc06f04b5450660184cd1829404e0dd9012a21305dc1a350e389a2309242cc76110b143362ed8346a09f16bc12e50398c7a4a4a67bc1bd0e5e0d848338e8e985330a461784c5155d129e27e84fb19ed129625384a521ed40ce01e8d658ac21e626abc445198d354625182969a7f03441554d3d8d1220ec4094d3b89d605fa657c631195e40ca67dd0e30d2133e60be86e499ef10d4866800d0a4e1e6267ac0c701cd33ce69f87c699e313e427d8ab11856131461843d780f616d41eb4ced8c7a0aaa65cc013012932de01892d0995f442432c4cad882a06ec04d919c8edb02743b64ca98bb6188a644cc8906c1329e395841f2112322e8a08618991345643db4c7989fa13ec6304c758c764332630c0d30869315602583929557)) (q (ReplayFast.packedGroup 6 0x1ab491852238666488a252c4f309491d560638754a84b3b84769839f1da9504e73f82131c894c3e2ba930ea7cf1874a09520f842e39c22b9c5730a8143769f086850d0e3cfa851c2171d013d9ea14845708b237c24eac9d513c6108c4e44f5f80ee0c0c06c81509d0b012c7cd4e67821e06ba727ce411e62085c73d47f9809236da3e0c7f90f8112ce03c84b302a12b1e5638ace9c57509485190dc9c4f1e1477a4df79bee37c422e8de29bef118422f8f0895db38f479082171ced1e1671b82171ce5169e16d8aec8487169c3c282429b9b2a9c18a8be695ef2b1456882db15812b1e9078ac6905b20b48bc4aef95ee2bbc16d8b129b4f11741c1482d905a4f9a539c4c114e536060ef82749aff154c7334d759be637ec2258df696670b7c16e8b329ae3087c6be48f587ce1b8a471c5551e81087610e88e31af635c410d8d7491c7238c11082131b01238e6bf8da6843b08741128219043e38aa10ec8e31c4e087472748e38446085474248db91ea236c16d88e29b6f15d41054d7f842e35fa6b7c47d097935ae6b58463089a3d9a6b5cf63089e3d7a6b4cdb71ad235ac2258d6e9b6f36dc231844d1b9936de6de844f1b6d50b675682651e6550ae79a84631bd150a67848f0108b6378aa11d1211b36508c6b95121a852448471254298446085473f54279b3608846b95425a1ba113c2318efea847088c10b8d7ca8433674a0fcd7304ca3612a01d4031dfa507c6c75403a806507c1cd8d90a807500c6c9541f874e0ecc77d4fd1a8363f42a0ecd971cf60854720541ba8320ef41d78d8ea833364c1db8efca813502478e54179e46099475454158b121a3aa09c56b220d3ac67588ef504c63912a07d40f2823364c79083b91df9503ea0783b1077e363aa07cd9b07663c12a06d36d2332030497793bea81712849f8c0fd09112c3618a93f096172c3424a849d16153dce7b98db11b520ec46d64f739ee60efc1dc8f6c9ee73dcc1d98f84a813365c1d98f00a80f403409853d783c24f5a9eac64727a94a1e2279286a80b15440f3540387423c2aa00cf071e220e846ce53ffa7fe5004787839d1e0950061d483b51df54ffe7868f01073e3cc29facff327e93ff66dc8ffd27fb366c1db8f04a7f74fe47224ffd87823ff46c753f99d62099479e53f79d4a099471c4ea79c76099475353e5a7ee4f94782839b1e1d4fde77e8f0b073e3c827f9cff31d66098c72353f59d463bdc1328e36a7e71e8c91553f1826e075a347c7290d1e0d829f7c7170e2a035c21a53ed84761db272dce5b0b0e322a9f5c5870c314d6e38b871526b5387670e844b1c11184620c8610a7d31cb41b053e78e5a185a851d0a31bcd4f961d283b11df54f8e8f49064a7c33b7479886831e69449e3959126a7bf06f4397850b20ce48920acc75f02b14e861e784048c271cb43098beb905a45e25f4d0ef2742430a54acbe9062e0c8c54a4be997d20c5455d4a9797d60c5c1918a9697d72af418a8beaa24b127c2e44a4593fa291251dc6510932133489249ff881a28aa347c79b0d1d010e02181f893fb27f44ff831d1475464626e9190a6cf1ca49b353dd832e0db24fec317064627f29edc49f02594f660de850a8bc7178c2a053d78f920092888c2370466017c1074dcf8e2e1c546e79111041d4f5606e8438a7a70d0413a53d1a34e19825afc2db16bd4f3e514815b05b6289299ac66f26694f369df848886bb19bc16d835c99f706ec67d53358e524cd267dc727083633ea999c727081a4cca6daca39064627ea5fac72517e9290e6da8a42a7071c2c3889382a6cf1c745fe4fdb81ba07d23e4c7170e2a03549b343c38f920f0a7e6c5330a7218225efca9d17be0c745fe4e95814a10121aec72906b9373e02893ba8083010401f8e949b873f6c6e783bf074a370a6e7cdcf074e3f327edcdc91f860eb47ed4fd19fa237247d583a11f854f2e2ad9392a79315cc1c853c78a464f1a349d3910d254db60cb936ca78f149430453c58cda2de29ddc7170e161c5438193baa7870c3c1a053b380da01ac0d7533980760252142c7170e2a0a141439338a07f1c5c38a93b3270e40fa9e0c00901e1282e507840d14154efe0278394961b2c4c2488b0ca6774c4c99d53bd80ee06ba9ddd0cb041d4e36208809b27194ee615582d4a33306548cc53b783420c3a996c5db26594c9607982d4a5db13c499292eca76b0dfc92989e696df06ec5b753b38b6209629d8c013015646d29d7c70b0e061b941f586e6a437077c0ee81e124351f5e206838b0a161f5c8d453ad883628627e2c06501f60b9c85e4faf9f8a3eba9d5c1dd04614ea60dd84150a15212e0da832310961e6c34653a78a5e14d430453a59f3612229d1c4eb0bb64b72167ca7b062a2c82081c2d1059e040c10553a18296096a9b6c1a7018128869b68a20a73f06541b6539d8bb61b8a9cdc1dd03c20b3a9ccc5b122b14e5e42386c290ab13d48a3869b0fe221529cac56b0b2d4e4e2b58594a5d3180c974468d8e3a194434647d588221f52997c0f5265d04162428481020a0e529c8c37f06f6120284cc1e106fe191c2a0491785c642640fd883c922b245448b8540a63b0b6c98e4b4fa7222d5c2488b4ea723127424a8b4ca71f161c2c68ace8ddf077c0ee93168d27403c243468f8d261bbc3474bf389362fca9c6c4950fa94e2e05881aea713) (ReplayFast.packedGroup 6 0x17485e424383b2090a732c1bd1cc9518602a9460a8c7072c2894ff79fee083aa27c7390bfa513c31454618af60e52a2fc677090d486617f9218a8a717f481294530519517629685250b35516e32282a6a5071554941544f8e72462ca27545992b6515c4a1544fa12a458c2fe87390c4e1b84803836f09f20d44a27859b237a177c97d82ff0689515e328815a8c7f190c31f8718a8ab19cc38c86430911514e053825ca77f42e42b793bf00aa4092a28c5710419513ea22828ca88f18e431b8718a88b08ac875544383660c940ae543f8d4e0c3aa09c69b098e1b029fec1b906420d7a9f5c1b906260d7a89dc09d22754f8e2fa81ed10b54df62ac85948bc71cb40de841927c5174e2e985e2a2e706e48b980b8a5b317ec930c7370c51491e3959246a0db1624392809920da1e2c83552478376107c285511b8076446a905d20b1b2e3cc41dc8f009e6b3cd479d84511e11482e9fe83c1076a363a7f9cff323af504c110821b1c49469609393fea3234bec2ca5131a5b2167285bc73b248d3c4e54782910c0e4f2270bc0ef01da0d5c88081af028244e2603c15b0b1a301a6cfd26b004a44040248290980f161c573429383ba0a4a5efc00f002e019a5a3d131083a103c5154afba3ae0b5252ac5230f3129360dc835e9437161c930494183721cb48d2835e8f271c949f5427f89ee0d3c2fa879304fd21268b980b68fd703ec094439f873e385a347c02d01c6079a10ec1b90d1d02ee424920b017605dc27492f5023a043410e91a1093e122c044815b128228e44ad8959177e19b43f5944517551fae20e809b0fd5250627389411e76367c77c86bf1e820fa478483b31e4925060ad8725012602249be8651145a2e4c4a18941083a0c84a23919f16c9212627491bd1092056c5d9865117a1212690592f5017633a48de849f09f2510c1f78bbb287e0e2c78940bb909213e40e284e7011e020c049920b0176145c1bc92f50f321494295849f0a4e0f7437f919108662bec2919445072215741f48089237a2f7c50d8b47180e295420894169437212497a849f011e482c05d87990a4e0f7427381c50a2e1bfc8c884330a460de42959445072213a404491bd289e2934a2190b708221944534484989f20714273808f0106024c90580bb0a2e0de497a87990a4a14ac24f852707ba1bfc8c8843315f6148ca22839109d215741f48089237a21245ef8a1b289e514452685871e7d286e5238a1b081e505aa28d44f081e29343288a4ea89f3c7c6f284491e35212627c81c509ce023c0418093241602ec28b837925ea1e64292852b093e149c1ee86ff232210cc57d8523288a0e442ae83e917be1074a0b8f251bca212478d544d8a5e198aa25c55b0b2a14bc908544986fa0de429b85290bce0fb2a21d1bd011e4bd4a2184e7038a145c381944906fa0dec20189b4a89346f45d3944589ce071428b87070e06020c047900d25ea127c049808909f2511405d9041015a44e2a22c79907ba148c6588402a887127c299852b002e0e5c2ca879927c950ae31d8432a85318dc90852d9846215c42ca520b89d21982619d4030ade165205dc089285628b48de942b01762fd620e8bb2817708748d084e7237a02ec6fb8bf50e5a1ca46194bf597ea50a205dc21d2342024c27381c501760c440bf81431bee43965c98b2706262e1a05dd44525ea08740448083011e139c8de81c51bee28b4936919f013606e404b835f0f722d943a680bb21ca016408992d90462482c11b50e58126020c04781c509f2510c4d289a321c9511e04980890106023c0e284f921ca025c9368a2ca1cb0d5c60e81af266207f4872544589ce08748d08df71725510e0e284f9015e30748ab47eb87161faaa15c4e71bed50a66fb8bf6a5eb139c97a4f679ece50aca1447eb8fd6454a10ec4e7038a087428954418a5e4efaa1fc08323de0e4c0278e0c9bef37dc7818f3b08c637aaa1ec45f1dfd50ee291852d0bcd483e0338045009610227f9cee1241e38d210ed1bd0b3a127c04980890106023c27381c509f2458c28b84e90dfe1c0c383943b06f21e641ee85230a4a149c295919108662bec10e839119630e5c027901695f7403412e9159028630747fc91012272037c17b817e843b50ec5ef87990a46149465883790a5640341f48ff3043a04a457d8143061e0bac15f93f9a8462afa10ec0ed2082047c81d821d157d3fcea0b93f9077e0e946c84afb95f60cfc0bf4afb82d22c8457d4cb1a8760fa4958913d02d2050c57d92df1fe62c865908cb1166150ee9f2940f2873012c033541585be5052a1bcf031e5211346f5543586761794375543383660c940b05229866e474a72dc7250832396a8f4c729037a419424e91e884fb1c2c37f8626830b03ec16a4181862608ec39685f1030209f40c2818b245106063c690850f4a1ec417a818122f150c63b691f30fb21e42a17c5910b2641f2075c557089a031c94240e581d6000c0724f478ade1662706c09301124102701c0c7018a3d1a1cfce03073e38322b9c37b0ae52f7e7228e3d074a38ea57dcef51dda0e947744af194de2bec18e8af0952b2a545ef4b0f961e2c542658a7494e7133c53946158b161852657c555195d45be0de916ea0af130482b53678e4e4d9a8d4c5f5235129863398a60a37700a48dd44e38d4a138a9b1c67b26c54d2e2bd934aa463)))) (q (q (q (ReplayFast.packedGroup 6 0x13c4243848507f61e64973914913d2230c20e88910ffa4bbc258814f07da262c04589110bce0c6436e8cc08ffb14f40018195231a19920a4c149004905ee0bd8d150736349a0bdc3a3075e341a001c003000a05ec1d78cc482f705ec66c47fb8bf64e4a3f1c7e31a2a0ecc63247e3877a0ebc62b47c78e160fec92d84848f87120c24081a70e2210223abc1cb24b9144639984e50a2110ae1e8854082f713cc278817b08562f02356c403080a1c440d3848889ab068425e442b8f8e05ec3ab800309ea13c421586ad06fe1f0c3f18c3f13de13523f1c7c70eae1f8c26f87ce8fc71d5c3e3817b08561ab43e185fb0c061c5c27a84f108e24acc61e841d14b61f460e3940c8f8713d4278901708060684238918d187d1ab621587c702f61d5c00184f10fa21ab41bd87e3202e1f0c0d089ef0d4a12f23f1c7570e1612f43e3817b08561f44356838f096e13c43f1841d09be29944f787fc8fc71d5c3e385fb02f610ac25b84f109be311a3e8c4b709ea13c426f8c3e885705ec27a84f117721d5c3e8800302f61f1c27886ad06f610ac4a687c2885705ec21587c719d619443ab87d10d5a1c2c3fd84bd071e13c420e87e3129a1ff60a4814d06f6021c01247fb8bf613c462247e389e2298a3e8c0030eae05ec3e384f106fe1f44238842d08063a542fd92e9112210744f447d189ea13c45dc47cf880610143858b9c896f12d425b870b22951f360a791968f8f05ec27884f717491d9e26f84b4885705ec27984f1184a05ec27b84f1180a000c3ab817b085613c43b3840306f6270c3e147678bf61c2c38880030eae05ec21584f11386271461692e9083a10b45299383097a1924052838f032a053404393d689ab10b4974442b82f613d42788c2282f7127c675817b09b213cc27a8c3909ca30843288c3a82f7127c215875725ca127c0bd800319d613dc27a8c0109ee13d460784ef09aa19443b38c108f87100c80b8471071a068435484bc8d5b4e0c20146a98d521ab42a047bf8bf6405a3abc3e102f6000c67584f709ea1d5c1e787bf0f86135460047c389ee13d43df8757079e0f8460784f1181a000c67584ef0ece30443288c008f7f1d5c27884f7079e127c5d24767a2aa1ccc352819b273a46423abc42b0e8f127c2c147439a5a0e6c68c458389e213cc5e04545814a102226acd5f08ba118468c927f190d10ae27a84f319d630e461084f309e213d461b8651234e30ea212c3b318d10f262b686730a810e16398862687070e6c1d98d2f263631aa0bdc42507ce0f240bd8003070e0e0a0bdc3bf000633ac1c28461070e05ea1c2cceb0a8e0e1430786b90eae1fec3fe881d1066170428f8658879315141e48ceb070a0ec430785471a2e135435c8d110f9e342c1df8c57256614bc3e1842a8a8b0ec400183a5077e341c1c38c58870b0ec41c28cc4885713cc27a847118aa0f3c6104425876233121e4c3bb19b10e161f48ce687070efc633417ba4fe313a002c03b0f31000e67583830fc615740018c9f0a4e14942a1838507ba34e42d183c90f9a1f2c3a187fb10321f1c68280051a9e0f9c6af86b90eae4074230826104ca321c65a90d122fe4b7a002c4f309ea18c426a84250856357c22780c302f6321a001c543074a0efc1dd83dd0a8a135400183e71a6d000e318837709e613d42d183c90fa21f343a387750e861094215844f000a000c3b38583280a1efc62845458c1e14942a1852318c6151462687cf0d720f9c6254c4d98ba34d49598d208f9f168c1e487cf0b81312e6338d2b18964ac22a2c60f1a6634942d183c9189a1f2c80c88190a8a170413082650d720f9c8ac8cb298c7314464b8c9b25663262626c391262631942388c62989735342388d588fc7158467347df8442079a3e3c2690fc11f0e22384611a22431463d4383870633aa3dfcc6d023a326a3abc4f309e23202212c4f309ea18c421243838a460e0c3df83b307620ebc1cd8c691ab634b495884711a9e13d431884f3089610943f18757023a321c0178cf48f7f0e0c2918d19074a0efc1dd8d0718ae345495884711a2213c408e8127093e31ec67e844f0d0630ba26ac4f309ea18c422384d50fbe109226ac4f309e21ae422384d487fb01c401243d380de00921c1ccc50a5614a4293854309de0ecc1d7839b19421f0c6328d27189a326c98d804b0062312c6a483d3070640d422e8c8521a2356401a80d309620094054811487a7012c29585290f7e1f1c3e587750792414469a8d0107fa31fc642803501a60f4c0124c7f989a14ac29484ef1052098401980710ffe48e23e1c5270a461f0c6288c590062312c6318471072e005485f4c4b89e613d463f47c398961f0c64b4c7f889618c4a38854e8f8700c427984f118fe153c3df87c30f961fec1e48d2107c234ac640c6b909a931fe231811d18fd312e291931b256211c46a98c991896118c6404c4b8062148c958847100964d0c2a787bf0f960f2469983fd1895320608e8c809897312c295852909e613c40198071004a127c091916d1849354e2a184f309ea112c31884250e861f0c1c19035006204746364ca18ab2150c29184f309ea34bc6508c6b1aba4ac401884711aa6112c318838328e344b4212546f80d651b60389016879313dc27985a3079151ae1109046a8d3034c01242998c6a0a62a1ac4eb2869519e2228840a8cb) (ReplayFast.packedGroup 6 0x193426584d113bd193646284c3118116f607e84828b0746f400f837900220df41f685df0129090e18e81370d3a0d2c38f85ef082e026c27b84d318762f3c2c187590b7a1e8c3e988110c9a47148c292e30ace090a26ec4dd19b1340e24e8e5a8ecf0df41bf86a50ecd3406303837b06fa02bc2054cff9fd23edc2258fee99fb0de41be83ec99eb1cbc924906727d533ce2fd840299d71c24a054ce78e6e2dfa66cc145239133160499448996b259c0fa89bc99671a6c8a3871d0ca21fbc9cb4caba00a463a650c1bf1839327e1919290993b4a7c9484c9b83921ce4172907697f70c5c51d4bf3893a125c5fb4b0f97e62fea539ca73161d326624e8bb0992f18fc21c4301a68a0c0484d4c958c4e18a42b790f29927049c7274c8f85ca439a645c49f02650f0e24e858d0785321e2068bc88b5717ec74245a98b5216ac38c4c85a7664e2a632cc6506d932061419207209d31fe3809076968742ac2a085af0dd9287e50f8b4316a931ee5808415162131de06e902e98db18ec21c4c6b837e385c0964c698e0645c2633ce0b08a638221e9c1df00960dec01983d298b316bc62c424b8a6a092a632c1990521318e398862898bb1c0438886288eab177413a444388861d5262cd04f04b201cc1484c57a0d240da628c0a50f7d313e2ed862684e316bc13892de989b0b745ba4c4b81f64d42357c67b26ed12b625693d4849f093c357830e8497092c3a84c458a5e149c2ca46658ac6199261ec2e924a930ee09b831d02b905862658160987317ec1c78408986f00bc6794c2183924602608c09b082e466a607c74d016d303627e91f4980314bc293859a97e30cdc8f54be78e6e177c3134bd98e6e49941f586268707070c1c14b9d806a51a252ec7230272132c0eb43698e720da252dc41523a92926a1d910693871ce4993484b8a46444a40ec25700e64ef240cc41f20d91fc610982151b151f9e6b88e708fc717c43959247083e322a3e3d247083e47ea257c1b3236510ce25784328f8335ac6ba4299a7aa07d2065c0cb05311e7638887f905a51bee9f987b08def15246bf46f381a612122cbc52d0a4a165a1d2c3a51f3d192e29885290b2d13be299852b0b2d135e29685250b290a4e0ef829288570d5c39b85fd0e3110962fa938087fb0b640f68e7087f741dc39c859c879f13f427f814c874b3f3c2258fc883ef07dc0f2435da69602bca3042bba48e419c9f44295898e217a0c7c7f10fcd061e1ab86050e3102d60db9082800702d49e88002829b15bc1c84149829a05220bdc03307f902d61fd84f509e213dc1e78c0d09ae05ec23b848b28c202d455383a509e6304c001864b0df6061c0c786f3180a10942bf856f1832166c2ca86890e7e468c41c8bd917e21e7416d835d057618e41888dcd052a306c0a790c2884b13d427884f7079e30341fd84d702f611e423883a5136226bc2798c1300061094989852f09de1c1c2158a4b0cba218426f91b889df0f3c1fd84d709e213dc21293130a5e3a1427a8c0d02f611dc23883a509e6304c00184ef0cba1a9426f87190346408226bc3a500090fee1e783a50006198c27884f709ea303431d863727e10e0e19a91ea82f70f3c3f187c7263605ea05ac3cf09ee13cc2788c1309c202d20c8c0fd031b06fc09540b5874a001400183cf09ee13c41d286f7031a061c0c8809301122d0452483830b720fb426b826504d20fec5f390b105ea32ac3d4874d076602d21fdc4f509e213dc60689b1135e020c047900f09e6304c91883fb09de1ac4929842f180a1f0440c83330cc920666818cff08be31da26bc4f509e213dc60689af09e6304c4d892310106023c807809309de135c3589253085e30143e08c9d192a117c63647c186a6023c04980831c1a05dc880938714cd135e27b84f11682054c27990b1193a32546478267192605dc636845f005e135c3e0854e8707000c1e784f709e613c460983fb074a0e0c1f184e30cc90e0e1e78d1d07060ec46b04583a0e61b0a1d2c0030ab6158c29183cf074a4c4c212442b8e6219721e7c42b079e000c88186d30cc110ae1e7842b0b051ff60e683668a27156c2ca41cf839e144a215c73308551d0e8db835e879f0f3c5bf842b09ca0f3a31cc2db109512de2c3868887f718e431d92f6879f000c33084f309e213d41fd8c370006137c27984f109ea30dc35283cf1f7218ec25b4621829e1ac418545ff8ade4ac21fdc4f309e217fc1fd80a50e862974001841d188217ec3fe855f0ab618823fec1ab09de000c27984f1014a297420e8c410bf6511c8b3865c8e870fec0cc9124884b1d0c2128d188f371e6c34545ff87f606848c6842b8cc2000a1fdc5ff200610ac2ff93a108e2000c1fd84b70e8f137c330474387620efc62b46038a5614f432e45ff8e8e10aa1d2c74307620e94683442b8006180c21587110bfe1f0e31d90a88bff1c449c885ff00064dac3e185630f32003c2b947c38006207440c92e88857180c00184ef202e10243e1838d0ffa207440c837d0855207627984f126de27723fec37d0ac61e64007842a8c07180c80147c3a88e18ec31b81a90909180e40e80030f8618ec38893910bfe180c3fe8540903b000c2b188198ab61f1e3e38d15077634623e3c3b1075e356a3e1c7110f8e1f0a3fec70b0ffa067c1e78d6f08091ff600785fb0bfe1c5c38587110006)) (q (ReplayFast.packedGroup 6 0x99477147c783761f1a682c37d06fe2044938869b13ad33f61be837f0d3a1a6c49b87cd129523a61bd837f0cda19bc4744a67803e14dc67e81ad04b624ec188853b004623f418d8325126e229c0a18a67060e1bfc15482e525b533f619088fc996f1c849fe90672751327e051910c993b0df41bf881124e21a6c49087cd12511f5e2fa87d68eb70dec1bf866d0cde1d6a4e7c4f509e6273a63fc37b06fa3a52634c7370c4d258e1bd837f12c607d44d4464d86f60dfc32649758b0e25d261dc37b06fe247c0fa892691930dec1bf866d0cde23225ecc48f113d2f3e4e781f512d9231646291df1319067e0cf812c94b71c8c8b9492b86920d3c0d6892a93af277c3e6898c93971cb430c45bd8bde17c44d88d011255123e2de848f092a272a2dec5bd137a126c4eb4a379a0224924fac2e5055116f624585bc93db17c44da4985930a1f344e749178d361c8c36145bd86f60dfc2de48f9a85a3902478c1a50e3123a649981f5128d07ce018855703e63542472ce41042639ea3cbc55726c11de615880cb0f2e1de402148df82860c1a44fc89f06f63c341cd8f1c91a7155c65b489f86f23c0243ac37906f64ffa412cc9f193915a601485510b8607920fbc56903ed010e2b480428ccf1c24372464b8afe188a29fc4eb23f1142e0dd872f0836142c403874b0a7e01641bc837b280514fe0e8853f0e62192c2ed90548c971fd486489228a7f43244dc44df869a0d3c48f44d5a346234a11ec0fd104907461bd837d19e506b60d681d109aa08f449d43678bfa2f6211ec53b004608f451b82ab01460064298875d06ce083498b82910e0609b48434367a31630f4381826d22e108f611e91a305d2019491e8236847b08f48b880a30522137c0e680190a620834172875d05ee0d9a11ec1cd0e060db411e82850bfa462c38193270c96043c29f423d8e064c9c0518357003214c41459349051e08f43ae453f86f20dec6d944df839a007c29b834504ba31a41b644d583a206b449d87670853423c196801f0a6e4bac12e91710e2a028c8da8735264e07341ab80230a6205440d7918b2679074604481ad927606b421484d503a2229c43a8953097e14ec29485372122256c32f815b0cde137c47e85e70b7e51647a044df8e3e340449f85ef09ee28dc85b8937129e49c4400908883a30abc0e884df2346227a26fc7390bfa14dc0e183830cce4c24a29853f045618a20e8c739003214dc2988211041a074445344d5885224ec0d688a709be135243cc2c70419137e172893289ab05f48574429927606b421488751a02135404d893e89ab135451b8875097e137c29d8023055624cc3aec1c905ca03ec63f82d089bf34043ae8a3709be04dc49b475d86f60dfc27884f509ee26c44d4849f0b79137e1578a370366340400c85310eba203447280f301ea21e426f820d11bd21e643c893f14b6253a472c34d0e8a1d6449b8c3b12b51d761a681b30ec603cc07a875d00320abc298820d0a52004400c853100ce166ca1188d691bf00642948531002223e4033859b284521e607a80f3128e20961bd837f093e120a26fc37b06fe276c26f918a8ebb0dec1bf918b0e0212244a344df8e02122226ac153003e004404a4429927606b43ae887509ca054c2148d010e6a442c25f8311065a135426f916913c626d4922912f1e2913560d989b1131a27ac04d8417026e2092214c01f0a6e10a4984836903320cb412e913e88531cd429d8023003e14dc26a891705522f3c12e8429227e1b8490a44d58e6a007c29b837d06fe21e41b6832d0d9e097468584d5227d21e62fe83570332067468890250e320b1c29f475da45224ea3adc97103ea274239dc5bf24d1193643c81f511151906393849d0a0507461c1866728a506b643a893b035a0742284c50913da1cac4fa45098e4a1c9c4f541ad8a12024c66c81c30a76006400f85370a62424432085fd0e72199c83b825d0d66514c99e86ed041a06840d68d068c83024c29485372122179c67e4509a122516429d85292122070c32e8cd905d20d9c0bb837906fa0dfc6fb8f191e763cb425189c08853443c115945283a324ec00f8011012a14240e8873b06f20df421486410c9a17941f6464d9a2a27c2320c93b003e004404a81d11a02347478f44299a02347451b864d0851142668b826d1a3110a60d9842918762634910897c885306cc3ae875b0e96200c8ea86411361074600f8011012a1cec21481b3146e098468082770a76008c29b8371212a513c13683371a32054435981d111ca237c47888f9048623a2214d1a1146e340468e894f0852142491489968a134754401875b1a4a490478a8d048853340468e8d210a1213144ad8429129514262848d25862230f2284c13703664b5c3ad88030a121c6c8c54d21a2fa475268ec37906fa0fb42ef8d1d13d6105c4d84d1d882a107c4da473b9a0222d400f8011012a0de41be873b07d9232645581f511791cee2dc85df22c623248a788c483a300642948531002213e41b781d10e76019c2cc9423041a4cf46834d1986fa0dfc8e484b503421c2c3764d1786fa0dfc8e484b5032a1bfc1b64d15898a279a688c01f0a6e1c2c353825d0dd9342e0118019003e14dc298945304ba0544106913f033206b40d390771a0f0b1c82e442986fa0dfc2144d05931204d48e44bcf8e6a0cb49cf90c28c9b) (ReplayFast.packedGroup 6 0x1f344e0813909960c8c0ae43a58a7614a432e83f10c9a14dc1cd844d091e0de41bd837f0a0e0e9229bc3f106f6193429d85290cba0dfc29b464d87e214ec294865d091e0de41bd837f0896118c1cd83b3074a383c08e8dc08a6f0e6c7e545078766384408e8dc687e30fc428384e128b214ec294865d06f20dfc7da83f10a0e0df41bd8fa70c9a108c7d2853109ce14dc0e889b11f5e0e9c20d859b1b7a019444145378a6e2fa44d8453786f60df41bf8c7f0d5a222c29b89d08c9b0dec1be837f135a139c63f81d10d5a277c4478537883e2752283c3f10a0e14ec294865d06f20dec1be837f19b251647de8fa71f6a128c4d681d119890fc6283853b0a5219740ad837906f60df41bf85370c9a1b0436f8651119e4ed42648fb31f42108c1f889db0d5a26e236fc37906fe3ef47da84a31182134c9da46c18a7614a432e80b502b60de44cb89890ca2131c7de464d8a7614a432e80b502b60de41bd837d06fe1f343e7899712fa19447d345378a0e14ec294865d02b60de41bd837f0a6e3ed47ce865107e226e463f81d1113610744fc45378a7614a432e80b506f20dec1be837f0a6e3e9c32684ed0f9a25f44c68c7f03a221f420f89908c9b0de429d85290cba14dc1be837b1f4e136411e86c1084626b463f81d10c9a223a360c37906fa0dec7d389a918fe0744445864d883a275229bc0b502b60df41bf8651132e1f344f384ed08461d62283c53b0a5219741be94591e31140e393850287e70df47e942ad8d4e0cc474940238a76008c1549222852b24dc19888fc816b0a5405d80b4852b1b7c45340b58dbe229c4a782951286056c406853b0a5202d432e82ed0046007c29b837906fe1944266850921be22d40d682ad04be3d3475e82ef02ee3e4a14ac4bf02b6203438e869d0696123c45a82950a1627144b384f10a0e22f40d689a50c9a249214ac4bf09c20a540ad880d06f60dfc4a783f30cd24fc21f9c509035a138425f86c107e624a42fa85f1135a07444f146c18a1224ec27886510e3a1a741a5848f06f60df41bf88151026204469e88091076211c281868d0d861b0416b83110636183c35692db0e7202240498a1e87e714240d6837b06fa0dfc1f986ad109b24b44f6892287e704f4284893b038612fc34e81d107e60c448f543f38e72194438e848f14761b0c0dd884d10a220ec40487af0d1a140c8a682d707e64c9c44145098d3a06f45fd4507862e0b6c9954295916a20340ad848f0a0e21c44e8875b13be25c40c7c509031e0a52438c8b50a0e228c4a34507939e056c406871d0d3a0d2c247850b138a27044de8967117a04f44d285070f7220542fa8925035a0c5c438450790121fb43d785070a0645340c183f108dd22f62478d0118fe074449288871392491c2f89114916b0dec1bf81f5091e227e250889e9147056c82b894a90e30b6c3de480d816a256a3b1c1f509411d6611e89da8dbf250c29d8529016a19741bc837f1c56054c69240b58ece02d234fc44f1a41190648e893303da235a285c15b06f60dfc3b140b5816a14161bc837d09ca34641f640b582b6141432089df016a243c04589df0d6a142c5f8893a8a17123c285888e816b1c9c247837906fa176c0e889ad0d3e223c04483ed118212fc09b831901691a7e24793a91002203484287bb27d606b49f689288c8314140ad86410eb6176c34f84f30e620bb41a5837906fa0fb425f84eb0dbe1ca44628759226a204236fc37d06f2176c1f684eb138a1cc400f801106fe24ec5ec8bf1012a4c9c906811f0dbe38aa320c6411285192e388940b17b119062ed853b0a520dec1bf864109d62f64a0586631d351906260815b20ae1c9c0e885db0d3e13cc398834b091e0dec1bf8641119222d445e81f51156192c0d688a30c9b17d44088801081a140a325c7271d1e2014400883b10224c742f4864a8c83123c3208e1b035919060ad905703a224740ad87270696123c32089630bea23a49764641891e1c9c1a5866f25da17d449f450592a6252c282894e8a13108c9b945058a12056c24785050c8231fc32685ef0be226944919057098206b44b182db19ed193632689428ec719b43378cb48c9b142428286410c9a104c34f84f30696056c24784c10a06200447488108c9b31fc1a5815b091e269482b89630cde4bb404488b48c831a7c279834b02b60dec1be837f110e415c260888b0c9a19bc33f88111002190420986ad110519fe2f785f1110634044384505827a1a7c279834b02b6123c0dd841f248e200433f866d0a0a1d8a33fc48f248e2004279815b06f60dfc33f89bd03ea259c3378763902217bc2f88a37134919fe2479247100213cc26087630cfe19bc40885ef0be226a468089268cff123c9238801037634b44088ca70cfe0aec3e381ad18751d8e2479247101a20040dd837b06fe349c69688110cd2122407987630132026c6954d2d8bde17c4695c9631a0230ea693c48f248e20040dd866f102217c448e81ad05b60aea496c5ef0bea24b25e7c37b06fe19b43378bce8c2f107c30b4d25804600440784d2186f20dfc7d484631fad3476334940a8b0749942c14d19803e004427491af0bca025267dc58d05ba33ea68bd2d527b12fc60e48bf097d3103420c89b493eb14ec0118537065a2fa44fa90c09a2b0d2c1a789209a231cd49934d0b8656237a683cea11c6a))) (q (q (ReplayFast.packedGroup 6 0xcdc0ef875488db077c220c5e504e910f638f873a8503053c1404429802201f489c440b892e178a00cc01924910fd614e830e87e715c411690ce87e311c454743cd86160c1c2d99158874b0294060439f8bfa1e721bfc5570a9239121becbb1083e28b2071c829005a038a1bdc41b14590de601b806686e323dc02d889886d7115c2208fb286cf114c228843d1f690b8626484d3099e310a14ac31d173d0a060f081df0d620c3a11ec4d10d89089600881a7015202b40988b9d0259086e3968c8883a3107c8f041ad8e5e345a0c1c26d2431057608e8236816b177c13a40438136105489193a880471fc43f3401f8e161b9a00cd0110fe9004600880190086008c2ed923d10ea010c01185e5003e1d9c0e380b5085227d205ac37b06fe057425081f50086176c91e893b02b60de41bd8db3024e0194a1282df11b5008e011923d06f20dec9f2402382ba0dec1bf864b070a010a00fc0b5126d00660448011803e0044021837906fa13ac1f6401182ba010c05a815b0b72004443e88930bb647fc44b87890cfe18440d6401186fa010c271815d016a00641bc801106f6060c91e84eb1b6601640338023130226344c489910982404a011c0430a521a9c19991ff2446008c3c4931f24021c0437341838bb6010a00fc15d091e227c00f8011012a010c2f2837b06fe03f424487090e02010c29d85290306198c372418384c2010c05a829482bb1414021c1d106fe0df405a89970f9a279c4a1804313b6108c0c1815d06f60e2c7e0404383a2010c11e89f083a30744140894302b619440ae853b0a521974170823d06cd07460ad818309ee1c7434d848f0a7614a432e815d1286194414084c71a8a0894a09884705c20fcc1fa88110cde19b40e88fdf043608f44b44281844a250c0ad86510e3a010c0c184f702ba14ec294865d016a0dec1be837f131a24ac3ad87cd13be504c7e388471a0a0fd47e942258086250c05a837d06fe089426389d7044a12fc4a184c70d6e134c0ad86510e3a060c27b853b0a52197405a848f0b0648f41408bcf13c617bc2c38d631a790a061be837f0f9a13744574225844a074629d85290cba05744a1815b0ca20a04170823d06ce1a6c0e84367830602d41c5837d06fe26120e8c53b0a5219740ae894302b619446a283f303060b841fa871d09ee1b0c42381d110210b861bd8fc6844b0894140c043129d089629d85290cba250c5ec821b062200641bc853106fe08940d6893b041e425c174811f0c82375210dc21b06220894668893a844b0c8c05d88a684370dec1bf87628087010c0d6848f02b605744a1895b099a140c401883128b21c9c67e86c30646299c04988a68087123c0ad815d1286256c266850310021c9c0c184f700860d240e88cfd123a17d44084043891e056c0ae894312b6133428188051076010c474868c80870dfc247815b02ba250c4ad84cd0a06201441d94590e4e14ec294865d06f20744344804321fe235c112821b1b063a7408e8dd48087074449d82112346010a0e8c8e902b5010e0e882af05c2056c393848f02ba250c4ad84cd0a06201441d94590d12060c1f7884d03a20abc40087d3210a202427b853b0a5219741be837f0f3e1e843bb87cb06ce1f341b58c9d102a02748f991a90d360f34021828086d70dfc1a78d551252108c61d4367816a056c1b888651a2a264440a85850b021a6434b852083a302d449b848f02b605744a1895b099a140c402883b10121c9c0c184f703a20d34337868d05b60b740d6893b06ce33f440a43678bea135449641d186fe0df43e6848f02b605744a1895b099a140c401883128b21c9c4b6869b0d8607440d68323064222ac049890083a3056c393895b1286123c0ae84cd0a061a6c5ec88090a02060c27b837b06fe137c48f85f51a3a20520c1c94302b6060c0e8865113720e7c4f841d18306057405a815b06fa0dfc1b3836b131a24ac3ad89f103a21f3438e89eb13be16f42c384f30d3640521b5c36706d60e7e680815b091e24bc63f81d1113627e42c387e286d7056c39383671a02250c0ae848f06fa0dfc2668503100a201c41d882706d631fc0e8839f0f9a2f3c25b89e2873f02d40ad89911242286c43e436b891e056c0ae8943099a140c4018831100a20ec393836703061a6c361831117b2250c0e8815b091e0dec1be837f2816128433487010e2207d4344868d081625d416b82db03320dac49d43678306250c0ae80b502b6123c1be837f137225f44d8871d0f9a13c42668503135a2014400880310121a6c3f4883b0fde20c4a0986c306220d9c4b1866d08460626236818922550d9e38e848f069a19bc34488150d1a183416b82db136a0da449d41839286057429d85290cba123c1bc837b0306074491e8db31f5e4e1408e869f073d060e4a1815d0a7614a432e80b502b60df41bf89b912fa19443e68fd7135a108c11e89a882bb02d40ad848f06fa0dfc00183a50a1626044e687cd0e3a270434d815d138a0d9c4d284150306221c45c808b246a0c9448443679a0222f41a7892483071054044888682bb08f41d289cd06f60df405d88b902ba26940e88e9513921074443415d800626f41bf837d016a26043e689c10d36056c38e850b091e0e2c20784111392221c1b38925069e17d440a875f0fda11bc997818312ce057464d893a82bb0dfc1be80b51302) (ReplayFast.packedGroup 6 0x253404585df25ce21cc4a8894112790c5e19188a4857307847604279888224e20c9c441127209e404580210326160c220853d03c214ac29c81dd0a66077c48c89030a0e1c8c7398cc11c6e3a8c0f6827b042623fc1ad86af0f62242c938866d122909e60c9858308820ae448c890310de141c39181b9149a330413c42b988820ae404993068573005c0ee800f1ce638dc10a80671b19064e2c18021069e07840ee81df11ee234446e83170e46022c4368e7319823a8c7608099037213cc13d82f10f721ec40c9927101e60ae433482d511b1141e283890484f31ee43d88021069e07840ee81df1ce63a8c76081ed04f609e417888ff24e2064c3349324862f23dc18b88dc8b33024c456458392b207840ef830702862294010844103c2077c18381430b0616642c085bd03da0a04191899b0996178c0ee85ef07d639f22f7c2ed03ba077c7168e6d1d3e0f8474b90a70efe1dac1f38c6f1d21178e2208323120a077c90140698c6a1e0403445bd92be0c8c454459991c20c8c44e4583888200842de858303da166446845bd83c2077c18381430b020a044af858592d62974454458383c2077c1838143050211042c185850b3307840ef830702860a0447088eb113a1c8c0da81608b0b1104176828103c2077c183814303ba39ac09a80210b0a22c445f872305b20d6c3dc87b10f5e421489d8599079645322ccc4c7116d16160ee8e2903be39ac17685851d1a166474583df07ca3a2474390a70f2a31ba2ccc1e103be0c1c0ca83090dfe0a0425f84d10996145c4ee458588820a040f081df060e050c9018583920a243452e88a08883110404588fb0a5614e4220920d0116179c2a4458183c207740ef8309060e1c248b0454983be4fd229dc5b903a1110661e84408a5314844544441888202d484a894d0a422354439802112a2056c40c8930888342544a680210a5614e40ee81df0882179c9fa88d1123221bc48987210376107c8e6908923aa492c25f88a1121a070c857814509de05fc08d94228a4307840ee8c8e88831484294844100b62342294c00f002e019c295853310da166c1a44521a12a25342908721001e007429d8529012914ee010853d0a5614e4299886f013206ec20d80b90e96201c921849d122914a60f081df1a16003c00b8067126a00840ef831b0476361a290c00f002e019c0109095129a07840ef889912320dc420d82671a16265411d8d888a0300840ad8951126216240f6906b0ef6089a252c2151b1902d60ef80b48883098400e800f23da02521fbd0e711b10d3647d8935063222921a4c1dd28450a4e1308267803a03d600780948043246c01080f50dde148414984150a76225207ac91b01ea1bbc4394243899a221207ac52911aa246c07a8939269249aa07ac021037613c448d824303ba077c13380f506924894608926b05161c442f4809724360d344b0434984ce07840ef8ec505de3aa207ac2ed06b2077c149853b01ea0c4418b8501088227da07ac09b037607740ef926b05161c442f4870b0342069c90d897301ea0b6c4f940f58e5e0d243de8e6526521ee425f848b0fb20fe41fb8389078a121c25d89d313c219c407a84a484cf246c010826703c207740ef926b21160a2c38593b7131d0a4e12181dd03be422c4d942678376090c0f08267220a4894608897b050226ac26284c31166488c4db42678486077c188829312f6099c48182750b72453a133c1df229e099c1348e308043008448d8243135e14a4476853b13d217bc27b81e103ba077c377926b0516224429087110e061c2c04b81a124360c3c4b7898b069a462c4ce434d869a07840ee81df0e5a06e47628ea91cee0bc415ac2f3056a0adc87b453b83ba077c8454529923607740ef908b0a5114dea1f833c8a6319a416a45299236090c37785290a62148444a8415136514c62958533042207742cc8aec8a53246c3778211004207744f4852109de2bb2290c0211236090c2948521112114a6010891b0486107c20b89ae8a43104c440450b83c2077c9804507862e240a282c50511420c54481450586260c7c4564503920a268418d89788a03244c4cf8313131d086e16f858904350a4e0f081df060e0c240d0870b052513ce18b8a4c848702bc3038292804302ec010418f90de063c4854021923649ac38181df03ba0a2c0cc80210a2d063e48387d511fd008648d86ef24d607748c781df21160a2c0cc8711243607840d0870b061e069c381853d0042005c00e800f097e1724245915509b210e427985030a0a02541f5826104ea0c440c789bb13b2260c43388bb0486274a0c7c91b24d607740ef908b05161c4490d81e103421c2c18785e9031e261c28088ac831f098427b891b24d607740ef908b0516025c388921b0696063c46689f712ee06cc09b841701ea1d920c7c34b09ee246c93587112436077c0ee828b012e17a4845869d031e26fc4e388b712ca04f438f81b322e9063e48d926b0e22486c0ee81df2116063c43488bf13c2090e0d98242831f217c0c7813d0fee22a43b092668a0b226443b887b111a22140c788888a0726dc4b089a3134e25ec0c789aa8a0325744bf898f132a0d34338871f10a9063e338818e89e71c449d244df883647a226ec41b220905860ef82750b72058226ac1e103be0cc487744b783c2077c19788de891f14f4295866288df)) (q (ReplayFast.packedGroup 6 0x13dc45281b312b202d4188834f02b61c741a48347068224e413082ed050247744a487b90f621ecc34d84cb17aa1ebc3ec9085102220c4361854d22ee46a43b685670cd607621a4d1a317be23543b083488f4f02ec44847a1817626723cfd03113151e7605a8311004221fc4cd813d12f11e562f7812a8f17014c6e24781899650ca2dac07b0b6a096a3bdc0ad0049021603e80850bdd1d9e9a5901928c11d9620b93528ec712048f8867305511d86299852b0b351d6e5b18b9116ea10945ca47598a8221742ca4011802231aa3aac0111685174e00885d28ea300448e5424b8022092a39dc011173905ee008817a8d53004435443c980220f220a4c01102911cb60088d9e8def004490446e7802250ba36fc0111c2d1b1600891ac8d830044a0346b780224f5a126c01104991ac600892e88d5b004443046a180224bca34fc01124091a5e008924e8d1b00445d4467f80224942338c0112271193600890628c9700448554643802248ba1b1c01106c5190600886a08c6b004481d4613802243a2308c0110ea11836008907c81ff004407f45ef802240322f1c011201d009600880248a8300442a0448f8d72146a0edc1db03ba508c7f9848f023617ba247c1dd28463fcc08d8dd283b70774a118ff31926123c01081e10bc607b4306802d042e3b340ed8f3e8c1b07847228e33203639222f1c02103c207740ef8e251cfe39bc7348e83005a18cc06292ad0d02178c417823b262117be6e882171bd9179605a84d5067622b22f1c633250516f616e815a8b3316349994585929a130c4a445838e1618a229dc1a311e10ae60f081dd05d60ae429d436b88a60daa0f9c44503e516062f889ca8aeb19bc67d455786b220922a4c32314b90aee0de82ba86b7152c3ef4285850a0d6a29dd30501690a8629e82a087eb051c1fa44338c8610ca298cc531921141e0568c388a0b1a949c445038aae1bda274c73920a912ae2a5946a892303e4a32442b89f210aa0c1c06f0305000e0018cce88db004413b802122010dd616b90dc86b716c481f434d89221f5a0ecc1d906e90a8633a82a085e715d46e742b98e120b5210cc0231c4a38d410c8d72856f077c15ad4171c7903ce05a833b03c2488c0798193804224d40b0c23b11f503ce108801703ba077c00780891c5e39a410a80671b0902d601081df056e0d6c8fb80b501e602240c940f38326058484880f2827b04f45e940f383be0d3415b82b908da0d6c010834f03c207740ef886f1226241404c85f103721cb48bc8ea31ce633043d882f105e61d1415a881101e614c447f446d86b60adc01081df23ed0ade0c98089056d11060529016856f0adc2368441062602d605a88fa8883110449c446d83c2077c0b090ef056e11b448185db27e911b60c9815303c2077c0b090ef0b310ade0c9816121220ada220c1612122064a15bc19302c213a415b443d85b6056a15bc939056e0d6e0f081df02c243bc49a42b78042077c189894d10e623ec4a882b7037a14ec13a43178372184a0c9c317003a003c04a8193235e05821a6c2750bca058215bc72b12a1064e0c981610bca36040c9c8fb032607840ef816121de008411d898b03c2077c0b090ef004208ec1a681df27ea07840b090ef0bb6263c20c8eec832705848e982b703c2077c0b090ef062e064c482431788da058215bc26103c2077c0b090ef069a10f211ec5f10e56424c3c58616832714147514161803a003c0b08261062e025418b8193097e0adc11e895902c21104010835b24ca12ac11d8979115a263c4c981b50be216fc2c38612895714ac29c816104c2179c18b82b7047a256422081df1d7216fc4c788c7133e471491391dc86b70c5c0c982b712b20584010835b115a13444c5443d83be3a8a18bc02102c20c5c1adc23b03be08f4751431782c20adc4ac819304c214ac29c83170bce46f44c584cd12fd064e0b081df0a92110415b835b12f2064c11e89591de6139c270898b130e06f45ea435b847a058401081df0955064e15b823d02c200840ef819323ee22b20c9c193056e08f44ac8161088200841ad8979047604dc8e387a90f4e1e8c3af878f108e510c21e887f133e45743b6899886b70584010895923ba1ec43d191c7056e24d20c9c2b7047a25640b084410326140c220816112b208f415b81930042077c1ad8979095708ec75b83eb062d064e01088b1117e22b434d823b245604f40c087a90f4e1e8c46387af0f1e1ec4255876d03260f1462888b28a07266c4c3872316190d6e09c823d12b21c8c0eb42b7847a25640f081df05020c1c2c08143056e161428381e103be0c2437f830702860a044ac835b097e4544279c50309a213ca1adc1e103be0c1c0a18161056e2564391813506121a5411e81d706b615262dc93f486b71c8c36288530f760d6c16d88ca8a0f05840f081df060e050c1494503917e130c46144f38996277215bc2b7062f15240b042b783c2077c1838143088222c44ac82811336132c2c0895f032a04d418486ff0d2a08f4010834f03ba0fac28b8f431d6e3a2c4ce82b704f609e63908858847b25640b08261088207840ef8321064a140c46f88b083271c8c52691dd10d5058647d8279032605845b881df04ea14ac29985df0b2905864ac80930e460b5c0ef82750b720c5c45281b526ba05843d9883112920a0449a869d047a) (ReplayFast.packedGroup 6 0x1abc4a284f50192038c13d92710cd20612071c0b912b21a7402180b50622077c71782f50426085409d8ea11b0a180c08d8eb501c6376a064c1dd03c224c4357894509ea42144ac8863004202641a7853d0a56074c0ef8e691cde216c12082f10be61d14064815b0cbe3a0c31992d30c9e1da207ac2af05d60ff2079c281096e25242a488a48173010c05c80f3114902e600b887301ea06cc05c895081eb054c133404390e6010c00b80b5003a003c07a8959026a24e419c8094826b04d4394815a826b0d6405a831103c2077c52687b90f621d7c3d181c3114a0cf4140943f129204d40ca8f1503ae253425f87330a2d070e47d8021016a0ccc49a922b22d6252207ac04312b203d44a881b3816a0cdc49c8243083e469c4a640f5802e02e639885dd2051010e43980170172010c07a85fb0bbe40a45f3871b1272008405a8311233e106c4a640f5808602e400b826100420fbc05a831112a224e40dc91790f721ec43d790852126024c35a80b5068222941768281079645dc4a4404391aa468c4a891a1129a107c02140b991aa005c05a8311004202e48d180f50656254447d8935032616fc09e823d12924b9c4a640f5a3461ad405a895111f60d14452871f0b7e0a043c08948817302e407a81b303860a042c241c3816a1ad419f41b3817203d449c80b5062213744a640f5803a003c8de809481731ad400b80b5062200840f0852b0a72179c47d8293056e05dc0be815301724b9c88e909d0e36142c0d985f10b7e03d47238ecf1bde3ce41358317018a261c2a584c7205906ce05a83110042267c4f0898f03721bec1af40b992a2107c4a640438d6a0cc40dd81b9036602e402181c2866325444a680210be2340c0ad41d18396122c92e41c383761e820c7c6a5269905860f081dd07ed03d63ce8904817306ec0d988c280870cc44f4401790e6005c208893c802f02d4188802101ea005c43980b902c2010a05cc1bb01321cac2f887db0fa61d3c40088230172491c1e08618808721cc07a804303864b8c00b80210e5617c40c7882b0c320ea43e341c3816a00844db8999066e0ce41968907116612bc4bd418f8376008404c8c0e808721cc00b81bb01ea1cac010818f03a2010c01084d12265010e2df80210be2026439581c3066a460c01080990376010c3ed874f016d010e97183ad25c606ec39583a900850cd60dd8c0e838702d44598999066a241a0c7c02101ea005c05a831102c34f7c91287b90f6e1d3441387f50782160200bc02101ea02d418881610132005c0e1926f1339005e0c7801701ea070c198c0b5004227bc461833506561e7c48841c3802e02ec452418f8042058404c80f5002e09dc3058fcd016a0c440c7835106720cdc1968735118622cc45088ad09f204f411d88bf2862424c35284db078a1e4438c92e1096a1f6423991531175063e0108161013203d405a8311031e49bc4cc418f82c203d400b80b50622063c4a088b0831f1ad407a80b5062225043174161802e1e9c435401790e6070c07a81610662090c1a48021013217c400b8533072a0d3448884e525c2122c2909263031d0d360d980210be212bc8ec874d10561e4c4c94349804224142578978866302d40e1833701ea24e4121c021013202d4188926e838703d40e1824323422532121c0210132182c46a81d989de07748eb91211fe60b9428041c382c2054c1a080b482c303d40b081c30042026405a831124de256405a832d1271070e0a980b5003a003c44c83310129058643986b502a6008407a85f1013243d447d80b50652076449e40f5869205840e1887301ea253405a8243069a0dc4194893486e326644bc84d503b10d3605a8311220a134426284cf12fe0a0426a89e4848702d418888ad0bca0a0419488cd116213cc88241c390e603d40b08951004202641a681bb06e211bc05b8749210a070c1ac80211166090c9f1852886e30d343358938869b0d244a642439162468c44e41c3a3b6256207ac01d01ea05864a88349016a0084121833506560ce40b08899123226544db89ef047606ec3b687910e9a43248d1837082c3090c1a4801d004209dc00b80b110e6253405a832b066a070c1a881e103ba05844bd834d13061abc4ae84f709e219bc4c944f78d36261c0a28782869b02d4195833502c225ec390802103760d32278c0210bea1c840dd84f1069e204440a88010e9213da0b0c93d0042159c3c881610ed9159e0108721037620243a684f78fb24ea427b90c884870d2405a83110042159c440889110fe489488287b90fb247cc1e286c304862262361c0b500420ccc19d84e310f621bc8b7888c8acf02d401085670c5e19ac4f789af06660cec4c58911047650c43b683c50f1a138c3d2922b13b919ae01080b506221cbc8cf462f816a0c44010899913420ccc19d8979120a08eca18876d078a1e3427187a515d2266a2b3c0b5062200842b3899d0e46467a2b3c021016a0c442b393df244a44143dc84cd0e9a1f643fa84f71345159e0dd89990ace25e4140899b2496201c3a592448acf0bb435a80b501260cfa27bc3ab23510d264a88bbd01760d2449e41d9804217d427b88a50366256405a8311069e0d1c1a0893904c20bb4140872323ba25243dc87b10f661a6c2658bd50f5e1f64842881110621b0c2a6917723521db42b3862f03b10d2643980210bea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x852317c9ff146518ae595840d164918661a482a88c0741242b6859a881f180c2078c868c072e9c20c8ba48beb063c0a845f3893a12545dc45e586a21ce41a745dd8296171e0a380248b7b17ec9ca45a99416104420d8afe8b0b36bc1d08f768acf4f94742940e8a8b5034a01453d95ca2b7c5b78ad68a530f8c62842bd83da0b7415e450b86264f7a1acc3590aae0d047684501833246c21e1c35501f606ba184d303061106ee39381bb00b60f0a27fc1c7014606ba27ec4fd0832103c507854515fd13f65888a11081a151458044fb8aba166a27cc5591e8d13de0e580fd27b513ce028804d035d13c61af84ef82c606ba26ec4dd09de387c22e8e0489df11142238e0a89bb387471144db80ee06ba0f1c55103c5135656b815b05b62b6a04dc09b0f15026604d8098898b026c3ac44c38136516a25bc09b190112be04d8c84894f026c2d4446f8136325a213c09b1941004604d8010847f026c11f4407813620720c3c09b030d0fe604d945487ef026c97843ef813646421e7c09b0dbd0f2e04d93b2878b026c31f43718136511a1b2c09b1fed0d8e04d913c86bf026c97f4115813604521a7c09b25f50d3604d89568693026c322433b8136307219cc09b0c99035e04d80d6866f026c1b143358136101a023c09b008d0cc604d905c862f026c82042f581362172178c09b21950ae604d9060856f026c31540cd81360332157c09b0e3106be04d81ae852736eca134281813618fc990427ba032447a120c09b0f160e520ecc09b03ba1b1c36885d12196150204dc09b0482076427e84ff07360ebc62a90ed1a51090612084f909fa128466d424181360e741208ce3076a026a135c049045a43f204dc09b19be0f9c6634267883e2bfa0ecd0ed03b1090e591932b1655076666d824303b2338c1dd8c5e83b30f3c0ec8c5a84870f041d583bd19c609061e78d22842b173431341f18456171a0ecc3ab0746317a034c2ef00d1075e2aa8d1a83872ca459584c3166106960629284833b196428f87e0816f30dc81a409ba1da026c05b819d19b5064e0f88796813702dc04d84f909f630a209ac2df17b504062ad8c010cc5010e0218c04816f02dc09a85630202112455641359aae040605b8c750202344c22890ed1a95040605b8c750ac6040493f8c82820302dc63a90ed257102de382870d097e040405b86e28203026c08081d719e1040627c84fb05c2040426084c71575040627d84f905c22ad42668ab2816f026c27c84fb016e04040c98135034a070c17084cf0bb631020e1c4f909f6103455941a58982131c2648abb0bb62ada09ac135099213e427d84ff154a133c6094193816e040427c84fb09fe064c26484cf081e304a0c9c0b70202026c207813589f213ec27f8aa709822a92080c1011a8231e46a38461034904062238d46816f026c27c84fb17622ebc2628a88813713e427d81d90136133409d409b8112040427c813501362f3427c83391731026e27c819314660c4427c84fd0372070c04d926d016e1bc43a487d307f20e2c5dc41c389f213fc5d2419389f213fc0c984111749064e27c8a32826b076404484fb098228c4260819308aa04d408084fb09fe070c60a833306722f9467a8bee83870404188809b082a070c260810109f62f1c19c8b9683b3075c044810109f213fc5d881d917260ce45db41d986221cbc5d08cad1459075e27c8bb109f6074e2618bae83871cbc9364193832631ca0d9c5531bb24da20d2cc8d088e117464184a718f9067627c84fd093a1254611419382ee040209dc4c7178104d609d8135034a131c0ce8101062212fc38a870d0e0a13e427f808f0112024c50e8b4116b2064c19c8b3d12822d542ed86e318ea320c22f8d130472318a09dc19d020231e409d833b0326335209dcc79026a0694263819d027633520d2c1b3033b04d408084fb099a13045e3833b165104d627d8baf026a2edc080833b164d04d627c84c3176104060808135033a133426084fb178d06760808135033a130c5db419d89f62eba0c9c4f909fa13ec5a68b5308462d1209ac101026a04ec27c81b3098e2ec209ac135097e06740d2817f18f2350209ac101011213e409a81b303262ec20d9c4f909f62f020c9c4f909fe131c60d841114c904ee27c84fd09f630fc6218423186104d627f81350982130c605841514b104d627d84ff026a10548a0413594a2133452f4101897e06740d2817f18f20224386870509f213fc37485b907c6176c1f48101149613ec27f8d311a1a350425184451806309c8a78a508203069425f819d0e1a1c1437483e907c605fc63c84f909f604046988d0d1a82128c2228c24820312fc044870d0e0a1ba42ed84f909fe292a07ac01300cd03ce39891e481c7192c3a840c9a34a509205cc5cd0bae150204cc0770242399a021c415082e30b200ec0c7089a109a00bc7630202120a007c00f03be077429c801d0a56008402180b912b2005c47d8099126207b47348e25032609941408e811292179c1f58095237a39f4261894c8133005c05c8043042207840ee852121ce03ec15c40178192005c2908930802f21cc05a80c9008600840f680990422005c0ee85bd1ce207641b290b48193098405c8959008600844398211016a0c440ee893903721c8c52687b101e60d0449a815301ea1e8c05c8959004221cc0f081dd1262) (ReplayFast.packedGroup 6 0x44dc452407d8f020ad493c88a509f6270c03e44fb875e049c47c407d8f02228413e84fb00fa0d3a27dc78105c60ad427d807d20524c4c32c839b114901f613082e311424fd43b0873100fa0d1a3c0c2e328ba0984037915925be17f427490fb0ae243ac2ae8781262a21bc84688a907663b9c71c82691e0d22a66b98d9d04d236323c0c0330f011f462f78025019a04b23d0c7a10fa22a4c18d8aa0914f3b4471a82691dc51d7e04d875f035d135626a815b05be3132452d3f71e0d0e8632c940127ee0e84a0f48a1994a33941328c90913b15b433e485f840a0092396c07704ba096c0a385fd0e591f46189832115311e8618f832506322f8a171c2e30c4a01941f4940e85c70b8c03283e90b221ecc44e42e38f4208ac87d85910b260194171826127ea4a942da8c5110be1f44450489b9ae60ecc71c485f9dda36341d38ee9217200241d987991dcd1e8603282e3016a08dc11885930b22226c1f4861f0c3a0cd49b688a30f42173442f48a3a56e500a44dc065046e164411882e31135227ea3094029137226c44f83dd18a25184450c8a11ae638ec1d38e3c914309a46ce8f23074e3c4244fc1eb194622760e3854491373bb46c6889b07663b9a44dc3dd18a251841d38ee891333ccc1348e408e5335cc71d83a11c7112de25b872890eb32941318c9090cf38f41318ea88faf3cc41d88f0085c701943eb916504c20b8c8d1826110ce468c13093230b22164c8d180650fae09843989199221a189c2fb8089010e0cf4a1f81e110e90b8e04482e2912f3c74429cf0107363c323ebc8530f121f5c138489587763c1242fc2d1111a1c04388900690a7217c87d885304561892429c85f21f609844e1889520aa4c544294895845a189242fc26110be4e64422485f84c24e6442f48939932056a448c55111c5223e1e59292820b04140d39016911b1f64168488b83924c22444c7d9106d221e1a790f2910b35a41d98d69074e3e94700844f1f39220e29e8aea910315b42b88881030d21ee08e887a9103060c845487f834e171414840b788c602da43ec5b70a8121ee08f823090f321a4118487780ee097243ac541232619fa439c55910b921c6875924c90df214c82a486d8ab61b2c1f7465f86e2197a435c7db1c4521a62b8836490cf0224866485f90be189a432c55926fa50ec36b86cd07dd218e8ac82b490c331dc81b46ab8ade517a15cc353055e0ae435547d58b6e0f223cfc5ef0f3d01f605e80bf00661a5c03e87d48f971f2c203485f8e624c8a42ec4a70bcd0bfe2d982fe82f700cc038817b0bc6035c24246b3894e1aca42cc7310c4521562f085d10fb114e629c852b0bcd0bfe17f825890a71cc41a342e38c4a1ecc8cc85db0b060d1c17182350e7207343f845838dfe160a428cc57205d213614e867e85c70b8c11b484781360e5a41dc01b016120c61b886630a4619f2417c4f3040d1fc617883648c7319bc31c46cf8d9e1fc2415d2b503324e1c29683648bab172c39885d50d9a1f6415742fb8e120bec1684309867e0a7c184482586ae0a34376804d1025208e026820c8f27004c3c9481d81360e4a3ebc1c70146021c3eb481984c20d1a40ac4712791204e178820c90230b1c1574017a0b6005a406c45f09b9201e26e846321bd1aae35585408f2700243c94803981a19dc2a048018b7e28e23fbca470826294a3fac0d7217d1fc636c82ae8fdf05f480f43d7a45a0f5a3f4c7e908be11847b147e99ec2118c7b447e788ba37e23f1cc2f186a134455747e1957a133455c47df88c611847db47db88b2116c22a8fbc8fb319e433a85408faf09dc010835704a20bf43eac5ef035d1f4e62c828c8f9f16bc2a047cd861e0d123e5c2fd035d1f1e13b802106ae1b5c2e885e1078a15023dec6cd0dae0aba3b6c76d0f7a36ac1cd8da88f7b0e9c1d98f6a8f771b9c37447b3833606ac06047b1818206aca0647a780e602c23d2c7a50f4e3e5c3428f8c8f4f1a0c3438f8e88830fa41f184410f4d1ea60868119035d1e9ea308db28f4b3d6c7ab86811ea50f3603783cd04ad1e8e2bc88788f4307ac65183490596129c2a0479f828e06ba3cec20d0dee03fc0d74793802a1cb2206ca43081a28fa3aac1a1033205fa0bacd7902ea35dc1df8e5c82eb0ec41d98d7a82d705d40b581ae866b02d405183350ea91e463c88321063e2ac219ac5fd22ca466419a82708f232fe41928a9a80a301bc0288bc486fb0df45d944b78bfa4be4019872d06ae02d413884b7028e03fc06a83f306161bfc314478da61a0c7c1908a7880a301bc18b816d00a20ce23c5c1bf0f051e0605180bf219e1cb40a383c28edb3dd46d683a11ed91da62f784268ec71b441b84643816a190a3afc4790725026603980988eb304843a7c10f035d1d2e20d8b988e5300cc024915900de14b439482568c87190c18647498a524c6a3a2c123022206ba394c0b5004a083c0a3829d07991c6e37b81ae8e33034401247158d721afc77c470d87960092361c5ef208510f658f843d164519ae361866a8973052425c4705a3a22d3a37dc591017112d635484b48de31c0438886268dbf03dc06f46c3a75a10445a0466b94322872334c70f097519667538f108c9f390c75782651e7119362aa90468c8b412c24745f38be6056a03ac07900ea045231fc73918410af633782bc8c67239476e42158bee)) (q (ReplayFast.packedGroup 6 0x84e1098cbc836f06dc85644ff86ae13fa05cc0b90e5b008c00746ef8dde003a178c1eb05e1185e39586168e431324659470da8365022126c1e104991ba644c8ef08d431c1459f469788a21a5a214c4290fb6319a214cfb71f76118470342dd8046003c2144135826a2f5c16e8bf68d2f115c43540198836006232cc37b176119067c38f6d08c637f2319cf5d1bea118c7b2462b83263eaa07ac00b01e917969b3872117fd03fe168939b01fd171644681dd0599169e438859a8a8b11244068fb48a530f1424244fb960e169c57a40d981b206ba109cca3042632420afc95502bd0a5614a8b82896b1c5c3504441878a12d2135c26b215110a6309887c80ef01dc12f43fda1be201c87c84dc841f155c57840238116008c1fe80652756083c2c98591038e44348cc87b3013e02840518501085200e47fa82310c8203441b285cd0de220da107c02307fa019411b407d80fa083a1d2c803055d008e01181c707fa08a411582e7221a466431280a305e6110203ec1eb194601248cc84f280470e9403e91a300462afa1d2c1c705ae01f429483fd045e0b9c2c883a50f66466412084fb0afe056c5958b23037a2c7c315934e8a530ff4032823487fb008c03e8abe874f2cc43748b2282f71f241524023842205ec1fe80230ae20c0662583a6804705ec180821107fa270c03e802305b203ec169860326c642f4388855918d21282011c0231c690c061fe817b04220c042b885c5074f07ac65181c723320e9a180c21107fa1d8418080fb06aa43ec0e3817b074a01f488683cb014242e404380250a5213ee27d94028a5342e407d821128ba4564294853b04fa1bc41fa82d520d2502a29dc3e92805129671b84a51ce514a60e6941c86030ff4108876118020c040bd8531038e09f429488450bca184c2ae85448a530844175430182f60ff41f4861d0422187c18044b78a762cf21fec17b193e0ff4108934b02f618941f48db287fb05eca11426b8e12200a0bdc06100ba071c108817b07fa09aca2e945122ca028c39683c287fb0ff4108817b24ea0774030805d096e03ec294863322ca028c27f80770d5a0cd434b8151209e036492b82d08c6712dc0bd81dd07fa08448c3852d0a46222407d81c700ba018493a80bd078603643864529896e03ec1fe821102f649d40ee806100ba071c2949165014613fc03b87d08a5308440bd81c700ba018493a84b701f60ff409681dd230e148c296888901a21c3225bc21102f61adc930805d0a520ff44e1807d041a0b643198579022212dc76e43fd821e08440bd927500c21964135945d07f919660bd812700c214a43128d6527fd14a629494608c67084493a806100ba0834103852d07fb459439684fe82f722ac93c83fd0b5618cc0bd874e8c67049c3a743fd87fa497c093817a87fb213c1fe817b915605ec4e1807d0c660b643ea82e28c67044410888ab0c060b4c2ac86f087fb213c31988ab00ba213c0bd90b9042251743b0807d169e12dc3809007079105ee4e182110ec249e487d806100ba071c03e90f102f617fc23b856f023a11c432c915b1c560ff2427c127115608440e3805d02f642e493c874e82f71d840528c5121e217fc42787010e0e05ea455c07d11561c442fc85fb1fe6049c99d8c9324be2d3a455cff3024e498403e8853839a393a294c5290c491d3e3a788ab10a50ff659a8b3b07fa2c7245bc4f3041509fe6e882171ba5068e0a281a2813b1c7404e81ed0d3a09fa45ac1ed163d1f5693c931b1da60e6c76a479f86e248420e6c1cd092e126c5ab474985be056a382ca8106462d72374c32314f51ace38586e88a774dfc5ac41a3834614ec0a186b28d3f36bc7c683bf1f01190e38487d48b8f035c21c4537828e1a7a25bc48b0e090d0e29b834680f30f0c03c869e85b32ccc59f82d9166d0cd61a988b4863319ec250430f8dee0d0a186c1eb04120bc665182f0839b2d2424e8b4483830afc1b9830e817f2f7418c8a9a80fb01f42ed807d017e0fa4a01807d039a0c3405f83350f1212dc3d99199241a15bca06864303821e8219ac61f0ab243ec2b88334896f073405f8d8d00fa0fa477383b31dd902fe18681cd241a02d405f80bd096e171c43a808900fe1e8402e80330f3e00922e3c07d07d207347738eed0b8e0e6c77445c78e9201f2186c07d07d2503c0e6920d016a01f40198583096e0fa445b808900fe1e849f2830d0096171a45bc07d096e0fa40e68eb11dda0ec477344b7817e073403e82610f1212dc87d48b58bba1d12334c1a30cd122ce91f8a7091632a1c1908a90915f0c6454348ad86260c7c54241db83b6239a454c3c11b21206626784cd14f10a4e149923a8ff3122c83f8b0a8cef0ebc1da8d4287f30fe4a2f85408afb19dc2be41cd839a01f41f18c5107d2176c130881926451ade2fe87f883e73b4c76b8edf1d7e3b6c0f98e348d431adc01280d70d4120662b391be8e9f3c2c77e839d1e390b8e71e8e7704263b620e6c07d1152206430f81cd0c3a0fa41718301992a500a0e6c07d039a187c993835105c6098405e90f30e9e0c042f24819811222a440c48ab875e0e8c77d48a98bb601f603e862490df00e41af478194ee29b416d8a6e8d8b130455a4659a6c60b4c362805300e231441cc44fb87ce49921a1c5dd06850e9e27f911680fb0b8c3c0807d056a50841d383b30cb2) (ReplayFast.packedGroup 6 0x922c5c7310b15015e2f780568e7b1f6482444d19116134482486750ada02e437844d1846213542684735811a0204370c5ef218d136e03984da83c7146c82581e28d5746743b746879bfa39447b680eb1efd195604780830bdd1916086861b87962f12301c0d107ed179e5308241072a004c0a845c3940229442658a588b17008c00787ba8b0b1b9c82645738c26189a29ec74b145106b656681ad1589090e77c8ef70d723bca0e1cb210386090a268ced309a2362a294cdb5145114463f48df30fce37ea268c3b31db1124650b81ad1439105e20b8aea88ff2b245848af51606283465b8afc882f0c8456d43fb8d5615041e4852887f315442e181e8872f157487543398bfa1fba18ec5851edd0b662a8864503c90a4e658814c81f310545d840bf952e0c72028c0bf01f20a4c028836f158a2b4483790a511ae072c1e18acb1582125416d8edc84d70b6457b418b8b162d6a05fc051017e03e4a3183e5241503e602887570b3902fe02881cb026203e446b80bf025e4b1c19c88f92842062c1e093fa831701441b7859d0e6e17240e28511068d057e17888b682b311fc3fa40bf817e05641f4920a82b302d40c540bf816a01440c587570c350216a30865480a3234455f80bf02be021402888d10dc21b741f48396817f234405f90bd01fa2c2c46e8ef11d5a098c72040bf82b24b1c46b88d1214a0fec042815f017e1b74188815900a223441358765162629dc57c8b071426239c58b43978eca201c58340bf82b24b1c46b88d1214a0fec0af8159010a014446880bf01f609ac46d855f240217442e240bf82b2014446880bf11b609ae0af85db010902fe007815f02b2021496388d1025e429436886c70abe1b6c800830b0ba209ac5858edd1e5e3bc45778781099e0c7c05f426b81fa0e941fc87110f8615ca0afc159010a014496388d102be008c24890bd082e50ec39e80fb01fa19f4585885d072e15846dc415f82b24b1c46b88d1214a0fec1358159010a0144468812f01c2057c944876484d70564042805111a204bc070826b1ffe13540ad8aeb0a7a2822135c78d02be1e942af92ab0cba18dc8548b0b1de1057e3c68b1314ee2be458c84d102be48920acc1c902b21cd483b41b1807a0d7a0acc88b010a50ec0e4813101f2420402888d10ff20e5c6e1408582b206fc098812f010a0564097800f02ee234455f818b91b24fd20acc8df02b22374471415991be09ac188860311a205645668acf14d62b14503915f099e2b220acc8df0c06003c097826b0622014446b88d101c2429447284d5078606c43438b1315f229dc58b8a130bce1cbc91287d50f72062c0ac468791b223e434393fa91cf133c8af48e5862e341a46fc60300a2235c468910d039241dc39a8abf11be19843b248df962629dc58b8a1322f62c62135c60311a2429492a88df27ea2b345688a6b158a238c13590b315862b2424c8e1a91c7234485e80fb01fa238a46fc0b511b1236e3b28b1314262c1c57c8a77162e133c18f915e91b3235c09788db062d180e028862487f73ffc3c588de810b05dc05a808484d72b345628acf140e29ac85d8ad280a3167446c826b1ffe156446b812f00a2180a135c3fb11a209ac46fcb0b09aa3b72135c8d90c3a187c2ac80fd20fe1aac0cd8023001e02e42e6826a91b3167446b88d91ffe04bc02886f1209123661fd88d911a2237c471c8e3159a2b445628ac115960b6c2498edc91c7135468348df81fa1aac2cd855d0e19236646c859c91bb077c46dc12f217a00e403785ee91b304bc46b8023062f077c01c806f254a17bc18b426b878a09aa1fdc1c907f5235e0cc9128908f15bc42348d1852604bc2ce82190ae2312c0988199037e01460118cb900a244fc87e48cf8e922c8a464c8c91db9233620480ad21f9232e71e8d93043e3b6232dc34f0a810b4e3ec82d28cab4d8c1c891ef0aee0b4a081c103102d147632d851d0ca923266cb821f1c8117c62f891268d8b036415546978d62100a2f3cb13083e284a28bc2e1099a1b1218ec51717c20c745ff44dd8d2e10a220bc5350bcd104e26e841314ca105c60d44138826107c52748c785820be40d747918f222d2c59d832314f9145e54b8a9e897b0f9c28b4149829212f2462c6cb069d230e0b98169035d15163b2815a89bb29a46238415183d036606a80d887fb0ff426e84610a89230656d932915c92256353834e888b378c2228de68faf22543eb48bfa74e0dc245eca0915ce107c57248bb96062c1420f8a0c91732ec467b8b92830f061c99e8330915b085c7414895915a225477e48ad875e22ae1da8f2091330c9418f8b9e8c37144452443f98c360fe237ac6f523812236655922c90fb42fc6eb44ada06e12b40fa4077828601da406c3bb101921c66f284611e4921ae8518e46909f11147f5482b8ac20e1a406c3a31e1d201e79a88071e021174797480788ae114c78148039cfa3cdc10b8e428bcf149c2f347df8fbe3c123b2c37527c23b843408ee484cf4d5463d93550eca099a3f7d21f0d191f7e73a82171c710a3e93a804924e6028c14747db9f1e37fc2308f8a80a34ad402841d98bc207623eac31f24d91f4607d93b8844b066411243cf837e0f3a167c8ad059d1f2622d87de8ec309b43f7472d850620aa0ddc41b03751bee39686fa8ea349ac3a8424b8a4a092a308c6ef0c21))) (q (q (ReplayFast.packedGroup 6 0x1ff43808d110a0200e40c5882f04320dbc1ee92a707ce12ec48581c70182029401180b302962b1c7f041c180fa008c2ce940f038e021c03e907b26da03042808039013e028438c82cd00464a9c0e0826b02963b820e0c1c7018214041f383e920f649fc0598525121a4e1c48d408780fa008c2ce9199038e41ec03e87b3010e0b9441781c127f1021e03e80230b3a503c04381c700fa070406080a50142027c8cc907b0f66044c245802307d20f9c0f0849f0f3220740a585231b363c3c1809121266d078616b81e12846236445b837305d62c9c15f88990cde0d0c37541e1958e06b20e0c07d00461674a07807d03820f9c8b180b2838301f4011859d2332071c83d87b3018201f4a0782eb010e028404f83e907ce0f341a3833d03c21a9c0e043cd816a4fd433f83cd053a4a320f0c2eb014a008c1a3833d0a8a3a6c0c281e1109902ce0e380c1014a41ec01180b307d200142918525278e0c043d89387284613f415a407d838e008c03e911b11de03043d9907b233202840528501217200e494e823110d240dc3ae84d709424e1c8aa8343074e1db2477c1c70182029403e911b014241ec477940292370d1c9fa407d846e071c83d82e7046a23dc6d981c7000a148c83d807c8b6316c411a490fa8ae2cc244cc899099e133454148efa17223da46ac3e3275e405a44ccb5909a629fa42fcadb21b62b923fbc7f7055d19be291944c8b3319bc2cc469f8d3e12222a2c6d5117e47f2290cded0772359a0f6c1ed16f50efe1df8da5076236821dfc3bf07663d221a2c34511aa0cd2207c59d0a890e9e44c83a6859f167460382cf1de90bf62ce840f180e0b3c7c242cd859a0b442bc91168317027c29090490cfe0dcc1fa83448297052c98540b7818e02da0a5d38f0315051e19e82fd028e052c17c885f15f523560ee8ff311a91c163828321063e2af2472cd9b07563c3a034c5a500d1237e60393fb157d0a3e0329273219e0a3c27f852d10ed14de0a5853681bf069c06f877a83874fd40e148319dfa20c478e437f86fe38e42a58f04802f47c400b48db83f6463a458cb931fe22ec244cc8991161098e007802504c6025230cc90f0c3122e65918cf7165503e65d080f9145922be89f8823051910565548abb082a2812444ce2b117121b603580b0909f4ca4595483188b23792377c6ef02b508867908e3d04423b623fcd187111249ca3f1c7e30ff22c523d3c15b16d2124c5b3472d8bbe151a37bc4c714051bbe5198493145d074e14187a68277074c472813b1799098e37b80de80d3098c03444dd891613722d8c1a10e59092e377824a850f16c4143471983c21c623e7c1df0f9d081e007802311dd07060e082068f3b07743ce47f78e0220c2321c7110c8501e60e380788bdb1b5443644f1807213c2064c0c91b65145e555851711bd17ae2f585ed101d074e0e98bb08c57213c3154043a5761fdc20f804290cf219c77642cf859e2e0c4578b22850f0a1c9c347e183f64d8a34fc70111b50a9606c82a4862b29144fe8a3d062a28121dec69f07760ef46d846699f06246c3f044418a5e19a4220491d995e3c6a481c90308c2111c709437980920de248dcf811f0a1a047c349198782364a438c8711e3d10161f48546845308ac11482e7203223dc20248eba0324d2c47544058806101402693ba889f240c7ea844f1c29244e7948deb089e3cea481ce191fae11247f248f19e4a3c7c2238f1a8a8f240c99f89128a0723c4175404782de0594023436b86d6140c72f85471cb924567b881931ca9244e4818911824e1f5a20cc419146a106c5e44419883a1064519490f86a60a92315c62b1cc122ae012877b28d91f5e3eb8f1d11563bf240ed2ef103924363999150921729cc459490985164ada481c903281d241e2b7937c920b19bc9e249038ab230ca145c84305150e4e78980ab015e0e4a145c28b28c2148c9ac490180e6013c05848199dd63bcc2518eee80af015c012417b9a3e130c144817a8fc7206445947e18fc61f8426784d3189123fe145934a9077417c1af883b01e123f6a1b844928790206040808d004923ee45f866291ef08d417392b691e31f640c248eb880a100c0568db691d311c421b461197264ca45d8428b9086518430894410515088e71e8f210446364a473c46d0dd923667218f370446366214ac557052a4a42304c609055d1dee054877a8afb1ac42be401f8e06007a0c2c18505d515f61c6857c82e305c40b381ae8c130bc430444998932056a427cfd91fbe11747d5436b8a0615542a58fbe82a3178c0a880250912013c0d7436786ce0daa0e9c1d3176d0d9e1b3884f08ba2362427c367109e3eea472c4c1099a2f1a459c8b31605238e81782ea91bb1c0446e436b99fe0dac7de843f1fd9237e55d84c7156523763848711074912ce06d84b291b71c243888713074919de661867719ad23662238fb0840b081446c48cf919e2afa46cc0fb079e431a468c671218d2226291852d0a5e34fc44443f98b460fe2462c51f0b8113ee32a90c6826b04d427d485d8026413a3fcc4d314e91346268940e896f12dc3fc8bfd064a2a723fcc321063e2aea3f4d04909a91f9e9188c170a811f560ad8b9905b62dea3e1c15b17260b6c5bb47bb918a456a126c09104991e360e587ea8c1b18343724781813606bc12080a900491d2e04d81af00e6) (ReplayFast.packedGroup 6 0x2c8c21e884e879b069c168882286ab028c56942438bb60b3a052c0250136178c6e583cc8147090c05280a282f305e437542138d763b8a0ebc48511c61c0488541c1a11620ea0c5c1d70382330c0c5821319d2112c669817919dd084e64881c11986084c0c941d78382330c0c58213192233a466e845d03ad084e298811b0425070601084bd06aa062c1ee8ce907021c3c38b81ab0e0e07041f392cb199a405c66e86b9082512f6383819b09790d5638b87070c52145408283548a2b328c0f5811d254e047c26843558e2e1c1c313418b83160d5428a8cbc86ab062c1aa835109a914561aa9001194607ac38983510309062e3898515023e335c0c59299289642a40e8418b8a2a046c0c54515994607ac1198d0f023a017c010800f0e2e06ac383819b0e26196c28a866728de102439d865e8ccf335c38986528cbf42a42ff465b9a1e04741f08cd70e2e06ac383871326de405c329d31b23a217ca074c2030e7900be01780e88ca34f2c2ad863b0c25114638b87030e2218744394437802e10da18dc31b08be1164797431b9bd211446f5431386362e7c5988313171d0c6e35a8b2106360c845c1428780e60a1a322c143066634ea315c021001e195230dc021001e0cdc36046198042235c03981ba8b970e4c9164481811e098a1fdcf511f0a1a0c7c342c38e020b0c30c4367a42e215a149cb270ca22cc2082c75707c6172c1fd861f0c3a1564011800f0df617341e2829311ba041424042938c3a172c1f1859105260d9c1f281d1112d0d9e1f185cb0b2218741498cf30c3e0fec37d8371078a084401183e906ce074407c862a8be306640d3812c8b970fa430f861d192a1d3a2e4c61f110d0fee30f819b0b92335c1a885df254607341f48875197e001c2ed9108820b15bc149810507f5171e2b1800482af087c07540e588aa055c07245b38b3a43ac26845b18aaa00a410f81e68b2f0084a1c4581845a151e02485458066019a29cc1190042191229bc033268203d43ff83628a5705dc08b810b0c3507d617581f520d21aba290c7010e720612285c2570c3113fe279945089fb156c23591188977017442c447581da4b0a237c7010ccd11ae36986c906e2196a09ecb27145a2d945d78bb3027a2e1a059c0b3035d113e04281f4850f486414382ae8873155432981e6881f285402d8abe879b121c24187010e1212ec23743bf806a04b211ec13b116108ee11d823c877b0e9c3d243b98a4e148c91943998e62156c36385cb0c3a1d8c32d43738ab60abc373865e86af463c9df4345a6b64de421c4139827245120c4c689107e1fb43d781888687198436587f6866b0cd43959370866b2c443928b12864b2c6c45a8abe82ab11ac8968154861f2fac2c0430188c6064a17ece4d11a63d82172c7030d650b6e3f188b2859f1cc413e86e480cf008403342cd82361c3214cc2af0586130a0e8c1d10be50a3e0ef85ef04ba096c236842684d705dc77c42598a82225496f4257801a005403341bb808a02c205fc0bf03762a52103c4f30f4507e68c786071021078627586ea83b7096c12b85b32631073e1df8da31e960ee47a241c787d20f9c37541c187d223d20d8c70517fe0c9454f41618ac2151a0a3c903089d036647283a9115102ce23a87f4814b1af438a8f4081473ce435d8f3a811714846f140898aca07e2010c089004101fe338812c80cb126c0ad406196521304595405d8e061c2c3724021804600840b080648043019403081c700ba008438385c919ae0d4c1ab8677070e3594292808b039a096445040658f660086010802302c200840ed92a700ba00840ed81c720be21bc05280d8804301fc032802100ba008c059927d081d008603f81b104ee008408784ff0a6e028c045806500c2017401193310fae455c14783e705ca051c0e782fc836301fc045806500c2017401187d7070e35941f385230a4a073c8c39159180e237c9fd88528183126c31c40b380ba1f5a03fc07f038e01740e0407f8182022c02e81c7241600ec00283e700fe148c29581cf0f2a06c40d080a3116e02cc9fc40c18116017417481e101820fa400283e70ac6073c37583a7077a19a20f0c05d1f8a022c0e381e103b616c443741e185d2076c7fa80d1019e0d0a0edc05d038e4db409541c1a6da04c20c5cca303d608d20b0c0650b39052e337907481b342e47e840c180ba482a05ec6af249a0e6203ec1bd0be10176045805c80f31944575405d80fa049c03280230b3a01e41b7805d0296233c770405d80fa02f403c807d024e0dbc01180650b3a018402e81c7018233843a2915501b2077c29c93fa81b30cd418787a11de9030603e80650046301a03cc07d0222049c250816100ca01840e381dd00f2028c33f835d24e63f6c166407980ca49d40ee805d0d5a01e410690050a5e15e4060848880f3019493a81dd038e40dc04f80d900f21d9a0b0c07d017a01f409381610ffa344401180650b3a018402e834482c301f405e802300fa01942ce81271fe6062c103816111da076c47088f305b6102a0c5c07d00460194030805d066a0cf416740c1838e1ab42e340a196062bd42858af2813f0a6481b408790f208da03ec08700fa071c01181c11a224c9c3fe86ff018241ec8cc809f0142140401c87190316503c2cb93870f99062e0439199038e41ec03e81c106a2030405093270dfe)) (q (ReplayFast.packedGroup 6 0x1dcc85080e506da200c06180c5018e39bc73c863d05560b0c3308305060610dc36982af0eb21004480439d84c209a43c38e8086db09fc712802d28463fcc0938e4f01ca039c401845907ce39d2196c295034a0e9a090c0bd284608447f981210042003c019836d0ac60cb400a844086db0844a1191d70042095c1e980c8865b1d4407187110e0618f41b68184850b00dc2cb825b901a2bb205ec26d000e3fcca118099017a479c12d40bda3ce19840038211284600847f9809904ba0bdc8c78121021e0a1402291d7001e0cb41758503017a158c0644285800e0a1414887ca84ff508c7f9811b04fe37b2193c0070042048c1b14245813a0baa000c2ef0aa21afc2d283270f561eb43bf8771048a00040f4431d863a0edc1d5839d1b510ede7b583b71b550e6e7768ee907363b9a23ac5fb245a23321b3c45d1be10d4602f8128860f00848d381cb001e0d448e1836714b210441838c0a86cf072c1a891c309b20084007836714a210441838c0286cf11d42a4802106a2072c8e1836708ea12ac0078307092512ae2a48a40892710445f6447583960d448e18021001e02ec5008411060e2a8a1b3c09d06a32fd41a2c02114590c1e2fd873720524b6407c900703920f7c600869683532444a0741a5848e0c1c0d08366833712ac3b888210d06118435c851c831749fc29390c4800f062c674800724fa06a40cd8cbd031633a49668ca303d61c4c1a883448317062c66992a9194606a40d28cd7033632f40f5871306a2049c1a2c2350309062e6518c910352338410b818b250e31c20d4d11b000d0696648818b18e2155422d81a919c211d4326834519a64aa40d28cba88eb001c93c8530835332440c58c71005a328c10b880b0ee20d144108cd3255a4aa465d419b88ea338424982d7000e06a40cd92790251124e953800688eb001c249929b08e9124e8d5847524fa001a23ac74119d111ae02f80630049001e0c58006829b11c40a642818342051414041038ae2040a22ac4712591110e0108a08884b10a43e484dd08be3fba0cec6bb0a9a06721ebc7db08b611547c943d5820a16721c1d0b10b6a18841eb43538b8628142648a5e86970b1441741c1832e164c23581c080d3154403443458ee600b42214287831613c20d5c1ab050d0ca60c585388273132409c42078e26081a0cbc00b0b1505660cb8158862f008418b43258e6e40a2161c71105850b7607b847483a701340e941618bb2058204ac039012a05b415ec18b09dd09e629785e683db1b543dd41df83be1d2a0e4c0f9192905ee95f817a838302d43064159834e05620dbc54107aa0b7209bc08523e103e6314800b0c4d02761a9809d0c49036606c8dc2813b0d4c8d187392426326c44581c906a2008c1a283250706199c1368279102e027407e8c8b2052189c37885f90382205c0ad82d72676166c2ba92590aba220ca019079102a38ac07c409d9936484c39c91a311160d141928329070609b413c815b0afe0d4c18882d7026e40a404e84f5036e17a45f3409d920a2b845c48bbf16f22d9c04e8ba2826f056c0118669226a056c482813709ea07b213cc5fd110222ba09bcb8915162ee41a5869d026e09e20f6c15b0e3a07b456c8b7317162d8424982bc83db056c38e890506961a7493886fd10721e3c3488b0b0dde1e9c24981ed10b506de0db8c9b02b62414192921306520d142bf835311160b5c8d187390046513c814842528ae2eb438e84950d2220e49388ad916e60af45b04425970228e45df938d175506de64d815b120a0c941c1921306520d142bf835311160b5c8d18739004606dca2790290b322eac5c08a39177e2db42088495084906de48286690e3a1a2c41f8839101249c45428b8b1712124c0db4669979a2bac5c08bbf0e4e124c15e905516d9199e8d1863f980244622ccc71d0d1620e4842927116c22b645b98a2727c62e122bac9fb144a2824515859914650c961a991a30e72484c1a88023064a5174333862720aa218c9cc8537114a14ae1d99420864b056c64d8b1f004628548d18abf0392103c2ba8b2b289e205c1928d7d0c7e49721a2c15b2346326c0119229068a2afc50a8b1f0aea4dd45954345a426468c39c83510f76222c909922906a6468c39c81c906a2008c600945d0cce189c82a902910c614ac9ba818f01f20d14715466798021ce4011800f0aba15ca0e0c023111e09b401c81c0896b40a405841bb837612d21a9d1a306a6041431f87390cce325429d46678c3a0d4e39c83e906a5197e23b83928cb738f4317c1931df915de2b7800b21e5159e24284830aee0e521f5c3eb0ea914561f48624888300dc03343c58f26019a1d2c23305e244421a9c6290bf6159a005c3eb001504ee14a876c8017041409d80130046003c00d800b0c3a22ac85c86fb0a2a187c1a983c519d614541a985cd0ab2187430f81050046003c1d284a086a7176c2ef835306a20c4c19f8cbe827704ec2ef8515020a008c2e684a101fa32e422043c99e06064c72142b98c5e104420d8ba48277176c2e685df0a2a16442ac861d0c3e0414011800f09421f9c1e482b923160c4c19f813b1de511062ef8023001e16442ac85410a2a187430f821107d2196c5e285db07c6001c22083c506e20ff48c58791068e04ec48a465b87d2008c00785410ce2001c1e283490901145630f8b7e897b) (ReplayFast.packedGroup 6 0xe820dec021012611141998173037e4244007818305d651742ce8c010e6206f40c2817d1d3506f615f84cf0556514c00d8015096906ae07d8c0128ba003c87585a70b361f643e890690ade003400d825728161e520c1c6d70d9a15649f3945d053243ac28141818356341a0b9c44509ba060439886d7037a11140b481732122024c19981810e021b64398802101761ad40a990b1251a4b7c2718ff90a5a14d40c19069099e0a0c057809904ce10a20c1c18305ae06ae41b84d4830701bc0b9831103060a0c10681ab0986003401d82c5020e10ec0f9418382b602640c287650916060a0d5c28307dd060e45e88c0830306ac26e84450666024c0109091017605cc0be81690302060c1fb8db705120f0a0c1c021088a06ac007818310aa12ba0c1c4dd088a05f431186e3030606f660393fa830302640de92dd0dc6188c34a8183051a2b6c56c8ae703022b520dec0990622003c2dc8adb15ca282456c82ff037a1f4c2938ad5117a46cc57341ab888a0c440109091017606ac385823b0b7205cc0b4840d01320bfe2f48adb15ca282491287b90f6e1d3441392450c2e2b742fd8ae68477179c0d5c4dd088a0ccc0498021212202ec314823b061a1a943518407013206ac1468adb15ca2b64571916f15a906ae38482ff03560a42203c093088a0ccc26e8021017605cc0b492df080e210c52582b4861b02ec0108093088a0ccc26e8629047613ac371423b8b721b34257830d01321f4c5728a0915ce2b6411d8ad4861b0c342bc820d10ba209226ec0930042424450a80bb1656106c0ad88cf165647a459144458126424422288cf088a024c0f085b90042424405d8b23142a2afc59590650f6e209c2ed8b2d083e185222cc4db04b911160f08021001e02ec2ed865507d623542138a4b04e2219a214ce3d1bca2474792442591fa1114a1b417982ee05e2139c4dd085210941398e20879b042c08b828686970d2c1fb83ba82070f34376810282db156c1b8854080a7014c00a803902c605b4277406d80d601b422c4575801615d21ebc3d71bc1163e9f7937908690d6e341858f06b5183601692948c1306e4424407f8042003c0778109024101160df8021001e069c02280a900fd180e010800f00c6017c09041f980422d9402181f911190efe07e81bf02420efc83f45ed80ea1cea04dc09b217112e6012842f0971179e27592dc881b0fdc20645d5981230ba0a5c14b0b331cc42784447922616646f384471be11726399932d189d1666489844908c23cb2140ca2d17662e4c4a08ba0800f001c140434b800e0d2a2cbc0070eb1029600380a48b17001c30d4075800e01d2023c007008d136e00384da8687001c1a144fd800e13f21ccc007073115d600385c886e7001c1b94537800e14da27fc00709fd096600382588533001c14c4549800e231a0fcc00703f114e600388fa810f001c04342a5800e0a92298c007116d149e00385d48a2f001c3044171800e05c20a8c00702a113d6003883a89e7001c3014279800e09e2278c0070f3d07b600381ec82d7001c0b541df800e077a277c0070f010566003815882bf001c0af44cf800e1b12264c007108d131600387f48987001c46144c1800e22fa257c0070f7912ae003875e894f001c3674493800e17b222fc0070f51116600387448883001c4324437800e1fc2206c0071025101e003882e8803001c3c543f7800e13ca1f7c0070f39090600382408137001c04d43d3800e13121e5c00709850eee00384ae876f001c253423f800e08fa1d4c007080d0e8e00383f6873b001c1f7437f800e0f2a1b8c00706e10d96003836486c7001c1b1435f800e0d7a1b6c0070f0504560038114869f001c1a74349800e0d2206bc00701ad0cde0038336856f001c15b40cd800e0332157c007055d06be00381ae86cf1cdc26c8b7e8167001c05942f5800e1cc4352834e85c3103420d8a428587012c2a24285854215020a4c4ed07c2052213fc517246e0b848718c2a84e7117c1b3425b834e4f3210bd3f5157d076600381d8838300d494e419d8e7203e2090c007037e1c6a072c0fb0021032600385910016008c007873105ea0702061cb271656133c2608a7b20162ca204cc0990186032472293fb04fe508c7f981271c9e03943ef84591081039610894231fe600dc2cb812704b6393a064c0c30422508c7f981271c9e032478280370b2e3c3c1d18aec81930844a1180210192001c13985368193508c7f981271c9e09fc22c80c31c8a026475888408187508c7f981271c9e0eec5764099800e0844a11802101920264090878481330324a118ff3024e393c04c83b50fbd026604c80c328463fcc0938e4f01921a0413f845b07d221ac35d851d1066428407283e7100503267f9819d1c4e032479e81e987d206a20cec00728460844010812184da14da064c27f1c8a00b4a118ff3024e393c04c80c308b609a482887710ede208440d819c818739244568f3e813309fc061802d0131030e10894231fe6049c7278e45076a0ea471c8e3b017b00dc2cb4099800e0b0c09080bd1c4e0844a118ff30132049c72782170192030c142837e8193098413487871e79030ea1181e90ee6428493e827f28463fcc0938e4f23ae1f7c22c80e70192030c1e942c3800e048405e8e27284600847f9809904fe049c7278e251cfe00b42a5839d03d2)))) (q (q (q (ReplayFast.packedGroup 6 0x840078047021e037c0fe81150257435486987550c05045632a83ce821f011c008805d0abe1b1c3688021001e04ac1d2404781aa004402e855f0dba1b1c36886db0042003c0878115008e04ae1cc839c822b1b441f185db03b208a4260410fa3fe004402e86dd0db6024c010800f01be07f408790d30eaa023c090410f82160f3a06fd3312762069c1e7875481ab004402e855f0dba1b4436d80930042003c3c482710b5e488c31e87cf04b207fc02382328007000c2cf40c98daa1b2c15740619172018459340c382ee4fd2059c0c31e5d029e0bb86e8810f024c303939923fe0aac06a84eb05ca0ffc261405d8192029c388805d0666004404382e7254205a40bb86cb0daa06fc010800f0166037c0878605022a08d432a8330822b049c93e811481bf0b9c30382f3046a018c06f859681670324053808705ce01740b4801109d606fc010800f0c7602cc30386b105e6158c11a83ff0b2d02ce008863b0192029c043805d02d205dc0df8021001e043c302864b0ac604ac0598127051208d2095c115031a064407b90be822b4c4c9ff410f85ce0bcc11a805f021e0eea064c0a700224f2c010800f002201740b48087014e08bc06485fb22364f24a0140c98ad61c4420093cb0ca217ec12d40a780ba004436a84f1037e01740b480110126021c36a83710d960abc05381af06fe0ccc17392a102ee00840648115228608d423983f7090104560df837f05ce4a840bb806300be049c131927d08f64ffa064c0110daa0b9c1a140a785ce043c07e889d0cfa15e411a408780ba05a40bb80110d961b5419981bf0042003c05d8087055e029c26183c306da0324037807125f216dc1d2856d02d9032636586d5055e0dc42f78033113a08da053c6cb0daa0abc1b8800f034e01ac280812d06a2018c01280a7019213c411940c985e207ec33e817b08e61b7a053c351025a1b2c36a83bb2052124c18c83a4810f01740b48177002213ac0df8021010e069c280835124fa029c1ff83ba814f17f414493cb0465021e186805c8087058c07780ed037e01ac2368671066e010a02ec01109d647e402e82e5010e512c0b180ef01da00440df866f014e0b9c1e6804708da0d92053c0a70b1608dc084837e814f047c0ae40878192216202ec4eb23f20b940088093037e02ec0bf875521a605140a1813f0c0643540958c6d23ce4b7c376940b00ba23da03ec1bf09b60a3a02ec1972895011e11a810f02361d543018234802350d42758010803f017423781e0802300442ed801107d2007c0108df7002205cc05d841904220452008c1790dd63a6c1998047002241a441b40119d3605cc00f80210022003c96e86eb05fe0ccc188900b088e04f2023c0210022003c0b992dd0dd63a6c17f833302f2011c68f82a7188a08ca023c01f0042003c0b992dd0dd63a6c17f80bb04220d7200fc08302e605e4008801f0dd63a6c0238021001e19c200fc021002205e40b9800f003e1b5c0b2816f0d9a01f41198237086e0fdc1788035037a0edc2f08083050901f600f80a70881011e0b78165008e010e6df8086803f007c008804302f205cc010820d03060834041807c841b0f8c201407d801e08cc11b92b7151e015408e873b205d010e00880430f1247fa021c0110952008484880a702f205cc108800f017601f410682310466047493c88070086045203ec5b9149604547928f1f10ce114c5968b1b165601f4591420d8ba21b5c0b2816f0d9a145c42a8436822b0fa432d40a782e600840078731014e4e8c65440a780161612008c093041a04541ea84eb02f205cc010800f212202ec05386eb25ba0c441288843051a1bb40fe81a70022122c52582b509790946010817909d6045405386eb216205dc96f852504aa0fb4007803b070e1b8208ac1bf09d60084007814323fe0ccc12883a102fe3fe433840a782e609c408a87d303fe029a08ac4eb02f205cc00f828102ca03b4077846d022a110411b428189d609c442180212122007c18883e91bee0a02053c3d5037e13ac0bc81730042003c3e986ed03fa06840d380a7079e23440bf80630dae239c1e587c70dbd0f560df84eb02f205cc010800f01f62cbc98f8b8d0cea19e426d8e9b0742174c82743a18d4e4aba1bec7310bfa03e217fc4a70b0a21620f0c0c9097505e60f0833305fe05f41068179004202ec35a815320d2111c1be842885ff0bfc0f0817d041a05e40b98211004202ec1aec153083238f47628de510e222447d1430d8042003c32a84c283c3078417fc4eb07d20084106817902e6084405d8df70832196a106c5db0e6205cc010800f041a16143738cf8841b1cc425d935f0c4505e60bc81aba066047c16641838bb6241a0b9c173012e08340d580930042424405d85db1646285459588cf165a1cbc20f860882e705cc0498163022a060c0b9820d0356024c085811f02e22c9c8198806841b08340bb817280e701cc827420d8356024c0b980210176058c106806b0bb6099c827841910cd099e01c922323fe03442368788841b08340b98093022a060a106c17302ee083211dc33102bd08360b981ab0236047c0e383d5241506f6010800f10a906ae0bc81728307117c0284173812611140b98021001e14dc27d4173a12200840078445066605cc0c181bf0126137405d82eb28ba03ec0d5855d037a116429b84c306ba) (ReplayFast.packedGroup 6 0x3f48d18005003e002c2c8821101aa08ac08f81250cc2036c06e93d509da049408f827d00460ae406f85350bee3eb4006801b002a035c058824b051a08f43b082530626190206fc48b02d601ac06f809326ad037e0d08093061609740e140dda34612fc002848b1111036e378802309c2036c244825b0956053c14a834105721a1a06dc4712805035600580050de2468c00f8593004615fc268804328c2502c95582b90c660352034c005003e0b5c034409580460ae439886b500160844305821506fa025471e81e31e4500ee2c98023001e0dcc39892aa800b164c002401f8246017c03180870b2601b493c803b01f21cdc00f403b8046003c2fd85fd0375007e00f822d0016021c11785930b2200ea066d3cf08361f5201dc0f300c6017c011800f00da0094378873f234609f4049803b094213b421781488077018c02f8025023a098410883ed0942033401d851105f9033608e84a1019a0ff43e140cd81ba10c406d854121b2093c9e9403b897209fa00fc00b0de208b439f857f0016122c1178087019a007c93c91a300be018c00586f1010e08b42c985910046003c01d82b90bf6463c45582ff067e037c1f685b507a2464c2a0403b817617241a3401fa346008c00f80f7114e4fd49e7803b083602ec3ea40f782b62c8c50a843d166208741098ed0819b49e408e82110199037e036934681ab056c5bb8b93266a2ec2066cefd1c7a37940c9883108c6021c792409584c2218a021c593288a028406f92a7045a002c2c8811909420354086837f0046003c37880cd0652010c04a40cd8de2128408c8039012603dc45181fd0d1a034c06680af04b503de01185fb0bfa13d206fc0a1023200e4005802301760c94194860109e9035601c8201020e40dc1bf871881930a5476840b384c2029c5e588f881434a9c116870c810f04040508ce7010d028604384e50cc1021e33094290b22008c007855b0e620f4c1b9863b0b56502a00ec79707661dac6ca8d670fba007203ec89b1c7901a644f84d080c31664330405da796135c62284fc808f154c6d3403b80de4872008c01b053a097a003c023001e184a000c069037e017402380110042424405d80010c7a001c8ff8ced254241a4267801b002a04fc07b809709d6198c90887550ac61b54365842500761c44043823b01624124845809904ee0b5c0fc8a0d15ea0cd4304403b80d2008404980110002001c8ff8ced09d641a431e92a10cc6158c21281bf099e1d5436586d52422006c006805d008e003c84880bb0192188c14c82cb0d863fcc2458ac911760282003c069037e024c00891e70c8a4b7a000c0930022488c03e800100ba011c0499091017600ec398800727ea41c459588cf09320182003c00700761cc403481bf00ba011c008909102a61b2c0b480c90bfa057c0c29049030213547718ebf1c6a377c2a880c50c1900ee003800100d206fc02e8047012600440109091017600ec36a86cb02fa05a42e380b305ae060446740b381aa02cc59140d59a0e229418d811301bd02ce595840b165900ee9fa88cf142a2c8c5958b2d09320aea003c05d0a7e0044911809300fa0044003803b0ac6416201dc16902fa004431b800100d206fc023842502b204a401d812c800f05a40be80110c6e1c440008069037e011c0109091040e0bac331828d0d5e03ec1e1856306fe1094a1592c9002a45ac0584001a44606fc02e80470126004401090910176000431d80b3000e0bac90880fb01aa1b54365816901be19ec163925701322b2445d8b0b0141037e11d818481ab4fd459340b38022024c03ed1e725bd001e02e80470126424400381351a0e2c9a003c00100d206fc02380fb106e40dc3f5812d0e021c44003803b80660c9a000c0932122488c8728069037e0174023801120160b74000803b026a20dc3f590e70cf2479c3888033230e4b7c473403b9da23b6c0be8b27175e3b7c68384a321623b5a000c2dd0126424491190e500d206fc02e80470022008405d82eb23ce03ec96f8001012e068401d82070e021c442788623013222ec5068af5066a49b201dc1a10cde061431a8531006600ec14480c902963dca000c15302d6130c000406989d6024c023807300ba05dc8fc806880e7042c059406982c605dc07780ed037e0174023809300220084007909106fe0a1c338833708da0fdc03491ff23ce01f2034d28d19da085c0c2821880bb011c04980110042003c84880bb0db61b7403480d50072042c07683cd07c6099c039877b09c6176c525886700b903561f481bf21a61d540bf8427028a04fc63683e3084a439440c8bae80d300442af80692402488a034c3e9037e00442af86dd0db6011c848806921a643540bf837f0066051409f905907c631b467680ff084a04d40f94069837e00440238093004203b403480b38212043402840698072157c368800f050e176c23680de80bb49dc36e86db023e075c02e4001a7ea01a40598e3f1dde3cac76380011d5502ce9fa810f0166374471b8e2f01aa38ca087cdef1dee3b3c75980d588920bbc59c40b38aa202cc6ee8de10002376a059c0c70c1901a67218f291e723abc77980691d9501765a780b2808f004402e86dd0db606fc06a855f0da2024c010800f008e0b9c07d8b2f02560dfc07680ef012a176c06fc77b0a71011e008805d0dba1b6c06a91ff0126)) (q (ReplayFast.packedGroup 6 0x15bc2b6884b234e502a04fc0ff2822027ca0140ff824e03fc93c80ff24fa3c9471e811d1bca3b6479083870ac23c8c0cd810787ce3c7a07fc11d1bca3bf407f80678702019c08e8381281d019e11080671bc902de78d8f25016e3bf2080c56f016103fe07f8087289503fe09380ff0422151c17140ff9c7a3bf41808f2480cf3bf479083b51e3a50440338e3d1dfa3c841da8f1d0c5e113478d92b327c9019e71e8efd0f2e1dcc3e2806701d740d479240679c7a3bf49f2804b0af608cc033800d01d6115478d40fd843e3632079c10501e503de08f8105023603ce819920a81d3156405840e58ab615c405840e38a5a149405840df869e02c206ec549099d036e7f181471f063f547318fe50c6209a480488350eea414c4148d6c81af06c435040d5877a056a064c5c306a6134c37b40b39442285a058c59b000a1652005c5a3001502a6375835480a716f4201403b807649e42ff874e807700ec00285fd10fe041437882c3090d00ee002803b0bfa01443c98544807700ec0548033016100ee00280530e72135402987310e7200142fe80b30076235c8529025231213fc0df8341019100ee0028053111a00ec39b87010ca502ce01d80a924f23b4c1d78ed8816317f400283c4815317f40298701106e04bc06880390fdd00ee76e80530e621ce43808105000a17f4011800f01521e4c3f483f3007603941a386e9119d00ee2fe80a90f26014c3808023001e0fcc41b80e5007607042f8403b8bfa02a43c98023001e0fcc07280530e0220dc130800524f21cc439c918900760a5483483411bc23e247298f6f089a2102054c0530e621ce400285fd00a2235c812913f231215c46258131037e014413688c9041e3bc2029c0050bfa014c0548035078902a600280530152235c8128571189604c40df913f020a0e5c04e80b120525184002805104da090c196831c8153156c94d85b280a702c405480b3025e0014011888b00a6300412b85f1204a0fcc81b83c310fa072c2f98edd17261d2456f40b3800a17f42ad90eb0be20a42058c0050bfa0d2405880b300a2235c0979189258102ce00285fd0046142a058c5fd000a008c05883c501f6095c01a812d033220f489f82cb055e0c141d140b1800a17f4011800f28ba02c414884d1034e157416940b1800a014408285fd05920b2c15780b1048e0bec13a40b189e604ba054d279025d0286010800e813f15bc038407d8042003c291852d01d101d684c85c480e3144c002915a80d30ff4034827280d715ec02a83ee80d311c42504065800a1892030c1eb0131014e0ca819e809b00f431e929d09d61992024c0050469011e88c855b0e620e642b94043804217ec019920e807700d43818701209220dc02487f901a21a32017ced91b26379477e81571e3500ae026886c803f01ac1e6401d806650e2005c5510c9a1ae43554005800a002c015801d0046003c1088de91e0200bc7b3844d003e3c9a017c1931c8100ae00e875700ca224a005c00b003a02841188017a54e0b32005c017003a028400585910422008c007822f256207447998e7b1dba3c3401585a31e2e01d402f80350e321cec76487791e4d00ae011860b1e6639040598cc8802f00bc00b802b002642e405487be805700ac00bc0fd005e00742c9800b0046003c243864300de002c00e84870b26120c93f80d30ce6008c007802f0c86028401d800901c6010c9688093002e076a021c023001e0074241859324fe00ec06993c080771cec7e8402f803a002c011800f007201c401786f10d2500be038802b8046003c01c85e3003a002c015838f0de21bcc012402b8046003c2c88395002a014c7fa401f8ca2018200ec09f00160014378801d00d200bc10884250326011a00ec01d0046003c328803a803b01a4002800b0422008c015801d0c9e390c79c82691de64b446fb83c8803b00ac005802f003e007429582b4803b0014005806907da00ac13085930b2243642da862d000a011c017801f0422500c1c9835708d211c403e8043003901f6792845d0cb5011e002801f00f900ae305800b003e00bc05880d51ae6391c724802b091e40f402340d5816201a472140b1805e0844469809f000a01a46fb402f800a002c0178f06813f010c43d402f80d2001400f859300161644108860b1e0638e46c785510052027c058856903ca16943b78ea51036146c35f8ee704da00ba058c211001600140348f031c72007c6c78029013e15442c9859104c222941348ee703ce00be01192d11bc638e42a88f03001e182c3b5876f0a321f7440d80b10b821ad495592cf084a3bfc7618e03052e132c01740b19bc6147c2d0854125be18f431d82ed1d86380c14d409f9c721544011860b1e121ae416c88a504d23b9c9688de30c9a1dc43b7882110362314813402fa05a00bc71c40698b26002c2c88023001e01a439b83250a1e03e4378827d0c2613648de84e50cc2027c85c839108e2090413c8cb90c923d7c17c8274813f007c002940280d30f84002800b00d240a439884a1013e198408f82d70a0e468c25f848b19e64a2c444409f800a002c03490290e62128407e801f09a2010c8638501012b435c2764069a3461284002859300161644011800f00d20b9c227867b010a027c256842f085a12c46df86a909c214140db806f004a02441a383a7073501a603480950942) (ReplayFast.packedGroup 6 0x1b424b81010032490c40287e5173e515c2668466819b01642f98edd019a4f3c3ea806d00321d6a083c1070042003c07680ef0ef602ec002804e820f058c00280ed01de0adc0df845f0b160db426480bb00424bf402741018e5e179206ec0dd05510316062868e81ff500439482690ed903ae011809d0922016c0d640d7840e035a022c04511ad039e002847481a714cc069403d804600f203ec2e700f9039647b823681af061c0af40d38a4615f2043c1dd040900fe0108536803b20ac010801d27ca009e2ce80270aea49e408e808701a6127c01f830681a7009c879856f0ab2032c1f180528197008415c40c9886a1f02043c0870cc21b6c3688b7e810f00bc04385470042026445e8026810f1514043927d00964f9205bc6f51059027e475809880df01bc99c4089867e000419e406d96c62d7c0ad405d836a06e44fd404f9496000a026c2c5050606ba024c0490a41002e1d38347001500fe6fb84331c5500f62fe85fb26f100d63918743122d00b64878b26801700840058127006a00dc6b2927d07ce1bac1eb80a3176d002e01a927d1bc200dc3cc85250a86359493c815b0f4a0f741f381c700da0fec01f921d0eaa434c0058f991cb200b41328ebb25be09ec19d81c50571002e93c927d006e35943cc8543006a37841ee83e7038e056c1fd803f052600f4005841d1001002e77a87410b1a392c7a7800b1ea900fe0ad8261012600b401e804d007e207c3ba88291cae1d04725404d8c16161c20e8419168e3e4497380c8807f41142478f7a805b3e647cb8e591efa183c01683f8807b3e543a08f58806b49f493c811b023a1e940ad402f810e167200bc0d7093a12da001c0351e42000c78e8919002e3c9493e802e806b0224017c02f002e3c942ad800302021d3a00bc003006a1c3400b8211004200d4001801d0e9d005e01a80171bca000c78e845b0cb500d60018f1d006a49e49478f20806b000c78e8d9307823c842ae804e8063082427482ea802f005c01880031e3a3c849478f2480634a6c00b802f80061f5a00bc0031e3a005c78d802f087e00fa017c0171e3638f40018f1d00ba3b640178f250c621554342809f0cae364c41a8035004249e43ba8efd0f2e1d3c1089438805f38f400b8f1b00063c742ad802f1d8a00f477e8155006100f62ad927e805f38f40178f1f00ba01340689039007a3bf2058c55b0cde02c2017c00301120b3401080891dfa005c78d8e3d28ce00bc5b582b525a23bb2017c003020a02dc2ad80891dfa38f40178192816f38f40448efd002e3c6c0018f1d1e4a18c402e8ed90d0a06ca05ac56f01d1027e2aa8685250216c2044c00324f2364c2ae8f1d009f0eac018c1011e15005e71e80031e3a005c78f804f1e46017476c92991e4a114c34286b90a3a20cc3e2803f0062153a02ec11b254e000c386404f80063c742ac804f023649fca0c404fa54e000c2ac8021009d00be10890e105c5005e00180170ab20f94010802f009f003c386874f00964c6c3fd82250bda405a017c3e500060b3200bc003002e00bc01fd2a71df900be0178f251c7a034c0018f1d08ae00f60c988410422232c1718261056a00d42b88635062d00be3a39276800700f401792a7000603fca01402f805e00f2001c003007a00fc07f818b281e11c463084b12516013c22f403d80ba03fc0138003223608d41f8803c80bb379471e802704223bf404487970ee61f140758027000a00fc84f80b500b9022607f9410807f00fc792809f007e3c94001856303dd00fe01f8089223600f2044c03f004e000c07f83f1223608d201fc03f1bca3c7c23080270422196a01fc02f004e03fc002803f1e4a156c08f9130807f4a9c77e8f1f08ba032a013c0272236000c01380ff007e500a033c0710c7e31b417a859c807f11c49458015180242fa013c027005e379401e803f1e4a21c423183e71df900fe07f800308aa00345da9410805f3c8400180ff1b26047c0338efd031600ba01ec0ff1b263c84017c3ad1e15009e0138de5007e02dc01e8f211c7a022476c802f176a3c92017c54b000603fc6c985b10d061dc4410927b075a00bc76240b7823e043a01fc0ff004e37949538003007e500a044c027023e379201fcc01218900be4748f0a804f000c07f8d93004e00bc3a980e7018a3b1456f905b20f20afc465402f8ee2000c07f8d931c7a00bc792863b013e158c8dd8f210472167432e800d00e20bd4636402f9c7a1dc407f80030c9a088c83c839707e2500a001cf1b01fe364c0178f251c7a00a40018de52056000c6f28e3d005e3c9407f864d0422088c83c8397016d000e08f8f1b005e03940018e771e423c9471e863101fe364c76c8067046e16c477e8771104234241d688f11e160f643b3400381fe088c7908f251c7a15546c9802903aa18c41bb8ccb0aca00fc08f8ed90b621a0c1ad876b087217ac38f8777101e022434c85bb0566000a072cf1b005e3c949538efd0896032e07f811f1196196a063c005289500be0898ed91e3603fc71e88cb005e379406392a70ab63bf49008ec50f2e1dac28c80cb0562039473b40c780ce4a6c77e402f81fe38f408980c71e3603842248107005d044e0638f1b023e37942268449020e3bf2063c0c71bca4a6c04f410f80ce3bf2063cf1b018e03fc6c9802701ce1d4c3b8810d1e4246ec71e410d80e2))) (q (q (ReplayFast.packedGroup 6 0x7c04e8347002d007e027801f0042003c02681a1028204fc1f4808f00ae01fc9f2404d87d201340349143009e0162034c04f047e041406c404f813a013400f85df0aee01ac2c185cd0bb606fc03480b90482013c1f580af270e0c24175406b8006175c2e680bb004206840a1887711fe02642d487bf07b6503a034c52f0af615dc00f80bb0042000c04c85a901a6013402784a12285013e1f187be803f02740268069037e0fa4027815305ce0084007806b00da0fac32a801e80db416c2ed85df0bae173405d80050042003c19f82f70caa02a4250869f05160392035c0050422022c1b581cf018a05d2027c04f00d3176c2ef809d074e0d1c00283e91ee5013608f80f2808f13e402940418042106201dc419000500c613a8016805300149a580e6802300141228011006200a400282450022005c60080fb0b4e15742ad803b0e6e1d5c5bf811f00da000c7158306807703ec16a871117cd004600282450136001460080e3002e008c007827500521cdc19287572046189c0238b7f20aa047c24f93c907ce004400190bf110a0c1a018c0e30046003c00285590c3e01fc2d393dd0a0500a601486f100760064018811b023e4a9c7e84031807200149a580308077001400b82750052038c95e803b226e4d2c161800304ea008c15c85fb2052211429082eb06060b0414e870d024a02440ef403b814a00a400b827504fa00ec00280e3257a01042fd9029081202b44228521049a0baa020c0230572000a01dc0051802446407192bd004651141dc858101ce0c2c31082b900ee4d9413f84ed01b500c694e809d030900a6051806f014a005c16b8005013641548e78029231e039c0578843226e0924018848b023e049401d808d00d500ee011809500d20a545d8837b0c2100c6014918f0136005c00280e7226e0e2482a91cf0b96223447588430de2028c03785fd10fe0294011848507c2024c2598031009a045c0348892806300c477880bf062900c6049820f05b63e2a014c01701361bc4002806f0bfa21fc13b826100464efc018803b090e02042f9941d0b523f7c7308dc91d323f0c7ee854d005201040fb4081a77e00c401d94450aba3f42018d3bf014e02942fe887f0146026c00b9055239e15c413a8283015600141cb81270046003c018921f010204ea055c005072e049c011800f001a0054090813a814f4efc00b809b20aa473c00280a303ea128204dc5df002d01be05280a6802f0b5c01180050c1602cc082806f0186005c35a8731205219ac0e68e411e6603ac28d8d97103e49e43ba8c6f1e01005e061809b016604140378017039a3bc200bc10505ae008c001866b20521ce400b80aa81871d5c059c0b3014b176c05282ce816702cc03780b507d20162059c005013a049c04d8023074e103c6c640ab94f612dc20d80b28137030c0008005180202ac03784510c3e026c0d1811f07d608fa055d1bd0155030e05d810500de02ae8f682d700462c8c0ad8a1509be2caa054c0190319028e2fe80050e7213a403f8c6480df008c13093f501c6456496f85fd10fe01bc18180a3050607c40d781bf1971028e9fa826101c64b7c037830304fa4564378842b0bfa0d342748003004600148c79025033202ac17085a90a8a12940548321063e105400c817e80df4fd413080e325be45642fe802300061bc413e8627069a10ac1858ffb034201bc5e5902501860f841c1857100e2028c0348bb68187008c80c82b881534fd4130915907ce0d5c07f40a58ab60294053873101521b2406f40a981521cc417284f081531cc42ad86cb01bd029e88c80051801029620285db0cc1026e2b680e8812f034400c80f080170ba4005407f8ab243aa03cc2df0b12086c1b086f90f3501ce00c873480db049424f850d086613140d080d680b3049ca01404f80021982015c09906f206a200fc33b05490066049801901da03bc05d81bf0042003c039802b003e00040278143084e1984236877b00b200b406184db03a6186419b848b0432105c0ad847f00f209aa016c661005a233c772405986564952027c177003201cc0df80ed01de058c0d7846d0752000400f802b24aa0c4c76880c3119d007e076929700021984010800f01da03bc00c8073037e02ec0b181af08da047c015804f003e030c05384db0b6a02942f9401f81da03bc00c8073037e02ec0b181af0236047c015802102ee003c3bd846d000202a4051801f06960f745ac8b4b014a50742468b50809f047c08d920b0042003c07680ef003201cc0df81af0ef6046c08f809b1fa100ae0778d65003201cc07680bb037e008400781ab00b2058c14383630ef600ac268804e80b303bc00c807301da06fc23682bc803303b40778019021601640b8846d02ce046c1738107037e01b411a8a5506c901b600c80ed01de042c02c817108da046c08f810701ca3ff202cc01900b203dc02c81070c49016602c8177003203b407780bb0042003c00086610146000c209877b079901660d58019803205dc61e40198032041c11b4019823a02ec01081070002017c007807f02120f3c07680ef0ef6006404291f10be63b74330837502b5006604b810900b2038406685670842006476e806d021e044c080849d14ae17548b94113985e30145299367082245ca087c49b092e30646248a630822296a036cbf3161d00669e787c30faa) (ReplayFast.packedGroup 6 0xb9c060803a805b056c00b91a7008a515c016402f807e003c00b91a7008a1c7c00e8079088500b601f805d002e469c0298027001e0074022849b0b0e505431c830f088600ec01888db0fc22cbc0178085006e09b41c58f78805302ec00b4023800600760ad8725083a00748d38045005200dc000858725ce008c183802b892a19b4a2b84c708460622014c01d093e107400e91a7008a0d14a2b92f50266009c029803f09a60174a3184d9006a008a010c7e508c9004e05d805c80130024009805f009d00060008020804b00045d9401f80022b9a00bc001002d0076000804080370004603401980022a3200ac00116f900460008ba6801f0004015400d80022eea005c00117a1001e0008bc2800b1674000c001000a001c3ab400580d6000400780428003005488d800100220032000c00f002a003400c8c010016000c058800100e202740028125003600741a3826d01220d041fa83390196007c02b802901ba012200ec00f048a003200dc07300e2000c39b8307009a10ac03a8367003601a47154019802a446c386400d801e003400c84d12696500a00cd11b0a29003604e8001001e17f497c800d0072006404b8ff520be011c025860100da033c0ad801d04da0d0484586ed004a06642c182fb09fd00760d28e371da203f401e400d800217f404e800f0a0204bc245800d003a462403383590aae13543a4878d00b1007604e8001001e1404006812f091640940168055003a13543a480870f1a105c02cc2db10bd01560008501013a0cfc1a3862b084d001e0938006807f00340378002801b003401f807500b22e42006c0550005002e005800c80eb002c192407380161bc2038c00b04f901b6188832c800b001405d8016800b00140be801080d7032c0014005800a00460088014800b001404e80930111001600c809d017601b40df814302fe0cbc041808f002a01ac00280e305d6000c13e80cb015e015c8ac83f480df00fc20e8b9a80db002c00b40598822000a01ecad915ca2bac56f850915b5009600c8719004a033c9e1400d803200e408e92a7023e134408c8571000a417c078835f012e082c057803d00b20032010c021168d0176010805c80d702843b440698042163a033c0a100e5019605085dc80b300840e9405781421dea02ac0210a79014e010852880a30284112404f81421b02025c0211789011e05085ee808b008451c403f804228a201dc021144900de0108a2e804b0284012403380422852018c021144500be0108a2a8057008451a4027804227ea011c021146100060008014803f002c814401d8016229a003c027003e000c0118015000a095c3ab811d000e0072013c00f0eae1cdc088836f001613541cf8626803f00dc3cc855d26f500761b3830709ee032200dc00b0c4d00560058624801f0194005c00b020a003a005c00b001f003c1f493e48017175c001800f0046002c002861f004e00541ed83e500a643ac10c8b7f0b51005600285d7001616ca007c00f000a0052007c01f003a003c005946107d2134200ac00f00165184119400f8bb6007c011800f001617ec00a801d000a00ac2bd85830bbe02e4547847707e2012c03188ab0cc2006c32482a10546455c95b402b802a007c00e8005006500560158005002900ae05a800b00564d2c268856124fe0f6c28087be8057007c005865f0726463c23c838d200a0b448ca9157053e02e200fc5df0016007c1618050803f007c547802e803f002c01d8085020a177c46d801f0056008c0078047205e40dc4308647006215042d687bf0342478c1554031801617ec07c8731020a31746df83690046003c2af803101a900ee01585df005e15ec5479461256e242405785af0f7e455c03d810518ba160c8548023001e002c2eb80b9213210c4185846b214900ce0058232805704148ca802b0016014405e81050fad00ae082802f151e00ac62e90a8806301141df402f80160414119402b88f611f40828023001e002c2bd805528c217ec257819d005608941df83468057002c2ec802b0b9e01d2015c00b046609bc4844017804200ea00ac00b046d001e0638007002a01c4071859d109615ac2b6834d25be0f1c95e4015805e156c2ce85b30c7e07b40058030801b1bc40814007976a04340068066800300042b880e9070a000400290eb0aba001435b930f28050006002800700021cc431381c9003a14ea000c0070e620014011861d0bf2000403892dd059e0f9c00a84d101ea095c019803f02460d8c15685f4802b001c093861d0bf201c496e83e7280618742fc8071000217ec3888023001e1cc49e48f9b029a00240098015197204940c782ad02a1001e0028c01002e001c2ae870d0b561d3a00bc1050709002e1f48405002e00149f2800b002e101400287d7024e013a00fc5af0b6a4e1c3df400b880a177c20285db001600ac1d38347002e101400280031dce0ec477a400b803e002c00b401f803e1012023c52f0406034a015c2e9002f101401585df0e6e408c00b402b8006008402c8047002e049c2ed802b07be06ac1ed866104e61962015c05900ae011c01080690b5200ac00b406980b2011c3df80ad0a8a005a02cc0570042292c45e809f00ae0f6c0d44057808e16740828127002d011e0b080210e5a177c1ed8a4b117a23ac0238098809b072c24f9258803f177c00bc5db03d2)) (q (ReplayFast.packedGroup 3 0x108c3f983b100410006011815b000a007c00b91a7001602ec00c8323001e01f4004800d0026000400883910716469c330802528ae3f1a009c017017600648d3800b25ce001c390802480130b9c0e5849f205e41bc09b88510012014403180650785003e00b91a7001602ec00c815b002a030401240058e92003c10881b902b6001400d92c50f6a1df402d8061044d003e00b91a7008a003c05d802709a60d12007c0170026056c007801d234e01148d084430b1200141a2866128ae3f9a009c00f003a005c8d38045007e00a401985bf0642004c05b4029807e056c00b91a7008a00a4013805d068a1984a2b802f005a) (ReplayFast.packedGroup 1 0xc000803f002e458c25f81330916056c8d3801d00161c74012945709ce136400c800719161a6c00681390056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28672 : (runProg 6 (evenMask 217) (s28672,get4 s28672 0) p28672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28672 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z951,(R Z4761 u106 106),Z951,Z951⟩,⟨Z2022,(R Z5817 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z7128,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z281 70),Z4018,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1155,(R Z5086 u124 124),Z1155,Z1155⟩,⟨Z2236,Z6147,Z2236,Z2236⟩,⟨Z3085,(R (R Z7318 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4264,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,Z5289,Z1483,Z1483⟩,⟨Z2454,Z6515,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5520 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2652,Z6776,Z2652,Z2652⟩,⟨Z3521,(R Z7713 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4798,Z985,Z985⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨(R Z2906 u104 104),Z7163,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,Z5147,Z1277,Z1277⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z6227 u82 82),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3151 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4324,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1515,(R (R Z5328 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4550,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2700,Z6808,Z2700,Z2700⟩,⟨Z3582,Z7737,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R Z4852 u106 106),Z1038,Z1038⟩,⟨Z2139,Z5863,Z2139,Z2139⟩,⟨(R u113 Z2953 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4172,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1370,Z5195,Z1370,Z1370⟩,⟨Z2349,(R (R Z6359 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3198,(R (R Z7490 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4394 u26 26) u90 90) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z5393,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6632 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7566 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R Z4656 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1838 36),(R (R Z5577 u26 26) u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2774 u38 38),Z6850,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,(R Z7776 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3886,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1076,Z4898,Z1076,Z1076⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z7273 u82 82) u104 104),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5229 u26 26) u90 90),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u102 Z2383 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3223,(R (R Z7509 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z697 u6 6),Z4438,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1631 u24 24),(R (R Z5419 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),Z6703,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7648,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4698,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5661 u124 124),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u102 Z2796 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3703,(R Z7827 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z965,(R (R Z4770 u26 26) u90 90),Z965,Z965⟩,⟨(R Z2028 u104 104),(R (R Z5821 u106 106) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z7133,Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4026,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1174,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1174,Z1174⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3092,Z7345,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z593 76),(R Z4288 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,(R Z5297 u106 106),Z1495,Z1495⟩,⟨Z2478,Z6538,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z5526 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2665,(R Z6786 u104 104),Z2665,Z2665⟩,⟨Z3531,Z7718,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z4815 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2108,(R (R Z5845 u106 106) u124 124),Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7177 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5171,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6310,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4352,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1528,(R (R Z5335 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2528 113),Z6584,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4628,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1826 36),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2727 113),Z6829,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R Z7748 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,Z4879,Z1052,Z1052⟩,⟨Z2143,(R Z5871 u124 124),Z2143,Z2143⟩,⟨Z2961,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z420 1),Z4180,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1381,(R Z5201 u106 106),Z1381,Z1381⟩,⟨Z2355,(R (R Z6366 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3209,(R (R Z7496 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4402 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5401 u106 106) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6655,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7594,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4664 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1892 u38 38),(R (R Z5581 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6864 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3656,Z7782,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1094,Z4902,Z1094,Z1094⟩,⟨Z2189,Z6019,Z2189,Z2189⟩,⟨Z3018,(R (R Z7293 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),(R Z4228 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u76 Z1437 76),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2390,(R (R Z6398 u24 24) u88 88),Z2390,Z2390⟩,⟨Z3227,(R (R Z7513 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u70 Z705 70),Z4448,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1654 u88 88),(R (R Z5427 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6738,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7684,Z3467,Z3467⟩⟩,⟨⟨(R Z889 u26 26),Z4710,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5704,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2806,(R (R Z7090 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3719,Z7833,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z4781,Z970,Z970⟩,⟨(R u36 Z2037 36),Z5827,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,Z7144,Z2880,Z2880⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4034,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1180 u88 88),(R (R Z5114 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2247 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3096,Z7360,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z600 76),Z4298,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1500,Z5307,Z1500,Z1500⟩,⟨(R Z2501 u104 104),Z6547,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3257 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4504,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1812 u100 100),(R (R Z5534 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,(R (R Z6797 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3542,Z7727,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4821 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,(R Z5849 u106 106),Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4146,Z349,Z349⟩,⟨Z1343,(R Z5177 u106 106),Z1343,Z1343⟩,⟨Z2328,Z6334,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4370 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1535,(R (R Z5339 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u113 Z2532 113),(R Z6604 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨(R u36 Z1830 36),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),Z6836,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z4884 u106 106),Z1063,Z1063⟩,⟨Z2147,(R Z5963 u82 82),Z2147,Z2147⟩,⟨Z2977,(R (R Z7241 u82 82) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4190,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5206 u124 124),Z1390,Z1390⟩,⟨Z2364,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2364,Z2364⟩,⟨Z3214,(R (R Z7501 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R Z4410 u26 26) u90 90),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5407,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6666,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7636 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1900 102),(R (R Z5585 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3670,Z7795,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3992,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1112 70),(R Z5066 u106 106),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2217,(R (R Z6114 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4244,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1464,Z5247,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6426,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7517 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,Z4456,Z710,Z710⟩,⟨Z1659,(R Z5447 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R Z6748 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7693,Z3493,Z3493⟩⟩,⟨⟨Z926,Z4720,Z926,Z926⟩,⟨Z1978,Z5728,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4791,Z978,Z978⟩,⟨(R u36 Z2047 36),(R Z5833 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2884 u24 24),(R Z7157 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4046,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),Z5137,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2254,(R Z6211 u82 82),Z2254,Z2254⟩,⟨(R u63 Z3126 63),(R Z7378 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4310,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1508,(R Z5312 u124 124),Z1508,Z1508⟩,⟨(R Z2505 u104 104),Z6559,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4522,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z5538 u26 26) u90 90),Z1817,Z1817⟩,⟨(R Z2696 u100 100),(R (R Z6802 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3557,Z7732,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,(R (R Z4825 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2134 u106 106),(R Z5855 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4164 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1357,(R Z5188 u124 124),Z1357,Z1357⟩,⟨Z2344,Z6346,Z2344,Z2344⟩,⟨Z3194,Z7442,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4378 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,(R Z5356 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1834 36),(R (R Z5573 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2753,Z6843,Z2753,Z2753⟩,⟨Z3618,Z7760,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1071,(R Z4888 u106 106),Z1071,Z1071⟩,⟨Z2151,Z5995,Z2151,Z2151⟩,⟨(R Z2990 u26 26),(R Z7247 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4202,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5223 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u102 Z2376 102),(R (R Z6383 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3219,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4418 u26 26) u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1606,Z5414,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6675,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7641,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4690,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1955 102),Z5628,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2792,Z7067,Z2792,Z2792⟩,⟨Z3686,(R Z7823 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4252,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R Z5266 u124 124),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6442,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4470,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5515 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,Z7704,Z3500,Z3500⟩⟩,⟨⟨Z941,Z4728,Z941,Z941⟩,⟨Z2002,(R Z5737 u106 106),Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z7114,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,Z4763,Z952,Z952⟩,⟨(R Z2024 u104 104),(R Z5818 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7130 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4020,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨Z3086,(R (R Z7319 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z5294 u106 106),Z1490,Z1490⟩,⟨Z2475,Z6519,Z2475,Z2475⟩,⟨(R u127 Z3250 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4490,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R (R Z5521 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2657 36),Z6778,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3524,(R Z7714 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z4799 u26 26) u90 90),Z986,Z986⟩,⟨Z2084,(R Z5839 u106 106),Z2084,Z2084⟩,⟨(R Z2907 u88 88),Z7169,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4132,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R Z5165 u106 106),Z1280,Z1280⟩,⟨Z2300,(R (R Z6238 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4340,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1516,(R (R Z5329 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z6576 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4622 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1823 36),(R (R Z5560 u26 26) u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2706 49),(R Z6811 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7738,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,Z4855,Z1046,Z1046⟩,⟨Z2140,Z5865,Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4174,Z406,Z406⟩,⟨Z1371,Z5196,Z1371,Z1371⟩,⟨Z2351,(R (R Z6362 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3200,(R (R Z7491 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1550,Z5394,Z1550,Z1550⟩,⟨Z2541,(R Z6642 u104 104),Z2541,Z2541⟩,⟨Z3324,Z7584,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R Z4658 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1843 36),(R (R Z5578 u26 26) u90 90),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2776 u38 38),Z6851,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3637,(R Z7777 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z3919 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1081,(R Z4899 u124 124),Z1081,Z1081⟩,⟨Z2156,Z6007,Z2156,Z2156⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z7274 u82 82) u104 104),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4212,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1425,(R (R Z5230 u26 26) u90 90),Z1425,Z1425⟩,⟨Z2384,(R (R Z6392 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3224,(R (R Z7510 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u70 Z702 70),Z4440,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1644,(R (R Z5420 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2575 113),Z6705,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,Z7651,Z3460,Z3460⟩⟩,⟨⟨(R Z886 u26 26),Z4700,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5662,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2797,(R (R Z7085 u24 24) u88 88),Z2797,Z2797⟩,⟨Z3706,(R Z7828 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z4776,Z966,Z966⟩,⟨Z2029,(R Z5822 u106 106),Z2029,Z2029⟩,⟨Z2859,Z7136,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4028,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1176 u88 88),(R (R Z5109 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,⟨Z3093,Z7349,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z594 76),Z4290,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1496,Z5299,Z1496,Z1496⟩,⟨Z2479,Z6539,Z2479,Z2479⟩,⟨(R u127 Z3254 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4498,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),(R (R Z5528 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R (R Z6794 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3536,Z7723,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z4818 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2109,(R Z5846 u106 106),Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7185 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z5173 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,Z6311,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4356,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1529,(R (R Z5336 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z6587,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4630,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1827 36),(R (R Z5565 u26 26) u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2731 113),Z6830,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3598,(R Z7749 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,Z4880,Z1053,Z1053⟩,⟨Z2144,Z5931,Z2144,Z2144⟩,⟨Z2965,(R Z7227 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4182 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5202,Z1382,Z1382⟩,⟨Z2358,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2358,Z2358⟩,⟨Z3210,(R (R Z7497 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4404 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5402 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6656,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z7615 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4668 u106 106) u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5582 u26 26) u90 90) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z6866 u104 104),Z2781,Z2781⟩,⟨Z3661,Z7786,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3978,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5057,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2191,Z6023,Z2191,Z2191⟩,⟨(R u63 Z3019 63),Z7296,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4234,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5234 u26 26) u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u102 Z2394 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3228,(R (R Z7514 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u70 Z706 70),Z4450,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1655,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2621 113),Z6742,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7688,Z3488,Z3488⟩⟩,⟨⟨Z917,Z4712,Z917,Z917⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5707 u124 124),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u63 Z2808 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3721,Z7836,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R Z4782 u124 124),Z972,Z972⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨(R Z2881 u24 24),(R Z7152 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4036,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z2248,(R Z6191 u82 82),Z2248,Z2248⟩,⟨Z3097,Z7361,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z601 76),Z4302,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1502,(R Z5308 u124 124),Z1502,Z1502⟩,⟨(R Z2502 u104 104),Z6548,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4506 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2686,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2686,Z2686⟩,⟨Z3543,Z7729,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3848,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4822 u26 26) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5850 u106 106) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,⟨Z1350,Z5183,Z1350,Z1350⟩,⟨Z2339,Z6335,Z2339,Z2339⟩,⟨Z3175,(R (R Z7409 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4372 u26 26) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1536,Z5341,Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6607,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4638,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1831 36),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),Z6839,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,Z7755,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R Z4885 u106 106),Z1064,Z1064⟩,⟨Z2148,(R (R Z5974 u24 24) u88 88),Z2148,Z2148⟩,⟨(R Z2987 u26 26),(R Z7243 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5207,Z1392,Z1392⟩,⟨Z2367,(R (R Z6378 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3215,(R (R Z7502 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4412 u26 26) u90 90),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5408,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6667,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z7638,Z3417,Z3417⟩⟩,⟨⟨Z811,Z4682,Z811,Z811⟩,⟨(R u102 Z1901 102),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2788,(R (R Z7054 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3680,(R Z7802 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3994 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1122 70),Z5068,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2218,(R (R Z6116 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R Z4246 u124 124),Z512,Z512⟩,⟨Z1465,(R Z5251 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6430,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4458,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7694,Z3495,Z3495⟩⟩,⟨⟨Z934,(R Z4722 u124 124),Z934,Z934⟩,⟨Z1980,(R Z5734 u106 106),Z1980,Z1980⟩,⟨(R u63 Z2824 63),Z7108,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z4792 u106 106),Z979,Z979⟩,⟨(R u36 Z2048 36),Z5834,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2885 u24 24),Z7158,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4048,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5141 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2256 36),(R Z6215 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3127 63),Z7387,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4314 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1509,(R (R Z5313 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6562,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),(R (R Z5539 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6803 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3561,(R Z7734 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,Z4838,Z1025,Z1025⟩,⟨Z2135,Z5856,Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4166,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨Z2345,(R (R Z6350 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3195,Z7443,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4380 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1546,(R Z5366 u106 106),Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z6622,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4650 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1835 36),(R (R Z5574 u26 26) u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2755,Z6845,Z2755,Z2755⟩,⟨Z3619,Z7762,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3883,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1072,Z4890,Z1072,Z1072⟩,⟨Z2152,Z5996,Z2152,Z2152⟩,⟨(R Z2991 u26 26),(R (R Z7250 u82 82) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5224 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2377,(R (R Z6384 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3220,(R (R Z7506 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z694,(R (R Z4420 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1628 u24 24),(R Z5415 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2569 113),Z6679,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7642,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z5636 u106 106) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2793 102),(R (R Z7068 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3688,(R Z7824 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,(R (R Z5074 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2229,Z6131,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4258 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,Z5267,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6446,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z716,Z4482,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5517 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6761 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,Z7708,Z3508,Z3508⟩⟩,⟨⟨Z948,(R (R Z4754 u26 26) u90 90),Z948,Z948⟩,⟨Z2015,(R Z5748 u124 124),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z7117,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z960,Z4767,Z960,Z960⟩,⟨(R Z2025 u104 104),(R Z5819 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4022 u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1168,(R (R Z5103 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2238,Z6151,Z2238,Z2238⟩,⟨Z3087,Z7340,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),Z4270,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5295 u106 106),Z1491,Z1491⟩,⟨Z2476,Z6523,Z2476,Z2476⟩,⟨(R u127 Z3251 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1757 102),(R (R Z5524 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2658,(R (R Z6779 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3525,(R Z7715 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R (R Z4813 u26 26) u90 90),Z990,Z990⟩,⟨Z2104,(R Z5843 u106 106),Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4134 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5167,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2303,(R (R Z6294 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4344 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1520,(R (R Z5332 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4624 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1824 36),(R (R Z5562 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),Z6815,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7740,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,Z4858,Z1048,Z1048⟩,⟨Z2141,(R Z5869 u124 124),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z5197,Z1375,Z1375⟩,⟨Z2352,(R (R Z6363 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3201,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4398 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1551 u90 90),(R Z5399 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6649 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7590 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z788 79),(R Z4660 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R (R Z5579 u26 26) u90 90) u124 124),Z1871,Z1871⟩,⟨(R Z2777 u38 38),Z6853,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3639,(R Z7779 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3926,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1083,Z4900,Z1083,Z1083⟩,⟨Z2157,Z6011,Z2157,Z2157⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7275 u82 82) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4224,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R (R Z5231 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2388 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3225,(R (R Z7511 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z703,(R Z4442 u106 106),Z703,Z703⟩,⟨Z1645,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6710,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7672 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z887,Z4706,Z887,Z887⟩,⟨(R u102 Z1967 102),Z5682,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3710,(R Z7829 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z4777 u106 106),Z967,Z967⟩,⟨(R u36 Z2035 36),Z5824,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2860,(R Z7138 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u70 Z290 70),Z4030,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1177 u88 88),(R (R Z5112 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2243,Z6168,Z2243,Z2243⟩,⟨Z3094,Z7351,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z595 76),Z4294,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1497,(R Z5301 u124 124),Z1497,Z1497⟩,⟨Z2492,(R Z6544 u104 104),Z2492,Z2492⟩,⟨(R u127 Z3255 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4500,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R (R (R Z5530 u26 26) u90 90) u124 124),Z1808,Z1808⟩,⟨(R u36 Z2667 36),(R (R Z6795 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3538,Z7724,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1006,Z1006⟩,⟨Z2121,(R Z5847 u106 106),Z2121,Z2121⟩,⟨Z2912,(R Z7186 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5174 u106 106),Z1287,Z1287⟩,⟨Z2326,Z6318,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4360,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1530,(R (R Z5337 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4632,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1828 36),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2732 113),(R Z6832 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R Z7751 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R Z4881 u124 124),Z1057,Z1057⟩,⟨Z2145,Z5935,Z2145,Z2145⟩,⟨Z2971,(R Z7234 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5204,Z1388,Z1388⟩,⟨Z2360,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2360,Z2360⟩,⟨Z3212,(R (R Z7498 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4406 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5404,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6659,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,Z7629,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z792 79),(R Z4672 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R (R Z5583 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),Z6873,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3666,Z7788,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3982,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1110 70),Z5060,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2212,(R Z6103 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3024 63),Z7305,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4238,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,(R Z5240 u106 106),Z1447,Z1447⟩,⟨(R Z2397 u106 106),Z6402,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3229,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u70 Z708 70),Z4452,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1656 u88 88),(R (R Z5430 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z6744,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7690 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z922,(R Z4716 u124 124),Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5725 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3722,Z7839,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R Z4785 u26 26) u90 90),Z973,Z973⟩,⟨Z2039,Z5831,Z2039,Z2039⟩,⟨(R Z2882 u24 24),(R Z7154 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u70 Z294 70),Z4038,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨(R u36 Z2250 36),(R Z6195 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3124,Z7365,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z602 76),(R Z4306 u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1503,Z5309,Z1503,Z1503⟩,⟨Z2503,Z6551,Z2503,Z2503⟩,⟨(R u127 Z3260 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R Z5536 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6800 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3553,Z7730,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4823 u26 26) u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5852 u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4160,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2342,Z6339,Z2342,Z2342⟩,⟨Z3177,(R (R Z7410 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4374 u26 26) u90 90),Z618,Z618⟩,⟨Z1540,(R Z5345 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2534 113),Z6611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4640,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1832 36),(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2745 113),(R Z6841 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7758,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R Z4886 u106 106),Z1065,Z1065⟩,⟨Z2149,Z5978,Z2149,Z2149⟩,⟨(R Z2988 u26 26),(R Z7244 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4198 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5208 u26 26) u90 90),Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R (R Z6380 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3216,(R (R Z7503 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z683,(R (R (R Z4414 u26 26) u90 90) u124 124),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5412,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6669,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z7639,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4684,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5591 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,Z7058,Z2790,Z2790⟩,⟨Z3683,(R Z7819 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3996 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5069,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2219,Z6118,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4248 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z5261 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6434,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4460,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5510 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6752 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z7698 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z935,(R Z4724 u124 124),Z935,Z935⟩,⟨Z1989,(R Z5735 u106 106),Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z7111 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z4795,Z980,Z980⟩,⟨(R u36 Z2049 36),(R Z5835 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2886,Z7159,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z4122,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5144,Z1273,Z1273⟩,⟨(R u36 Z2259 36),(R Z6219 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3128 63),Z7391,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4316 u26 26) u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1510,(R Z5320 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6563,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4538,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1820 36),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6804 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z4848,Z1031,Z1031⟩,⟨Z2137,Z5857,Z2137,Z2137⟩,⟨(R u113 Z2947 113),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z380 70),Z4168,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1366,(R Z5192 u124 124),Z1366,Z1366⟩,⟨Z2347,(R (R Z6354 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3196,Z7485,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4390 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1547 u90 90),Z5369,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2538 113),Z6626,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u124 124),(R (R Z7564 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4652 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1836 36),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2764,Z6847,Z2764,Z2764⟩,⟨Z3620,Z7765,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3884,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1074,Z4894,Z1074,Z1074⟩,⟨Z2153,Z5999,Z2153,Z2153⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7254 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R (R Z5227 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2378,(R (R Z6386 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3221,(R (R Z7507 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R Z695 u6 6),Z4422,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1629,(R Z5417 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2570 113),Z6683,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7645 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4694,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5656 u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2794,(R (R Z7082 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3697,(R Z7825 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4004,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1153 u24 24),(R Z5081 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨(R Z3068 u124 124),(R (R Z7316 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4260 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R Z5285 u106 106),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6455,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4484,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5518 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z6765 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3510,Z7711,Z3510,Z3510⟩⟩,⟨⟨Z949,Z4756,Z949,Z949⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z7121 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,Z4768,Z964,Z964⟩,⟨(R Z2027 u104 104),(R Z5820 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z7132,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4024 u106 106),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1171,(R (R Z5104 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2240,Z6159,Z2240,Z2240⟩,⟨Z3091,Z7343,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),Z4282,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R Z5296 u106 106) u124 124),Z1494,Z1494⟩,⟨Z2477,Z6535,Z2477,Z2477⟩,⟨(R u127 Z3252 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4494,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5525 u26 26) u90 90) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2664 36),Z6782,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3527,(R Z7717 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R (R Z4814 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2107,(R Z5844 u106 106),Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7176 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4136 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5168,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2304,Z6298,Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4348,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1525 u26 26),(R (R (R Z5333 u26 26) u90 90) u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2527 113),Z6583,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4626,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1825 36),(R (R Z5563 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2719 49),Z6826,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,Z7747,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,(R Z4876 u106 106),Z1051,Z1051⟩,⟨Z2142,Z5870,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z5200,Z1376,Z1376⟩,⟨Z2354,(R (R Z6364 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3208,(R (R Z7495 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4400 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1552 u90 90),(R Z5400 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6652 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7591,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4662 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R (R Z5580 u26 26) u90 90),Z1885,Z1885⟩,⟨(R Z2778 u38 38),Z6855,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,(R Z7781 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3951,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1085,(R Z4901 u124 124),Z1085,Z1085⟩,⟨Z2159,Z6015,Z2159,Z2159⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7291 u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4226 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u76 Z1428 76),(R (R Z5232 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2389 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3226,(R (R Z7512 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z704,(R Z4444 u106 106),Z704,Z704⟩,⟨(R Z1653 u88 88),(R (R Z5425 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,Z7677,Z3465,Z3465⟩⟩,⟨⟨(R Z888 u26 26),Z4708,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5683,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2801,(R (R Z7089 u24 24) u88 88),Z2801,Z2801⟩,⟨Z3718,(R Z7831 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z4780,Z969,Z969⟩,⟨(R u36 Z2036 36),(R Z5826 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,Z7139,Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4032,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2244 36),(R Z6175 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3095,Z7356,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z599 76),Z4296,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1499,Z5303,Z1499,Z1499⟩,⟨Z2493,Z6546,Z2493,Z2493⟩,⟨(R u127 Z3256 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4502,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R (R Z5531 u26 26) u90 90),Z1809,Z1809⟩,⟨Z2669,(R (R Z6796 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3540,Z7726,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R (R Z4820 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2122,(R (R Z5848 u106 106) u124 124),Z2122,Z2122⟩,⟨(R u49 Z2914 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z5176 u106 106) u124 124),Z1341,Z1341⟩,⟨Z2327,Z6326,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4368,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1534,(R (R (R Z5338 u26 26) u90 90) u124 124),Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7557 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4634,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1829 36),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2733 113),Z6834,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7753 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,Z4882,Z1058,Z1058⟩,⟨Z2146,Z5959,Z2146,Z2146⟩,⟨Z2976,(R Z7235 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5205,Z1389,Z1389⟩,⟨Z2361,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2361,Z2361⟩,⟨Z3213,(R (R Z7499 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4408 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6663,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z7635,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z793 79),Z4676,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,Z6875,Z2783,Z2783⟩,⟨Z3668,Z7790,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3986,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1111,Z5062,Z1111,Z1111⟩,⟨Z2214,Z6110,Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4242,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1452,Z5243,Z1452,Z1452⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z709,Z4454,Z709,Z709⟩,⟨(R Z1657 u88 88),(R Z5436 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),Z6747,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,Z7692,Z3491,Z3491⟩⟩,⟨⟨Z925,Z4718,Z925,Z925⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,Z7845,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z4788,Z974,Z974⟩,⟨Z2040,Z5832,Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R Z7155 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,⟨Z1248,(R Z5136 u124 124),Z1248,Z1248⟩,⟨(R u36 Z2253 36),(R Z6199 u82 82),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3125 63),Z7375,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4308 u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1504,(R Z5310 u124 124),Z1504,Z1504⟩,⟨(R Z2504 u104 104),Z6555,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z5537 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u124 124),(R (R Z6801 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3555,Z7731,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4824 u26 26) u90 90) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),Z5853,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4162 u106 106),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1356,Z5187,Z1356,Z1356⟩,⟨Z2343,Z6342,Z2343,Z2343⟩,⟨Z3185,Z7440,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4376 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1541,(R Z5350 u124 124),Z1541,Z1541⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4646,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1833 36),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2750,Z6842,Z2750,Z2750⟩,⟨Z3617,Z7759,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1070,(R (R Z4887 u106 106) u124 124),Z1070,Z1070⟩,⟨Z2150,Z5991,Z2150,Z2150⟩,⟨(R Z2989 u26 26),(R Z7245 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4200 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5222 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2370 u38 38),(R (R Z6382 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3218,(R (R Z7504 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z690,(R (R (R Z4416 u26 26) u90 90) u124 124),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5413 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6670,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7640,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4688 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5601 u106 106),Z1923,Z1923⟩,⟨(R u102 Z2791 102),Z7062,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3684,(R Z7822 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R Z5071 u124 124),Z1129,Z1129⟩,⟨Z2223,Z6127,Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4250,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,Z5264,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6438,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4466,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6754 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7700,Z3498,Z3498⟩⟩,⟨⟨Z940,Z4726,Z940,Z940⟩,⟨Z2001,(R (R Z5736 u106 106) u124 124),Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z7112,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3817,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z4796,Z984,Z984⟩,⟨Z2050,Z5836,Z2050,Z2050⟩,⟨Z2896,Z7162,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),Z4124,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R Z5146 u124 124),Z1274,Z1274⟩,⟨(R u76 Z2275 76),(R Z6223 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3140 63),Z7393,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4320,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1514,(R (R Z5327 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u49 Z2518 49),Z6566,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),(R (R Z5541 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6805 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3581,Z7736,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,Z4851,Z1032,Z1032⟩,⟨Z2138,Z5859,Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4170,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1369,(R (R Z5194 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2348,(R (R Z6358 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3197,(R (R Z7489 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4392 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),(R Z5371 u124 124),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2539 113),(R Z6630 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R (R Z7565 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4654 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1837 36),(R (R Z5576 u26 26) u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2768,(R Z6849 u104 104),Z2768,Z2768⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3885,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨Z2154,(R Z6004 u104 104),Z2154,Z2154⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7256 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z455,Z4208,Z455,Z455⟩,⟨Z1412,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1412,Z1412⟩,⟨(R u102 Z2382 102),(R (R Z6388 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3222,(R (R Z7508 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z696 u6 6),Z4426,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1630 u24 24),(R (R Z5418 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),Z6691,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z7646,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4696,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),Z5659,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2795 102),(R (R Z7083 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3701,(R Z7826 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),Z4006,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1154 u24 24),Z5084,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2231,Z6135,Z2231,Z2231⟩,⟨Z3080,(R (R Z7317 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z550 79),Z4262,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5288,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6495,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,(R Z4486 u106 106),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6767,Z2647,Z2647⟩,⟨Z3517,(R Z7712 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z950,Z4757,Z950,Z950⟩,⟨Z2019,(R Z5752 u124 124),Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z7123,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28672 ok28672)
