import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 837768490630152232) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 1004423675128807474) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 11945787428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1974447) (lf 112162668904506) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151174) (lf 7969624018563054534664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130803) (lf 828753598149492774) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 131952334995496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279119913) (lf 927840484922605620) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555767885) (lf 8560172030501967134728) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050813) (lf 7305793459875714990136) (lf 17249050813) (lf 17249050813))) (node (node (lf 118757323341960) (lf 819734302656217104) (lf 118757323341960) (lf 118757323341960)) (node (lf 680003) (lf 1004406080123928584) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 972858889278357524) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560280153176907939914) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 123151745351720) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 990904631520952460) (lf 12617244732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 1044938474622779428) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3539315) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 13690896460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777753) (lf 846751500763168776) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 8117540261217354580006) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013707411) (lf 1335380) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1117004865827602504) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 8560262102494514708488) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056439) (lf 8560235107285029503032) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 100066027552796) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 9396019212) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 7748461254658811691028) (lf 7449944167) (lf 7449944167)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 138546787287080) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026216531) (lf 13288333382) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 972888576092618788) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363464596172608782356) (lf 16643981396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16711885015) (lf 7969741112153366380552) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 7231952437086679138354) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645083369476) (lf 13086916680) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126003273486450842) (lf 927853679062138956) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778327) (lf 76973061996556) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 8560262131081817030716) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663780156267462668) (lf 981870486714122268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 122607492284452) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 8560181044298291658772) (lf 62129454243913) (lf 62129454243913)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3195229) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 112162266251316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369429) (lf 15570108479) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582629) (lf 93469628776486) (lf 16980582629) (lf 16980582629))) (node (node (lf 3154239499) (lf 1335336) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 810743595270570030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 101164197019656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 11946262578) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 79170474672144) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 1135026961187029076) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668568) (lf 108861046964236) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 972885278900027460) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651824268) (lf 11677319208) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 99740291179273090748661770) (lf 14966636582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465828) (lf 1044916484659019796) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 1080962874132037672) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 1004411580903374904) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1044932977064558628) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731907719) (lf 3244397) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 6124985639985762959368) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 7305793449980110340134) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 12080930868) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750364200) (lf 918834384642572342) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555702301) (lf 8560181037701221892104) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 8117450199120411656248) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 810733698323644444) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 9127583752) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 91269397528596) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 127557442535506) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 112155823800360) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 1004423675799896124) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 13153894436) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 9127100424) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130777) (lf 8560090984400371990570) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 119852807913544) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890863261) (lf 7231790286609372577804) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023647) (lf 1044936275868319800) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 122604942622732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 103364025614356) (lf 6912794663) (lf 6912794663)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 1080987063388209192) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 122608834936902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023667) (lf 14764703780) (lf 2023667) (lf 2023667))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685058227) (lf 136353804124246) (lf 12685058227) (lf 12685058227)) (node (lf 51133398278219) (lf 93467615510536) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 103366038880306) (lf 2056315) (lf 2056315))) (node (node (lf 12147925139) (lf 136352529055816) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504349) (lf 1080976068271833164) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 93467883945996) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 111063828348996) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230805) (lf 8043699236229295472668) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745221) (lf 122608834625572) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 118757188632596) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 119858847760436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 1826924) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110080740) (lf 7231925408891845099558) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11745239183) (lf 100066497314856) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 819754093060210740) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 8560117987306438590472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8117540267814424346674) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 9664266256) (lf 14429905047) (lf 14429905047)) (node (lf 1135011022429913244) (lf 9298167939321234718810) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876647) (lf 115458116829196) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 111063962566726) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 589864) (lf 778273) (lf 778273)) (node (lf 113813212455051) (lf 11409285162) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549880550) (lf 882796790993436708) (lf 136355549880550) (lf 136355549880550)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1135007169977434152) (lf 352291) (lf 352291)) (node (lf 121509793849541) (lf 945857083193573432) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 945857082320945188) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 92484965266054652776169490) (lf 688200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 81372987424776) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 108862791794726) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 1008906378532257846) (lf 1515703) (lf 1515703)) (node (lf 68725718556701) (lf 118756383326216) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 111063023042616) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 85767544438812) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 1004421473286946824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 7305712375291212873748) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 14496399448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 1080976068271767592) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 13153894463) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 1044942872669356068) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 123159127523406) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769429) (lf 1044909887320260616) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 8560172049193664806954) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 138546787287112) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197264028) (lf 666609717912698892) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658067569) (lf 8560172059089269456956) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 1004406080929234964) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 7453367392674450538516) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 882786900221427845) (lf 3211609) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10920940888539839889416) (lf 98967723868206) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 133605361344659) (lf 1004421477716131914) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 990907372917112868) (lf 16577880275) (lf 16577880275))) (node (node (lf 7526974222789667537028) (lf 10939924496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685058197) (lf 136354072559706) (lf 12685058197) (lf 12685058197)) (node (lf 121510733439179) (lf 97865662087176) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 107764085456946) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733704834072708) (lf 136352529055828) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1423205656064114740) (lf 8265123241897275113548) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 12986944728738600517664) (lf 8560117989505461846028) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 118760409858116) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 981870486714220572) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532535098123534344) (lf 1826852) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820872) (lf 7969939277134040809492) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 138550545711156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544200349672429731908) (lf 122610042896472) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 138554707312820) (lf 8117369124431514189862) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 11745222791) (lf 112161125400616) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685277862) (lf 963869282075738164) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057755) (lf 103363220307976) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 7231970454783723536440) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12416376969) (lf 123154966773776) (lf 12416376969) (lf 12416376969)) (node (lf 1548473) (lf 1004379691844468744) (lf 1548473) (lf 1548473)) (node (lf 1925349) (lf 9396125708) (lf 1925349) (lf 1925349)) (node (lf 3457291) (lf 127556637229126) (lf 3457291) (lf 3457291))) (node (node (lf 188431) (lf 14362001448) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 1004406082942500914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 990883183660941348) (lf 7315742763) (lf 7315742763)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 113254932742184) (lf 1466531) (lf 1466531)) (node (lf 120960038027460) (lf 122607895412792) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194319) (lf 101162317971492) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3457393) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 16107044936) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 747672307484622856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 127554489745446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 13691543628) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 918836583665827898) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726917660) (lf 7969939270536971042824) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105595) (lf 127555697705016) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 1116978477548240924) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 1004400582834143244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 8560090972305744085012) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 972892975481421906) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 119852807913512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 972885278027612228) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 972886377069330468) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 14362001492) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987498068) (lf 6936723444023752441864) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712016089) (lf 120957688315946) (lf 16712016089) (lf 16712016089))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109979) (lf 1008926169741606984) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232406172) (lf 909804095509135372) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8657969249) (lf 118759872987196) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 810733699665920028) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 14966489108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 8117450179329202356244) (lf 16577781927) (lf 16577781927)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 117659421818926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 14496292952) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 118754504278052) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095555379332) (lf 107212047974416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424767508531) (lf 138553498501216) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 8560090965708674318344) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8117459203021131530290) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 85771570872336) (lf 1237139) (lf 1237139)) (node (lf 12685107381) (lf 981897974504915022) (lf 12685107381) (lf 12685107381)) (node (lf 141302345474265) (lf 7969876222341210996748) (lf 141302345474265) (lf 141302345474265)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 8265123215508996046876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 58829979639883) (lf 14966161444) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487591464) (lf 8117540251321749930004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424567))) (node (node (node (lf 40133315338247) (lf 3162467) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745419407) (lf 123157516910646) (lf 11745419407) (lf 11745419407)) (node (lf 12544200349672429617172) (lf 6789032397843495747592) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147479) (lf 101166210285606) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 117660831105064) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 7600977391653600460852) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 7453367386077380771848) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498287898684) (lf 7748479288848530505784) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14563844233) (lf 6862999522521609830416) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1004393985495842824) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 801722100888141844) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 118760812511306) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 16643981352) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 11946156082) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1044928579017981988) (lf 16846250187) (lf 16846250187)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 98960878764072) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 122607492759602) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 945853783786012708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205152082650513412) (lf 3342697) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174669969) (lf 113262180548666) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215151126) (lf 8559919828922833928200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 7305757421183091310630) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 131954482479144) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1405154423445291048) (lf 1008905279020630068) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725987057749) (lf 882780301003620360) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980353213) (lf 107764488110136) (lf 16980353213) (lf 16980353213))) (node (node (lf 118759605059732) (lf 1116971880478736400) (lf 118759605059732) (lf 118759605059732)) (node (lf 1614019) (lf 882780300131205128) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 990873288056274964) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 990902975944425546) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 131948912115752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120960037978252) (lf 14966816828) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040911023) (lf 103361341259812) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348821) (lf 882780298319003656) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445145505848) (lf 8560262118987189125158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1135019264605519944) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733389981) (lf 8560280116893024223240) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 8117540271112959230008) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 102265050841116) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 14966423564) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 7969822183543728963604) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 1008923970718318632) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 14966898758) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 111057922768932) (lf 8255332403) (lf 8255332403))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 16912449620) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950553) (lf 8117315064743311228936) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 101167015591986) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980840616371454885892) (lf 117660831105096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486385306) (lf 963882476215369804) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778319) (lf 6789149493632830849036) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 108864805060676) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 1008892084880998428) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 122607894986788) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243881) (lf 111060607123476) (lf 62129454243881) (lf 62129454243881)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3244381) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 113261777895476) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 15570108511) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582581) (lf 8560054953404329705510) (lf 16980582581) (lf 16980582581))) (node (node (lf 5301985295) (lf 548904) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 7527082325669036064814) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 7748461248061741924360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7969939293626715226162) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 98965710602256) (lf 14429642899) (lf 14429642899)) (node (lf 12685058205) (lf 1135030259721961556) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 111060070252556) (lf 843877) (lf 843877)) (node (lf 3457287) (lf 8560280149878373056580) (lf 3457287) (lf 3457287))) (node (node (lf 270363) (lf 12080021544) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 122606687453222) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 765703198936973348) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326265)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 6509830161) (lf 1135006070465789992) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 1004413779926663224) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 846777889042399268) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731907717) (lf 3260781) (lf 9731907717) (lf 9731907717)) (node (lf 32439284441139) (lf 136351925076026) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 6567707497755597504520) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 107763280150566) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 12080144436) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058262892584) (lf 100061195862070) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 68725987057693) (lf 111059801817096) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 8560172056890246201400) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 819740897712603164) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 14966390792) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8560036929110215540756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 14093746258) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 963882476215304232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 122608163848252) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 945863679390810148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 136353133035596) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 945830694041714696) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130745) (lf 101166478721066) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 123151745450056) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 7453151215494289850380) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 7305793462074738245692) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 10469670940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 122605478903828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 7969840197942238478356) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 1117015860944044072) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 13556768842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056435) (lf 15570108452) (lf 2056435) (lf 2056435))) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170901) (lf 138552827412566) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357961290) (lf 8560054936911655288840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 7969840214434912895026) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 112155823800355) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860085) (lf 1135019264605585484) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 97865930522636) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 8117477227315245695044) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 8265060165114212745244) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166948361) (lf 122609103093796) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 120956211920916) (lf 66528037642281) (lf 66528037642281)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1004421478253002834) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461781422260) (lf 97867675353126) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 13892722831) (lf 107214597963816) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 828737105475076104) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 8560262125584258891826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659209) (lf 112159850332176) (lf 10134659209) (lf 10134659209)) (node (lf 516155) (lf 9298240000213807661152) (lf 516155) (lf 516155)) (node (lf 942183) (lf 118756651761676) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 115462009143366) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 13690830888) (lf 221207) (lf 221207)) (node (lf 120410282221707) (lf 14966669354) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549880548) (lf 11140382756) (lf 136355549880548) (lf 136355549880548)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 102259413696552) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 1004418177973239864) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 972878680487821348) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319406406334308386) (lf 14362001480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164759) (lf 7748299118475156291592) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 8560181054193896308774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 589859) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1116992771199762486) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 120955406614536) (lf 68725718491165) (lf 68725718491165)) (node (lf 974959) (lf 115461069619256) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 981870486713860124) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 1044909887320743944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 127558113624156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1135019264605519912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998050958) (lf 13154115652) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 107759387836452) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834773) (lf 131955220676686) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426865737) (lf 74774038741000) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018089) (lf 108863060230186) (lf 17249018089) (lf 17249018089))) (node (node (lf 29139004465171) (lf 16644333688) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001394393259) (lf 981902372551442504) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 747674506507878412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 108864268189756) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 131951865233436) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 1004410478975811604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 11677532206) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089990970954113218) (lf 1004423676739420234) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 1044950569250865188) (lf 16577880243) (lf 16577880243))) (node (node (lf 918813498284261508) (lf 13087408144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 138003542139091) (lf 7748434226463977652232) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 7748515314347014651954) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227950108) (lf 9298140910026889052236) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106390194929471084095537184) (lf 103363488743436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 120959433146436) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 1008892084881096732) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532535098123517960) (lf 122609640030244) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487820840) (lf 8117513229723985657876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 12214403126) (lf 11745452199) (lf 11745452199)) (node (lf 102762089264516544363790356) (lf 5460866824533992112136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138555109966004) (lf 8560090982201348735014) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 13892706439) (lf 113260637044776) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685277846) (lf 981883680853655604) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555816989) (lf 7969840191345168711688) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553852) (lf 7305757431078695960632) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14563860617) (lf 131951059927056) (lf 14563860617) (lf 14563860617)) (node (lf 2105533) (lf 666607518017028104) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 8560262104693537964044) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 13288439878) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 14630469672) (lf 778263) (lf 778263)) (node (lf 8634004080183119200394) (lf 1004410480989077554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 91266713174052) (lf 7181262891) (lf 7181262891)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 5637734440) (lf 55528894308389) (lf 55528894308389)) (node (lf 990904631520952460) (lf 1004410481660166204) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 12616957988) (lf 16175194287) (lf 16175194287))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 100617462112403) (lf 16643981384) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 765686706262540296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417176) (lf 11140956198) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5570453523) (lf 13691805772) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 963882476215304264) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977997) (lf 8117513223126915891208) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 12348915768) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 1134992876326158364) (lf 10537361547) (lf 10537361547)) (node (lf 125357547602052) (lf 1004403881369075724) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 6936804515414115024916) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 8560280157574954451026) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 123151745450024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 1004421477313478724) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 990900775847247908) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797112474236461066) (lf 3441021) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339638464533) (lf 14630469716) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 7231871349203642138632) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712016057) (lf 127554758180906) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182836931262867980292) (lf 107214061240366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260044443) (lf 1080987063388209224) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 9395535884) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 120958896275516) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 927827290380369948) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 1004421474092253204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8560172037099036901396) (lf 15503777959) (lf 15503777959)) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 102816082649227) (lf 100067638165556) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 14967046232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582643) (lf 1044956066809085988) (lf 16980582643) (lf 16980582643))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139035) (lf 6936804508817045258248) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 8560181060790966075442) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 9664004112) (lf 1237127) (lf 1237127)) (node (lf 12685107357) (lf 981902372551442516) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 8117450174931155845132) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 8560235113882099269700) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 9298140883638609985564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174300683) (lf 1004403883113906214) (lf 58829174300683) (lf 58829174300683)) (node (lf 108807751488355205353373736) (lf 972858890620960788) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473719))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 7231754255613330292744) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7969822193439333613606) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 119857706909736) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 918833285667848244) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605901) (lf 107761266884616) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599005) (lf 8117414170323392626744) (lf 16980599005) (lf 16980599005))) (node (node (lf 14564139157) (lf 7527082309176361648144) (lf 14564139157) (lf 14564139157)) (node (lf 565315) (lf 801715506838388744) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 882786895388770324) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 120959835799626) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 16912449576) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 14966734898) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 828760191729549348) (lf 16846250155) (lf 16846250155)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 122056126677134) (lf 918833285130780712) (lf 122056126677134) (lf 122056126677134)) (node (lf 59928551710733) (lf 1004406083345154104) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 972875381952888868) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9740205152083120300038) (lf 3178861) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1974417) (lf 12482936890) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215052822) (lf 630578721870413832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 103365233573926) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 138549404860456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11511308765289750364200) (lf 8043744285419708792884) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555767837) (lf 108860778528776) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 7748515317645549535288) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118759605059720) (lf 918813494458548240) (lf 118759605059720) (lf 118759605059720)) (node (lf 1630403) (lf 1004410478170505224) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1044916484390027284) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 118761349382226) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 136347495497768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 1004418178241675324) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 891820483057057828) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 119860458373196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603593) (lf 891787497707962376) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070709319761976) (lf 8560280133385698639910) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1117005965339246664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1044909887589253128) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 8560262128882793775160) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 10469572636) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 1004418175020449804) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 8117396136133673811988) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1117010363385823272) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 1004421477447696454) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 14093533220) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093899) (lf 3408255) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622771) (lf 123159664394326) (lf 12416622771) (lf 12416622771)) (node (lf 136354476007638) (lf 8560036922513145774088) (lf 136354476007638) (lf 136354476007638)) (node (lf 136904835801273) (lf 7969822200036403380274) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981059645553156100) (lf 123158389325896) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126002723126591642) (lf 981896874993287244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 91268860657676) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 7969885260326791331908) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 1134992876326420508) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 122608163455012) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 909808495837659156) (lf 66527500755017) (lf 66527500755017)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 12080283700) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 15571083368) (lf 51132995624981) (lf 51132995624981)) (node (lf 16711983285) (lf 6789203551122010554406) (lf 16711983285) (lf 16711983285))) (node (node (lf 9731956875) (lf 1597480) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 918829986596061230) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 7969822176946659196936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 8117513246216660074546) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 1117024657037197396) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 8117477196528920117260) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 990899677409542212) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 12214255656) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 1004403883382341674) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 801731996492808228) (lf 131957033582820) (lf 131957033582820)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 303139) (lf 100060390408232) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 12348809272) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 882806686598234148) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3309933) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878470707) (lf 13690830920) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 7231790284410349322248) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 8117450189224807006246) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 12215148598) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 918834385179476022) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556749) (lf 909801898767892488) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056863) (lf 108863999754296) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 85766739132444) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 1004418174752014344) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 93468420816916) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 120960775323736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 981896874993221672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 1004411581708681284) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 972885277557686308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 13825114190) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882121) (lf 972852292208590856) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 8560118005998136262698) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 131948912214088) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053652125) (lf 81373255860236) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153058960071049438) (lf 107764756545596) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 747678908379611156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 8560136008302017871892) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 1135030259721961512) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222074355730) (lf 14966931530) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990867) (lf 884772) (lf 1990867) (lf 1990867))) (node (node (lf 112710479093893) (lf 1597475) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685090997) (lf 123159932829786) (lf 12685090997) (lf 12685090997)) (node (lf 104576584825608357357961242) (lf 7231925392399170682888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 8560136024794692288562) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147990677) (lf 117660831105108) (lf 12147990677) (lf 12147990677)) (node (lf 68723570860061) (lf 8265105227498765598796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 8560090967907697573900) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 909834884116725828) (lf 2105569) (lf 2105569))) (node (node (lf 121506572230797) (lf 9298077833243826683932) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 516132) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 127553281785876) (lf 62129453998121) (lf 62129453998121)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 131953475846196) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 1004423677276291154) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110080692) (lf 7748434242956652068902) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 11745222795) (lf 10939334696) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 918833285130944564) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 7231970428395444469768) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 8560280139982768406578) (lf 2072701) (lf 2072701))) (node (node (lf 12416376981) (lf 9664364560) (lf 12416376981) (lf 12416376981)) (node (lf 516151) (lf 14965792804) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 120955675049996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 118760544075846) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 13825065000) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 1004421475568648234) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 945847186716147748) (lf 1925227) (lf 1925227)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 918836583665713192) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 1004421476508172344) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 990893079265738788) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 14630469704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 7969660047360073564168) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 118758396592166) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 589891) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983244) (lf 127552476479496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 909407) (lf 118759604551736) (lf 909407) (lf 909407))) (node (node (lf 3959644171) (lf 1008892084880736284) (lf 3959644171) (lf 3959644171)) (node (lf 97926681115943859833552900) (lf 122604674187272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 7748434233061047418900) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 14764834908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 113255335444520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998018190) (lf 14966882372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 13288128548) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 6272640657369000624136) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 111062083518506) (lf 17249018073) (lf 17249018073))) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393243) (lf 1008923970718318664) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 828739301008506892) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034801) (lf 8560181066288524214332) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 136349911810076) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 1004411578487455764) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 7748515297854340235284) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380318601250) (lf 112161863598126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 981902380672499858) (lf 14093639762) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 990910671452045348) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095555379338) (lf 878297594512916496) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 7969795155348894924808) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 8560172053591711318066) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691175955) (lf 1117010368419266646) (lf 3691175955) (lf 3691175955)) (node (lf 11658900734477227950108) (lf 9150593979034708475980) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12987084341976450695200) (lf 7453367388276404027404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 127556503011396) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 1116978477548601372) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 122610042732580) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 8560235087493820203028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 112162400469046) (lf 11745452175) (lf 11745452175)) (node (lf 12544200349672429731860) (lf 630578717038575624) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 113262784528424) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685179542) (lf 1008905279020531764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398294605) (lf 8560136001704948105224) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227422780) (lf 7453331383668640809016) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14564139159) (lf 136349106503696) (lf 14564139159) (lf 14564139159)) (node (lf 2105529) (lf 1004384089891045384) (lf 2105529) (lf 2105529)) (node (lf 1876163) (lf 8560280119092047478796) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 15033172008) (lf 778255) (lf 778255)) (node (lf 8634058123378647646346) (lf 1004411580500721714) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 909820588183601188) (lf 16040943819) (lf 16040943819)) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 10773132748219717271556) (lf 117653516124200) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 112713499443340) (lf 1004411581171810364) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943823) (lf 972880879511109668) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 16912449608) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 801715503818375176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259417144) (lf 7969939287029645459494) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 981896874993221704) (lf 2039993) (lf 2039993)) (node (lf 139103322218715) (lf 8560235080896750436360) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 7969939296925250109496) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 95667980976156) (lf 12550643867) (lf 12550643867)) (node (lf 1026932878448541828) (lf 1004406080392364044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876165) (lf 7231952420594004721684) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 1044953868054364248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 131948912214056) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757764691) (lf 1004423676336767044) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 1044943972181000228) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661720085) (lf 15033172052) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711884985) (lf 11409391658) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182981046450943836164) (lf 981883680853491747) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846779546229620890) (lf 1117015860944044104) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794719) (lf 972854491231846412) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 127555966140476) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 85767544700956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964805) (lf 122606686879780) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 882786898073387028) (lf 1908841) (lf 1908841)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 14764728412) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712097973) (lf 120953527566372) (lf 16712097973) (lf 16712097973))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 7231952413996934955016) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 118759201898546) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 810727101253877776) (lf 1499287) (lf 1499287)) (node (lf 16980091067) (lf 1008926169741606996) (lf 16980091067) (lf 16980091067)) (node (lf 123709958095064) (lf 8560172032700990390284) (lf 123709958095064) (lf 123709958095064)) (node (lf 3318163) (lf 945863681135755332) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873428) (lf 9298167905236374257692) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 99740291233317385855918146) (lf 1004413778718703654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803303) (lf 8560280123490093989908) (lf 136905372803303) (lf 136905372803303)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3178857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071952929991475342) (lf 136351656640566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 7453115184498247565320) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 8117396146029278461990) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143082815497) (lf 123156241842216) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 8265060178308352278580) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 7748515291257270468616) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598973) (lf 8560136028093227171896) (lf 16980598973) (lf 16980598973))) (node (node (lf 14564139145) (lf 810727103401459728) (lf 14564139145) (lf 14564139145)) (node (lf 581699) (lf 1004400582565707784) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 9932406804) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 127556905664586) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 810743593928343592) (lf 1826971) (lf 1826971)) (node (lf 59928551710789) (lf 1004418177570586674) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 846774590507466788) (lf 15772246187) (lf 15772246187)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 1008905279020367912) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 1004410481391730744) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 990889780730806308) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9740205152083120300036) (lf 3195245) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16107552912) (lf 123157785346106) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748167) (lf 666607514057605128) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 8560136018197622521894) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 11678277678) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405189058262908980) (lf 8265105214304626065460) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057741) (lf 7969885227341442498568) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 7969876246530466807864) (lf 1056891) (lf 1056891))) (node (node (lf 118759605043336) (lf 10469310492) (lf 118759605043336) (lf 118759605043336)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 81371108507668) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 120960372670546) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 138546787188776) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 1004421476776607804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 909834881834975268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 123158993305676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 909801896485879816) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130793) (lf 1044926380263669798) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 117653516222536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 666609713080860684) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 8560280143281303289912) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 112160655638556) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 1004421473555382284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 8560117993903508357140) (lf 7449927751) (lf 7449927751)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1008926169741606952) (lf 57727112241161) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 1004423676470984774) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13651140118578511626290) (lf 14496235556) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915996995733) (lf 131955757547606) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 747672312182259720) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 8560118010396182773810) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537312403) (lf 131954482479176) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 1008918473160163404) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 8560036924712169029644) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 8560181070686570725444) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186389) (lf 918820091528314908) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 122608700391460) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227497) (lf 115458653700116) (lf 62129454227497) (lf 62129454227497)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 117659824472116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 884831) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980418741) (lf 6936777503711955402790) (lf 16980418741) (lf 16980418741))) (node (node (lf 9731956871) (lf 107214061027368) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 95663149350958) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 8117396129536604045320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 8560235103986494619698) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 9150666042126304673878) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 909804097791148044) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 1044942872938086468) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 12482723880) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 1004410480452206634) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093924) (lf 846767993437601828) (lf 136355080093924) (lf 136355080093924)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 319523) (lf 1008906378532012072) (lf 319523) (lf 319523)) (node (lf 12249052438445024641036) (lf 14966784056) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 12348489764) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 13825065032) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441649815) (lf 7305577260705321746440) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 8560172046994641551398) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724123619464) (lf 12483584058) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 927841584434233398) (lf 12416639157) (lf 12416639157)) (node (lf 51132995575837) (lf 115457848393736) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007735) (lf 8560181064089500958776) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 918820090991149084) (lf 3959660571) (lf 3959660571)) (node (lf 97926090784102505085681668) (lf 972852292678778888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 7231925398996240449556) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 127557845188696) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1008918473160097832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998051014) (lf 1004413780731969604) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 990899676335603748) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 117661569302606) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332425) (lf 990866690986508296) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456441) (lf 107763548586026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 136347495596104) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520908) (lf 8559955859918876213260) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067577) (lf 7969876248729490063420) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 1004403881905946644) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 1135043453861691432) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 1004418179181199434) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990835) (lf 972892974139195428) (lf 1990835) (lf 1990835))) (node (node (lf 702640716170477700) (lf 107212047712272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622741) (lf 131956025983066) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357895706) (lf 7305712368694143107080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 7305793456577180106802) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925125) (lf 123158389325908) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810909) (lf 9150548943038434689100) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695256) (lf 101164465455116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 115461874925636) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 963856087936303132) (lf 121508719730843) (lf 121508719730843)) (node (lf 57730333745161) (lf 778276) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 9932996628) (lf 66527500509225) (lf 66527500509225)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 136351522422836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 122609640243282) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355684057268) (lf 7969795171841569341478) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 13892706443) (lf 13086818344) (lf 13892706443) (lf 13892706443)) (node (lf 828762948696850582) (lf 98961684234292) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817037) (lf 7305757404690416893960) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 1044932977333436466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563860629) (lf 117657408552976) (lf 14563860629) (lf 14563860629)) (node (lf 516143) (lf 122607895044152) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 120959567364166) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 688168) (lf 778267) (lf 778267)) (node (lf 8634058124478226456770) (lf 1004403883919212594) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 972868784883023908) (lf 7315742795) (lf 7315742795)) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 112155286896680) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 1004423675531460664) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1044936275599491108) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3441009) (lf 2885902347) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 15033172040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 8559955857719852957704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 120957419880486) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422724115) (lf 1597512) (lf 3422724115) (lf 3422724115)) (node (lf 1515701) (lf 9150666024534118629430) (lf 1515701) (lf 1515701)) (node (lf 105180088500219139439820828) (lf 9127690248) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 115457138689183988937637950) (lf 120958627840056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 1080949679992406044) (lf 6107389979) (lf 6107389979)) (node (lf 125358017388738) (lf 122604942032908) (lf 125358017388738) (lf 125358017388738)) (node (lf 6778560549) (lf 7969795161945964691476) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 15570141288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 117653516222504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 1004418178778546244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 945864778902454308) (lf 16175194345) (lf 16175194345))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286629) (lf 138552290541646) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438565960) (lf 6789149491433807593480) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249018041) (lf 118758665027626) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801122323) (lf 16912769148) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816351084699) (lf 1117010363385823304) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763637916) (lf 882782497342259212) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034785) (lf 111063291478076) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 138548935098396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 9932890132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 7969876226739257507860) (lf 16577781959) (lf 16577781959)) (lf 3375401))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 11677630510) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 14966997074) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 1044953867785797668) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095354028164) (lf 878301992559493136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 136354475212896) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 8117369107938839773192) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 108863597101106) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1117015865977405536) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656064065564) (lf 9298167931624653324364) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 12987084341976450662432) (lf 107761535320076) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227907) (lf 13154222148) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730829) (lf 1134992876326518812) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 122610311200804) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751456828358694338600) (lf 945837292856688660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359031))) (node (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452267) (lf 12214501430) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 6124949611188743929864) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147507) (lf 7305739406784581795878) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 117658683621416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986125593821334) (lf 1080962874132201524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605909) (lf 7305793433487435923464) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 103366441533496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416360585) (lf 138548129792016) (lf 12416360585) (lf 12416360585)) (node (lf 17181409464) (lf 122604673597448) (lf 17181409464) (lf 17181409464)) (node (lf 1876131) (lf 990868891083964428) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 115462277578826) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 16107044904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1004413779524010034) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 11408850980) (lf 16040943787) (lf 16040943787)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 10773348927599102173218) (lf 119852807815208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120960038027404) (lf 1004413780195098684) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943791) (lf 990895278289027108) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 113263388508236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 828737101985251336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259286072) (lf 8560235097389424853030) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1008918473160097864) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 8117540244724680163336) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 8117513249515194957880) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 98966515908636) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 1004410478438940684) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1044956067077619804) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 136347495596072) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026200147) (lf 122608700719172) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896979) (lf 13556596772) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887797112474236461060) (lf 3539325) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11363464596172608782372) (lf 16107044948) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101272279) (lf 91268592222216) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185305) (lf 6936804531906789441586) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981059645553156114) (lf 107214598111286) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1126003273486450858) (lf 1135030259721961544) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778331) (lf 1044912086343516172) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 12617351228) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 963856087936204828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 122606955348004) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 108861583835156) (lf 66528037642343) (lf 66528037642343)) (lf 3195179))) (node (node (node (lf 79187223900077411688054791) (lf 3178845) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 129204361715851) (lf 12080185396) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972369477) (lf 14967079004) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980533429) (lf 127550597431332) (lf 16980533429) (lf 16980533429))) (node (node (lf 5301739535) (lf 327715) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 138555109113976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 7305739390291907379208) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 127555295051826) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 918813493921382416) (lf 1761431) (lf 1761431)) (node (lf 103916399665309) (lf 1117012562409111636) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589668572) (lf 882782500026875916) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326211) (lf 8560262135479863541828) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873420) (lf 9150666010240467468316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 99739700883462732043010058) (lf 11140849702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803301) (lf 990873289130475540) (lf 136905372803301) (lf 136905372803301)) (lf 3211577))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433745) (lf 12482838586) (lf 1433745) (lf 1433745)) (node (lf 47834326425623) (lf 76974940848136) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8560118003799113007142) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 123158389325864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 8855355988668131672116) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 7969876220142187741192) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 846777892263657528) (lf 17249050845) (lf 17249050845))) (node (node (lf 101165137297544) (lf 9297969740255699828752) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 1004403881100640264) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 945837291111481364) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 13556875338) (lf 3440913) (lf 3440913))) (node (node (lf 1237135) (lf 819754091852234792) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 1004421476105519154) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498567338) (lf 882803388063301668) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p29303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42761c4909c9e8b085c7a2501b8432406a874c04f1f79439e0208392a0c7050c8318392a1cb046485950e38af619aa426c87510991f6645587d8a1c309d40528264a1bf01c42dd83ba81e303c4076802c87270dec1c950dd8afa008c11b50db8d0e43660ae82f288af0e2422b50d7831e06f286ac1a701ca0812869c7370a82433421d885510ae230c45c886b108e41740f28482a1a31cdc2588505216e433e1048877037a1e5e3fc8796a19b065c36b843b0999432e36f833ea193424c7158d7b08ca38ba2abc53d0aad431e25884a714850e6e024839aa18b15242a284c4a18716c42f350c18c2e18542c550bf82ba0bba85ec2090a0a42ee29e873720ba1a6c85cc86f115322ac45450b78a7a08242828552a16b16c42f150b386f601040a090630725115e32c812d08ad42c639e901f2136162a857c04b1fb50e76026839ca15b07e40bf47c58fee1f12855c20102fd42a60bf90a783f20772852c12308b1428e851846308ba38b2851ce4f08d238aa12dc2a7005a096c0d28342a1431c74382509f80ca08e284ec5470a92114a84dc5b90b6a1cb214ac21305294266230846719fd425e1c4812308ad425636f8340a127424c6bf84631b05424e23784671ca142462f882112001407e39e901ea11f1d041bb508d8712115a845c5a300b2175c844c083210f22043b6c8690ed942160ae82f4a1070e142d783b6a10308542d88234a05b0d941bb4fc781ba0db43088739205a18cc3e3cfc70f8d41fe06e8270a0fb1b7c1a14f75833a077a7a2c5fd015a099a6bbc72f0de935962c785d68c3f188c30f858a871f0dec1c74d5f8422024412c45618e9215826adcd5b1ebe0f1c7a24d5b879a0f047ba4d559aaa357c6ad83fd1aed357e6aa8d6507f6357a6b3c3cd0b1e0e4a6b2c4011aab359c6b284071aa941ee39087190d8d41e639886f4a0ef057c24d4f6588060ffc7b25075807a41ba839c1f9030141c6108809904b141be2c98394a0db102c2c985f106f60844048803d04b21ef41ca480390d2200a835c1f9030941a67f181408f1f21a43c750678c7218dc39650658e0619b2831c8050f231fdc3c850618af215ec3754faf8b763eba82fc139037941762588552886715140758432a0b71d341bb50598e9a157a82bc7410e094156308836f01ba09ba829c53d0e721552828c5950be208440488fff04ae3f0c3d1504f8db21cec396504d870a152c2a483ba8d831d3435f46af8d5e1b04396504b8132095a3e7c8b10f9d4126075810e88b704b422d42df86da0b7a823c7670ff9411601b8390a0870b8c7d74b5981460fc2227c44f16b141062a48fb3005a0664102503f91861f1a0ddc53d0aaa06ec81ec86d0f2b22e43ca503b82be061236cc6db0db2162a06cc4f31549035606a801501b108de10a8236a073028c1f94faf842a3eba818d0371eae40c47a45037a06e0ffc1fe8d70a06f3dfc2058d62a06b166435d85e294b31b74292870492df25bc13f8a58a06706442675031880a0ff46ab502f8c2218ca816c611045209c27e8c54b01ea3f42815c0a307e940a68148f57081235c2814c407081a355a813cd6d1f2a102c7a9487390ea21ca812c04b023a00b2811c15d06220612810c6d7032e0c9280fc6150e5940762a386e90e59406e32c812d05454066324858b0d0619ba800c56d2002182280bc591044540562d4805d0755404e3d2876791661d9a808c121201f012c0e88150a01b0164041500b835a131c3768536a0131b7c396500791121e9a802c24d0441400e3a887faa003221445888789fff083401d82249ffb17bc3024ffb808a04340694ff98be218127fbc0cf038a08127fac3910c123fc63ff8889914622223decff10f793fce348816905e5207e40f8ff191621fea7f7c1b501793fb600e801501193fae40f88b10f453fa60b58204873b105c1ce4fe7841207dc2a98799118621aa7f2c1431fc71ea43c6c8910f191dce40f88b10ee53f8635386b30e590e6602683989fbf1a8c3eb88c311493f7636e84e49fb7028406746bf8a8a1582305c6ad0d7e1cb2303c60b0aca181a7ecc16d04093f5e2f784010c113f562b485d49fa702841398264823b047c08e82049fa318942194fcf8a96189421b4fab84320b2c7d54fcd82ba0c3c0bf47b58a9610ca3b0c7610f69203e434880e9f9709cc1434fc98e2e18cc4608fc79186224a7e2c8b1103d201e1c1839c8ea31d444034fbd87063ef26fac5f10bde37d27e1c8b10f793f06012815090432024410483b82be08123f1c7610fc51d663ac883a90ff168c1d447558eaa21fa404c75510113efe1c1839a8ebb1d743e147b191661ec27dec59d07393eee01a80311a75209609081508ebb1d744124fb98e6a1a7a3d7c8b10f5d1f4e3e987c191461f027dbc12302a13ed6438878191361e027d9c16302ce00b20b0c16502c200b27d8c15b02b200b27d7c071047119ce2a383e508650b0e1618121054519b633985730cd93eb67d6845d08d23c127d6cf0708c63c727d5c1210c9e0a8a7d4c15d03093e9e0cd819f07e9341e1df83cd0792341a110c20d04413e967d28fa705560adc7004fa79d920ab470d4fa59d86383c1588ef69f4701a403682049f4301347d04dd380960542643c45f08d2374a639cfa318e600c401a8d2698e73e8c643803b18e53e8e0198039007e31d27d0c4130739) (ReplayFast.packedGroup 6 0xbac13e51738f021e62416c857105945c62e6807b217945be0ce907ca2db1674337516b8e361c8438251698ef2223a8b3d02f21dd4596344872ca2c70f5c8b0c613084d457e329872ca2bb175c8adc7550f4943ce8798420a2b300f405e51578e9e1e8c11250f7a1ee04028aac39f10de205c1e85131869a44c28a9c50b0e660eaa817c87111221e04435903f01ba184481788a1048e040a193c6d1064d45463a4855ea29f16747df483b8a9220ea8a6c81910e144b60a5912ca29721242425149897e40ea881d1030c61221e3aa8886a28f01347de51458e7e149c2af51438f5a20128a0cfb50aad44fe0ff817ea27b1b5c1eb84cea277058417a513981c610a289bc6e909d106f60c581bca26b12a41d091338cfe055c24251318da2142c399912f90da21ec37a510d8c1e443245fc04b01a11e5e3cb88bea25b051c016512b83fe0602894c5b1224f019411b512583fe060a83ad0750755448e30d863aa24316c411b511f833e139a88ec60f084d446e2dd83b8a23307ec08751178d9e133a88ac24d1a2d444e2ca90ed2223401c304510f87ca3f4231ac5290abd18be31a870b0c5d14ae295855ea21b037c213510b8f02040a884c5990bcd441e0df903d0755441630783a10851440e87c8556a203411404650ff83221b3c87ec43b099943ee1d590f990e6227287bc82b0ef543563098270a1a716c484f50cd8b3616bc2f350bd8206227c31950bb8eb22002858c6cf0999422e1ea8868a0ff07fc0c250758dee41be43d886ca0bb43bc82ccfb502051f163e2879aa097108c20e83e50a6541160308063040940ce0fb879ea0530404318889f8f0a227a813c6190869407e30c863aa02f037c0814ff7912218c27fac7ed10ed3f9e009801f02a13f4e10a90b084b7086412d4f6580963fda6b3c53d1fcd232e1bd8ff4919319e486948c7896242ea462c3c7211506ee10481ba918712c485e48c18e6e417245cd029204d22de2a390d4916714fc86648b1880a3d92455c40b20e9228e01b8d668db71b6c80f48a186de41fa44dc54520b122661bd906e90ff0dec82248758be6412a434c53f2065216e1be887e8ff3083480b4555842e3f4a148c21305210876106821c84df0dbc13742558422095212cc21104b1095e1088256875714f42aa43a586fa0e92170c37d075508be1b682e0841f083c117422b841e08aa116c20f045909c61b7827087c30dfc1f042dd86da0b72191c36b0645088e1068222843f083410f4225841a089214bc213052d0a4e109829287230dec1c8439586f60e52224c38108910e9e1be83a687530df41d443ad86fa0eb2222c381088911361c0844c888f0e0422344cf8a7e133a213c543084d132e29f84ca8ee31fe43b847ed8ff21fb23eec7f90fb91f363fc87cc8f771fe43dd47858ff21e120fbc87503ed210e43a8842906721d4419481b90ea216a3c1c8750f051fde43a881a80231fdc00847f58fee1fd23d6c7f70f591de63fb87788edf1fdc3b7475b90d21d6a3bbc8690eed20f6434883c8137226c04d405f9136017a448c89b113120c644d88309033226c40c47c991361f223dcc89b0f7121064558840909322ac42448179156205a43dc8b9116d215e45c8856907f22e441f4829917220a23f3c8b90fcd1e76461879c8ebf230c3af485591862152422c8c3108920ae461882a8fcb230c3f247d791861f5a432c89110c9214e44888528fe722443f947e191221f82431c8a310c5208e45188228fe3228c3f8477591461dd2428c8b310a11f7e45987de8adb22c42b6474f91621d3a41bc8b1106d1c5e463871690f3232c38b47a1918a1c5a3cfc8c90e2d1e7646087168c8f2284323456d90f215b23cdc87b0ad907de3cf81f68f331e740fb47718f4207da3b1c79b03ed1d7e3cc81f681371dc404d405f8ec6017a008c75f00211d6e3ad80108eaf1d5c00847538ea600423a7c74f002143d6104853d0aaa21b445c88b70da21bd2879c42307e90ca61b58328864b0dac192432786d60c9a266c53f099912062a084808907150424144858a821212214c54308510f7e1bf83de87c70dfc1f143dd86fe0f72225c3810895154e29e85528a9f14f42a745518a7a1542643c46d190d438610b90e087370e0c1cd4fdd8a8e3f722b0c5450ac1428639190a0a13f085484f439d87060e7283bc54920ed42961c490a4a1e30c5c81650438b76410a877c20b20a541c62f9907096b30e1c5ac445b8cb2116a815c387205543b62ca8ffea0430dac8105039870e40e280ac37d20290e661c18398a1d7166c7df44378a9610da130c21704c1099610b826484c7085c1314fa1870e3e82270c54709c10e5e1c1839687ef0e1c1fb43f1870e0fc21f7c38707dd0b0e10c82c28863152c218442f8a9610ba21ac54b0869114e1c484528473085411c4235842a08d211dc2150475099e10b8266853f086414f42a384320a8a22ac38908a908ce10a823287730e141dc449f8a92127a24ec5490939126e2a4849a854f086415342a184320a82152c219054909a610b826887770e141dd43b7870a0eda1d9c38507650ed61c283b487e70e1c1f943f5870e0fd222cc38908b1125e2a484968933152424c44e98a8e13a2272c54709c9138e2a384e289cf151c2734fa7870e3e9a2aec5450ab9156e2a2855a8abf15142af50df870a437a86dc31521b5)) (q (ReplayFast.packedGroup 6 0x4bf2995c3ff07294ca62bd82a2a5730e548a192b893af15142a389d716c213cc5b153278a8a151c29953258a8e152c05685fd07ed4c8e32782a4a643104498c531f8e0614ca98ec6ed0a654c6e00e80cea633151c2a583f107de00542b88806a62f15242a3845aa62b00741fb53138086481c1ca5311847e0e3a987c64f0ce14c36104930707554c2e25b88510ff9230e33d88c2a6131ce48779307a1f218ca3f3c6d70fce46da982c8050ede4032981c45f25fe2e92980c1ad02794bfe2a4854725fd4276326909ca5ff048c22a445b8712116a97ec06707691be639986f8a5f7275c97cc4f113a14bde37481a906854a5e2c99296a23701c488d48c18a7a140c46092f5a1721a7a979c7430d8d402639e9008a5e346742ea52ef8d3209142eb52ed80ba08b2975c58104cd4ba63c7813ca5cf16741cb52e58e4e18ea971c43909d61384264840316894b862bd8238a5bf0af40d98fe504494b762fe83f4a5b709cc11b52d98126101405c52d782ea081296ac52f033e14e2969c32b05494b2604985ef25914b462d183c700b20ea2967c2e304714b362d291c0a597168c1e385d6a59310141f052c785c60a8a962c15f09314b0e2058390a58302ac0568342a3c31a448f047f1844a0d543f887a6a56f00ec01a8c7a852f046c1588297256e08928e6c2cb23994afe01280d6a57b1934852c4d121494aee2cb92b98086089295bc7cf0f454ad6166866ca5670b34958c6bd20c941a608b90688897046c322844aa55f0ff42f78608a55b045c09d52ab801a0a5a954c6bd0cd9492e20a924aa54f20143c8813ca54b101c44c52a38ae21604334409b81361e62950c7af04594a7e00b802501a54a7600e80d2a53715ec2b985e6a533005c01280d0a52f0e547f88604a52b0e4c949d0bb08914a4607c807ca0531804814528f843e401e80386048fa70c843e9528d8b461752945d22f0f864a263bb9230a50f404c90252858c9a4232928c6ef24a14a0e111914307214a060e880d684d31604134527f8d72178293ec64f054d020601b8393208e020293dc24f006e49e6402876f010549de3b6900ca4eb1d542e9527389a2114a936c04324da088a937c05924dd49c601f824923f549be12691faa4db1e943aa9222a4d745fc1115269812202e2933c7550ba9499601b83c724c7016492e52618be215b2406c7591019497e2c8915d0ff149768098082a4b7404c11052598a86038c0fb5227822e0ad49135257907a1eaa92ac5bb00e208ea929c03f0576489a928c595044a401c7eb524f81261eac3bb80bca49b168c1d2524b89a240aa924c487248f019c1dc4099813217cc1f15245812602f2921c59d073949063268668828300fc0a0523f8b360e5a91ec12d0cb20a9a91dc049100d0e662cd8398a47322243015237a45a02e23e9c003000a09643e982969127224c31952358c9e0a82919d169017948c604880bca45f0c846afc5f11abd48b63ba87a6a457074c6e9522981420982913c1411fc61fe2912c03f02823f8c1115223877e168c6b25221890e425a90fc5af07714876322811b0891486e2508180a43316741cd52178b3648560278fbea427166c1cd52118c9a4292907cfb523dd48360328232a4171844318520986d61b443ce5207a28608828afc65722bd1bde36886f6a40b00fc10e520382be156c38d849ca40319e4256869aa2c3038c8b051ff82be06028dec20b01be46f42ab51fd81be212c422883110d610a438591eea3f7020c8098222871f015c01b8083208e0e3a8fcc1a90dd213928d8c733236147de07280e7005947d60cd819923e7022c044802ca3e3063c3688324a3df082c2ab51ed8cfe055c11747e78fce1e823cdc7ad0f3547ae2858a40a0df165c1c9429ba0de1be20b0c161005a0a6c17950258142085c81251e989fe13e45b151e7a3ca2b4c27989b6a3cb13c428589aea3c73d1410b84e90152068c1338583005947860b4849e9f0719e434f4f4b9aaa22c47a5840b1f05477e0958127040947763008adea3b717341e851d98a0e142427789daa3af141c284850113ad475618b817ea3a70674102519784ca18748cb51d18c4a03d421a51ad82ae46b28b7c36122dd473e0ce9094a39b193c33751cb832213e482f4ff783f643841a145eb8a261804398820922a63fdc83a45e98bd215bc2f551c7816e471a8b3c2070e7214148b351c981be471e1039153238b3ed40805173a2e604028e1c045019d470602b820ea37f17ec13351bd884e46ee4188870a3730bbc34582a4a36f0a2c81051b582d212728d9c15f093946c68978552a35f1f7443c50758e6641d28d6c67f05bd469e1f291a6a297452c41751ab834608128d4c15d02fe01d408151a78e321c7427381fb0f691e5e3cb81be9fef21c43888ff6a34b012c06750f58a1643d28d1c193064946863bc8804a33f096402b875b0f8506f609981bc8eaf208c3ab519d8eaa1ff28cdc047208a00b28ccd06f0aa53ef60248fbca32f17f43da51958b6e0ee28c9c15d030546462b885810cdd463e424886ea31b34546548241197d462e2cc866ea31313ac39f855ea30f215c43651858a5245428c1c43b09954606188905aa2ff450c1c9452b8e7e14aa8bec15f093d41060639040864f063c193517b8332066c0164327869a0c9a8bcc64d212d45de2e6807b0c5e227c0825175840a) (ReplayFast.packedGroup 6 0xe4c40287ad17c22f6411182bb056a4c1460c8c03073a2e521ecc3bf0b1e2ee45ec804304461eac3b68179201a2e5203fc71f00fe2ee40bd82d106ed01fe154935d077e163c09b90e48017002c0bd8bb900824d741df858f026e0e4c4028791016201fc0a04213858a0f6a04dc09b17820af45f8409b856a0acc5e2407fa6ba4d0402083bf0b1e04dc1c987fb0ea20164170847f25a220143b78791106e04645f0837d0a764034859813d00fe0934154820701be2db41ed8bc104261914225874f0ada313c1ec819101350f6e39281fd0c9e0b8c15182a106e2007c1ed414182fa05ec5dc811916ee050415e83711701002e5f0800b181e092c1278b77087b0114032934e80174d740058bd1077e163c9a0804307261ff43aa894b0bad002e9ae813708c62ee4025843d00160aa421f893d182e0ab415b8c0126be30a249ec2a9009645040e98825251510fe154804b17862f5c8a081d3178a05441558121178110f601b804302f22dda005c463077e163c1be93410a8e2e1c5e58751087a15b4005820d04260b845e0843b059624f221ec3bf268215242a3843d087e19141708b0500b20b2c0bc8b7c979715142a387a30ff6088c1c88bd707f24d1a5c3c58f0bda17bc8f28bcb044649940bc8b86983f4c04299484380020e4a1cec72503fa019417192cf046615ec1508371073911c690c817d180d0f6e119839d84e60d0a09bd35d026e0e7484e83db05520af415d8843186e301c238846102fa30ea421d09d08da11bc2338c6b18da30949588c1288e3427401f8591186e2e1460d8465049a231461e869520c90f6e1ce803f0b2204dc9ae83db08e22e141e3926e88e3427401f859108ce0efc9378b8c87b742741ce859126ba15142a483db08da119c635817d1826092c936869509890f6e09b8c34873b0e7484e8bd2873b04dc2338bc6826f16741cd935d26ca0e745c5813118e64c841c58bd100b20f1c275837d268208342c8824d201a23143b2876f0ece1a543a888830f4a4b4417085d5269a129c33c873505520af415d81370d3e1d3c457884308e210f42b683db20ca307a9b2d09d18be119462b5363901e1eaa9b0c20103012ef62a4854b17794d7e0e88824a6bb152c2a48be121be310a7f1cfe302814d6e12685910576494c0049270a6b304c490dc20124354d5e11293558f561e3c09d535383a246929a8c045269f0434046534d849a088a9a5c17b17714d260bb8bb8a68f074c2985345826242aa9a1c24b04454d062d1859f188615242a583b2a67f00d492e4b79848209345bc526b808649aa99dc0a104c94c9e15492ff02f6304c15682b717fa4044612528ba5160ab415b8bf0a51730141588beea3f7015c8fd526185c60a828f2c5470a96028c1fb4d65809a3efa599c5470a96104c5ac49bf80a615142a48547166e26fc5998b350e6e06440dd4c5387860efc61d4c4f84221634930422b85ae08aa029c05317a12fae27f8bdb8a162d72447d19d1ac914d68ce839080a731a45dc8beb00a62f6c6328535081a102c62f9321186914d62f8803b0b2215142a38c4f0f561e9c3bb8889246218240d693410dda14d44478c22989f00ec2c88c4e97b72fac01d8c650b220fe45ed81ad24621ddc3d58c4f844240141258b8b02ee303a5edc3f917d6014c01d8c650b224a2c5ed92310eee1eac110824b189e308a5edc05317b62faa447c03b0b22317c8f2888f0f5a314c11051e58be215142a3860909fe142c2888b5c98a7092c627c371181d2f6e94583f90be2024401d8c650b22308c5ed8411264e1bb4304933b111a088480288030496313c99f4bdb87f217c42c88bdb0c12479462f4bdb8be2024401d859104021ca4442888f1f861eb46af82570442401418f826b049609041b88bdb16fe2fdc0328c52a3cb15142a384ff23ca2b32945c3f9264a1c940fe8347068600ec632934125162fdc5fd53418be216442a2854703724d04304931d18bd4d06442888f1f861eb46af834921d92fae029932517d54cfe5c28177180d2f769968bc880a7014c5dc8bdd17a14cee2a285470f561e9c3bb933a97bb31946348c4d0bde10145ee80b1242a10725eed1410b1a15142a385310a5e06b43768bdd111e182299ec3cd10fd4cee44480bd0c124b8e0d6931ca4f7169402b8247045940162c89004989316441104be38a92152c02c80571892437c5f1514183aa15142a3931ea09b0f3493d4c5385e608ca627c391188f0f341df8c43265a2e2a5eec03b0b221de43d680bd04424134049824b04822f725decbbd21be2f225a1c3cd048e020a4a5c6952189110e0bc8b8c8883037c105841ba282040a201c24d20190e8e09082a480a702c45dc933b189e100c61e841b07fe00f4632858f213a31b4049837f0a92151c2a58c5316862d145a0894b072a110422183d90ff61d3c2b680530746311a629c3ff213a31b42a48547154a10ec5514403989e42743928c530806315c23192e28807100c84e8547186e13245524c538162106a627d09d189e314c6178463081202c42108aa0a67743a4058841ea6732e2c1238a38a09b16447ff4c478b3e41346235337864241c25fbc64f02420b2c1524bdd983e0ac45ee8c0b17ee46861718faa913348c48d08898889319142245335a1721a8a999c06720994cc690a90ab265f1af486252158b3a4852996c5490a96))) (q (q (ReplayFast.packedGroup 6 0x3006035820497f72fec6cb82b11b012fee15e82b31c092f96073820497c32fec5f08be5078e3d525f0cbe119f52fee5fd8be119ed2fee5f28f4297e30efc71a4bed999231fc68b9051195108b62d2822c97cb0f341e08f7097c334541df8d0497af0f341e08e92974b08fc92d807c9733426c7d18238971b457c1524b878a9603ac1024137895604da160c28b05812dbe30e858a966f146c8d3855e966703748e290ee937f037c307842889b302ac26c83f4916f010c95c42678142099a29dc8b723e6151c8d5447f8c1e4c22238c31b03051126230846d08fd100e25188b3230e154209bc7371f0501fe1df90e68017002c62d909d18ae01fc2de840326ba0f0c23e8549177204dc593440382620f621ced09d18ad01fe03f909d073a4d749218b3318be100c62b84c91899100e62b85490a8e11f422e8b5a873b002c62d407f80164d741be93410a8e152c2de8c5308e2163c1ce805317724bfc29d807f174e2f546388c6b17fe08340218645080615b43fd839107f20ff45ac8c50880717b42f791e518a101fe29d85bd073a2ee497f805308e2163c005935d18a601fc5cc8ba5172e4c0c322811b08fa010c94a407f8a760e745dc92ff001611c45dc935d18a60df4224817700fe2f045e98b3708fa191408d845f252501fe2de8bb90b1e010c5b787fb100a1ff441b876f0eaa01fc4df8403171a2df4582c47d243926fe34a8bb908d22c1425381d3137d2dbe2a2854707220e4c1fc934716092cde5bb8bd308be228a03fc07f24452c1622f846918d914ee9ae800b073a2ee45f08fab05c64bfc224c7290b7a1c7c3638c5318b615246078699166e11f462b439d88e2163c005935d18a62f8409b8041072620143c887ad0a76112498b864f073a044408c8b0517a604cc3fc824b18260b8c316c2c505450e7609b858f02622f8485982a904020e72224d35d001611c409b8c530b1e18b48598449056a2fea316c1110c5a2dba224d35d00162e1c238813718a6163c02083930ff620dc5e08117213a11225c3c13708e2163c005935d18a62e1c5ff811721662f2e15a8bd4970f2f8429d806508e204dc005935d18a6163c02083930ff63f0c2a3854b262e193c6358bd50232083485982a905760af460a8c2705c64b3c11982a3054215e4135802506560fdc5f6887518a10e761ce818288930ad45e9847d08912dbe08c811717f92db608b82b521652c160a2813d0552044408b862d17fa2f4c32782a305760b8c609494b8622060a49eca37095628ea316c5490a8e115229dc13100164d82238c47108ff427461b447188e24d740058c3b08fa04dc6298549164d11c60058c3b26ba2ee45e392ff186e11f42c88c3b26ba314c2a2854908e22e141268035166a2c9c25888c488e330ec38f85490e5216f40bb86c7180e1a641258a448427193c335405b807e3f94111400b8016016c61a414383a242ba02dc05b17c24d740a183c7088604dc0198bd126b6303c109922717f5110e90a8bb8828748645c54141a5f6274a03fcbd1049a2e2a02dc00b00b62f44005824d08e22e2a02dc24b049e2f1c90c8b7680174d742de858f077e002c03f805b0282050c1258bc5172e014c01c81b3026e046415c90628287050402d807f0016110c9ae83bf0b1e04dc0208119072620143c887ad087e2f145cb82b90285110e2de83d980a62e8a0a0c05b0016110c1ec847f0a76110c02d807f00164d741df858f026e010408c8393100a1e443d6843f028114ee0bc8bb887b34d742c785bd006e0f640298b9724ca08821ecc03726ba0efc2c783d888ff4d741df858f0b7a2dc45bb8053007210fc09b917e8887016c125807f00164d741df858f0b7a2e5c0298039026e04641c988050f22050609e85450a8e06b498f844280b7016c1b8814088872e5c0da8bd68283016c0bd8bb900824d741df858f026e0e4c402879100fe04640a0800b17c2084c221824d02fa2e0496f8b70888704640208b97178a026c0a1405b978616f40058b9b00a600e49ae83bf0b1e04dc1c987ff111220143d687790ff63f0c03f811916de05045f0837d268214ec106824d25be2dfc6028c1921da102c15a8bef08862f9462785f1012241b493492310c7e190430282570e9e063c0d8862d0c56037402d9032888709cc19591270af2098a0a0c00b26ba0efc2c785bd0282010c23f8b9b0886014a23fc14100864d741df858f02f62ee4221c13707b7481c1c943d9826e0f620a0c00b02822e5a1ecd305072505060a08bc2828706cc0a14141a6ba0efc2c785bd00a600e409b8393100a1dbc0be900d16ed01fe005935d077e163c84e8be10b7a2e940298039026e0e4c40287ad00fe304c0a08bd30b7a014c01c83db0445050684e8bd3049a050203fc5bd00a600e49ae83bf0b1e04dc1c988050f5a01fc1258bd280ff00e421f8bd280174d741df858f213a002c03f813700820e4c40287ad07b22f4c125843f8576088a1ecd35d001601fc02083bf0b1e04dc1c988050f5a2f8484e8c1307b22f4c9a683db85520ad41ed8bfc87b3304c0a0c17d171901fe2c78bb925fe05ec5e98c1300864c9c125822324ca110a005d35d001601fc0a08bb902f62f6460c824b07b20ab415b8c03202230aa0a0c07f00164d741df858f026e01041c988050f2210fc5ec824d0496050460c443fa6ba0efc2c78041026e) (ReplayFast.packedGroup 6 0x1c7425f86bea6c31cdc9b041378e6e12ac9788136a23f007c0d5510783f207fc0578fb08fdb0dac33d82fd051621e43ee87ed1e9b0b7c0f583249e97082c8834d558962140c8d848b19aaa3d2c458840d08123d32883c0b70a12441a77fc05d041d147e28f911e9deb3bc477f83fd1de9502e3c88882a81301140684ebf897e060a6cdcd9b1d7e0ad47055407825a1162a02d3df093d500e0a6817ea80314cc20c53d585324f541a0537b80ba4dea9ffc73318d90ec6105936a80e70ec4039525ba4b6020a800c5ef20014ff67a88f9107fa3de29fdc3bf25191bde28586f6a29b45341e84dbd87fe36f29fcc64f05454fde0738072a7eb34447b683c71f1d2c5633c867b16293cbe79783c9079e33b2797cf31079633d2679cf411e5e0f3467953f39a223d441e08f6ca7e334447a883cd1f1d4fbe2d983b28c4f15bc31353ed9b86373c1fe8db28c4f15c431353eb8a2613fc5a84aeb8cf22baa9f4c67b25e94f9e2fa83f2a7cb027c04e8204a7c7004c00a80f6a7c304a4196829ea7bf01ac1db4d5b8cf20e846ad8484a7bb17dc13253db851646b29ecc5091451291652584a914894e260548204a1f343e49c44fd39f623f4c016537184124dc297ac4b125e94f5e0e280d6a75f12d49d753d583f20bca713c013003a035a640c3cd1901359e27981911acd1a8671386a0a7a70f5c7bf53d18a1206ea9e6c3a1279a155a9e7c5ab0bc94f368dd9138a79700841db5373824248aa7e9c14902fd0a76187829c8e5715ec2c0862685ef1c8c395872721823f4c10b821905ed1d8e0d28264868b4dcc3b142f7868a0bda9d7c72f04124eba9e4c18f0692417a1a2c1f906890bc610a821905e14f1e2fb933aa17342e435053af869e142c9d78552a4134824368834d278b22d437a47a18a8243fc36788570f412dbe3108b6e9baf375c22f8dbca7874ef45498a9b094e2a429e0c933126a162a496c929125a162a9dfc15d062a061214ec29d21b14ef69de84ad094a2b029decab909662b229ddce3d078238c2759c0df1d651c262e485cf13ed1a96326866e8d431a9438486a0a7730b3483253b7833e11629dac0f704094bd639b850125e94ece09c8474a76319ec05f828b260222940f287d705bd4ebe437886d115221ec34f870f1aed4eb60528264a7573e3c7a883bf1ed9458e89e882d22c546660718eb382ae3aca37bd1990ded3ace1d0867f1d654ea65eb8e8ea74f3c6478683bf1e054e9608c805aa5eb4bd42a753a38b9e0f4a9d0c52d0e094e7e292911e8fcf14fc3f3539d8e6e155a9cdc0b713494e66012801f01ed4e5e14c8ff2a72b3aec1e68eaea72705a417b5371869e4dc237cd1990df14e460ab84828537142c8a9834f05351f9e1b687e6a19f433c1d5538f98fe35bc1e68d56a3db0d741b282a48f671ecc97651af86da19fc8d791eca2971ccc28185529d67452c21447678ece392a5f8ceb3077e3aba3b3cbf11c511d4e3b38752a71b139c27081a32119229e43d88a6a7171ce42ab53898e72153a6adc1f1085133fe6ad8cfea70f0f341e38e24a70b32a471483cd1c954e0e0b3823aa703168c92f537f80860e529bec0eb013e028c5c3935b08614dee2d483aca6f305a417a53778086088a950d2a10f454d3e68b8f97078e3dca903c043240d48e691c87a6a5db16a49764fdf9fbe47b2117c7d7045d49a6094934e9ebf3e746b9840b1ebd481e9039226a45b00ec9348feba45a08820f1c6c50bd1070e7f583e2838307040f181c2a6eb00fc11053738fb20b7a9b8c50b22a640f40e150f58e6643d29b7c00107214db60368238a5a70b249695343863a17a2721c09f268535067198d4107fe390a9b5c73726014da67238e29079632a29b3c1a906894d960388236a67b01b499e5361a5ea155a683c67b118133fe6908d0719fd4d7e0d4819f06d14d6e037848f07714d3e19682a4a69b1cbc34f531b80264c6a9a1c1cb019d203e1fe887e8f671ecc4079014a67b0ba411c4ca787fa329a99ac3bd1c694cae16482f2a64f12fc8d9514da29a155a98bc3a109094c160eb80d4a60700940675301896a4cd42ab40bf8cf61a8a05dc0bf000602ea97dc06721054bc685c8556a073105481c4e279152225a69ccd391c4e101469b4d3988160ff469c52df8142034a96dc12505454b3e02280d2a59b4bc41c852b9801a02f295bc8a50d3d4ac600e8264974b00d45d2528f8b2a4a3a14bc645052d232e2c988ca880713b420148c18e5e2302929c24f24a549c615d9270919312ac46450f5869643d2599c20b166522de2cb88b6a55f16449a65295821a470a949c03b044110fe01f843ea4df00f4995407f8b1e01fa936c593255d49661b79258a3d313cc8f4516381c6458a89ec197227943fe27c90fea44f165c9135005806a4012932c247259948ee02192b6a40712fc90151f1869a47c28a9c20922a522ae1bd88aa91470dec4514875842221d2813c0eb204d43c63a090f0a44f010c1c852238b1e4cf28dac59708de22da8d5c0910be2095a8d3c3cb08da0e4a872c4d107e9418e08e8150a067163c0219342a0231a448da4fe58b321ae48614f838b5616b43964e938c9e0b143374c738b624b6a638c59b2475230625888c085bf19ec16f4c6d875646ec2144c3d833e1392615c06f076930a60fc81da982f17d41fb4c138a461162607c5b3076d)) (q (ReplayFast.packedGroup 6 0x69c0d147978f2e1bd2834d205007e41a2a7bc30d20b553d64039030a9e706a43748340a9e30c741bb54ef8b5e491aa76c5770b1219a2a75c5990cd1068e0d1802ca9d318649e751378e7e1afa372c1a9226d1b8637086e50b15539e0758434a9cb16b4344858aa9c7121c26890e50b02114aa70c273239d0f7e2a1853f07bd537e4328516a9bb1d142ad54db807a530440f8390a9b31d0c31d54d781463fea000c7ab0eda00029efc42d27bd535629f853d0a4614a459c54d38146012c06954d18146034a1efc80b0ea2208c3fd83df00060e42a60c5430a7e5302a67c26b050d533604f8fe8a997028401654c98a8214f423084b7297a20dc42754c7813a028c3da43dd8a8614fc2f783dca49b150c2a0924ca98b012404654c3849610faa60c09307bd52fe85d94bd8a7e150408c8446a977048c01654b98e92156aa5bc749203d52d602c83a6a96719142265279806e49e41c842958c8a0a52a58c4d508b2115434491b2a95f02240c254ad8bde0f8a8c7c7ad2009413602b904c8f97183c282930c810b130404245f3a716463c24240e381c61f2a1a2c2110be5045608a8113022e0d12a55c51d113552a632d866116dd529e343872ca5bb02b496e54a580e2529a9ddc5df0bba162a7d1c019004e034a11dcfa304754e1ea5293872775529e2dd83b6a94b32c465183bf194946fe19991bea94715e42b885e6a943457c150549f8caa1944396549d8d121cb432a849ea93716c411c5499914e35da324c64b0c921cb2a4bc2cd0d764192897c7330a061b44897854ea1ab038c86a4c15982a0812340c6830d02162aa4ac39f23a1524e3a383192919524618d85e8a91f0c548424773a5b21dcc964548d86c60dda8f7c73923dd021e39a91ef10de21c445488910d361c4c31940858d0a1272000c0870002021244cc40b113128f651e8a1aa9170ecc9f794898b6e1cb2a43cf830bc1521683981da9ab712b46ad54838e8a130c2ad4a098b922822a40c21504f951fe00c8021011951f67a2827c8d4317243509412a8f715bc7df547980d60ed2a3bc61128251f1e30882710f8e504e39a94128f97184c8b087cb04e1356e30787350b9218cc44b889d1092356aa3ac15d02fd5176a2e8dcca6ab00fc9aa82229eb73d8c2328f5a9ab720cc6ad54738c9a114aa38c5c90d454f2e2bf93caa8df19e42569316a8db0234030806708693ace3078eb2a8d7019c0464a3d947e172451e546986c60c5c1bb54678e461c6431d54658b7a18eaa0ac73528291b662ef85dd0db11f2e41987ca8017002c6325463898651863a286be828b165c2338119244904fe0a28005027d517e2d785e4a61b1ce49864ed38232045c769545d9b660efc6df543f948e293427f8994932714144c954318b9a18ba8d3c033234d232627688c8a853165ca1f51398c2644e2957c035255d4e7e2ca9292853b1a2c14e53798dba4e7a9b2c69126f1473e2dd936486c30d848e745ab8b5618dca14541da83a4e2a522ca45286139ee7928e13048239eaa2dd45b049609146f7545b9cae08f475154599e3239e41208e0ea8af3c6c6a7840b1e05515674c823d1c9537c6122824b1be14ef673e8f270482385259ad3bd164f2a6c59384b116692c9e5958b2f09562c9aa29c5f507dd511e1208d6e9ee33dc47a183c31ea93dc61e483bd1ee1510e0338c0e90c70194a1d4395872a145443187fea50713f42848b5ca1f7165c02192829d4f38a470cce8b04823d52661ccc3288e093411f8ea48f8b16d411a45f38be61f1443a46318e7243ec3184c779906091463b4df39be634941228cc69be7093c1218ea699d733ac70c8df3196533ae6758df3047a331a675cceb047e3a026f9c249048637ca660cd21198209046564f2f8816232a72fcf2f1d4e397c11f8d249e5f3cbc6598241198d3cbe126944299e73cbc679545181d2043a5b2c5cf0b9a2d92a27c321052d330e6618caf0482348aa26cd3f047e351a4c9c4ed1325512e63b82411905512669f82471a65511e72d82471be151167d8817ea2ff4aec2cb804322fd510e6f982471cbd42ce08c8467216550be95d9143244d327ea1792bf196232641228c9ea57f4afc125823d19894afe95f8ce8a883093411f8e7ea87f164c2c78e5ea87b16442ca85971ecd50ee2da8236a87339341fe8e3ea57f090465b4e87802e4afa6f3cccb048232d265ccde719ea32841208cb89bcf3a1c71082471bcd3a1e11f824d1d0d2cd62538b34974b015c5d2517da2fa1312a1bc6670cbe4302a1ad14717c13446688824d1c8d291652284ad096a290aa19cdf913d150c651290c7143550b665f942ca85f50bc12782431d3150be78c82471cf132fea178cbf195150be12182491bd550b673c8e0f047e3382a15cf191cf2091c6704cbf847a32faa14c6670bc946367818ce1079a3c62731ca25143612c45104df9a85246326f1cdf9048e09346f14df99bf208fc7315429a852091c1268deaa853392c11f8e98a72b4e54664542799e23cf41e68f2ca84b16542c68e56a8473ec40c254078cb2501aa10c5950445507e2c89270a83b1ce4983541b82fe061c0af84c4a833477c22a54178032009c06b5415a716172498354138b9218ca916c5912459481e2cb9206a2071ce4881541187ca10c23b1d0cb0ec64252a07c1ff021d3fd633c8480864f454c7fa8326a81b) (ReplayFast.packedGroup 6 0xec04991568f3708342ca85ef0f36089277fc597262524e61548670926b1b042994931806a16548038220925b17bc1fe8604924f0e0c1c293f3122d247e751823f1cad246e12682471bdd203e2c9880e91cb165c11048dda0060e4a469c5930c0a3fc443f48698b523bfa3f6c0dd0b07082c0804553841647141d544378a16082439984a321fe461c2a941e7870a0e1c9e2402984fe21a40f387ed050223744728029003610dc29480d32a7910de46984eb086e246c2c385750b0615f448f8931125a037c307820b21de4c24438824d2215246e2ba8587123654d4296867092370e0c1c389271a72246a493c383070e10723f6d0f10fda2372488c735119b037c30785cb21791fb6a4987ec8c63082c31843d786ce48ba0f3c1e711a606b4014801b019e0e0c1c383d7016e20b21ebc437123e037c49c820707060e1c14089310c1e0f5c416c41d1235171e18b905a83cf21a446984eb2a7e0a040f384370b0e15d42c1857d123e24c449688e508fe172c18e893486f35124126944c83cf0a04a9f874111a610dc1bb81ad0052006c06786ed09d60e0c1c3835d2a66079c290953883cf24c429e820706f21ce487788cd123e249c48888e510d6037c307847f03221b5c1b5879d0c62079c2e385c3105a44f431f9000aa7f06b4014801b0a4e0344293953d87060e1ca9cd031123554c61ae922e90d321a4a9895390b0e54dc2ba953b86c619c2a9cd5312a6e161c2ba83770e8e19a2a9bc367211d54c61b883752a613dee1fe8f7a90d300a400d80cf10d1440e307910290d30e0c1c384211162246a416d11d105a21a2a9ac0290036034aa0ac6c909d147f625a9414886f189421b5135874244d425491fc886f0e141c380f5086d3e6e7cd84671bb9255e1c484af096612944ab948112a554ce2c385750b0615f449655318b0e15d4917952fa8d219baa1fc6b923154f1630c842e9f9f03d47e751178d9e43fc39788552789350618a91929a7334e46a04e638a22272a0cbc197222d28fe7318a3f149612cc51d4a3f896a12bc51f447182be130423841cf802e00540e781aa9327264ca1f552d9b4e3c2c2338f20a6bf4d7c19a9060aa5716dc3489246aa5308a473f5527862242fa117c67b045d549625f86c0aa47082427990cea29b12d42e7914caa4313bc284850113a1547e05583f6aa3b16dc3429246aa3710941f055198a0e140452055178c32510a9dad3e527690f6e2cb83daaa2b193433855138e761b1aa88c4d10a65543e41591389e230ff47884fdd8a423f72a86ce2d1c9e119c6c0550b857611b493555098e7619c2a83c64d08b150f6393871d0d8d38cea1e94291c66163471855058cb619842c543db80860f6a933c7a50ad2499aa81c7550c8d532e10b8067070a0114a655501914a35baa7fc093017153f66c282b31c1153c60208390a97700f4a47c58f0b4a4b32955c32125560962935c59724d552060af86850982126aa38c0df095244148dd91eea3b74e2c437881723b512f63a284bd0d7d4e76105939ca7271a449c9488f879a223c911540b89a2501a8adc5c922b54bbe2d292eea763102c9838ed0a7374e6c4b453a18bf2135c1fa5389815a17f4132537da93e11622f0c57b0ae617829a6c59d0ce14c1e1fc92e6a6031934974c4d108b14b2e343948ea56319e42569470837f063c1a681bea45f1d1ca7851658e820d9c9d0513d841213cc8299187099940a62b885810ce1216691782b11f861e8c87644cf8a9245921ebc7312051079e1eb86d7032e44f4267885903ce20c421352a184f208da8eec0a308661c74310937d0d7d041602394ba81ff03fc0f38104a2b712d439c93b0907f154c23c883f10d9133e1d59187099d3e66275889a9ec31b7c82b4081879a02027aec56f0af619c278ec235046615e4958405f8696017a783c261014a4e226edc739260e47ba6ebc4d308a5368e31092469493501c8f0429582360a52495c591043d22967aa840b1f2d1fb62ba85870cd11fa62058e4c8fbb3c1c78e84671b451f6e8ee8ada8faf15fc2bb85e28fab15bc1dc478b8af215c42f04789842e52023c3d17b03b11be601c81b301791bce2ca9007273d191e2d285d48b431ae4884455d8aba376c7b084671f3115766eb846d08c23d72191c613233108be25a87370b9e0bfc11480bf260222940f2822e85bf17c430442dd938e2d2c2858b46858345a491842bf842202443a741a78a92152c0d341f38b6217920f7c04d229d065639986f88327104c02680d082ab1644126900522b64b2a09ed2a10441017e17e828b0cf61b4439787d70faa229445a82c1057e4d3434e86f50de600fc10684a108d6163427581550fd247c4192832303da07ac0f78193032a17c416f87ed0fb61f7431585a103e6173c1268241027a1e1c3c58789111221443028507096e0b742b6874f0c8e11f402f42dd8aba24aa0f9c03f04424ba43d541558da21cbc14582fd0fae22d437986f509d619ec452869d0b1a16f43ea82c1269a128415f803f0fb20b7416f82410b4a07cc0aa87ed0c1a18aca05855d1491502e235850b096a04f4a0585d4949329247a6c74b0c751f5e3eb87e51e9946c62858209236153ee27b88b2a2e703748b9509586ba4252816c685092d215e42b884686330c6481646238c461cb2a7cc2d1059a060a995c15d2655069e2d783b28347)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc14d48f98a8246ba466c249288119ae28792828033241c48280190506086410a88e10452399c14588f91211006648688cd0cd615dc00c893d019614b47df8422927b246410c82170cd6432c487890d01f2009c10a893d064239ac7708e010b2a4ec46a58ffb174a334249ec9190aee085c00c8ebd127a352420588071d5d24f610b8df7042a39840138ffb199208fc470493b87f207840ef8fa721d222c2493c0eb0f692436466866b124e1cf491785890aee54ba482c219042e19ac865890e919b2334482890c922f0824829490d842a3a12482c283120a245c4864927a99e0a0a466c219042e19ac86590f111991f4e010857f07710a5e32287d3052d245e11488e0920f2434482c219042a549a47cd22f11f119ae2c48577245e23e43354901a8b639ea47dc5cb0c6523e687894ec919b2424487834911b502160af80848507238448382810505129e6a294471a75106e39e863a8507241c141841b094e09fc2c288f9004e0fcc10a8fa320620dc4a168c711199129e14189188837129c20d48cd919a0854a2c821528a9233610a85bd28b209141258dea894f129c4974283925e0a0c20d84a7894e48bc3eb44a7843208546fc8177062e0c7425385cb1c963b7c6e682b51211129e2c485770b0a15fc9e0441b8b1208642bb8585042a15fc91790bf0bc651649e082ff12190a0e253892f06e20a0c48388f90b1215dc0138585042a15fc00c942d00ea234448e892901be183c39c820b0206106c466877b0f021e0c25093c1105621c444e911d21de18cc1ea84eb0b7a107c83d80cf22ca54ea28fce011c1e0abc6be44a784fe241a141c90704fe241c25382830aee15fc2f2851e8f13146c1fb451f91f24f2c2bb821500323efca3f8be11bf223b2141c8f90aee009c2c2801905061d248c280cf0abe146c1fb8fbf0839129e48384a712310de61bc944b18e9129e25388f90b0a15dc7d1802707e60064a7a44a78b0a23e401383f3050603a43c4871d0e462404a0b810d0a3e14ac35f84a711f624bc481c601126d23ee2bb82150afe397c67586c50bc5129e2c2802707e623cc47d84a727a524060878fbd206123fe03d8d1491f303d4312878891eb19fc89e48f1843205341b182d291d7130447548ef863a0c5c33648eb8d0a46cc0af8285063a40ec0c1804728d5239e00d86d920cd236638d835906ed02fe39b80be91af18949f34293841e15ac149433d86820cf446ac5fb2675233e35486b50e591b9e0e980a3117d1b8e863893c8b0f446ca9590848afb11bc2338f1e8aeb16942c882410bad129e47889010c0224121c3c04102324a9c1c94385a7e60e1c1c283bd1a090e2600d86e30dce4eea1c3ccfb070b0f141e58f42870713e4288850516d1079e6a98f3b036a36a2014c02919da0f1c798402987820efc67a401b803618a42c3831d0aea15f42f2838707060e149d3891680470f1c780401b91ce233c1c481e721ba006c14288d8803700a4011857d0472161c253838300360e1414288d7011a23544938ce904521b1465e8cc5077e32ea473c57d070e161c2ba8383070a251c2f2831d274d233e07c81e70046437400d808d11ce233c49f48e78036008c07c808d0712079c86e857d04720e1c47388eb196e08a4014893a91d7129c00d802301f202349bb48e783ce006c01180f9011a233e2538927070e161c1c1838517c21b14670438983ce008c86e801b120623ac1c4808d0b0e0c7467443898506239c4778385204e23d43098587094e0e24a40919911f1079e86e8587094e0e141c48075124e52042618bd7120623bc47588f911fe079c813828311ea0c8c47341e791de079c4674bd7804643742be823917ae4c4c7448e76a6ef249c35e85869cef0e1c73b8029127608a473c4e7780f639dc114802911a94c4e49f807b11ad2f5e1428bd69d13161c25380750d7a249a5ebc075004643742be82390aea0e0c1c289470bca2f5c11f93869cef0e1c1c183851cee0f0473a4bd7a7522f5c1e38e8899d30e1c6704cdf99be0efc67451c587820f34787510b859219c286ec587259600a486e4cbf8cfe442a434c50527910e1e2ba8cbf0afa245c2f28023003647140468869070d47162ba8cbf0afa245c2f28383070a2f8265fc0290046006c142808d21ba471465f88cea38b129c00d8587050a008c48b808d124e00a486e83892902130c9658cbf11f223fc47581e7a26a079c47a482d8bca1b1a1c3c383070e40c4416441b81be106a3efc7df0f49461e34382f4a2af0d6c1bb5139862242c63a0835d06ed07ae24181eb2161153e39b854e8b0f161c2ba91390cd144f6885885729f51d4e3a98082a273161c2ba90f10cdd442e21d9390a1af02dc6ab50598b9e0bfc1d84f598c224c326dac20b20b1255e30993cc92ab1d2ca464953869a435a4a8c71906ed250e2308f58928311746da44a7a216250c4a084a690d30e0c1c2810d17c1129e2538868929f07644a6c1f9030525162e58fc890d321a44a249418952128c4a04949874244e2434c957129d129e43484a7094a12b44a844a79282129ca31894890d312844348943a27a254c4a689430966518c4aa513d929a12bc4a14951a8c62542599c0b71665442e2508869870a0e2496247d183fa1cb23d8c59726ed0a5616b82950fa21ec443450ff9c720efc72b50bd8a8214fc2265001841a) (ReplayFast.packedGroup 6 0x275e2d783ba901b11f4278880d243927565ea82bb17750a5e190829693a32ed415a8bf49333314c2a4854b187630b41e792fd170913c623e901488b715242a38c0308b631ba264c5c90b9a2662221d32d188904de2218137001631941208bd0859b1ec42cb914326fd04de27889d709d61c9438f8705059a04dc16890aa826f1c944eb871f09d61c1416684f1026e08045f58184859b166435d84c9059a19ba278c4eb16b204dc27884230832028c94a49cf958a060a264c13716b213ac56941378402117409b8181242631940058bd10482110e22184f10a8a151c4ff413788ba16744eb84f116b213ac392871f0e52151c2a5804f026e484c0bb86c70e0a0b440a8866f004a16041fb9295083d04de027845d0b3a110c84e84f1040215142a485470a9606141678151004a04dc4e8866f0b020fdc2648b5d13a6273c25589d496bb04dc221854509e62af24e8c44309e2151435d8c6500162d6c4c884f3147504de278845d0402061417c84430a8a151c5ae89d1041204dc35d8c652672002a5adc22716f22f4209bc5470a922d6c2a28b5d026e2d7a4ffc991147613cc51c445da4324cc2221c45d073a1194221445d873a118c22e84650e4a275c38f84eb0e0a08043948bb318760b440bd8c0702f22e145f58c650016091c1138bc705ea3eac5f982d7055a27fa5f5cb5909d6166435c866f15a7160421191e508312b36632800b209a488a4ebc4f115a62b344eb4ad38a8a151c1c18ad309da13dc4ee4ad38a8e15141c189db0a062762566c4f10a8a151c56692f913a52b362a2854717d52b1635c90c489e32b141b384f1159a13dc569854515b12b3656985450a8e2b32569c4f1158a151c28184ed06ce2b4a278c547157613c45618367158913c62a284f115792b162a38c51158a315c56184f11575315e28184ed15a52b1662b85450a92151c5628acd08762af262bc4eb03fa077497f8c5698a313ac392871f0e09251633c873512892d662a28b591f662a9a264cc51099231aa7d9c54716b22a842768aa496a70434022929d011928b651984f114592d2e5a5850309da2d4a4e4cbcb139a13c44e44b4b969613c45a24bcb89e6142c5a949c797962ffa06cc0d9139213b44e34fb180ae01649ae4ba980264a725accb5918d210046264b598a8e152c5ac9319175230fc2068b9e9753101c2048ba89f4f12c485b4fa3862a1a1c96586c70b62449c7d44f318a221bd2780c67f2721236618688d912a24f5224bc2a705460b2497b4163892e058c24c42138b321aec1094e89882a4c12742c3b917c13a0699f90049cff0bf48ad4db99bb2321c6dc4e7d8e7218ca344c0dd0d1139ee35d918a9667142459948e1897a238231ac74d0c6939de3af81809b4716643384c0195e22bd42518aee886701bc60040eb81d641242198da30861399e49481da9cc3089c84d85b10015379e079802c9bc70c3c8c94d55841635526a4c1f903b2341606080c70ebd33a68e78fd129491a26105905c892f125c8088689054522362ef83890dc206aa41ec83d11192dbe04f93d68bb747e481c86e48bb3176c2b185d8926f00cc04148578b665222265cff510ae132a00dc01b2a09041600d81048dc3006c3704933803653920d1c01b03451e1e00d8786925f006c8204929803645ea36cc01b0db11a0600d8680924b006c89d4923803652a2490c01b2845247600d94449233006ca1b490f8036441a484c01b1fa5241e00d8b6e85ef006c17b453b803614ea481c01b23e523e600d91f491e3006c8fb416180360582468c01b225920b600d90248c3f006c30f47d78036466a3e4c01b2181096e00d825a8f43006c8274799803640623afc01b1f6117ae00d8fb2805b006c016458b8036162a2c2c5c9240112f62c284bd1265161600c8371120e33a410a82ff1cf112f625e88d112120064141826b06c6236c1038359121e063c1b2893701ba0a1c4838ce906de11c4491854102ae1d7c3cc886b0f92228438587d70ac2454c49444bd9212241c6748019068e0a0c1b78d05121e12f417c82ff126623c418c8373050a236c49b892f0da21844398858508e2248c2a0867f0f3a21e443587cd21aa24743eb86bf0f4224a439385eb12320f9449347d78942130c49090b712511e862bb857f105911c616884708b0b24dc49787310506184446d85890056009c2c289250dd606ac3d089230a921a140af808509821cb40c28b8728851e86141836f0cfe1e8449044bd99d22424682890f120e0a0c00c821506ca0dc41b18285126e236c49787d70da2184439888f91246240c49284ff1cfa12f42994903850a242400c8365126e24bc6748d05121e1b4410a83711d02240c48c836311b60d1c6eb89290a16352445e90789baf146c44d4d4990e6454a682c35900312426483890905f633a400c8589043215dc10a83711cca0a2c487835d0ce11f5e4998ce90032085449787d70b960dc473f4ced84823e5a675c5030de933a61418229120d32f62bb857f0bc9326e6f18de7193532ee6a182411aa11bde10486f690d308244344cb78cf641625ebc7352561255e1ff94da919b233495f432389520c8a478c31711e1239602188e48cab19546eb4947862251d249fc591298524f60ad94ae86331d1c18c41938146064a078c01b04d60a0c078490d8412433a37bc7330ded241625489568537)) (q (ReplayFast.packedGroup 6 0x15245788137826e317c10085450a8e198c18d8533029a060a1ecc1d725290e3e876803b246d07f62bd85730bc9069e57a84ab15e1014e61a92190017069c2a28549098a1ae434a838f03fa014c0408c6500164d0422e925f00862e121c7c1fd0a8a15240d384c508ba1ae45c28203988e31920fec20318b60e3c09881fd12722b141ec41fd87f207f41c79215158a2b3461a438f840207f417c817e840712840d3405383fa0be410080530309069e0fe82f90885014e0fe82f904020e3c0d38bab00a61ae463241a78a8a1ca41018c65034e14bc5d592ff22f914be0fe82f92689080e0fe82f9040205fc029cb7703fa16f409b8c5f0262014c5cb924312722f1c1fc8acc83fb2f442ae8203171607f4862803501021a543628c65268209341e6925e83fb1574101934b11322e2c0fe8ba318d20fe401a808121da1eac3c787770a5e06b405e800d027514be04083f9026e317c2a285470a5e4c8429986ed222617bc626452f87f204dc62f85450a8e4c7404090ed0f4e22242ca82df22262f9c2f79325185d07f6098813718be15140fe85470a5e14c41b381d891332e2c2ae813718be490c1018081113231947d88c3517a2010c1e6824d24ba4aba49cc13718be15142a3934691332f4409b8c5f248630d40d388990782310a44cc59702f620365dc808121660e722aec55d18b51e363d2876b8eaa4a322aec55d1715002e6328b5b00151c960c895228abb157410180810a8a1524593831b18011b8e20b83988abb0f3c1e28c650893069c62142038402080c1c7c13102fd080e5e18b7f040608042a2854903fa0e3c60a84490989116e01a823f23f5112634a86b9006a020409b8c5f18ca014c9a0824d1736497c92183cd180d110e1008184871f0804250818484bb15ec337409b8a8a1524593408197a21b8c12e813718be4acc3928c650886026c040899907920f345c8409b88861b8c09b8c5f0e06450412e92b301360aa42ce86710c9e486c5ff408188861c940058c650f1a1dac371813718be450412e92b3213a026c1208591089202045b88ba7234e411c1dd408184821644278845b172a15745f18081070e02dc1c744f18816481a224cb85173e30fc9cf90130775110e392800b18ca09043c686e304ba04dc62f92b3213a110c224880d173e30dc61d88990ade4ccc61f8c2d273e4d8c27848998886026c4068bf30c9e1b8c09b8c5f0e0624e2406c6e304ba04dc62f92b30e4a31942218449001609042c893410e06450484e809b055241942ce932d0d2a19c42eb864f10fa2ff45ff89d10ea213c2224d2191331110e3928c650dc6097409b8c5f25660e2c2248c530792110a224c72500163194120876b0dc604dc62f825d256642742248c6b08ce0f6a224c38b0e4a002c63282410ed611241ed478d826e317c2a386e30e0615140eb85328ed72d7c371c25d0dc62f4461182bd26911b8e12e809b055204dc62f86e317022ddc5be82bd0c9e2dd4090922b16e239ec02946e38e4a1b8c12e809b055204dc62f876b0f1a014c5dc817b17fe4dcc5d3478d84ba0af49978c268ed709749978bd48dc71c9412e86e326b21daa371c72518ca0f3c00582472682164437185d7231e220a371c2470a8a1524371472595a609722a5c45f07960f6a1ddc03500ae08fc041425d9132026c5f782a9026e317c10085490e52151c2a5864f04ba3194005822705ea3eac1518025003e27fc5e1870304824c3c2b785710b3a0eec1fb8c071832302460583fd077e481a12ec25d0402273a12ec5991132026c5f7864f043204dc62f872504021c7c0fe872922823eac5fb825d05e9026e44c809b05660ac45e1878d02f62eaa3c6c76b0d762eac5ea817716ee15142a481a7164e0f145e4476b826e317c84e85450a8e31945dc805300162f4c0bd8b9717aa490c0e98bc70a62117c1e4817707f22ddc5ad838e81370a245ae809b16ba0ad444c8bc316ba0ad408b8289026e317c2a2854716f23194959909d0e06002c4e38bd308c220345ee8b7716b600cc02b83cf126e1dac3c68c1e901b0f0c4064b79826e525c62f4b5d96ba2d7e5dc81372282317a5aec899180a2d745d8817b184e04dc62f92ff184a15142a38c6500a6002c5e28b9d2486074c60d85310792117c1fc817726222e025aec899180a2b4e15486bb13ab4a6c8c54899913227546328245001527565698ac516ba2752569c59905f204dc62f872504021c7c0fe872915a6450417882f305ea193c5fb825da39a39842c583430d7209747d14b5d89420be4100872916be089c17a8b5c96bf0be4100800b0b32060c17c813718be1c94100871f03fa1ca4569914105e20bcc17a864f239a2fdc730858b1f4609741a148999132002c5628899213a15245af8bd517a62ebc5de4b5f8a92152c17c872904022de417a90df05e6193c15482b716be04dc62f909d0a921c0c6138c1d184a2ebe23e89f096f30be41008b5d95a6060a44cc2f90e52080411382f516ba22625afc71f0e5219b46d186c691330be44ff813718be1c0c84e82a90a8a151c2998bb9035a075c15d82af172e2f4c5e080390c9e19c4150859d17b20cac5e38bbf08ce22625aec2f90e52080411382f515a52d66023815095a70be409b8c5f1f5645049458bc105562f124ffc9ff15a62ebc15b8bb095a70aec15e8c0493ff2f0c5d582b91789) (ReplayFast.packedGroup 6 0x12bc2588a9a998312bc4d2491f8dba0e7248dccc11236247a650ccdb194238841248cf49943092c1278ca099b73bf4705824d19b5413e2d785a0829f053c0a4802ca09b1b6c22c41a18342240a792cbaf24d242fa709cbaf0156240a672ce131e4a0934672504782fe3414a0750459cc208d2820ca91158212d455e5039a94618ea813d2e717c140960e58bf4a037215c73d479b86fe1e6a80cc3c719512ef65de8c04925300640ef81e1008e24a2804d1eb13213f4e7e98c1e9e4f0ce409482a6867f0d0c0d08bd5067d26f628589bc99cf032ca0794028ba3339c793824d1c2914d62c785350ba13fd606c8b51168e13e44e540d9aa4203627f5cfeb131e14044c84feb8a0a4f627f4c4a1207629127e9cb6f22312b9650b8fd315c92c7e58d8b1f1641349e0208d269ceb39d470682411e1537a6122824b1bd132ee65d8d349fc7186c4314b1f89562c7a7f0c04b1331276e27689da9fbf1c6c9724c15808616941208c149fb70aa433646698ade15ec3344fd99ee63d5c1df8f969e573cac4904fd384522c227d9c75f005a04740c14fb1a66a38a2741c05900ae3a0a7d1c5fb07393e0e50e8a1b0946288260cc00b183208127b8ce57049e32b226ec1f9093e137422c4f658f6a529262bcc5721b117fe2ff858a9e6b203481a4f2b8096061a351c7350d452dae39b872f16d5032606480c31239314e324866e9213053c4844b6f80962dba61ac107008a23e40608c5289b730d45ad4335866a136c0e7492f818224ba762c5fb1d893c1e374936681af27fc06b4ec58666098a761c9d121190fa61f487b49d7f01bc21682049cf7002c1dc4e3d804a03da712c6490cde15bc3494dc580da08ca229d38d08a537062c893549b7b1c8419782f29b5f002c1da4d818e76271a346ce610471058e80d8162899f133c346858a9ae719ec6acc2fd26c134ae87f8cef99de38941e18e3099df0f241de8e3c989b15e46264c8f93a2320636d908c98df36f46e24c6b9a5234c41fe8d2a98d3075c7ed4c658a72544420e4c5f90ae0eda62dcc5b1b76325c1e08dc098b7316c1e683bf191d316e64683c71b5d315e347868b0b15314e3af820498a31bf41ce45f98bf20e72626c5810d25311e39a873716751ade35586b7073931166b08d57077e35ba621ce571c5a0efc71c4c3f995a395c1e68e2c98771a4c1ce4c379c5a36042378e54986b0cc41024c2f8d621b0c1ce449583fe2e8c0bf406f80de1252616c03d18292fc65f88eba983f05bc10240298052307c7954c279ae632046ac433d81420cf41304c25813e033a611c1cd0409176e05085fd1e8a176c1fb4c1f9e6a0f346774c1d8b46305260dc0430b224a3493b88809833123c1da4c158b1e4b32605c17113fd30260b88204980f0b8c92a4c0582e60812601c9ff01a52ffe494820497fb04840164bf5821208123cbc1910d9e1e5a5f9c59d2a292fbe3af818297d73f8c90246138c2646f25f3c9f513ca27a44f689f1064627825f2c03b1fd62f8e01d94fe97bb17bc3794bd9834629ba0e1c5ef03852ece33d8bb297ab1cb4151488da10a4b2c2d685e68043007c010801d0bba22325e9c637279d2f462fc83f6979313743e84bb5976a258a583ce4d1c921bbc70d44e78dc2139a1f5c6dd03550e261c4839c834f024c1c741a3834e12d42568b06815f068c1f580ae978f1d2c4064bc5978a0aec1568d92978b367c15a8ec2978739240da8d3a97830ad415d8ec4977f351411e8d4e977b06940d0802c892b12548ca4b9b809605ac4ff8b9b01a22eee0e2854897733dc49d54bb594d6296c65b8a5e976708a417f8fde976323c40874baf82ba08125d5d2f7280d2e9e39b820b00f645325d1c149029e03c25cfc0e904092e76187940291b30d6446c4b9b91c227fc02588d101a12e662888d76972f057c75f4b9586b2171a5c8c273271101b60368069040919660968659258d2e361e6824d24d52e2e02c824f078e24da5b6c59716d92e164cc81c504092e0630c87b51fa24eb25bfc0a904092df6368834d23612de606f860f22e12dde0ce835b03b110ce54c8a8d0c022a72005c00b0865215e005885691cf002c47348cf8016233a5bac00b29412dc600593b496bf002c9be460b8016182a5aec00b25ad2d6e0058f068c47002c3114af580165332579c00b28312b4e005949c959b002c5c64ac58016521a4ffc00b27c92746005949e8c93002c32449cf8016522a11dc00b047527260059100938f002ca5349998016418a49cc00b1fd122660058b98905b002c5f2480d80163e0a3ebc00b20cd1e8600590088e5b002c8af47298016474a38fc00b10591b6e00591de8d5f002c3eb455d801645d22a4c00b2089151e0058f648a8b002c36d452f80161aba22ec00b0f4111260058fe08887002c7ec411d801604721cec00b0e59081600582048407063c3688796826f3f448cb409b801610cc1db4053a3b22722005c09b0016080c029409b958a026c62d40818c9e4b4a005c09b0a8a152400584c518b5002e04d800b010205f462d40818136014c005871f0e52020463286c70b1e05e44064081a13a02042a485470d7231ac09b8af115e610ec577409b8886026c23e839c88871124632935d00a60f242218bd100a60204120926a840308a4071409b8402014c1de809a8887014c22f839c8403014c1de84a10102))) (q (q (ReplayFast.packedGroup 6 0x9fc4f0861123fa27a24a9c4ab23de21bc43687d90f2a254c4fd90f106ba278c4f382fd27b5254e33d82090a16254c4f383591ab2278a2d4c2d10cd904f609e8333064631e48358377211e1c641a18fe913f2261c4f489fb13ce1c241a68f40827b00644eb8333064631e4811903b211e061478e81531fd227d44fc89f7130e27944f889e913f61c24104867b0a16348472b8f9d1d464c342f98fbb00b250942d486110279275e0508f2a86670ccc191893d8e96407a311c5a500ae04f2199d03b20460a1463c9134864739ec191818502be41fc8358ce51aa210d2191c33320fe043c1998185030e0c8c1ccc1d100323412191c333127a06140af89d723a64efc73d85bd18f20c8c0618399070a28645108a23131a285c3078daa86670ccc73d907f050e408c0c2815b2936339413e459b945e28ac2518a28866741fc0c38333127a46c2199d03b1cf6474c0c38c7920d60a1c6a883330b363ea2271c4e31486129451d44e3895212bc51b433383fa34a43a3922f042e1794340862306661bf48bc82d11e8a138a89ac9f513ca27c44ad89e9226a27b28ebc5f10de5474e73d85e8a3631c7c08751af93f2279417e89e29f530e144f44e7b8c6e41fc63c906b204640ec1408d51086a2f9a6d8ca25141a0bf45014d35830e41ac7d4814d030a22646d8936c98f331e483590230e8e34d483d8899193d35462d78e7a9a6b06140ad9023293650b2672c599279d31e663c8cdb19c931e6a16859921852a7e69a8c78840329d454f820114a9097e12f827c9a6b35441268d348dd70c0417d8a7c89c71bac1b481d509c5466e3128fcf01ea51f28ccce17285e3c2a8cac9f5130e27ec5be89e6851727d414589f696bf2d7c1025143901a162a7b8c1d101a9350e9b283b3185616dc17a4c778c4a31da672cce51ee2092c8a14c7781ea09f2121cd4318ee093c1218d46963309cc78e88d904c62c641304f1d84e63c728c9c01d035601b28c7c35904fe48a28c2d1d1050d45ee2c785931e51178e2cc85e28bef17dc2fd84489a87354463c82471a8545d657b82a6a2cb06ac005515f824247b28aec281239d456e78c8ce1049a383a8a6c74b22ad450e1248d20a2830a247f950f7937e037c87b513d84fa0a1a89dc0a104ef09dc9ee428b93de261c3e589ec84532dd4114828b1cc94486036912088bb1acc353845c9bb3071c0364dd18c961bec6d1445d88ba19246d14db98e960dda643caf70549276e3a3837692870e0c28189da9283321c4a1846b1281250e64389431b7136de6db8dd108c63762897cf451fa144b676b8ed1077e3b7a88ec423083a135c5e85061a0c20ee2764cec9056a36a288bce4508ce35f2676cced1d35441e31d901f27cd274e7c98e9704823922335c66b13a544066c48dcd048235f212dcaf704b538863ae8e2096c71ce43988b62a0c3418442b50ffa5ba3f42871c1f903b1187621894e70c3a136286fc6fd101943760e5820499df15bc8714c4399de310a3a2c7450e7e19b26d8c56f0af65422635cd39057631aa6d3c9e91536172c54c4c6f9b4e385c15a8ec698d731ac6378405081636c286ac59122ba08825e4d0e50b024ba25afcbc916bd433e9fc8af7825204941024a0994de282450185cb15ed28262e78a08a18f17d41fa50c59c521fa469d50b7a16e391a860c24b240d247e3a0891e8bf31cac32445f58bea17e285cc6df0ce111562688454825f19540974927a5fa491c31089268d1b271c34650b7a40e3d42859c5fb0bee1ada4efc04313bd3cee79d8d6d0366372a837d3a1073909a619b8269054d1a3e34791269427289c5098a2116fa2632694c5790ae217924e2c5050a062712693c03d1a4d277e01d803f1a51265e6e48d6b03663ce23c4c78908451bde37b8986899313244ef85cf132d1bde4fa89fb0dee279a831c9070869400628d85591d9b41847304dad955227ac2e58aaa8ebb1d7415e82b11b311d7676682b51b59026643a875d013134ae1c58d2a87131d0c1c44fb18a224eca798c34f1e610e1e233838699d71ccc67548d38816234a57ac09d15e91e1e00c87869797165416f45098a122f2a24bc64f092d352600c8d488b0b1cd42c24fa78cae418a5b5c73516d518b6327862c973b05745ce4f278e6e3e9a109c2c504253c46021906e8dcf105437345738cae3c9a22cc4d1082215c41fa80250ae61162765c37f2001234e2f888d2822b0db408a4e1d89f2445a6d5c50926190d161bf8344869704aca5842f1869644ba0b0c2f102c134364e68d0d13a536867888f1a9b3b36846ce84611e091e263c4841c8bff23842ff4da188be11b46d04b239f62391a590c01911a2076258cc579003a08da492c2f1124923f678d8f03080e3c5a191cf2b20760c8c14148f7a5b245a47fe48f3877a3c32474c01911e10c8e47e88ed11d223cc19188f696132bb45908b191646017c5844d0d8a1e144c5b14bfb97f636ac70e82b51d9532162f5849a8bff1f242ff41a7880a069a63ecd0d18fa0ff46424d0d88160ffc68649cd8a9a475c4e64b5f8db62d7a4e6c2dd0a0614144e650ab9a263d4c1e68f92a13b1a14a89509b8f920e72267c4cf07391bde1a686f6a0cf012c9404c5ba70e316c15e8028a0c70cbc150505d80da08da82cca51208308a452d4efd8e6e42e47d34cf58c92462a66dd04119b62a5c2598ad699b7) (ReplayFast.packedGroup 6 0x3f4a60dc71b1c4925162a0894489bb1c8426e479789fe1e5a5c2c24d1835250e0258b84852f0ac414b44f789623bf20a0c141128613da8e9d1e7070626c28d8cc7f049a35ba8d2c34913cd3cee13b839c836f06dc79d5173816e25b287fc0b713d541f687f8c768673189407a83389c170a8c150812920f910862108e0a96af2bdc14f47b5a7d62d5a218c7b5086218841dc516580ca53120f3c1e722bf00e401f8d3a83cf35f401d8d2c836f06dc0f3514d9a1e39147b581551f1142a6281883e897b12f447650a3838e15225afc48b09122d7a837cb6708690fa60168b6707d12cb659685cb165d40262d992469b5f2e1c6d74df3878238ea4c9c9931be52bae33d8aeaa00f31e411b4ccf877e333a5b4cdb31b9a0f346484933926646ca5abcb5709fa2da27fac29f0cae0d0a7f8c0a500d603da0dbc1b7037234b2764cec9057a0ac46c94fe98cfe17ca7b1c2090aad1a7e39b869e9c7b3f9c4cc8e3d02a13b362ac906e9d1b4b54590853895a715ec9c18ad28cd7234473b44f58bf219ba06cc0d909ea19aa734c48708ad39560fd81d89bb308cc6ec8fe69c134fc470483c9079e33ea704cf55079634526f3c2e505ce0ce619c87d1040932261208c889bcb0acc6be4b6781de379a58bd0a31ca92c5658a8b170cfe2d9a64ece091bca091c64e41c9839208126ffcccd1cd208fc6ff4e2d9efa0f34685437b86f60e047a74339840a0ce46434e0d9d9a08da500c24d19e1266e1a68a00931f263c288850f1465263e4cd850d131d37ce8048a3a8cd703643358ff49a1b057c24d84cf8e36133a317c5cb0c5d13d67fa84f50a1e276227bc9dd09ee276216ecd0d05b9374e16182a302b206025bac2351b8a15cc730472b86de45ca19fc33f05421cac5ba433f86860cfc0fd872b13ad36c601e8d3a899f1c8439384ce9b5747447d78c7698af34f471683ff1c812eae5d5923c96e331d41278d3e961323440bf4a25839a2dc2473cdd30c090fae11a8e610dbe0faa370c56f0af215ec1d18c5687d708d41198dc51cc2007400f83ea8d5b09241278e5a8487071c85641d78486075c3a1813d0982401c8ef438986b248ba121c1d7027a177c35684c10942177496588e10c6e239c3eb83890dc250b47d441d7848654dc1218b09029a075c8e9813d231a28948d886ea9ab34d6c5f04b0983ae05fc0ad91d328361d2470641d78486075c345c14d0cd9075e8e9947503ae356434541d783ae3564470824302fe42b40ed91c528ea23f48a68b089ab3090c0eb83632151075e1218db903aa251c3a5946923a6075c345cc9f1b61075e1218db903ae474c6d54243848636e434591a521e21baa345d0bf210a1a2c8af8946944f015c2d28d58943f418400e801f22c9090e8e991e5143e090a512d1d3143f45243a490068c2725c405b89b0848704f425082810e96287c8d28a2523a60a1429c901f144e22c41ea8613048637cc206840b1ec609147464a27993e27aa50fca25084628948e98a271fd2452428d8ff11b720d1c50f4fe9944e28948e9841d07aa0a143a582811fd2407c30951e5944e27a2731c2ff14e527364e68e6316ad46968e98a251b55289e8e98c9e944b0a14512804b144d2896512874b0abe506a512ca2500960a14513cc25234a04f404e8c1e944b0a146dc930523a642b41428db9263644fc1a3874b10763834a0d91450a36327c50fc98d144a287450d8a271c3a287a8efcc9f13d12d565aa84ad1699476639b92f10e6e1a6a86fd0df0b41435e1c690d6a3a718dc31c8cf521e218dc31c8d3496ff02945bf51af802e4c0a375d1af0dd629bc17f8a5a96270c0417d8b12a38b0334062875ea3634d94262519382de44d64ff91a4a1130484566506ba7362a32803d467203e273c5f04c27984e401c64183c918f5401e1e583cf1ab93fc63a4841d203e3f7c70685f5003a1e2266fc0a3220d008e01191c519bd3eee7c584671b9d3ea64f289fb13ce27bc4f988f513e13e8e37e88ce9f3b23847c1c6150c2e006a0b3c6a9027901ce0b380729e833cb479b83fd1e7d3c2e2f88d42917f102c7a040f383a622fa039c0f300e533767d1826680473c2c0118cdc9e8300f494b4e7b814e0fd2706d46717c2407c62f4dab8c524634a2b8daa9ba73fc41c8461393f227844fa895b0c2627b26d5d42b1e323c0c73c94bb1a9d184e39b86129b433c2c66e824d1c19356684485d49aa327fc0684d438b2a401c1124d358c9253aa271c4e31f05348691c82209a0b36847814cf788be3c4a672cef1240e382a63cc01f2325292e16890649487173456d4a2b93ee27ec30089ea8fbf0c2c3ef8222827b1b0409e4a179cc24172249c493190128560e980d4941f52946a149d795ee0a8a210c3db1de10cce02789988647283c52582fd140d04f609e8185030e41fc1918399021d0c8e09e9537030e053483f906b10760ccc1918c7913ae07440ea835b0cda50f483d87471a6a1924143827d0ce23d142ce88b108422854502859b145e28cc1788a2893af04f4a9b8187029a13a6917866c827b13a40c3813d030a056483f922f05a2374c08744e9864604f483d833318f2061c098906b204640ec9179179068e27d44fb89870e721c944f984e909ca1c0c29c83e52269254e1e78cf6827b04f41998c79030e04c4811903b13ea27e44fb898713ca27c4104895312b6)) (q (ReplayFast.packedGroup 6 0x9dc0b0813701d2035c0848fe1163205ec06486ad23bd04de06480d7050a04dc0af817f03c60c4478e9432826f03a406b80a104ee085c09b9475123a013413f92292676235419d922f0712182c2d9433b8b0215e4349839d0e9a131219bd33b067a16044eb413781d2035c050827702122d7419d831104fe1874626933a819303a406b8109019205bc38f8fe1026e2c649fb413781d2042406b80c91fc2307c08e8e2502f61c7c02580a10e0a04dc8a4848700e6176c13f90f1245248540d49400826f03a408480d70192307c09b80a104ee058635486b502c2233a09bc0e90212035c0648fe102f613148c7905a819303a406b80a104ee085c0848337067e05fc064813717c21ae4356413782be056c0ac80a1223630ac9ad806f09ba04dc83e857b1e8a42348fc901d1d9a131439d8538867f03a406b810916ba0cdc14281e317c20cfc246861d814209dc13f837511aa1f4226ec0a12676465c2bc83b6867f03a406b80a102120cdc14281e317c209fc1ba88d5232e273a19dc6b10d8630bc0b0c33b19b9035e1428161098617a4074810902c212fc19f816f0096035c7f091450c3a27fc08e84dd17c212f401693f704fe226c5ca8dd72002401a30ec74d172a375c50f44dd81d20584921889a867f0584074833f0c3a13743108be1215a3f3413f8dc523bd18860bf815b097e0424615935b00de477431084310afe226c0648ecc8c3b0c5c19fc16109860cfc82d906511350cfe0b080e911da3a1c71384c3097e04240ba8b5d13fe1d1412e866d0abe0ee4a5590650c3a06ac19f90ca91db058426188c3a28a19b20b0c1610d721ab40b047e7850a078a382c21500e200b22fccad90a2226c218cc9e3234a261a0b0c161245e058438280e902120c640ae947521b60b1c4a1431981d2042418c816f05a2250a18cc16109821a5438280e90212128418c85f9215a371407484dd02fe056c08485b31c66327c15489e917c24e148c68c2b26b60c2c218857f0fc2028c3d4891d005e088a2fcc4dd050a09ac6d58de505062f840648433131a3c6c68b824f1f2d0c6626e83190b6513768a38d650aee03220b0c70501d20424142941b098a012c0b789430292389460f89ff09ba4d94348939702c201c40d594110fcd137607481090e0a506c60f816f13fe250c142827f21e2137400c8909050a17e433482348bf3131464f80730bf11376a0d8149098a0dcc46191cf0f8a411456984dc9187506c0b789ff098a230c0398a229187327c2fc47058d7a0c5c1b8833701d205d45fa817b05f20a14461870915361c144d248c38e120c444768a5b14de299453588c3133d0cde0f780e981d2503c19b84c302fe416c525889a9447238448440e9866e29d42de810f01d2412488c8285224250b4145498d931a288c50c8a210412440a53ad40f066e29d42608daf14ee2f8469189e894ef503c90a817e94eb412419b82850fcf348c2fc46ad850a17a2313c627279d192e784857d1b4908eea3a90ad0475174635c85e889bf1ab42e843f589be0fd2117ca5714ee08bc56045f993de27b44fa898713ee1c243e544f5a6ca4b2c262425d8ade097219bc285066e412425f84c328a20c5c1888375113619b42fc866f0df615bc3138c3a866f0c5c1ba8285066e0c7433686fb1e6a13ac1b8827f062205ec17c90490c9619b437d84f50bf219bc313839d1836123462d870914ea2a6c382ca9109ee2a5a325ca6f133e29b45288a6b13c6172c7ac4337863a0dc4336837504fe1c14325866f0b3a1b7c36e8311050a1f9a054c0a9066e4bac64344f58b3a19b437f84f49767193c7054a019e7a280470d4af1862242fc842871b0ca63c941bb4ae9857a45fa570ca6f14122ba45788a0315c22f645d94c479c12487c1c24bb3988e2eca476d427270a0af41588d751b2516ce0bf815b030e42b489f827f06e6371464f85b3019215fc6ac88ec8b6716cc5f089e88b6701bc615935b203610c42d980a3218e247c3748368967b329c659451f978a147a59dc10b180929565108b3b16791c263848e00948708f474747099b4e1c2452144f3917236b455289a71552295455384f31eb138863ae94fd1c411f9e45c842314c21f9c5534a75933a261c4d289b1136a08bc4d047e794aa2aa44d38aab14ea2a0455286110e7219ec1a487e69f3f0d2465c4f8199460f3c7184de5a23609f463b93ee9b5f44646d74d7583f62bdc31645739bca4ef219fc285062209fc1ba833e852f17c414b41a79aea396c7cf81a71f010cfe1348573067d2cee2e785cb16753a967fa8dd29c0327e438489e884d3081457b82689bcb396c11e8ea493a73b247008de51c3506967c989d31c9235b49168eb8834306940d04f7593f6142c4fa4de18e66155a697c9b115b20d345434d039ae2373c0d98f3e99f337842058d2e98f7340c67c840518f5058e80881629e0b012c6014d7f813a03da4eec9eb13c2279c4f6916313e527662328f049397117c6bf45098e5e1bc2029c50900a6272c4ee84fb13b12e8e0ff8ba303053bf61228e4a9a47456c6918d15049632a2691c24f0492392a356c6ad1a46092c6574ce599423392689c7e1061105567b78d131c9205547c94b8589de141c5b047b5877e2e12284c5090f692506250894084d302a4134425f86b63dd2076c0ed04bd2ff610c8bfc9d03091c7404e2582f2) (ReplayFast.packedGroup 6 0x5dc0a38399201e250c00c80ca815f022c03780890182031c1b88019186a39da045c7e701910226064806f050a32f4073808911f203ac04580af127207641b1806f01ce03241428cbd11f20224075808b015e24e42ed81d8815f01bc0ff80e511a2060a045c06f050a032465e80e711f2022c2f4817702e2524418a81d903b608145cf8b8711e2189c97d852f010a02ba075c06f050a032465e80e711f22cea073c285019232f4037940f021e446441680e50196078c58440cb80de039407388d122550326064810d0192022c044806f019605ac0a3823b1252071c085893881970324045808900de1e1c1b180c924320324044806f01161e1c065810b021223e47338c05175e081441d87030d82433c0ac8f5d250a08e49238bb901d504262bb85892a6e19c2065c0c900de05c40658107186a437400c40cb81920224037817701160dc43c340c980de032c0a6810928060324673827f286a503a084c317019701bc0d280cb0192052c0a38149021103260bf8187019215fc9ad40cb834a01bc065814b028e05b409b8109a0924f2c5d840cb85f20694037812f018e032c060838902ea0fb400c86bd0cda14ac262810917ea24bc394819900e24c8c9c98df909e50fb6037812f018e069406085b30711069603783ed018e032c8a38be1034a09fc25ec147029109fe25e80c8834b01bc1f680c10196031c0d2814707322dbc807817b105a006433541a5834a0fb403781750d7a19b429584c50a760064084892f04fe4fda2d9c175204914ee812806e87db01bc087940f01ca039c1f6913f1612052c2bb8fbf17c212f21f6c06f021e039488c80e706e22c821c4ce7723fe1f4a13fc25d04fe098e18882348477075447481c8840315bc11d41a580de061c0c083711a9105261cc81379286403c474412f80de043c1b88e548193411c03740af9f4e04ba037c27f00de03241428149011617a4057816b245e042ca7c8998815f0524086806f029204dc064818302be53bc1428cbd01161d7c0ff91290bd24b2ca308d2903fa484c044922f0bb643c41c48263121e02bc1ea88b908461664831820113d50526064813d026f01bc142934281d308f474b40c38e1e1a72037c27f0186022c064806f026e05ac0a480e91f7a0e6c2bb88f1120614ec49c809f0156107c878893481d304dc03780e905a248ba074c06f0186032487886c1026e042c49c810d029205ac154828501f22384481853b015614cc20f88b101d104de0619219018601bc0648de3241a04dc0c1815f02b207fc045808901f216cc5dc810d0772249c97e90090d8243c42bf938907d23ecc05783ed117203640d245b3818601bc0648de3241a04dc0c1815f02b207fc0458089050a12f47d985b328c241ec3319285021a0e2491786ad0d1e1a4c4a08a908d274c7c8f180ae8b67378c906818302be05642d992850c421b04593945b13d116ce50d8b2f16160bfc2d9406f8186022c35880c3243204dc064818302be1a4c061808917720ee403786c38ade15ec305825c8d27030c36192190d251b0e061808b0d63042c4cc4693818604dc064818303fe05640af815d241a1a4ca309285219e03ae35686b1143603ac57746b18d5a1ac428f8c008d63516ca868bc514051ab6310945914351a4e064818302ba48340af815903fe0a143608ae1164e1a4c3369285219e423c381950d178236da349ca1b162616ca057c533015e14e2347d45b142518866ce87dc8b67286c57382152a522c2a0d0c2ef0d1e436209bc31704fe0c74061817102ee0be40648285021608141b883110d82006490681a116ae1c2466d813717f6416475140c3819204f418b80c906e200642d98621009a451c06186928c4316cc064810f242a44aa2d9c37101920a1470486ad06220c74360827f0c4216ca356c10f062209fc073823328651a4e73b8109066518860848fe08c3b1654888939e8c17544c33845f99b461bec22445db8bd207f435385990d66368c9e78c508b6747fc0c08ae1164e05643168bfa8697480c1a592c489ef215c1dc44f587960f2465844f393d627bc4f289f527d227e2201c5e123150fd6a1c8e28876b31f463d43b382ae3fa219dc24b04923402117c0ab07ea1f420d3c3b50766004ca3d40e981b236b40d340c98192042c06480e9098205cc470853b011602245de810d09860cec917931f084622e45538aa1134e2a945518a810412100a075c2fb161503a607484bf050a03242f4817302fa022c044810d02161c244708c63177a14ec13f905b0e9a226c27580eb097e2bcc38485e902f205f425092190e0619b470690612a020aa416490bf1f5208bc2798a9b1cc64662279d3a7047a1d9a117cd8b1d3e119c74740eb850a2b0455d8a851522295c55f89ab15721b5c1b586110e6a19e46ad879f155a206c84580ea842b13dc51e40e9850a03240be8173098a085438484f5021a2384085827f01d208bc29d85e9243213cc8e985330ae508be4c389f713ea27842828f58842b042c10a80890a7616cc11c8faf0af616e4117849e8b6708547f9816115ee384c67444f384fe0a148478703084613ca27bcb65165913766cf8f0308ce3c4a19fd12f1b550cee90c80c8845f14ec826416194923fca09bc9f913de261c27b89f481d32a444f7822f1579035e2fc85050a0626da064c0e90212035c09b8c1f0142))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1142b9ce4326a6027449c453b8b321ae425e94ea8a5f464433787990c9a3212283c09324da45a48ac44f3857a016a23fcaff15fa2be423f897a89971bfc37d8663158912f637f86fb0c92450a245c59526a9121602b823f021d12062ca8d2088e3123480d43ed8076493c94943d38d7a3a4a1dad23122d20b7a1ccc96314be01ec4f14389a2e62a82192c047030508a69de8df10ae506ae1ac81aa83cb379c4eb4197832e11b44e541979c5611846bd40d7832243f205fc9ab017e26c41da89ab017e26c411489b3134a1d240cb80d7096607944d48325134e15842af84bf0a3626b44d78679074210ec240884b0c7620642de83d0864b26ac05f89b1045226cc4d2838d07f207944d481970ac212fc4d683a125ce33ec97e8f4283cb0c940f289a6864b26ac05f89b1045226cc2b084bf135a19e43a4855f09d6269425980d7166e45144d789b708761cbc31d85bd0d3622bc426881b03d507964d580bf136208a44d98561097e26b433c87490abe2694259819700de256406b83f9071a0c94140899d130e03742e793a30206204c0f28845090a120c1cf843b25ce10bc4d78f5509ae2f1c2d04325871a1dfc40b946507a508a619289a713560e643858711045226dc28686010712225443d86f087130c944d38229136e18044d29431130d08a64d58325134e02fc4d88399134a1c4c3858197045226d42e484b307122064456869a845308a49174399935602fc4d88399076b518c4da439987da1cd44d58325134e065c3198897102e26941c4c38d09660f4a192c9a507320e244da87350b920c921ccc9ab017e26c4388860f0c2226a44ce8b3723a23f44a3186c1113654944d7839f07aa26d425084eb135a10ec2654325935602fc4d889a5032e01bc4ac8633112e227440b881b10660e244da84b307a20e7c1cc89a901be441419289ac873326ac05f89b101ae451444d9525085e26dc2758398871326ac05f84f2864b205c45483d10d360e7c33a932684531c0ca41419780de12f44ac40bf998201bc4ac820b017e26dc6f088710f02065c037838912b1065e0cb8281136502fe0cb89b300de256410580d711b61cf44c380bf21e244e418883770502267406e8229136a4e744388781020601d44a38fe70dc208dca1642298e7a1bf44e340bfa1e226844c3819713661cf4037895901ae267c17d8229136a4e7443788a928ca02fa114c9871342267c17d873d01ae0c74917828106ba26741f582291345065e0cb89b500de25644c382e58b96021a0cbc06f12b2082c9c5886b0fca21544388781064a268443787d901ae48bc1a3819721e20d744cf89a3236e26bc48f8685135a4f6c17d8986832f01bc4ac820b271621ac3f2885510e21e0419289a110da21ec4378849136e11c434289ad1e0210e417289a30da2065a172c06f05ca269c9178347105625641da86cf135e1b941ea83e5221a26a2238c9b7245e0d1c3a3806f12b2082c9c5886d10f6035c1ce86c9076b33ac4d5419780de26dc17289a7245e0db442a87390a7a268c1b48471135a19fc899879d073e1844307899d13523f3c1ea83e5135e479c0cb432580de256410580d702ba0c5486d8289076a48bc3a38347138e1b246de89a306d20c9416381ed23510ed686d80d71b021b7c36e89ab134626bca0384ed116652044d640d781ae26d44d283b5096a12b44d8940d13590ed624589b30c36267430c89a9050a256406b89b5134a141c4d8940d135a19e41d08949105e20d44248785090a07941da90168a0f122c4d9861913520a144ac80d7136a269439b83b50881122e06b89b5134a18343939413113a21cc419806f12b2122c6ad89bf135a0e7c8d99327094247bc4d840d781ae13cea3189b0897b26941dac07b130d035e46d854d076a12f44d98f8301ad12f603789590416269438e860d0e4e236c18e84bd135612bca0e85bd0d8e130449189ad28e226a225ec54d076a035e06b89aa876b01bc4ac89a50c1a12f44d983b5261112f625e8f9d136d12f603789590c3226a406f861b133a082c4d2860d0e664ffc482839f010a26b2245c9a90c4a267406e84bd091626c225ec625133a0dbc30c89b30e6a1834393940d134a26b4a0985c90f8e150433c88971f92089c4548bd705f242144d082fd133e2e5487889a30da226da245c9a90c3226cc306820b23fa26921f6c5cb130d0ed62e68986873326b41ea83e5135e1b3c8c14389930e267406e810300f62692172c2e512b2141c399820b075621c44488601130e18bc91789b485cb1804283806f12b2082c1a390750e2218c213fca512082278a11dd1bf1e75078e2f8825883b7277c69341cb9eae3d242008f52834b101c7bd41719f5a3c2478f845f1e4505267da80fe826f11bc20382cc825f423484b81270305043e01a925a8217005c00f808c8213018407b410787960ef468440eb876a093469c40e78c221a82072c5fb04c9032e02b8dea81931c4c9b540c78faa201a060c3c71ac102a617280a90409017e52f8a9d14e6017c53f40af89163202045c5a5041d022635c840280df01bc04480c70116053425e408b811601bc04480c1018e03240578019186a2472064c08b00de022406080c701920a1465e8bee815f022403781cb015e041c60240af80de022404580c90182031c1428cbd1239022e04480c900de0a14a48808b015e) (ReplayFast.packedGroup 6 0x2e1e42183a6970b20040da94de87ff0ffca60881f24dd10265d08c5d081230ca5bfd00324992dbe5978b8896cb05e45c44b61877e49325a5c03d1677164c9614b2f8a86150402c83c1074d0f761fe83dc81771c5429f81e903ea1c3429e86ef0372146443388650ef21eb4400888b01764e7c91391710c0d0a4e16b82ad052516aea51929b003253ac2cc918b0b5612f247bc8f71d152cb60378fec964f166493f442d877210b441d4b218e4e3e5a4a9c6c10a56130c4a9866c962740c44f54b09a0fa18ba57bc03f26ad254e3a69468905b01140e689c88c4318840cb882d055a2f046cb43c391c2052c0b58bfe820f33fc1e183c9020d0f0e4a983c5078634024a9c9531e8d1e5e103879695e70114795432582be2ffc192903a95cf100c39ec73d19e92b8615a906895a7165488882209577004c2184ab9a55e00d49314245848a32ea3e9c7d31ce923de6a2840b1d351f4e3e988f6954b05f4542d45914ef29dc11e824b1d3129de77e8dea848b091411e824b1a8d29d67fd8a63813a027c60242459a7e091469947998f32515a524cc1704f9291e13a93e2948709ec4314a3d8e9228b628d855e94471cf436e880c943f019c9a84383a53653aa0a0c14123d20e0c5ed8b60837f142c1049153207a06fa50bc9f113ee27b46ad89f894270ab415d8d991b1e0efc6c849c7855a0aec6cc48258576363a3e3c7c7093e081488f83b68f8f07fca0243a3863a0e8a32bc0151f810e8ea89832d865a2384330865b0c3e18ba196cfa3245d090e6d48047104901a69178a1325961d1c034832d138e3984121827b224e251c7f3943a865b436c32b83a284871d1c9658315138e398413d91270486285a034c74702ba4b2c86d8315065a36f41028e6100d10e8e86d83a30f8d284e86d82c9245d25261e4950a8fdf05344a744ef929213bc52340c9a3fa172406445658cbe199c2c5421fa46a147a10ec7ef0fe63f0c3d4821f043a159400182588fe30af401f87f088030ac47ff43fb85523d041fa9031057a0fec7ab8f491b6610049b98f5287f706949b98dc307fa373a0d2c1a51efe0fec7ca4a0388265342449d2d11125275e0378fca93a301bc83549cf84e63b141b984db142d0aae15b82ab057235e24e6c389017d1d3e059874e88b3104422c49cb890e13124dfc64d244126de37d86ff1cc126d640686c69367121c94242f7858e49a2173c3cf126d084e173864f042618b499186ff0df60e7417b8f3488ab121c22a49b1880a3ff222ac455004a538a123c3cd048e523a4d7cd5703663cb24d6cc0b1ff526aea358bb893534b74a798f4486fb0df42d18c4e85d30ba46e24903920635f40198ca881d703ac393494992922d2a4d3c67b14f52696308827091f71cd447d40c38e0e030a4d1c57b053a08e24d0c2e30c59201e32787032215116622c8807002a005c5e4499f85aa427a14bc595052d25660538b6707e51c9e4ac8726933b0b2499149599efa0ff47aa924312b1263616a8d12930f0aec124922492b33df42008f92916701bc06a4727916635ba076c7271835009e01380ec838716540e144db83f6136a496c593125913e62c793fa81af13e406b434b897e0d2a4a4c50117090b9e39382e680d301a4950494186ba3d820edc38b03b524d6470873d213511762cc845c925f1c0486f48e78b26239a370c40b1f7515fe2ce8c52892715fc370442f83fe124a077c6190e9210bc21a915101de15844e890c7091249ca493c06f12b5247e80f861919e924760f68f4a921f2dfc1324909a10e24da2dbc0bf21fe256a24dce4b203238d20d5c3630355126624d84990b6e0eda482c6651f7d227e081889f1cf9014e275841f00a5240e01a803f192123e61e78d0a91ef290c71842dd939a0b7230ed20f0b0513fe26394ac83871014049939f038617bc20283ed09fe1872478c40511ed23b61fc8fbc91d3019404648db85020c4490648d5808a5342060cc7f018235ba468cf69078e342a459c4051ef922c6769813a910f06dc05f48739a9e06d46cf484da23631dca3c8de485df1d2c1408e0c82cb0594177405f80be2a6a422d2c502be126c1db8727298d14bea40852e8dab1bb45e543518e620d42147c6d5051e468a40dc183030e206c4a7483594be298c4b18a5b14da3acc5334197832e5432419cf5d213d03de7f680f6905b065c15d82ad1b1e117c6ca481b80de238402291c525bd206602289c889f714b494f44ef89de293427d8a2e89df13bc51647e79ffa024c91947dd833a0d6c0ee47d586b648ba3e9cde91ce91f464e4913e8f8f01bc86d89470c9e042c15244db83f2136a3e0c37102791cb68678bfa83cb1cb40f2479f856250ba3ccd0c504965402076c58b0c3e03b2173c71b05ce2f523c6cdb9050d1dfe83d943d0d191dd60e98630817b43b43d587770f463f1401d85ef01260f8c88980bd098e4b8a3afc59500760adc16f87a704491d163a191228e3f07fc19246f180de05bc6a84001849a000449f46cf836602fa358c2f902791ab62f490c303ad1a869aa81ad25291a6e037946a8d2716441269005078e1e32347c5910f1a4dd2335c591049a0f1c02c810e8c6301bc8c9462f80de0a1a313c63720dd0236037808c8bb74e7c37987a50ad249d216fc0910f821dd44448d5f017a0d3416f45b38b1a17544438ff88b13011472189c88aef)) (q (ReplayFast.packedGroup 6 0x31742348b86800b319c002808100fe30cc62c83bd0176312ca6b801a800b03bc040807f000a30cc62c8c551712164c05d864d165e312c3a887fb10fe469c2038bb7214a3172077c08100fe03bc61c83c5170503be04083c1077a2e3a05dc5430a82164c1fe83dd07be3f141d387fb26dd020603f8005003630cc62a80810ae216646338c63179e0efc5b0880b0ea2208c3fd83dd244e312c203924b18b902060778b890176202c411808100fe046c6194133887a2a9208dc01b00de319c1ee813281df02040028c5500fe30cc1cf801b0a7e14f401b83c1165e1d443fd811b18c61ae49208c670b26203c1c88c4b080e028c62e86fb0dfe13445628b3901de0fc208dc07f18662cbc408876f078200dc806824d179d020603f8c3302362e2401b83c1165e1d443fd8080823702ec3a887fb1016208c0028c5500fe30cc00d811b077e318c35c817924822edc3768c67072a0f7462e8415189502ee03f8c3317622d8405d411b87f201fc08d8c3282672354625411ba44e2f3a040c3f90722164c633407f8b3a359400d4005803607bc61985430a7e150403f845f077a046c2238445000a020208dc5430a8220e43ac880910020e941d38563108501fe62c807f08c6119c0998bc51072202408d4133976e049e00d8bf918ba0b2c9b9407f80fe1fec3a88837297a049a03fc53f0a8201fca5e8bc5088e111400285670c7a0e4c1df83c118b204cc5b98b7b17260b2ca1f413382f22eda03fc839101201fc093cc5902372d845d88b6f18c63f940bc8bac80ff316403f883910122ec405dcbdf1fca318a040c0090ace23741d3402b8c262a9a00dc133174200ac5db808118ce02ec093835f17f208647d5864f05961a1c08d81e918c61acc2fa801a86bf049c5d08c6703d2049c05d8c6700562edc040813317424af462a8bc50eb22004455845f18b21ae463183cd16c9049e0998c670b2602040158bb7174200f459d89570ff6312c41b812717f22f141af4127974204cc633859312ae312c05d802b176e020410c8fab0c9e049c3438c630d6617d4165801b8d66368c6e8880d0035049e633812718822e84099803d16761ff43aa87fb1f8602ec34a840b00562edc5fb8bcf063e481c2ba8d5f04962f7c5f48c0d04e6301a05dcba10266319c205802b176e00f405d8bf90c9e0b2c5e7866d23161bb463181271882046c90388cb048217c45ef94e117d1046e1e483cd16ca316205dcba118ce020409985930176044408d8c552602312c0f4895681772e84633808100562edc5258c210266102c2c98bcf08021e7c3d181e9106e02ec1afd2bd18a902ee29f8541296502066338c5d02660e2c204802b176e2e84040846908c6316462a864d244231040938c63287e2f3c16880bb18410206099838b08463174204802b176e2e8429f853d115620044328515178e1bb461082d1010231543269097168e19b425f94dc810304cc5d088ab0ff620dc29f8541088e112c0888bf9133a020418f906d17d100ae5d08133007a14fc29e8c67081600ac62e846f170a4a92015c13318ce164c1af8c55174214fc0158c63076a316423683c907fe312c2688b28876b319c0158c63024e31041af8c55174204cc205864d0716150429e89b3090e04ac9398655083a2d342ac901a824f2e84099803d077e2e7a015c35f18aa2e840998c670816164c326803d0b3200ac2368c590d72490437686fb0dfe1c0c40680191842162c0d983b50a0e2fa42fe8c4a805716641af8c55174204cc633840b0b2619342a1853f07fe312c980927309a200ac093844f168a0f9c48384cf0b1614ec2d7849c86bf2e840998467297a1d6440088ab18cd04ce5d08133186648542ce835f0a322edc63192191f7e2e2425c8bcf002e0f1c62c824d188226cc62a851718ba104422c451788ca06d41fc853f0a7a145c43387ad273e319a28cd2e7186512e65c483cf18c50d7e619859d17421c341cb921507f210445db8c5d18ce06d425c85e90c520d7a25cc53f0a8214f434a86b918b211ac28b84b910a221821afc59d0a7e14f41af85170a32119438a435f8b3a217c432883711160d7c303871598aa1bb4920470d98ce04cc0f48ba088b3319c0f4cc4b179e10140f4435f88ca52f20fac80d0bcd07a62a192c91f8a221441387ad0ef21c540f481f50e1a16549cf8be322e23ff2099cbd9174230cc5db835f026631740da92e70a8614fc29e89bb13862cdc4e04133976e00e42a192e707f210446258c6706fe024ca6088270ef21eb490c8bcf17120834876939f248a1dcc099807700210d7e5a88459055206b45d08bb7007231740f0835f179e2f045468ba118ce107c8768f450f564a245f44bc1881a319a22cc1ad176e116462c8b5118ba4b9c90c8b8907f22f2442f88670ea21eb45e08c41179e401463186b921992f2629f853d0a32145c376846517912d46a6a92e688b32edc5d0853f0a7a2f6c62e94c918aa11645f98c4b18ce4de4296852b080a2d425edcbdb24322e225edc4a109d601d4a424bd9a42a30ca5e4cbf318a92f1e29f853d03721bbc28c4bc58c8a046c85e4b7f8792163c1c943958a7e14f423780410b26101c1ca407f877e2dfc03f40d181a205b44ff4bc18a861504a5a4b878a86150429e83bd096e213c429875110022e1a5decc2103a218c25d8c5430a824dea5cfcb7f1675) (ReplayFast.packedGroup 6 0x114a39ec59d0c9e0ffa01cc9df1a6e00e46bd46198e621e5a2edc61b0c324e622e8c6b929d514a6009810d1c86152219ec52903b90716037878c823b16542ed4019803242bc05081c517fa00b419e8275023913262d190d487d313ec2e842af9b52366c15d82af1bf9031e1bb871b1b72416c9178019018e1e841f484c90f910fa639e8019018e0fa43e487a1003a15240e28bee8f931cf49a880c68e7b0ddc38d8019018e1e8439e871d1b7201bc0c3903b1242531c3e48f1507d2391c79c82b7029a20d23e4d05b20761f223d0c01515e5031e6dc905b245e1e843e6905b245e201c81d8b35100e06140ad87a12076311c0c3907f023a0ddc38e801921d6031a403c7a11b7248bc03785e9100248544d5480180de25344e447cd80261f341f48801008e013c81d8c469003061c892894d0bd2012441d8a451772446c54247cd8296253a264c01d124217a4032849d150a29121f4d22f1b7204f478a87a106ee1c6c037849d1fda470c2f483e928d6011c26443e9850e17a45dc91d122ca516c50b40c7988e4fd406383e9185513264cb84c91f1d1f269178b348f4348bc6dc905b00de2a6c4b48a9715321c2466d8086893b057c082849c8f3f0b2432784590ce11e760378b9a8b431ae42d083832a0e288c2f447738d7248fc2d085af0b5a19a48a2917c8ee326dc3344759877a2c1485d8f108e9f0f24977919d16fd1cf681188e921091cde0ae92da8e5714f489290ce8e2f05b448740b7816e02fa30fd07d04e636aa245c8e10c3e122a38aca8d0b9e2aaa33bc10b16b1139e33b86cb0e5e07a495b405389d6139c029457d8c9615f44ec470d904252b2380c03f250e020a270c039026a1d3a0c9c4e1187a064a095c12b276d0cbe1ce832f15991bd61d2885c8d872fd494c44f3aa3229342868a3a871f409460141f7823213ca0d8c04d1405015608c83810be21654048803b044a41448898d43071e1e8c3d587a701ba1cc47e182bf0eee0b7c6af92310da206d40d881af0dea22f43c181f700aa040a32ac20b113d18f6260908c8c4f34b46d9840b1b9d0b061608ff887db16541f6461da7f209021afc7cd06bd162608685888c2704f42cc86b90d59099e1958267014216041308c868b17049c67745759f4e4f8444c4573846a37149af90448ae31a9c2fa80048acf00f401b804318e9158e74a823d1c8d156637d86ff0739151e023810d0ae5090673282411d8d150e105910286630cc484c8cfd08da3462198cc8d192a117c64940ad9fa22134056823b1e8a0cc475f45418a7e019429e90d3213e150487886690e8e1dfa2a0c53f0a7a427c2dc90d30d8514fe0328493808e023212fc14d04be124a29ec15d129514ee730933c8a5f293c50882fd1415041603788e102be40ec83b818300ce3fb40824519a1f239f228bc807175505260a4939c8a2b1cdc30e44f589ea3e02254cb1f16aa12a425a8b4e81a3012c0684507880e39220e5c83d0c0906960d281ca81a7011406944fb9fca05f414286b90b3205e42d0929b02160e0c30b85ad04ba223449787a1054e0b4a267c73d0cd912ee05091c28973466c14344b78c4e2f42245c9070211116622c82c90c9e0d745fb82a5002e007c046894688b30b241ae9234889f193c164866e889721cc78b44098b3220342f242379cc208da0ccc3670331098613a82608333193c204866708960a940cc8bf703b213ec0ee444b833a45bc20486670ae243845d790ce888f37247c8848b1c8d11167da91ee88130f5c749953687ff23843e443df84d60a0c30f416f82da05ac0b7813c87bb04646e043c582322bda000c0010e550ed60008fc8822b000408a43a7800248220fbc00103ed0e960008770872b000438b435f800221e20f4c0010f39049e3808c5081df39742378d8680db01b411c40bba8ea05740228c02810301bc4b8407f80fe2cfc4e18511165501fe4e289bd166101ae48d8be6803705b44a140058b3219242c5400180d63164000904f010100060028c4103d201ac00d80bb18b22f3c6318c0d00fe30cc000812718aa03bc2318bb7171a0adc5de412780d6316403f8c33137e26cc5db811108de494a000cc6303d201ac62c807f18660f345e785910176303403a8d230036049c62a8487137e26cc22b8bb70222147c00090fb26aa03e41fc81ad2531049e0778bb7024e0ab43d892571789046e15d811908ca489205dc11b03d201ac62c8bcf18c609341e6835f176e03bc62a848708ae2fe415a90fb24d60fe42378c5d08aa312c05d8c6686bf01ac0bd8c5883d307a45c440d394c6034a077c467297e228a035cbcf03d22e24035811b08da0f2c07741e98102287c00d411b80fe30ca035cbb700d62f62040c005188101ae0408bb70236006c47081230096001404e802d00d6310208dc01b00de046c0fc809f0a8d046e326883b212d02ee407881f07b902065db80810036012c250800501760f2c6318c41171216bc03394ef108a23842cc921f029e14ba05dcbcf008602ec62a40ef8a8214f49858f108177150429e845f096e14fc2a0884f10a620dc40084450ace0e4a040cbcf008602041e4858f0036150429e806f02ee2e6c1fc83911002214c25b84bb08be1a64608408197120f242c785410a7a00dc040930b0725020622f8c54800b0014040807f003630cc62c8c670b260ef405d8c4b082a))) (q (q (ReplayFast.packedGroup 6 0xa648f88a88825729b45be8359151103e6536836314da03e4a7b8ad481f329b455f90e31caa27dc14e8069175e1ca456d819f02562a2456788c9158e478454c839f174d02ee56e854d0a724b5410584eb0e660eac436887b01762b6c91787d5068e2a243688cea8177006c10580f9040229b418b836303b202ec53d8d0704070bfc4fb42018962006c6b982f114f62a2418880bb16ed05be1a7816e83bf1f4453041dd8fb62aaa0e9d05b031b1d34056c0ad23a103de34086c681d303a40c680e9296e03dc142905b0e9a3fb42c4863b0c2a074c90c878883a70a147f68fbd220e2c4a07bc74d0abe416c07b835d06b2073e36081c9898619b20e0d20d101e068207bd05b0e06254c07482850e9a03dc28d80d5038218dc0298d34838303a43a687ee81ef254c82d8285038203dc0e78c2501d21d3429b863b296e1854a8f81c5a43210720e0c0e9031b13ec36040f781d2152414082850d8252dc07b8c0481d3254c82d87c1098603a40e09145147a06341c18c9e831b416c0c6835918f20bba0e0c0e9050207140eb81c103190716100923f193d0706140905b03ae0b444a390ad1b8903a682d80e903820b444a341c1a0b61f0426180e906b20d944fc84bf09420d1c14280bf12b627bc4fd89e71f52081c288872f147a16dc10140e9a0b61f042618281031a075c07489470dd602fc4f189ef0272367a074c2850666485ca5b80e8831b416c140874d0ae6251c0ae8fe72876117411b414b829627ba0a6c01b03b9052e0a5814d0a0214ac4fa414d9f3213ca0a5c3f90296263c4c885131481052e0a5814d0a1e28ec0a684fd0a1e52ac51c414d829646244ca414b87f23faa06bc0d7017e27d410484eb00de256c0a6852113d616dc4f7814b031a04040f680dd27a2278439c828113ed06363be87810f2a21c40e08f27068e48bc4fc414d80de256c06b84c7017e27d410488df11c613ac4fd873322a621ac4368871207e20ac3ca887b0f0205344f1834f21ea06f40b789eb13de3cc409c905f0e221b3414d937103da063405a8103032227840e2910f13d907162138c6d295a01643ab41919142467c137416f8e6624748e3414d93de02fc4fa89fb22a601bc4ad814d06b244c44f3414d862e36e491789f913ee12c4384808681af249c27589f5017e27cc0c8853313de035c4fb90ef029a0d1c43788a9245e27e4258908f05f20c444f2867b1f71053639c814b1219035e05f853313de27cc4fa84eb029a02fc4f7814b0322082487889e3050205bc8e590d10f2627e442a88eb01ae27c20b7d0f1068e0c6491786df227246447fb90cf0ec505360a5819104121c1c38786d7075624344f3886f068e22a489c90f1245e1bac4fc84b10d3d052e09c90f113c5051e2cc85e50b5e07cc9e786b3081207f40a385f90dd2134c154902d09c63c5474a8f6d1f0a0a5476e8bf70f3e372408c84671ea21b8c4cb8446828f1bec299410785520ab4338864f1db902960118a13270d01ae037816d2269006e0a3814b02de006c035872901e20d6c0e2406b829a01ac336814d028e05bc00d81070296029410280f104be071c03788e116ce254c14388eb13922f9c0eb9217193d071e8dc9084820f05bc0a3814b014a0814078801b038903ae1189084814b01ac0a681c709d101aea9b801b8622101400d819d0895006e1b88375080a296418e817702f605bc0a6814b12a62384035844300362ffc0e4819b214248448b5919115ce15fc83b893b014a01c40838a93152a29fc54b8a9b11922a42052d0f3095501ae188814d00de0dc41ba840514b20c740bb817b02de051c0a5895311c207ec0788b671b8a18bc05281d31afe4284908916b00162b9c24f874300d5029631480a516ce03c40fd81ad03be13ac29689dd2322097487489590ace1f2472f8379193638cc07582c0880b0c74345425f838e07440ea814d1bb2097c82e402980524e1c15b802287db10141f646a588be1d62341c5951ff111c61258948848f00dc12342e983f20ba2130c683136908be390847083b717d4117403983b600e2052c0a504c119462ce86a4815f07fc05745db850a176a217c651085d208602b8e80817b101405e414f91c2053a25ec599097911c638d8470834305740d045f98bf2462a40fcb5f191d13d627a8c3e8de3012c378480f97aa0bb4197480d840e45da405c0532185118e4058ddd1b76118c6ea480b9eb611bc7cd457387d615ca404ca13188502de05b89748fa302dc4b14451972e01bca39928508a2135464080170fa1201e1ac905a840343a410083968fdf18ec8918863150913be5178a3309de142c61e80be895727ac5558aa7154612ac48d47cd83c2221a3a7c59d07a51d0e2958b348bef0f6c2efcf1508da367a0a1c2bb056e36a200cc0450976050c5dd80188bbb163c3a7445d8e4236f417982c72111112e7d5909481d34f8c71e40538d721aec2ef85dd11c22f4c22e922f0bee2534a3185df17a601a486985f7242617743a188e106c643c42b880532062107405f853913d63924074844a8bef011c046854902f205dc2ef85dd0e861a9c3e685810bee17d42a285ff0042428c3f790288f9b17743a188e10f9318dc00247a18f42010c01d8d568f4336c471445678ace48ec65180311a6d1e36a748434878724e41e1811f823e05422bdc56f0af61a0c30544538c9a) (ReplayFast.packedGroup 6 0x295c9658fc71619041e2cc80d907d21a6c4708107026e1aec09741378f1624cc254412f825e0aa408380d907d21a6c638806f0cc604dc470801b1fda2fba09bc53905ba3dbc7a98e49077a50ba097c10701b21a6c0378c710b7a100c35d80850d4e04bc0fe8da2825f166c1eb865b017e06f409c8137025e367c781909719ed04de7148d7d08be425c722412f847a0ab415b812f08b2049c5218e6a825f090c7d241078b320fa403785bd025e100c72386bb0d4e3c5409b8a2f1462257c5028ddb020e0adc30681271e7104be06c83e918e23d442cc869b028e372423784671f1a3e1426592410c9a1aec042812e828f0fa416782d100361e7478a8f39017e35ac09b81b91f1a051c2f441f181be183c32a41eb80362d620deca0515fa2bfc4bd8afb0f96459c57c91d115c503662f486b901b206f402391250bd2011400a801300de166435986a703e64f3c0e58e8d0f99072e11d913c81b306f402391250bd207f400b806f11c216f439d85990812198c1eb945f20c61bf436f86dd01b2072a0dec2f90379072e15289d308fd06f60de804703964d0c6cf41cb8bd24b2c63881eb26863c0c73c86b90b32072c78a945f11e62b920f5c5e9008e005463893431e06383c35986b90d4e177c11d88b703c30af477b41cb808e4d0c2cc9125279e09f20dec59903e504de09b8e470026011c022823d1b9235ac74a82bb18e644a475b826b20a23e4209bc08d00ca158a084c0cf188901763078739237901565dc8be102f251740de8767019e03c45f08bb903d638cc0bc945d00aa072c09b8f550b9204241e2805d1e9d04266ab81ad036a3d4c05d80e901ad017602a81cb01e24e9c09b8f550b8a3d0c0f5806f17c21d9c06787a117723f64a1087a90fc20c0c16a87a30f5e1d440b9810b1fda541c942847b13c643c4334909f1d160b5c02e92ed225a0eb41358497084a042413441378ece033c3d08be117723f640f594210f4a1d543d3888900de05e4a2e810b028a04dc0f085c909f23dbc7b5864d25d224b47b441e183d61d9c0788be117723f64037817928ba04dc0a280cf021607846b741eb8ece2ee45f0806f02f2517407893a71fb2042c067879904963d546b788b7236a119c0f0cf931f12193422892e9017a3df20e5c76717c203c49d389f914de29dc12590f11eaa4aec3d487e10cd2267c1834055819e03c49d387a11c661d9c5dc8be100de05e4a2e8fd902161a543a38085245e1f7c3cc8a770496290c4e78c611ade3b0c5f880551f1106f607893a705761d9a078cbb902fa2f82069c589245d033e0de806f17c22ee40698a63008a033c085843d105a272420c819d033e3d1414380f1097229220decbb917c205f42c48db8829324ac95d92051b7502262cc8089099605220d0c0dd0a29066e60591c28303006c0c04195803601bc33b416f834248320a6c01b02d6011c03789ff019d052635c8669164d04ae5b8824b0492320a081c1210036054207cc17b184d02ee07c8ac7157e040c05f895315aa128c05d836306b60d9c5368a8905e22b7205dc0f9158e2afc08180bf12a62b54251806f12e648bc56d8679273a21bc435884910aa02ec554812b0a462b3c0a4852d15b9052621d84a30a0607aa095d22f15b6254c56a801b157e03e456387dd029a2a240cf88c9159d02ee07c8ac7245e2b6c33c806f12e6254c56a820b00362afc1fc819515ba02ec46090a7029a078417c817f03364b3a081ca99020601bc4b98aa9035a035455f92e721ad040e0818add228a01bc4b98207157e03e45638ad50a0a128c2a8886f10da22a43ca90f114da4f24544913906ba423ca988b1505f21a7c56d410387f201bc4b9820701f22b1c0a48ad522a621bc43888490f0204ac56d816f03e2055c0818a7b00ea1314811412ba2a621c43c0886d10f61e54437884110921ccc07c8ac7157e128c288806f12e6081c034922f14f60d1c095913302723cc482f829b26e211e436681ed016a239c1e0810282df03e45638abf15aa10dc56784a30cf2120c5be843915121b941f28ab328de2a620a4ca9928c62b6c0a48347069e171c5364149957e03e456384a5029201bc4b986791c3a2b3c59b8ab3262e037c1d08847109621ec4188b990e2210a20a4cabf01f22b1c0ab8a7b00d22b6c3a69181068e38745168ace81f303e4a928ad4820b12fc89b40f9957e05bc05f81bd01f22b6c260810481f303e48788a6d0a0a01bc4b9820b1e4e21b43ca93c9151244e40a441bd81f219d4348868514f62b6c79384b110de22a48788a6d05fa1a7a0cac3d72a6e2b6c17c8311134e4bd20b7c0f900de25cc1eb953715b60c440a4c9f714f632dc54c40f995ba03e42818abe81f32afc56e80f902920be407c80bf0e6601bc4b9820b08f62a64257855710d61f940b78a6d025608049178a7b04062b6a0b7c7330416155c436887b0f2a21bc420834f1e6205bc09c8fb1037a065439286cb0d9a20fc22685930395052605f8add157e2a640a4831d062e2b6c9d78a6c82931ccc037897304162a6425785571e2a21ac26087e515b64ebc6838a6d040229ea082c085063a041207cc06f12e6082c07c82f9063a0c4456d8a7b1a0e2afa07cc01b00de25cc105815f030605fc55f84a1098201d48a58adb1532052443880b10f02040c06d8729151227dc1788cb701f229ea100cff30512)) (q (ReplayFast.packedGroup 6 0x1afc0af81a1062e00bc1b8874b06220c740378175097e4aa48a7825d01da45148848c031c4204bc2af86fb0a3a52dc818945307390686140831706220c74037862d219e176c9cc84cf296d057e18b831d0cda01bc18e8311062e06841b8815f166a06e40ff81750e59057e0af81b980de0c74188831703420a041b89191121e2ecc4e941a194de2ed44f1402f8e960c5c18e819b002e0c44316806f063a0c5c1b88281002608cc017817702fa1d2c12e891f27c60edc60481a117f64f0c1a58cda834329bc53289e314be09fc25985cf1d4504be38a89ea81ef04bc537402f863a0a041888013046600bc18b817b009e1d2c2b08cdb01ee066e31b8cf481ef382448d89e8805f0c74188831706e2005c07b806f005e051e31689d2805f01441408013046618a4537802f025d04fe13b863a825f278c52f827f0732173c662402f802608cc0178015294648fc13283f904fe0e646638cb51e16326207bc371062e0c7407b89d528ce415c33640f7863a1d2c14080f702be0c440098371062e01bc097891f144904be3a58281027e04bc06a413fa6764f1c81c412f802e00543a5866d0a4216ac12e862d123e541c7ef90cb0f8d03de18b831d00de03dc4a988c301a903de02580b105020c440098233002e0dc418b831d05f201bc2628b3520e644ac19b8ea517f629bc07b8a0712ba06844fe40f7966a246c5fd85bd14de2bac4b18a6b0762297a077c2810e960c4446d82e903020faa057c74701ed02263c8813f00824ab4077813b02220024233846d025e1eb43b7819b015e3b8c66980891fca3b9c9578e028113334c1c58e6d16863b9c04486b903ae4acc2d540af8ede1eb40208791255a04bc09f846d08ce04ec004811101de066c32695072602134c0dc89b3015e16840a392bb193902be3c8813f008204ec08892ad01de4a143d6846d0c9a1dbc097846703364c04a8384d3037204c405786bd0d6a233c7f9827b208902be32693012a0e134c0dc89b3250a12240f88137015e07f48ea866c83fb14940fe8667137107f637f839d0e0619bc1ef82d3061a1f120f8c2190ba106e666a8e050f624abc124823f1dd63c5473785990b621aec81a866f163217fa0cdcee919ae3b9432692852a0e26cc2448ed90782381c95783bb1dda39c42e885990d7242d436e893481df01043c8813b0222002409f8467025e1eb43b7813101de066c0dc81fd040626840f882130c9e4a14a8384890dba058c26f82198d72166449a90b484271ec46578e51010626cc6f942038c9e119c09885d1040207c426f89b3028d080616292a883fb06e40cd80ef00821e4409d8111001204fc233812f0f5a1dbc0fe859919861ec40a389b31ca107f60208791027604440cd81310f5a04fc097846701de06e41e981f1136600243b781fd0b42051a0fec5a109bd07c61c58d1b2126192c12487b08373066c32780410f2204ec08881b9250a541c24484d303e202242e88599126907c63b787ad0f2204bc09f8467008204ec004811101de066c0dc81f103fa0b8c4d98d23028d07f63b787ad0f2204bc09f8467008204ec004811101de066c0dc81f113664a143fa838b03fa4d940a382c525664aa465c93230dda0c7c1a941f1aa0e134c4d9838b0c5a125c0f881fd193e051a0f8c2730f8a08d44678770828f0e2c3d89387028d06e60cd80ef00821e4409d8111001204fc233812f0f5a1dbc3f1876103e218b40dc92bb1f5e32ac7088e371716394c0448281210106e61c581fd193e1ec40dc814683e30e2c16a81f103fa4aec6558ded24ca394a0fec0890b320f4c0eb41f185aa193c17682e303fa32ac70881f101060c241e686951ca608042d541f1849e07c472941fd8f6207f4671903303e234720fed2af04923c840f8c0890ba21bec3eb419b81de01043c8813b022204fc233846d0f5a04c41c5819b0662393c3d88249047e3c544d08e9c833703bc020879102760444006813f025e1eb4a8384c708da04c40cd930103e23904656838b1cb2164c1fe94ad1f8a1fec9b4887e83e31ec409e82c50cb2246c2cc821283370e2c68f8c370f62092411f8f151d42058e162865881df01043c8813b02220024006813f08da1eb43bc8131071607c40778163257630da0b1d30102c60e2c95d8d3d18ae45620b1c43d250a058c02293012a0e131c10c819b1c8237bc72b85a503fa46cc03394cb005a125c605936483fb11ec2488e391a56396417083fd0e19058e086804502c5066e0868045250a193c3d8819b02c7166434d816320220b1428b91b3224a12ec2178c228337043448089ad1826066a077c7ad25760fa41c58e3300821e4409d811103e226cc09f928508f60024097813103fa38ec72d80ef0b460efc17087510ff6141ca7841fd8f22010409d811103e226cc1f4950702620e2c98084d50a924d440fe4201859241920fecd390ece107405f8aed059207620f8c791027e119c3d692bb1c8906f608684ba837332ac1e68e52828f01040418cb1195e32ac2c79301250a26cc23d8ca50b460b843a887fb167a53c209bc137199e336209bc3c1079a3b6a097c46f027d036606c8107a8c617a206ccb5318e2036481888b9020e01bca778d290bd23fb48729480820f03640378c71206234a47f6918507e503662f4810701b21a6c03780750b7a2d1c5148b49130a07c45a091d12252) (ReplayFast.packedGroup 6 0x33ec714824d200a1eac3b6801f0be21e8c7e18259000e0b9c7a8825504d6003c3d3888905f2165461883711e5a0af435e89f90e0201542e280e7239e313c3018e8b04da139a092cdb3024a008400f8e29007e16541b88f2d057a08943d18fc31abe355c2f8825504b2003c00390710f5e1d4417c8f55025210f4745826d0b4a022c6278a1f0cfa3d54714803f18623d0c101805510b64054347873522c220bc41887d9072a190c8d64129887a3a9a092ce291b6600fc00f85f10b2a3c0c15d82250f463f0c6af82591aae003404780211eaa092c350401f8346007c6ab831f1c5216540108bf70c9e3d546d9803f025a3c0c1629261054a0a847458ea7024a04a416a822117ea1e8c3d79265021633ea096ce2903460c7c5fb8db300423d54327801f1aae165415d893f04961ea43d387e1111204b40dc81ad069a2f2c1fc830305aa0a9c09281290d8506e6714859503460c7c5fb8db300423d5449f87a90fc2092c15d81b91e9e48f416a8302837336cc71482bb078904b618f8bf71b6600847aa8e29127e1ea43f0824b0576193c796899d0592116400b8125025a29c41508369204a0e3c7a786d105aa06b44b18635274a0c146aa8a6a8347007c6ab8e290b2a3b441908f2d034636cc01f82b5044a1eac3c780211eaa0dc4781824b255a2b840d681b90496165411287a711121ea43f085f11a862f2c398862b0a22094c1d341b987f222ca0d1c01f1aae0c847968e29034600d42a38cfa8347007c6ab83211e5a38a418f859506e23c0c15683711e060744714802105a23d5403783690a8e092c318903b03721f7c0d18f50803f0c7c2f88e29016200ec04880211eaa007c781824b273e1e8c3d487a71f861f84444825704d6091412182d117ee3b44156824f0d2a292c45c86d50cd9093e7aa8e2904960c1410182d505ae495474542439c520c7c0108f55003e3c0c125939f0f561ddc1228db3057602441218703049e17c43d18fc304ae09ac3d487e106d20b24768825f05aa0b5c1468e8b24aa0df47a1425f9b663c0c71482bb00423d54125830284a71a5c16c8304849f0d8c4f142459c5200847aa801f1e06092c9cf87a90fe602c418f8f2d06420adc3af8ed117ee36cc4d78db906ae180405d401f81620c7c1b88f2d06423b441628bf7264636cc00b801f0f0e1b3a121ce29007602c47a988b91fdd08de0bd8e08846b2fdc76842039e863d5402a84c883eb44348dd90ee83e7298c8e1416b878e2ae2095c12b153d041e878819481a701bc08540a399e232443678c7e810b3414051945680a748541698f5c804301bc11981fd00a600840c3894d10310086029802101a6041a010c5e900a6012c90a806f11c208cc2cc86390c6e0084a5185e70d5a0e0c0fa85af1736042c7f684bd144612dc20c402180361124083935102d60184010820480a7238411981fd0b3202142d785e70d66014c0c3907f242a07cc31b81d70ae23d920f9c59928be0212029c5af00a61792042c23303fa16641018187010a202c0f9408583fa08cc1018187242602147458e951d2239e46f58d89077a11b415d917e8407041c90a8085046607f42cc8047011a019447b888d1d163a547488e791bd63eac1de942f055a39aa083c2330405021611981fd0b3208d40c392150d5a07f4119823520fe16643c681fd046608d40c3822725960214359921503ae041c1c2942d0b7a287405d8a0d1442102450c860f06da19fc39c86c9076908d6037823303fa16649098bd31fda08dc11a80530892447406c423583fa08cc2cc8bd3046e01bc7f6921311c2528c2f489330ac208d211bc06f28da1c7c21a42358b32179c2d687d703fa18a4a518233223a0fcc81884a91e2a35ac7238f791f2208f45ee42338d7600bc2f08317231508c676e8eb71f0a3e4479c82971c8d08662be8d9e83fb07f41f486b90b3217a401786ac8427226c381905a840704f430981fda29e1dcc00b85a0837314ac8a280d481df238436c8448804f518c55f8069004e1f541eb8b6312da2af4548820b050e27bc5bc833f1559009e05f828703722b0c18e8027098201a4a31953121e248bc55f833f040603bc0fe8abf152217344978f1881df2c2c5888b0f01de2602101ca3b12c228dc50d9471146907f617d897d16062c0457780ef840e1ce45bc4027835a48bc18e8747027a15040f88027154203544e680d9048a03ba0f8c703245d009e09e86fd0cb619840f88261004e470a0f8c13d0cc20e6c21141b9a8c627bc55e8abf0a1648bc1a3915310da21c443d889103e206e483c41f18b9a2a420dcc7070e2218ca0d0cf551d1649ec67d406b803601aa0cdce3f049a3df20bacd111f1d057e0db8988823f019c27b40f9a39e0152002c0050d66442207bcd7d1b7e37343358c9081df052c6b6406d84f22ebc036400b801610b2017c0ed003601bc0b6913502f605dc18b83710e960c4418e802f01de066c7d59215017e0a0431480f70cda432c07c89e91f3e29fa07cc0bf01f213d4679831906920ac472f8c9b12362a2c6ff85f1096622fa077c0ed02f60a0418b8311063a08d40778cee805f03b400d816d062e00bc140837106221c5c5ad85810bf60b0c08f834081db0a0418b8311063a0be403780ed14de278c52f896314a209fc52d83990b9e094c33d87b70f7240fc45688a10e161a72076c15f0e96)))) (q (q (q (ReplayFast.packedGroup 6 0x25c6b088c5243231fa04bc4c324860e2c03b81e7001e164426081a70d2a486409380970179049e20892e6817b3dcc4628d16812f079c07b82bb012e02f49c08f68824b35bc7cb8f191b9a3df472582bb017903ce90c818681db4e2475d40e7821618f2072c4111efd038e7b991cf1d3503862e485cd13f102e62c68fd509010266167866c812f126c06080bd11a23df204ac9cf1bed022e2c68e4c801f003c03bd2150001012e050804a801f000490c800e805b16743cf400f805a003c000808b004237e41398df71c9632a47268d7d120609ac04a92e71a7646ac7e188850f861ddc04882110b1a2f341fc8ff9017248c42e180fd00ee03ec0d781b51786104471f837f01320d143ad86d30226046437a84cc812b37dc7268e4b0b1a451c20b84131c9238fc43a8fc3110a3f5c1b88b068117003c000802100de240c0478df904e6016c03e859504f609ac04a859d011608945f687a303623f0c43a8d0a812b240c047807d1bf209cc02d826b049a025415e83711e7902562ca822520a21e8c8d88fc3036221d40cd408f992209346e6408b85520af415a8cf119a20b8c2278fa70d6d01f688a8f9680b73aec1268cc8809744ec07283750739003e00c800f005b0084691401f85c60dd45ba4019a4320002007c0ed0c5d003639e94d880071d2c09f40019c52000475780211eaa0034001824d04963a9c67d8f0304e6273c9068177062a0c3c1718ec91411000e7ab8e29001e355c3d0939f0f463f14025800300023abc7a2832b1da200b400c40039eae38a40078d57273e1eac3bb87a30f5e003405d80211c663d540008eaf1e5a000c6d989af07da3d249c48b911e8a09ac745831f045a1fc400386010df1000e7ab8e29001e355c9cf87a31f8a1e8400f8f0300063b44016804b9e92107481885ef0386024c1f683e315a6402c7a9402d9eae38a40078d57273e1e8c3d780211eaa00047579389172209ac74585a50455000e00182cb13c5007e16789e300073d5c714800f1aae4e7c3d187af00423d540018f2d056e0af41588f031b663b4432782c323420b54745926502ee33ea001ce29000636cc15d801986e23c0a001ce2906e23c0c15680030469003e0008eaf1c52003c154801f1e5a099c76882b5055a006200fce29056e0af400ccf0300d636ca007c0011d5e44ec0108f551c52006467d92af0f461ebc00785fd005a012c381801e8097000475780a1003238a40108f5519f64abc3d187af001e17f4016841920ce36cc0d28f530bf644ec550801f08ca11ac0938f4f1ea21224229402d9c523d5c796801919f600d47a4802d24a23d4a016cf571e9217bc01683f900960064010807d1c12297c331913700b501f60008eaf2276006471480211eaa33ec95787a30f5e003c2fd86ff073a3d5c7a485ef005a0fe43ba8db3003233ec03e806f1c5200847aa92af0f561e3c01a80d5035a0664458407d891201bc94f928480b7336c7a8404b9eae0034515402d9c523d5c00c80211eaa33ec95787a30f5e003c3d3888900023abc89d8e330c121bb400fc5fb254642cc467813c801f00840008eaf26761554007401980023abc05080211eaa085c714810d008a12ec9678019035a36cc00f8f2d009610640e68549005a04446e0404b9c523d5c0108e3300023abc20a8f451ea60c7c37787f0803f0004757810d003236cc25d81ad01424b3c02280211c66085c714852918d200b47a9841902224e2402d827508ca1b6c7a7400f84d60682006c01f1c5200847aa800f19f6093431480011d5e4e243a5800d227618ea00fce2900423d540078cfb049a00d471980011d5e09ac13986231d15003e14086290042000475793890e9618ec89d8fe31d4e00367ab8f490bde38a46ab90310de5000e0008eaf1c520adc1568f2d06563b42000cf571c5217c400f8001001a33ec0078f2d0096043403e8f03056e00847aa824b125608743d18fc304b241c4001808f1e921b9c7a986ef15a60d541fc81ad281101f60068cfb02ee0002025c00f1e5a000400f8e290b2a355c3d08d5f10b23f0c76887a3044243b415b8f0300424684753400f801a33ec000801f1c5216540078d570f42357c7e187a3044205dc781824b012d003e0068cfb0a8e0002006c001003e17c47148595006a03846ab80e71e06092411087a30f563f0c3b68259000e023c0068f2d25224d4a006ce29003e00d42ca80e71e06092411087a31f8641c403e85f104aa184412c8095011e003c00387a90fe61f3c3d78751000203846ab804b18620adc1a8800d1da20484079808b0ad6083c74580e304e21c1481f88931e85022e7818e29006a165412482210f461ebc025820d0ada025c04585a31d161c147a140f385aa3eaa006c2b704b20254006800704aa4aac148829305b2190c1af827081cf0004070806b1aad0386714801f1abe3f0c3d19005012d01f6714807d049a025e0108f5480fb38a401a8001003e17c42ca8221090224c43d183f91f86357c12c8d57011e01f414280ba80fb3dc40798f2d0dde3d4a000c01f0be238a42ca8db3007e049467d80e71e060aec12482250f461eac3d487a71f861e3c3b687e11112357c12c825520e2001c00680e1012e49c403e89870276081c00081010ef61df43c1903f1052227409486050c0614342074129a8ee269416d830881cf36cc0108f55024a) (ReplayFast.packedGroup 6 0x2e472591d71f2d02e605c8e4d0b66167c2d291271bd502e62c892930f4e1e9444487551ff200b6946864701c50026a148391100a1ffc3d6888900123fe47cb8e4d1e36092c62440099bee3aec8608eaa800f102c01e85f1046e239a002c13b000a00b469d8007001223943d287551aa618a42de84f928ce358405c8d4f056e030405e83c92a2e35ac467863b02f21d246968145139635a205ec009000a18a469d800711ca1e943aa84f91ac2165c32380bc818302e400280090c5234ec00388e50f4a1d5427c8d61071645740eb40b9800a16f400486291a76001c47287a50eaa13e46b08597071602e463f938f090a02f68ae8d448173002400286291a76001c47287a50eaa13e46b085bd02fa05dc6b580bd1a5900260168d531a76001c0948121004235ac63f8d6f04960f246a78177001100b60028d3b005a31fc05c80211ade519c253824b1486353c35b841b256902e609d8d3b000e23943d28755005a31fc0028d710c52165c1c587a10b7a13e47ef8d6100ce030432385d9240e175405c8d450d2a22e42cf86ed0cda08e49dc932a818300143148d3b000e23943d2875509f235842de9467005a31fc1e495171ad6233c20d817d0b5234b46a782bb028a35a43349248805b048403a800501ee35ac140802c800b0014317402d800e0e2c0fe938f1ade31fc69d85970cd612146b091cf1a890016003838b0f4234ec0168d6b000a35841de80c11a5a11b478888050ede046c63f81212019046e0038d3b018234b40168d6b000a35841de846d16da352c3278f11100a1eb42cb838b0f42046c6a78233058a088425380d3258d046e0608d2d005a35ac00380051ac20ef469d950b049604ea060c0050236008406041219a7601d412491b10466353a08dc02d000a3584135853f1ad634ec6a2811b047e2efc0bb8c7e8237001c1de87b308f611f48bc8d68800b00b408d813d0236353c0168d6b1a76001c03380051ade11c42498d2c800b09ac14185af25f603647e8862507ce001208dc02d1ad60c7408d81771a5a17a405ec00708da34ec6b783c907b62db405e8d4a82370c740168d6b000e31fc1e58d3b0b2e12146a285bb01ee178c8d840f7800e0f2c69d838b07b6481c2a5846d206e22e46b492bd1a5900b608d869501ee049c09086c50059048608d80f71a9e1a540938c7f1a76001c1c581fd271e04b415482b7055a354c6a58121057634b2090c4590d521ad47d581211eba03ac1978625076d04b669d8249000e165c1c587a108b6088c6a287a9131a3eba093cd3b000e019c0bc808d1a5a05f400b8d4f057604a44d981451ad103de08d869503fa358469d8007071635bc02a80f70b46001c69d838b0f42435208dc5e90e1235ba060cd6f1ac234ec3358c7e805b34ec8d886bd13f10026696846d15d1001e0108d3b00ee34b46b7802d0012001a016cd3b00ee34b415a82bd1a9600b46a940079ae2355c03b8d2d22be03046b5800f0ff204fc3d187ab08c211ac7e2876d2432453c9738d691ada31fc00b83f908220f3c49b95071ac6001c27f402d805a355a060c0771aae34b42ce81fd243235bc63f8d3b0b22046c6b080c100b249c46a783d31a960ad408b812c823734ec6ab8d2d243231fc0fe8d6f0b3a453c9738017136635a408c811b1a9e0f4c6a582b5025a04fc02b84651a8a35b42088ce8823734b46ab914f002e26cc6b4811925ce0fe46b881fd1ade34ec2c8921918fe003c15d893f023604b43d18d6d000e015c7e281271a8a358ca5285ef2a3504b60078d5722be1fe43d388890f561db403a813f025a353c041859d07a6352c6b885910b7a457c060914f072e005c1fc89b31ad211943228d6d0822358c7fe85c10f3504b66ab813f0b3a003c8af87f90f4e22243d487e10b2216f403a92710182453c1cb801707f226cc6b484651ada10446b18d711ffa172418540099aae457c2ce800f0012046408b812d1ad2352c0a58c7f02aa35ac0fe848707a635bc060941f1a9d055663f813b0ff2404c173414ba432355a09fc00f244a164409dc0211add04b60888119250a35a2094c1fd1ade03de8d8824b02fa353a05ecd6f094e092c8218d4e812f0e2c007407f8da22e62029c441164901360a584ee802b0abc1558d9f057a0acc6fd4013863a02f404b914f0026005400b804f009a01240bf8c29024a061c89f90ad0252130404b806f0d521ad494288cf00fe10d488d83b9193e147c02986630dfa057a029c1cb00a501fe0c388cf25ce1304856809729060e2c34a81a7001e147c0968fdd229a055407b807f08ca04645f5849a825b2f4420f41298982025ca41871d0e4613dc973928509ca04a460b841e8253238434a892302820552092d14f009e01240fe8186817b485405e40f380de272205ec0bd0982115c04b948303fa1d3c8a7859d0c9e07bc90c879f02fe51d400b8c290e6e0a9c154866323f2050426f8dcb1f2639247c381b707b902f60378d410b3a193c079831b0c5a433c91a8dd3004a122c85c86b6812f0c7404b921501e5025e0fe84c1012e486490a913f25ce453c2088aba812f130c921838b00ee025c0938124812f490c1c5807703ce003c26081a70d2a025c7268e350b1a231490c8ca8812f164426081a724860e2c34a800f00ee079c04b8f0d243223146704097a4860e2c03b81e7001e164426081a70d2a)) (q (ReplayFast.packedGroup 6 0xf6000828507f2101c0d294d31b9500de0f780010c52003400c88e50f4e222449680030b7a0a1401b83f9142a038c6e140378002006447287a7111200342de808b050a18a490380350d064e5420a88d4806b3ff43418eb48013006c57a91c2800716f400480a10005002600c800d011618a400280070002003c94987a70f4a22243aa80090baa15a4983860480134e2400c800700ee18a4045800d000a003c94987a7111226c43d58777000200ec0048dc31a1600dc3498f6925ce0fe401a8f37057a06cc05e403791f23de201ac4db050a18a497383f90de617b45c0803e803316f41428019050200246548035006e126c1e78e47007a136c49e803f9fe2306201ec00d007e38fc2f78019000a024c1bf8009195200dc01e800125ce0fe401a80771afa0d1c0188281011618a46fb8ffd11e21f9c108888500f203f40d784e11f863f1415f8a5720e20f8c1f08113022e49643f59020807f0064004803d000232a497383f900ee35f4002803105020034045862908224e245e182c11bed00de01b803d806a00640048ca9000a003431487e9079a091c46980951bd500d600c80050b7a00246548031001a022c3148e1b006a35f40d9803d0fd20f34a78824711ce20146f58569185a348c1c380890096391201ece1b0032001401a8d7d03660024654803105020034045862900024b9c1fc82c10fce00f46fb4037801e00640028009195200c4140808b0c5200dc440876d007e289c6f5403f801e00c48e7900d1c6900d600c8005006a1fa403b4035806a01da01bd28d0c8e38d48e78dea806b16f400c8005001232a4018800d011618a41e6887f11ce1ffc2b48889185a14d43038d230d2a1bb404c4019807e35f40358db9003200fc6be82850aed00662de8035007e35f403586291952348c03b838b003200dc60e805b03ad00fe01a800d0c5200fc9218001008201141fc84151c7e17bc4734045850a16f401f8045135a02e402694d900f902e62de8ca9007e490c0008041006a022c3148deb1bf2289a03ec0d5039a1dc4036905c8097058c4e94045807e01149218000808b01f47078035011618a4020804507f253c43fe8755087a012a022c38b008a00d400682850c52235496f83f51bea239a03ec5bd1a4602e4000807d07f20fd4071c74b19bd02e6921803e80fb32a431480350262240c0458a271bd6307402dd15d1c69012e2de804a809b185c30d8262807f00d472481ef000211bc020808b07261ffc444800d0a0e18a401f861b278e3fe46fb404b9bd629dc323403f8b7a3d3201ac5bd006a07bc9c24035943e02c42de81092432126a00cc38b001a0a141fa86e70a0d0036726800d0032012a019c01b0c6100360198001001a486468b400d806a3c6c019800f0b2201dc05c87ab0eee373c15d800d000216f403a934f01da001497383f9007e02f40da8f9508223dfc5f2807901c6046408b805a806b0034019800f000216442de862905f205f468b8035009a4d3c03b92e71b9e01f40028281239e312474d87a30f561e942d280570f5e1ddc3aa91c10ba62e9407e80fb022a038c15a874f1dc1038e1fc80bd036a3e5476580e480fb0134006817d01da345a026c00d02fa012e68b80350066003c2c8862918921e943aa864701e23a6a006c033001e16443148f91001a001414080090076345c1e78c490d26038c3d2400d9f22006468b83cf0066003c00085bd1fbe18a403e8f1b009a27e42ec8745001a21f402583710b3a3e847708fc31d7a3cfc99b8f7e809b16f47ef800f1f220004a3388e10d2a167492194b9009a106c48c85450ca23434522404d8002490c7ca94b90b3a003c14288e1248201340c98141238a060200cc033003101f62de82f90d324bcc4fc4033806603dc17c8007071601f450f81d680fb00cc8ae80f680673c6c03e803301f101f600380430b2216f43148f91079201f474d8ced0c8e2204401839308da046a03ec007087a16f47c883c900fa27a208dc06b1b9d00ce78d8e4d0116046c8ae803282370f340be8d1680673a6c0038629182a0fe44d6806b1a2e00cc6e740f99c9a3dcc07b8f1b0c5205f43da8d1681ef3dcc1c58e4d000e02c42de8109011618a4125928d11061eb447240f19c9a18a48ae86931ee503b61e681ef000100ce03a85bd00fa00cc3148a2680b73e2c7348ee0800f001400482810716001c010805b1a4637e403e808f239e102c078942f057a046a02dc021071600241408629000a016c20586f309e217bc2f88e2d27124e5202dc02100120a047cb8d17079a016c8e788211d35001e010838b00120a040038d2303ae03e48ae805b81ee0012003c38b00120a0400282370b2e0e2c31480ed01ee37e403e91a11696001c402805b0f5a273c50084011dae3b7c3498cd082370dc450040f78b2e18a494984f10f4a3e5c3b58f7281db165c1cf91cf1bf24a4c27887a51f2e038ea8180e28013008400440c18c52373c7fc8d8c817b4ae457b4009805e0022045c591011502e6726843f1b9d002600c800907160154a8b8f4c805b17bc2f880ed1ef900261408629000a002405c838b28521fa420588a528ae092c47287a50eaa00b205cc00911da0002004c009050a3fb4001403da71238fa004c2810c520014004803b007a392c6fb800f01710026004800f017a37dc75e8ebb0b22312493386f2817b) (ReplayFast.packedGroup 6 0x6cc7418e1b1e7a00fc087411789621cd437f87030dda13ac2f685f50cea47642e48f2f107e00040d98fbd1c363ccc0af8cf080a70aa4376885725ce045400085ed0816444c88b4035a39a53cc8748131055226a405d800506f600043d080f9025200ac0b48735096221bc4358231108207f423a8e33022e102c0298a81010e0dac31585c90b7e00d4a1790911bed064e87880ef23221c0c26c902b00de064c298406f8426149c28e86fb0dfe06b4333865f00de0fc40d3830d0c3d000e0018a988027000c00941c38006077205dc00301750436001810c8377000c50b40f1800603c20dcc003145506de001828a836b000c10a41b180061c22055c00316d5029e00189d680df000c96e80a70156081429d806f0c5d06b600186ff0a3a149c07786fb232213641f78e7b040a14ec58441a7800618ba0b4c003017e02ec48b802a82cb0f3c2d280571212175a079ca3f216d03a62ef808c81b333c41268f3c808b0b44022408d8002013690c8ce08017273c4664007a5ce001c4a3808d000618bc06c80070a7a12845a98069009a283c0d3952b0c4a3f441d7800b03b61d041b992d50f99013631791d100aa03cc54d953716d610cc7cb804d13d10366001800701b1023600380e9011a036606c8946811b416c0b2836301e6416c0b1808d26ca1d340568a0e82cb02349b280e90e9a05940fd81ff230e0bd4390901b0bd2254c079416595e202364a98021011a446c079c8b3000a03dc4e8800f01cb0e2c02a408d972e001e046803d011a05a407286910036001c00185e9035902360c78069098a408c0638047165a023407988e9124a059432982f6830b446c0ae9085217e161c0c2871b045e194c17b8376834f446c507884d04ea3f4457888d91e89030e39785cb01861c4c38894990d39030e3978633112e2254454887b0185063e0c7819982f61b02020c2ad0081063e0d386c10332063c4a981ad800a348c07b41a78d82130c025418f82f21b020c5c0dd031e062c0c840838be2024401880830ea61d943b48fc30ada0b7c14781e282e322cc00240ef804203ba0b3c37113a503be07781a701de05c40b383a282e305c40fe81b1083606b20d8c6610cb60ffc0d6c32d02e3000c0108171034f1aac1d141718cc20e6c0f886610cb6198c305909d0af6069c0138687213e45ac22c8171036206b4023862113c506c611487d308d2516a0d6c1071001069e0699284834b0f7c1ff862e81df196c33083ff01de106a013c003004d068e4a9941a834305740e3407f869a01fa0cdc01b103500f618e803c81a3006c068419980361bc20c9c01b03b106061b3874114b105ae154821e8137011c1e1400b8016026a0b1c0e90c5d057e126816a82ab227447d414b8412081c0404145888a160a0a0d22f098904fe88d935b091a0ce47f9413b86e609ec4074137a85e445a096cdb523dd04a605b8aaa824f06ec0f685528187030c6bb412386de03741d24121a1ba02e208ed0650e06518c29c411b8236047470a82b91c3d047615e82bb1df5046e6c181431b3d04662468e08822f3b847c58e4d1d7a513c79f406f87be09f201bc06f006d039e03780e6815f2384057402780de009a08ac8e10ac902de03780b6822701bc0ef410d80de12e2068c06f01a1042e037819882132384192402b80de00aa07ec06f105903ee0378a4681f301bc4e640f780de16da078c06f106903b6037838881cb01bc78240e380de4e6a06ac06f235d033e0379134818323848e240bd80de2ea205cc06f2635028647086ae813323842f5409580de25e2049c06f12fd023e037896c811701bc4bb408980de258a03ec06f12e901e6037896480ef01bc4b3405b80de25a2029c06f12d5013654c806f00ea29542e580531305012e00185e8808b048c0f54041826e3b5476783c7199900fe2c8858d1c4500f62608685093900ee327806f06224fe40858dd2806f256c4f6854313e900d631f864103d100be3078944805b04340f94019a6460052004c46d0bb9001e0bc849c8007008414080031f2e00bc78c8009000e006401680031c963e5c314928f12621bcc15b82bb1a2a001479e85471b9900660018f970e4e000c7cb8285081a101c6b781b10001001e0018f931c96001c2a68f190012035c6dc895503aa278c15d8dcc801b162409e4009806e348a003c0210e96000c31d802f1e3203a44fa8a771486348a001c2810032002400380770012000c00c8007260e0002001c01900120014003800f0116000c94987a711121eac3bb800100760034314811d01823fe430380350d2a1bb497384111d7206d47ed80bc801316f401e8009005e348a004c03d001207bc0008003003200342de808b050a18a447287ab0f4e1e9440188890eaa24b427c803f07f24a7c20380411e2211b423380451ed23de44d98f76808b07bc00080190b7a00f4314800d000600fc1fc80e280830fe406a81ad253e00042de8e2d019e42ac1e68e09071a3a244d98cf103ee343a01fc8e50f4e22249038683272900f62de80b100ea07bc01b80010c52006447287a50eaa13e4142895b13c21d2c07f901f0ef6543c4f640378e9618ec521802f1509002600c85bd006e1d2c31d8009011e290c8804009801201ac6914009850a002201bc1ef0002000c00c800d0b7a0a1431488e50f4e222401b803d240e1a0c9ca80091b19))) (q (q (ReplayFast.packedGroup 6 0x1424128905101fd00660d380bb004a12d400c82f906020bfc01880fd010e01e207ec363018e51a438e871b096a2e7484290d901d609cc13c843d0aba24a40cf84eb028205848aa854e8033006c05a81a701760094064820b00ee03f4069801902030c5c78c4019817603241058077006239fc03c8311034231bc09d801881fb02ec4a38ce100f20c5c73f803081e7006c05a80bb00ea251c079807b00ee020403c8e7f00620c5c0d140f3803602ec49389f50416032417c81a281cb336c0d380bb01e627e456b807d0e7203945bc839f23a22ad2079cad7041601f2078c33b1b4103b61d4885b0b4e1462072c07b23b5038ea4a83d081bf205c07293a281bb49f404a4055a5fa015206ad0511d61033e1ba81e4819b00c40068b571c41009634a8024818b1aa4a8e8809274d02e614f8e20816b00345bb40b1900e00c2057c3f901c605c2056c03f0391029e13c90ce814b024410240998ade15e42d885b50b7202bc2c5409585a600540184093827a01943bf409184f2069a044c06b003618c40a6813c801b0034019803681070c5c0184037834e02440068093033a1f7404180370c4a03d48e88fd1298e308c1178ecd091e050201bc0910112024c3ee8083001a03f40ce809f12a6128401b8df91a4609e45ae4037817606e401b4083801a03f404f84a10162033406280830282026439480db04f237e405d8927028a27d2049c095012600340168091013e37e469183111f5d02564598095221e00340168091013e02240f78fd1082a226c4f489932155027e917804a812b024c1cf80b1012a02ec05f892713da081c87b4095801a024c05c94a5210600b46fc4093a3a202c400681ef0112025405d80bf01262a7402d8a8f040e183c8e480df152e0404a31878302aa2a6a049c00d03de024a04ac9e9012707f402a4091801a07bc1a3835b06ba07f404881a706e602ec05c88b3016202fc49389fb13d21cc43cb89f30dd201548878c5e81230d641ae800d06b600b40fe8371006203541a381ef0162327c05381a706e604ec13d8f070c92024405285bb1f5e04fca524091953a2a5402d80030c3202fa006c00d033a07e4067809f252a41ca006c091001a024c8ab871903360d0a049c00d012204f40de8951068500360068091862e024418e874722ae04f405c9350812319b4044c35d01220224847409182160d82044c35d00d603548788311028e00c2041c19d06b6006c19e4031806200fc0e74057804241ea018ca6513c629ac04480bb006229bc25882e4806348bc535805701760224877886d10f600c405f834706ce0d6c53880dd14b9015e53584ed0a0600c405f8a71030229a2018c0ed14de03bc5358505015a02ec10490530e72024c8178a0b015a29ac28280bb01261a2407682090e72414c817861110e2224473e8b3310d640fc45085a5111e482c3c087ed20aa00c4537886f1082015c4cd809080af1694447858d00ae08443f283cf02ca020c1c084768123141434480750412414c43887810fda02d44488739241621ac81f90550be20244108861110de210443b80f3026206bc0918153063a05fa049c03114d6141410480bb20a621b443d8093012a0d3406ec6d120f100c6044831f14d6141407680ad01761844104905310e222443c0886b207e21bc42087391666415406e87ed0d122284817920b1cfa08446af80910be200c42d2858d0f7e3f0c4478755110a175c30484af01e203cc09a890b032103ce282890d08e60e040c540f1841206cc85440ad81da29bc535874714a248bc01e806914ce128c05680f081db29ac25880bb01120b944f140e18cf60bfc2e586a281974a14310409b817627944f889e9124e3acc4f6404180824e1a01fd14525ce1cfc29590f1007e157c459800f206100fe29588b30e7e157c28e809b21e214aca318105031e4b9c02580bf0e0651cc01f942716d206cc002403f954200fc58e8b1b0876371a04dd13702fa084a042cd892a163a52039c075011a0e2c77b808511fa0f64a2b40718f7a2d2a037c08d22f6367c07490e680cf4324231824b04310176a9281d280a7017430783d5282a07a201acdf91c66000401a9207019632a201ac0011bf2481c93c8ca8804b038405d401d803a3f440d3401da1e2003e010800f01de464412e852d082a104429083f900de1c0c02993df01da156400e83b9091a009404d8cdb132e02fa012c3b9091a009401a401d8dfe1bec007852101de4644029801d08220fe4037806700e201cc2628b351c12246c079401d87ee007462f40ed88564c54607405380a6003c208806f09d601d402a83d50176016c54b81f50d122a3c8e88a5280a7003c208805507f201bc077800300a61284051c05b152e2a6c0d8808680a7015401accdb0069003e37f870303262964459800e804b0464742400f832603bc00786ff0e06296403786fb004a014c2ac867509d602ec05f800501da052c094802b118e172c06b405391ae069a01fc0bf154204e4576403582ea42da012c0252582195c991800513a6044a007c6ff0e06064c52c88b309d61bb407787030dfe1bec037819309a229643338035055202ec05f814b1a0600140f380f9025200ac258899703fa014c08b8115136e003c02a8001081604da007c703017e001407c80ef025212c44cb81fd01761cd4275838b1f7a20fc00780a3204e) (ReplayFast.packedGroup 6 0x540b78279036201a410280ef119e4d7c84f40478052011412582a9032a367c15a85bd01a6031c4a68373008e290c0e0809900d9011e3958240808b034c59680290552016c0238179014214fc34d80c703f62bc49f08021008a08f402c404582620aa403a808d009e3b1c78786a5008a3c8202dc0290552016c6cf82bd056a01840108ec680c3034c0108f3d27f2116403c405b81a600a4154823d056e0ab415d8da900420dcc6c58d99148604ec0e04059855a00847394029806200a405d836300b601642e680af285d016602c805b00fa00c401481a704f20dcc5218065062e025c0308b2d11d2053c0318c0500ce01dca80942e80cf01944d183170d1a039c013833500cd018e049807700c5016603e806500b1016e0188029034e09ac03e89cf00ca0c5c04b806100ea0234125805900b500a6014803080b73d9c06a8d5c805348bc03b85c71536016c66d8029152d01f6018831700422a12031d42f22fe33e42368f5e80c34d440308063024248bc03e81b106220c5c0bb809f26a20184066407da6a201840318121013e04cc0634053803602d2027cf150022367a020d493006100ce6c28d8b047e325a015c2330249005e00b807702f6276a00bc017094248bc01140298006021c2e589e88047028c00140178b8e004600b80110046446c260817902f6452400c40238022006c7f3802b006605e40bd807f01161304261921f0846327c06b40178022006c7f3817902f6005c001839f094202fc02d820700462a6c26084c300d22a4c54b83b314e5008e02d80030d2a01f42de921f010e452454b40178022446c2608029153500460088023002e00ac01880291536436c0298a72805302b454b801b017e2a4401880bb0e72128402d82070aae21b43ca886914fe05ec34a804e802f010400d8fe70022005c0bd802917ee013e858866c805301a497082a28047006c7f3804100b20044027817902f600c4014802308b23eac03cc0690cd90166a4d806900950106008804f02f205ec01880590082016403c807680b30044015817902f600c402c808100f301a47d5405982f642fc0bc8a730102014e00d80bf00b6081c5488003009e00cc25084c109862a4c54b87390aae21bc43688490f2a32fc4348a9514fe03bc78381a9209603ec60f4011806605e40bd801b006212840988fb7020626640a880db03f6044403c90bf00fe159c04784c1098602ec05f814b0082016c4898915152229cc5498a9706da19fc0ab87390aae1414093812d1ace17cc43580b3152a01640298011102203b2020c02100470104011408f80f2022e0bc817b0103012c03e407f82f205ec90b801300fb327c03dc07713d101e600d8091133100ae00d8033000a2744874817902f600c40158021231a4e1415b811d284d00ae00d8033031e001407c89d121d205e401080bf000a42ac282802a80ef0064a928025803201dc0cc802500fa0064012807700f202ec0d38ac914fa4f0c0e9808080f30094188818500fa02ec01289f90032254c01f8079034d01de01289f90032254c01f8077062251d42c38163017601f403ccadf017e4744103873116f22ad203bc077003201ec250802500fe01e405d807d159229f459b80819d662ad203fc081003101ee360801880f300fc5ca8a8b15be2b2453e8ac1278623d45684077804a2aac012801912a602dc01289f90032254c01f80bb00fa02fc0e1880c804b02ec00c8953017e01dc055820700f624440128019034e01e401883010116549403f408b80620c043a6834f018613ac056855a80ff00fc55b8acb095a2f5c45787f701c501e60d380770156081c03d8911003200fc18b952500f2074c55b4079803254945ca80770156081c03d891100f254942e3818d034d01e65418aad155e01fc453858480ef02ac39a8025003200fc0d3808b04d602045ca831700ee023c259807f117622d445480e10fca480403c91f1228225ba055c019034e020418b805d2a4a06ea040c03f0cd9006600c80e50156020405d80bf13ea052c064408181560394012804b010202e478c817d062e05dc018803b1c4102e605580e5004a012c1b88f188103039401280190156012c47f80bb017e052c0648080815702e405582f90096348a06fc2d1006102e6072802501561ac425080bb124e021c4fa40ab85f200640728025165a034c05c8131020e011c05081790a7e02ac34d818903f6031c1a380df01d600c457882fd064614bc4c5850b121903ae1ac810d036d037e0258cdb28b502e607280250172037c29e8cdb01d5037e02580e5004a006417c80b905fe0c0401880f321e21284075800701ea3cf406f8d2e81eb128401890f101a62cb403a80bb034e02fc0a580df0102244455880f50c4a301433981aa81bf02fc0a580bb015601d47b191db10de0e7c06f40eb85fe03aa079c35911b2031c25080eb817601e40438a788173039405d80250171006607280250176006405cc92713ea12d4043401981ca03cc012804b0032345400d80b5004a034c080803101d60dc418880b881d700c405a932318dd006600d80b5009603940798019150e02040d3826b004a0be418082ff2a6e00c453c8ad928d20d8c66d8b9d02ba001c6f186d10e360bcc17a80eb0512089c13c843d12522ebc2758523031205040b0839f07a2204c40a881d0fca21ec3dd87850652)) (q (ReplayFast.packedGroup 6 0x15c09e800113d229cc17d800c800f01a41b880050022009c0038053017e04e40054007802205aa002c083000a02c4a318077007e01ec54e8a7f06d61b443609463153602ec25f8033152600bc54740058042001401580070362336c0074007a87a1d1c917803d0026323c01380df003d001600d8005003212840114005802e010469180bf01ae3dd4009800700120164002401780821d1c01681790052034c2608025250a009c00b86a9003a06941ce85390a66135c0e24001807a1d1c08f8013000100461548010805300a4018403380ba069a015c1a7174600c2012c665006100060008b22803f00040cb401d8002432200dd0f10061005e32e8030802b000470b400f8002395a006c0011c1d002e0008d7c801300046574007800238ba002c0011cb5000e001817702fa020c1548371063a00ea001c31d00ee0dc40418003000a03bc00d81b102163882002c00301060aa4188831d00a6017a001c08305520014008837111de001c007816700061d3c1fd8034800f23bc18e831101060aa4002801106e2250491a8044800b001404182a9063a001c0b688ef00123f9c00585212422003459a801d093100360008e468017000487480d11c9643140974009863a0dc482b916b0dba4854908907700022cd472b8b170369001e1b880830552011a002c083055202b41ba86be8007007c13c827b019d00060038001027a001415480070006004428f4005804200c40038001000a0b4400b813c800b00c400380050006000404a81a704d600540058187094201541ac836506c606e437b4007804a0c7403b8371000a020c01c801b015e2a32002c0030002069c135802b027a001404a808900220084154804f285a09cc0044005800200ac09e81a707f20dcc0198037011200840068051285a001c002827b04f222dc40f952d04923452006c089001a000409e84a100aa05fc060804306ca4652021c001027a00c4021804d009201661e689e8806f069c000802b027a0fe4019803700a2010c154826b0042002e000800b001100de1b98001027a12840d3826b006e0aa4a34835906ca27ec05f89e700aa1bdc4fa81bf20a20c9a02ac4c300f500de0188011009a001402483cd240d00ce000802b027a07bc019803700a2010e0188011000900ce009807a80570dc4019802a8073000c01c8233049a1d72019c08900060c5c764803080570c5c119802500560dc418e803100860ac410d81a707f201dc0d880012476000c76a8cd91a9a3bbc1c8823f0ffe39cc16f82731d5100ae012831706e200ac0184009800204ac019800919c10146000824b049a3382015c0510056000c12692150eb9014690a80388093012400188251d81001600180210009013602480030002338415d8c8a80930ab415a8d9e8073000c0008cf1057a0ac464540038c9e00e4001934d01de45b201cc00303de0b24001831720b600dc9178048806f069c13582a90056000464f812b163200cc004804c806700041258249199641446924009800204ac1268f2920a23ab2001c003013e069c001803700a2010c0048fab00620af40538032801300dc018800300a2010c15e8009034e09ac00082e3062600e472f8e19006601dc64d806b17ee17c41bc831f00e20952028c003009f48bc03d404380020362019c001006500de18b80098006000409e80370022002201bc2cb0c9e069c0018001092a47544a3815902b60ddc06e8719006e014412d403984ea02a2019c033049a3222004c0010062050c6708d9f057a3bc479e83cd1942108467285f708ce11bc1fc866b1df2046c77a84551de5000e1b88003058e0044004400386e2000409e84590402193c164800300860004a1681a7006e09e464340038592193c9348001000650b41b9857505d60292001c04f059200c422c8039240e0f6c0018a9d28ae180428682bb18d634c46ef940b0dc1013e0fe8007008727a401cc1fd059200c4000918d05762da200ac36311650026000813c800f03c4000c007029a00540128001006200242c48007800e00040ca4007802a009490c8006804b27a418e8076800f000401880250e5644944a6883b030605640658007009606d40024025800e000400a80ad0091001e0008031000e00260a181e11b3d001e000802100d20024077800710660092003c747000200c400a872b0d8e001c06282ad0576481c6c7402580d2005401e874709421aa40d38b2d013608ec63b4009800200c431382bb057a01ca003c01500ea02340748efe800b271c6374001800205dc0bc82d1018d000618b800128c62e5c00a802513d1000601c8fbd0552005401c80010f621eac4018043004201d40028a7529ae3fec05e88b3087a0274084843100aa43ec037808527fa4fb40048b20800b00e40028363012a438c72a864f0e52001c8ba40058072001400a80f68073005401c8029009100e601c8021055200540a487a90fc2012415480750d2a524c185802d01d2009a01cc0150072012600c89e8807300540108e33055200e411187a90fc20fe403a869501de524c185808d059a108c63284dc80530124482401580520aa400a817d02ee0dc4023c31d046600ee01d80458362388200ac0d300520aa402285bd049606546cf82b5008e187401482a9008a011c06980152652427a023c06903610056521804702e600a41548045032a) (ReplayFast.packedGroup 1 0x800500ee01ec02581b11536000c0034001a45e00041b8800500ee01ec02581b11536001e180801480030dc40028069000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29303 : (runProg 6 (evenMask 217) (s29303,get4 s29303 0) p29303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h76 h82 h84 h86 h88 h96 h100 h104 h106 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z5223 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,Z6436,Z1932,Z1932⟩,⟨Z2767,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z164,Z3799,Z164,Z164⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5354 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2210,Z6726,Z2210,Z2210⟩,⟨(R u127 Z3045 127),(R Z7341 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4242 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1409,(R Z5559 u106 106),Z1409,Z1409⟩,⟨Z2359,Z6845,Z2359,Z2359⟩,⟨(R u122 Z3216 122),Z7643,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4831 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5988,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z7048 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7812,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R (R Z5273 u84 84) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1975 u118 118),(R (R Z6507 u40 40) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2849 127),(R Z7245 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3841,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1283,Z1283⟩,⟨Z2242,(R Z6753 u82 82),Z2242,Z2242⟩,⟨(R Z3095 u58 58),Z7388,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5759 u100 100),Z1452,Z1452⟩,⟨Z2382,Z6875,Z2382,Z2382⟩,⟨(R u127 Z3253 127),Z7675,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5075 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R (R Z6075 u40 40) u104 104),Z1770,Z1770⟩,⟨(R u49 Z2595 49),Z7112,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5297 u84 84) u106 106),Z974,Z974⟩,⟨Z2095,(R (R Z6575 u40 40) u104 104),Z2095,Z2095⟩,⟨(R u49 Z2929 49),(R Z7267 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨(R Z1311 u58 58),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u76 Z2278 76),Z6774,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3115,Z7568,Z3115,Z3115⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4564 u100 100) u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1496 u95 95),(R Z5789 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6915 u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7724,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z696,(R Z5152 u100 100),Z696,Z696⟩,⟨Z1822,(R Z6184 u82 82),Z1822,Z1822⟩,⟨Z2653,Z7142,Z2653,Z2653⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R (R Z5331 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2140,(R (R Z6641 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u122 Z3002 122),(R (R Z7300 u40 40) u104 104),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1366,(R Z5421 u100 100),Z1366,Z1366⟩,⟨Z2342,(R (R Z6822 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4777 u84 84) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R Z5846 u106 106),Z1536,Z1536⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z7002 u40 40) u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3328,(R Z7761 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z723 u80 80),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1894,(R (R Z6268 u40 40) u104 104),Z1894,Z1894⟩,⟨(R Z2694 u100 100),(R Z7170 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R Z5232 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,Z6460,Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R Z7224 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u76 Z172 76),Z3813,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1235,(R (R Z5360 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2218,Z6732,Z2218,Z2218⟩,⟨(R u127 Z3056 127),Z7353,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4258 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1418 u12 12),(R Z5608 u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2363,Z6853,Z2363,Z2363⟩,⟨(R u63 Z3233 63),Z7648,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z5059 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6003 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,(R (R Z7820 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5278 u84 84) u106 106),Z922,Z922⟩,⟨(R Z2002 u40 40),Z6520,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R (R Z5387 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2247,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2247,Z2247⟩,⟨(R u122 Z3100 122),Z7420,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4298 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1473,(R (R Z5769 u100 100) u106 106),Z1473,Z1473⟩,⟨Z2389,Z6891,Z2389,Z2389⟩,⟨(R u127 Z3258 127),(R Z7685 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5080 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R Z6096 u118 118),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z7121 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R Z5307 u84 84),Z984,Z984⟩,⟨Z2107,(R Z6596 u118 118),Z2107,Z2107⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R u122 Z1321 122),(R (R Z5406 u22 22) u86 86),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2300,(R (R Z6786 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3124,(R (R Z7581 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z488 76),(R Z4584 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1506,(R Z5799 u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6939 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z704,Z5160,Z704,Z704⟩,⟨Z1832,(R Z6200 u82 82),Z1832,Z1832⟩,⟨Z2664,(R (R Z7153 u40 40) u104 104),Z2664,Z2664⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R (R Z5335 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2147,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2147,Z2147⟩,⟨(R u122 (R Z3012 u106 106) 122),Z7322,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4202 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z5511 u100 100),Z1375,Z1375⟩,⟨Z2347,Z6826,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7623,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1551 u86 86),Z5865,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2514 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R (R Z7769 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1901,(R (R Z6323 u40 40) u104 104),Z1901,Z1901⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7178 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1955,Z6471,Z1955,Z1955⟩,⟨(R u63 Z2815 63),(R Z7232 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1256,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1256,Z1256⟩,⟨Z2229,(R (R Z6741 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z4268 u22 22) u86 86),Z406,Z406⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5634 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2367,(R (R Z6864 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5066 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,Z6012,Z1735,Z1735⟩,⟨(R u49 Z2545 49),Z7098,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R (R (R Z7825 u40 40) u104 104) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z5282 u84 84),Z960,Z960⟩,⟨(R Z2025 u104 104),(R (R Z6541 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7254 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1293,(R (R Z5393 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2254,(R Z6761 u82 82),Z2254,Z2254⟩,⟨Z3107,Z7450,Z3107,Z3107⟩⟩,⟨⟨Z459,(R (R Z4304 u22 22) u86 86),Z459,Z459⟩,⟨Z1481,(R (R Z5773 u100 100) u106 106),Z1481,Z1481⟩,⟨(R Z2396 u106 106),(R Z6899 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3266 63),Z7694,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,(R (R Z5084 u22 22) u86 86),Z682,Z682⟩,⟨Z1809,Z6128,Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z7129,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3726,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z993 u24 24),(R (R Z5313 u22 22) u86 86),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2128,Z6612,Z2128,Z2128⟩,⟨(R u113 Z2952 113),(R Z7279 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z295,(R (R Z3986 u22 22) u86 86),Z295,Z295⟩,⟨(R u122 Z1333 122),(R (R Z5410 u22 22) u86 86),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2326,(R (R Z6811 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4668 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5807,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2476 u40 40),Z6979,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,(R (R Z7749 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z714,(R Z5173 u106 106),Z714,Z714⟩,⟨(R Z1843 u40 40),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2668,Z7158,Z2668,Z2668⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z5339 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2157 u58 58),(R Z6684 u118 118),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z7328,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4218 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1389 u95 95),(R Z5545 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2351,(R (R Z6832 u40 40) u104 104),Z2351,Z2351⟩,⟨(R Z3198 u58 58),Z7633,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4795 u22 22) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5956,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3366,(R (R Z7779 u40 40) u104 104),Z3366,Z3366⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,Z6408,Z1919,Z1919⟩,⟨(R u49 Z2707 49),(R Z7184 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5269 u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6488 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1262,Z1262⟩,⟨Z2237,(R Z6748 u82 82),Z2237,Z2237⟩,⟨Z3091,(R (R Z7380 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4278 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1433 96),(R Z5663 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2372,Z6869,Z2372,Z2372⟩,⟨(R u127 Z3248 127),(R (R Z7670 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5071 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u100 100),Z6052,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7104,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3460,(R Z7835 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5293 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6551,Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R Z7260 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1300,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1300,Z1300⟩,⟨(R Z2265 u12 12),Z6768,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u122 Z3111 122),(R (R Z7470 u40 40) u104 104),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z478,(R (R Z4312 u22 22) u86 86),Z478,Z478⟩,⟨Z1492,(R Z5779 u100 100),Z1492,Z1492⟩,⟨(R Z2400 u106 106),(R Z6909 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z7713 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R Z5105 u100 100),Z691,Z691⟩,⟨(R Z1815 u100 100),(R (R Z6144 u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z7133,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R (R Z5321 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),(R (R Z6635 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z7285 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4012 u100 100),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1345,(R (R Z5414 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2330,Z6815,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7601,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4752 u22 22) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1527 96),(R Z5818 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2492,Z6996,Z2492,Z2492⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u80 80),Z5183,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1885,(R (R Z6228 u82 82) u118 118),Z1885,Z1885⟩,⟨Z2672,Z7163,Z2672,Z2672⟩,Z3575⟩⟩,⟨⟨⟨Z148,Z3765,Z148,Z148⟩,⟨(R u88 Z1161 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2162 u58 58),Z6719,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3024 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4232 u84 84),Z353,Z353⟩,⟨Z1394,Z5551,Z1394,Z1394⟩,⟨Z2355,Z6840,Z2355,Z2355⟩,⟨(R Z3203 u58 58),Z7637,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u76 Z606 76),Z4814,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z7040 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7798 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,(R (R Z6423 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u113 Z2743 113),(R Z7199 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z5225 u84 84) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,(R Z6444 u118 118),Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R Z7221 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z165 u12 12),Z3800,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1218 88),(R (R Z5355 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2212,Z6728,Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z7344,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4244 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5568 u106 106),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2360,(R Z6846 u118 118),Z2360,Z2360⟩,⟨(R u122 Z3222 122),(R (R Z7645 u40 40) u104 104),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4866 u100 100),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5991,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z7049 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7813 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,(R (R Z5274 u84 84) u100 100),Z888,Z888⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6508 u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R (R Z7246 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R (R Z5384 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2243,(R Z6754 u82 82),Z2243,Z2243⟩,⟨Z3096,Z7389,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4290 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,(R Z5760 u100 100),Z1469,Z1469⟩,⟨Z2383,Z6878,Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7678,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5076 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R Z6076 u40 40) u104 104),Z1783,Z1783⟩,⟨(R u49 Z2597 49),Z7113,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R Z5299 u84 84),Z978,Z978⟩,⟨Z2096,(R (R Z6576 u40 40) u104 104),Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1317,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1317,Z1317⟩,⟨(R u76 Z2287 76),Z6775,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3116,(R (R Z7571 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z484,(R Z4568 u100 100),Z484,Z484⟩,⟨(R Z1497 u95 95),(R Z5796 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6920,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z697,(R Z5153 u100 100),Z697,Z697⟩,⟨Z1826,(R Z6188 u82 82),Z1826,Z1826⟩,⟨Z2654,(R (R Z7145 u40 40) u104 104),Z2654,Z2654⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R (R Z5332 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,(R (R Z6643 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u122 Z3004 122),Z7304,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5422,Z1369,Z1369⟩,⟨Z2343,Z6823,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7618,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4785 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1538 96),(R Z5849 u106 106),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2509 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3345,Z7763,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,(R Z6288 u118 118),Z1896,Z1896⟩,⟨(R Z2695 u84 84),(R Z7173 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),(R Z5234 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,Z6464,Z1943,Z1943⟩,⟨(R Z2779 u22 22),(R Z7227 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u76 Z178 76),Z3814,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1236,(R (R Z5361 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2219,Z6735,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4259 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5610 u100 100) u106 106),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2364,(R (R Z6856 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z7649,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5060 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,(R (R Z6004 u40 40) u104 104),Z1712,Z1712⟩,⟨(R u113 Z2540 113),Z7065,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3415,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,(R Z5279 u84 84),Z939,Z939⟩,⟨Z2015,(R Z6528 u118 118),Z2015,Z2015⟩,⟨Z2860,(R Z7251 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,(R (R Z5388 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2248,(R Z6758 u82 82),Z2248,Z2248⟩,⟨(R u122 Z3101 122),(R (R Z7427 u40 40) u104 104),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4299 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R (R Z5770 u100 100) u106 106),Z1478,Z1478⟩,⟨Z2390,Z6893,Z2390,Z2390⟩,⟨(R u127 Z3260 127),Z7688,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,(R (R (R Z5081 u22 22) u86 86) u106 106),Z669,Z669⟩,⟨Z1789,(R Z6104 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z7123,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R Z5308 u84 84),Z985,Z985⟩,⟨Z2108,(R (R Z6603 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,⟨(R u122 Z1324 122),(R (R Z5407 u22 22) u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2316,Z6790,Z2316,Z2316⟩,⟨(R u63 Z3125 63),Z7583,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4593 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1507,(R Z5801 u106 106),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6964 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7744,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z705,Z5161,Z705,Z705⟩,⟨Z1833,(R Z6204 u82 82),Z1833,Z1833⟩,⟨Z2665,(R (R Z7154 u40 40) u104 104),Z2665,Z2665⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5336 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2149,Z6656,Z2149,Z2149⟩,⟨(R u122 Z3013 122),(R (R Z7325 u40 40) u104 104),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4204 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,Z5515,Z1381,Z1381⟩,⟨Z2348,(R Z6827 u118 118),Z2348,Z2348⟩,⟨Z3175,Z7624,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4790 u22 22) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5870,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R (R Z7776 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1906,(R (R Z6324 u40 40) u104 104),Z1906,Z1906⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R (R Z7181 u40 40) u82 82) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5248 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1957,Z6472,Z1957,Z1957⟩,⟨(R u63 Z2826 63),(R Z7233 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1257,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1257,Z1257⟩,⟨Z2231,Z6742,Z2231,Z2231⟩,⟨Z3068,Z7367,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4273 u22 22) u86 86) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1427 96),(R Z5636 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2368,(R (R Z6865 u40 40) u104 104),Z2368,Z2368⟩,⟨(R u63 Z3241 63),(R (R Z7667 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5068 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1736,Z6019,Z1736,Z1736⟩,⟨(R u49 Z2547 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R (R Z7827 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5284 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2027 u104 104),(R (R Z6543 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7255 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1294,(R (R Z5394 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2256,(R (R Z6762 u82 82) u118 118),Z2256,Z2256⟩,⟨(R u122 Z3108 122),(R (R Z7454 u40 40) u104 104),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z465,(R (R Z4306 u22 22) u86 86),Z465,Z465⟩,⟨Z1482,(R Z5774 u100 100),Z1482,Z1482⟩,⟨(R Z2397 u106 106),(R Z6901 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,(R (R Z5085 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1812 u100 100),Z6132,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R Z995 u24 24),(R (R (R Z5317 u22 22) u86 86) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2130 u106 106),Z6616,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7280 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z3988 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1335 u82 82),(R (R Z5411 u22 22) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2327,Z6812,Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z7591,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨(R Z1523 u32 32),Z5810,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨Z2477,(R (R Z6985 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3319,(R (R Z7750 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z5174 u106 106),Z715,Z715⟩,⟨(R Z1844 u40 40),(R Z6212 u82 82),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2669,Z7159,Z2669,Z2669⟩,Z3557⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u88 Z1156 88),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2158,Z6713,Z2158,Z2158⟩,⟨(R u122 (R Z3017 u106 106) 122),Z7329,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4222 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u95 95),(R Z5546 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2352,Z6834,Z2352,Z2352⟩,⟨(R Z3199 u58 58),Z7634,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4796 u22 22) u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5959,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2527 113),Z7028,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1920,Z6412,Z1920,Z1920⟩,⟨(R u49 Z2719 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R (R Z5270 u84 84) u100 100) u106 106),Z879,Z879⟩,⟨(R Z1972 u104 104),Z6496,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z218,Z3830,Z218,Z218⟩,⟨Z1264,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1264,Z1264⟩,⟨Z2238,(R Z6749 u82 82),Z2238,Z2238⟩,⟨(R Z3092 u58 58),(R (R (R Z7381 u40 40) u104 104) u118 118),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4280 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1436 76),(R Z5755 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2376,Z6870,Z2376,Z2376⟩,⟨(R u127 Z3249 127),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5072 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6056,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2570 113),Z7107,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,Z7837,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5294 u84 84) u106 106),Z969,Z969⟩,⟨Z2084,Z6552,Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7261 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z271 u22 22),Z3876,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1302,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1302,Z1302⟩,⟨(R Z2267 u12 12),Z6769,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u122 Z3112 122),(R (R Z7471 u40 40) u104 104),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4332 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1493,(R Z5783 u100 100),Z1493,Z1493⟩,⟨Z2401,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R Z5149 u100 100),Z693,Z693⟩,⟨Z1817,Z6152,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z7134,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1063,(R (R Z5327 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2135,(R (R Z6636 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u122 Z2992 122),(R Z7287 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z300,(R (R Z4126 u22 22) u86 86),Z300,Z300⟩,⟨Z1349,(R (R Z5415 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2331,Z6818,Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z7602,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 Z1529 96),(R Z5838 u106 106),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2501 u104 104),Z6997,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3325,Z7756,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),Z5186,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1887,Z6248,Z1887,Z1887⟩,⟨Z2673,(R Z7165 u118 118),Z2673,Z2673⟩,Z3577⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,⟨(R u88 Z1162 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z6721,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z7338,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4234 u84 84),Z354,Z354⟩,⟨Z1396,(R Z5552 u106 106),Z1396,Z1396⟩,⟨Z2356,(R (R Z6841 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u122 Z3209 122),Z7639,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u76 Z607 76),Z4817,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5979,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z7043 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7799 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,(R (R Z6424 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2744 113),(R Z7215 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5226 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1934,Z6452,Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z7222 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z166 u12 12),Z3810,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2214,(R Z6729 u118 118),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R (R Z7346 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4250 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1416 u32 32),Z5572,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2361,(R (R Z6849 u40 40) u104 104),Z2361,Z2361⟩,⟨(R Z3227 u118 118),Z7646,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4869 u106 106),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R Z7050 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R (R Z7818 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),(R (R Z5275 u84 84) u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1977,Z6512,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z7248 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z5385 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2244,(R Z6755 u82 82),Z2244,Z2244⟩,⟨(R Z3097 u58 58),Z7392,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4294 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5766 u100 100),Z1470,Z1470⟩,⟨Z2384,(R Z6881 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7679,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,Z6080,Z1786,Z1786⟩,⟨(R u49 Z2598 49),Z7114,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z5301 u84 84),Z979,Z979⟩,⟨Z2104,Z6584,Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z282,Z3882,Z282,Z282⟩,⟨(R u122 Z1318 122),(R (R Z5404 u22 22) u86 86),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6776,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3117,Z7573,Z3117,Z3117⟩⟩,⟨⟨(R Z485 u12 12),(R Z4576 u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1499 u95 95),(R Z5797 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6925 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7736,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,(R Z5156 u100 100),Z702,Z702⟩,⟨Z1827,(R Z6192 u82 82),Z1827,Z1827⟩,⟨Z2655,(R Z7150 u118 118),Z2655,Z2655⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,(R (R Z6644 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u122 Z3006 122),Z7320,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z5464 u100 100),Z1370,Z1370⟩,⟨Z2344,Z6824,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z7619,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4786 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1539 96),(R Z5850 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2510 49),Z7012,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7764 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,Z6304,Z1899,Z1899⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7175 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5237 u84 84) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,(R (R Z6467 u40 40) u104 104),Z1944,Z1944⟩,⟨Z2806,(R Z7228 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3816,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1248,(R (R (R Z5373 u22 22) u86 86) u100 100),Z1248,Z1248⟩,⟨Z2223,Z6738,Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z7358,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4262 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1421 96),(R Z5618 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2365,(R Z6861 u118 118),Z2365,Z2365⟩,⟨(R u63 Z3235 63),(R (R Z7653 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5063 u84 84) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R u49 Z2542 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R (R Z7823 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z5280 u84 84),Z940,Z940⟩,⟨Z2016,Z6536,Z2016,Z2016⟩,⟨Z2870,(R Z7252 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1290,Z1290⟩,⟨Z2250,(R Z6759 u82 82),Z2250,Z2250⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4300 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R (R Z5771 u100 100) u106 106),Z1479,Z1479⟩,⟨Z2394,(R (R Z6894 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7690 u40 40) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z671,(R (R Z5082 u22 22) u86 86),Z671,Z671⟩,⟨Z1791,Z6107,Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z7125,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R Z5309 u84 84),Z986,Z986⟩,⟨Z2109,(R (R Z6604 u40 40) u104 104),Z2109,Z2109⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z291,(R (R Z3910 u22 22) u86 86),Z291,Z291⟩,⟨(R u122 Z1327 122),(R (R Z5408 u22 22) u86 86),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2318,Z6808,Z2318,Z2318⟩,⟨(R u63 Z3126 63),Z7585,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4652 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1510,Z5803,Z1510,Z1510⟩,⟨Z2454,Z6968,Z2454,Z2454⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7746 u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z706,Z5164,Z706,Z706⟩,⟨Z1834,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1834,Z1834⟩,⟨Z2666,(R (R Z7155 u40 40) u104 104),Z2666,Z2666⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,(R (R Z5337 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2151,Z6660,Z2151,Z2151⟩,⟨(R u122 (R Z3014 u106 106) 122),Z7326,(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4214 u84 84) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5542 u100 100),Z1382,Z1382⟩,⟨Z2349,Z6829,Z2349,Z2349⟩,⟨Z3177,Z7627,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5886 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7777 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z6332,Z1912,Z1912⟩,⟨Z2700,(R Z7182 u82 82),Z2700,Z2700⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5249 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1959,Z6476,Z1959,Z1959⟩,⟨(R u127 Z2834 127),(R Z7234 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1259,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1259,Z1259⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨Z3071,(R (R Z7378 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4275 u22 22) u86 86) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u76 Z1430 76),Z5640,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2369,(R (R Z6866 u40 40) u104 104),Z2369,Z2369⟩,⟨(R u63 Z3244 63),(R (R Z7668 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z5069 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1737,(R Z6024 u118 118),Z1737,Z1737⟩,⟨(R u49 Z2548 49),Z7101,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),(R (R Z5285 u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2028 u104 104),(R (R Z6544 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨Z1296,(R (R Z5395 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2259,Z6764,Z2259,Z2259⟩,⟨(R u122 Z3109 122),(R (R Z7461 u40 40) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z466,(R (R Z4308 u22 22) u86 86),Z466,Z466⟩,⟨Z1483,(R Z5775 u100 100),Z1483,Z1483⟩,⟨Z2398,(R Z6905 u82 82),Z2398,Z2398⟩,⟨(R u63 Z3269 63),Z7702,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R (R Z5086 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1813 u100 100),Z6136,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z7131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1045 u22 22),(R (R Z5318 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z6631 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z7283 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3992,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1341,(R (R Z5412 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2328,Z6813,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z7594,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4688,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1525 u22 22),Z5812,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2478 u40 40),Z6993,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R (R Z7751 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z716,(R Z5176 u106 106),Z716,Z716⟩,⟨Z1871,(R Z6216 u82 82),Z1871,Z1871⟩,⟨Z2670,Z7160,Z2670,Z2670⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u88 Z1158 88),(R (R Z5343 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2159 u58 58),(R Z6714 u82 82),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3018,Z7333,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4224 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u95 95),(R Z5547 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2353,Z6836,Z2353,Z2353⟩,⟨(R Z3200 u58 58),Z7635,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4797 u22 22) u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5960,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2528 113),Z7031,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1922,Z6416,Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R Z7194 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),(R (R Z5271 u84 84) u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6500,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R Z7243 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1265,Z1265⟩,⟨Z2240,(R Z6751 u82 82),Z2240,Z2240⟩,⟨(R Z3093 u58 58),Z7383,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4282 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5756 u100 100),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2377,Z6871,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7673,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5073 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u106 106),Z6060,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7108,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3464,(R Z7846 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R (R Z5295 u84 84) u106 106),Z972,Z972⟩,⟨Z2086,Z6556,Z2086,Z2086⟩,⟨Z2912,(R Z7262 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1305,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1305,Z1305⟩,⟨Z2274,Z6770,Z2274,Z2274⟩,⟨(R u122 Z3113 122),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R Z481 u12 12),Z4401,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1494 u95 95),(R Z5784 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6912 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7715 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R (R Z5150 u100 100) u106 106),Z694,Z694⟩,⟨Z1820,(R Z6172 u82 82),Z1820,Z1820⟩,⟨Z2647,(R Z7135 u118 118),Z2647,Z2647⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5328 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2137,(R (R Z6639 u40 40) u104 104),Z2137,Z2137⟩,⟨(R u122 Z2995 122),(R (R Z7288 u82 82) u118 118),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4128 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,(R (R Z5416 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2340,Z6819,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4770 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1530 96),(R Z5843 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6998,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3326,(R Z7757 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u80 80),Z5189,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1892,Z6264,Z1892,Z1892⟩,⟨Z2678,Z7167,Z2678,Z2678⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3793,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1181 u95 95),(R (R Z5350 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2191,Z6723,Z2191,Z2191⟩,⟨(R u63 Z3031 63),Z7339,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z364,(R Z4238 u84 84),Z364,Z364⟩,⟨Z1398,Z5555,Z1398,Z1398⟩,⟨Z2357,Z6842,Z2357,Z2357⟩,⟨(R u122 Z3210 122),Z7640,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4819 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R (R Z7800 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R Z5208 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1930,Z6428,Z1930,Z1930⟩,⟨(R u113 Z2745 113),(R Z7216 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z5231 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,Z6456,Z1941,Z1941⟩,⟨(R Z2777 u22 22),(R Z7223 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z167 u12 12),Z3811,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5359 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2217,(R Z6731 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z7350,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,(R (R Z4254 u22 22) u86 86),Z380,Z380⟩,⟨(R (R Z1417 u12 12) u32 32),Z5573,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2362,Z6851,Z2362,Z2362⟩,⟨(R u63 Z3232 63),Z7647,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R Z7819 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5276 u84 84) u100 100),Z917,Z917⟩,⟨(R Z2001 u40 40),Z6516,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,(R Z7249 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5386 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2245,(R Z6756 u82 82),Z2245,Z2245⟩,⟨(R u122 Z3099 122),(R Z7395 u118 118),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4296 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5768 u100 100) u106 106),Z1471,Z1471⟩,⟨Z2388,(R Z6884 u82 82),Z2388,Z2388⟩,⟨(R u127 Z3257 127),Z7682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5079 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,Z6084,Z1787,Z1787⟩,⟨(R u49 Z2606 49),Z7115,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5303 u84 84),Z980,Z980⟩,⟨Z2105,Z6588,Z2105,Z2105⟩,⟨(R Z2935 u58 58),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z284,Z3884,Z284,Z284⟩,⟨Z1320,(R (R Z5405 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2295,(R Z6777 u118 118),Z2295,Z2295⟩,⟨Z3122,Z7575,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z486 76),(R Z4580 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1500,(R Z5798 u106 106),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6929,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7738,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z703,(R Z5158 u106 106),Z703,Z703⟩,⟨Z1828,(R Z6196 u82 82),Z1828,Z1828⟩,⟨Z2660,(R (R Z7152 u40 40) u104 104),Z2660,Z2660⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R Z5334 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2145,Z2145⟩,⟨(R u122 Z3009 122),Z7321,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4196 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R (R Z5466 u100 100) u106 106),Z1371,Z1371⟩,⟨Z2345,Z6825,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z7620,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4787 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1542 96),Z5860,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2511 49),(R Z7014 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7766 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,Z6312,Z1900,Z1900⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7177 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1946 u40 40),(R (R Z6468 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2814 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1254,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1254,Z1254⟩,⟨Z2224,Z6739,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z7359,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4266 u22 22) u86 86),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u76 Z1423 76),(R Z5625 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2366,(R (R Z6863 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3237 63),Z7657,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5064 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1734,Z6011,Z1734,Z1734⟩,⟨(R u49 Z2544 49),Z7097,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R (R Z7824 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨Z941,(R Z5281 u84 84),Z941,Z941⟩,⟨(R Z2024 u104 104),Z6540,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7253 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1291,(R (R Z5391 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2253,(R Z6760 u82 82),Z2253,Z2253⟩,⟨Z3106,(R (R Z7446 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z455,(R (R Z4302 u22 22) u86 86),Z455,Z455⟩,⟨Z1480,(R (R Z5772 u100 100) u106 106),Z1480,Z1480⟩,⟨(R Z2395 u106 106),Z6898,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3265 63),Z7692,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R (R Z5083 u22 22) u86 86),Z676,Z676⟩,⟨Z1808,Z6124,Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z7128,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R Z5312 u84 84),Z990,Z990⟩,⟨Z2122,Z6608,Z2122,Z2122⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7278 u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3984 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u122 Z1330 122),(R (R Z5409 u22 22) u86 86),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2319,Z6809,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z7588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4660 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1519,Z5805,Z1519,Z1519⟩,⟨(R Z2475 u40 40),(R (R Z6975 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,(R (R Z7748 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z707,(R Z5172 u106 106),Z707,Z707⟩,⟨Z1838,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1838,Z1838⟩,⟨Z2667,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2667,Z2667⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z5338 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z6668 u118 118),Z2154,Z2154⟩,⟨(R u122 (R Z3015 u106 106) 122),Z7327,(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4216 u84 84) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1388 u95 95),(R (R Z5544 u100 100) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2350,Z6830,Z2350,Z2350⟩,⟨Z3197,(R Z7630 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4793 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5906,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R (R Z7778 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1918,Z6404,Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R Z7183 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5268 u84 84) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,Z6480,Z1968,Z1968⟩,⟨(R u127 Z2837 127),(R Z7235 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3828,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1260,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1260,Z1260⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z3080,(R (R Z7379 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5650,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2370,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2370,Z2370⟩,⟨(R u63 Z3247 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5070 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6036 u82 82),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2551 49),Z7102,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z5292 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,Z6548,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R Z7259 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1299,(R (R Z5396 u22 22) u86 86),Z1299,Z1299⟩,⟨(R Z2264 u12 12),Z6767,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u122 Z3110 122),(R (R Z7469 u40 40) u104 104),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z469,(R (R Z4310 u22 22) u86 86),Z469,Z469⟩,⟨Z1490,(R Z5777 u100 100),Z1490,Z1490⟩,⟨(R Z2399 u106 106),(R Z6907 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R (R Z5087 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1814 u100 100),(R (R Z6143 u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z7132,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z6632 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R Z7284 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4000,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R (R Z5413 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2329,Z6814,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4716,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5813,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R Z2479 u40 40),(R (R Z6994 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3321,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z717,(R Z5177 u106 106),Z717,Z717⟩,⟨Z1873,(R Z6220 u82 82),Z1873,Z1873⟩,⟨Z2671,(R Z7161 u118 118),Z2671,Z2671⟩,Z3572⟩⟩,⟨⟨⟨Z147,Z3764,Z147,Z147⟩,⟨(R u88 Z1159 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2161 u58 58),Z6715,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u63 Z3019 63),Z7334,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,(R Z4230 u84 84),Z349,Z349⟩,⟨(R Z1393 u95 95),(R Z5548 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2354,Z6839,Z2354,Z2354⟩,⟨Z3201,(R (R Z7636 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4798 u22 22) u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5964 u82 82),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2529 113),(R Z7032 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R (R Z7797 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6420,Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z886 u22 22),(R (R Z5272 u84 84) u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6504,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z7244 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R (R Z5382 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2241,(R Z6752 u82 82),Z2241,Z2241⟩,⟨(R Z3094 u58 58),Z7385,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4284 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5757 u100 100),Z1447,Z1447⟩,⟨Z2378,Z6874,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z7674,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5074 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z6064,Z1765,Z1765⟩,⟨Z2594,(R (R Z7111 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3465,(R Z7849 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z5296 u84 84) u106 106),Z973,Z973⟩,⟨Z2089,(R Z6564 u118 118),Z2089,Z2089⟩,⟨(R u49 Z2926 49),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3879,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1310 u58 58),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u76 Z2275 76),(R (R Z6772 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3114,Z7567,Z3114,Z3114⟩⟩,⟨⟨(R Z482 u12 12),(R Z4432 u100 100),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1495 u95 95),(R Z5785 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6914 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R (R Z7716 u40 40) u104 104) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,(R Z5151 u100 100),Z695,Z695⟩,⟨Z1821,(R Z6176 u82 82),Z1821,Z1821⟩,⟨Z2652,(R (R Z7138 u40 40) u104 104),Z2652,Z2652⟩,Z3519⟩⟩,⟨⟨⟨Z113,Z3742,Z113,Z113⟩,⟨Z1065,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1065,Z1065⟩,⟨Z2138,(R (R Z6640 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u122 Z2998 122),(R (R Z7290 u82 82) u118 118),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5417 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2341,Z6820,Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4775 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1532,(R Z5845 u106 106),Z1532,Z1532⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6999 u118 118),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3327,Z7760,Z3327,Z3327⟩⟩,⟨⟨(R Z721 u80 80),Z5190,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1893,(R (R Z6267 u40 40) u104 104),Z1893,Z1893⟩,⟨Z2684,(R Z7168 u118 118),Z2684,Z2684⟩,Z3582⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3794,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2204,(R (R Z6724 u40 40) u104 104),Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z7340,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4240 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1403,Z5556,Z1403,Z1403⟩,⟨Z2358,Z6843,Z2358,Z2358⟩,⟨(R u122 Z3215 122),(R Z7641 u118 118),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4825,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5984,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z7047 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z751 79),(R Z5222 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨(R Z2750 u118 118),(R Z7217 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29303 ok29303)
