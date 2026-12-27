import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8117450199120411656248) (lf 57349)) (node (lf 10847144912192706764806) (lf 98966515908636) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 9298167932724164952142) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3342673) (lf 1044946171472969802) (lf 5033517067)) (node (lf 131954281660560) (lf 1008911876090232872) (lf 131954281660560) (lf 131954281660560)) (node (lf 120960038027460) (lf 122608700391436) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389501035) (lf 828755793682972684) (lf 8389501035) (lf 8389501035))) (node (node (lf 12147925139) (lf 3375485) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 918833285667848244) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 1004418177033715754) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 7969741118750436147220) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638229) (lf 702640712344371216) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575925) (lf 13825114190) (lf 4362575925) (lf 4362575925)) (node (lf 68725718605901) (lf 1004418179181199434) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 8117414160427787976742) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3408175) (lf 9002983986652628320312) (lf 1335435)) (node (lf 7046897705) (lf 119857237147676) (lf 7046897705) (lf 7046897705)) (node (lf 58829174317131) (lf 9298167939321234718810) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 846751503984590856) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3227993) (lf 1098999263142969436) (lf 5301723147)) (node (lf 102816619585683) (lf 1117004865827602472) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 127556167467020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 1098976173398310924) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 9150449851752004452406) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 97863783407666) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 6936804515414115024916) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778263) (lf 100065222246416) (lf 778263) (lf 778263)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890977997) (lf 1099000918718709842) (lf 123709890977997) (lf 123709890977997)) (node (lf 974943) (lf 9003001991155533185062) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8560262131081817030716) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1134992876326518812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 8560262102494514708488) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 3162467) (lf 1140957193) (lf 1140957193)) (node (lf 7852204085) (lf 1117024657037197352) (lf 7852204085) (lf 7852204085)) (node (lf 50033618231379) (lf 1004406080929234964) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 1044938474622779404) (lf 16443662515) (lf 16443662515))) (node (node (lf 14564139145) (lf 1135006073083625524) (lf 14564139145) (lf 14564139145)) (node (lf 1116998273120780468) (lf 113262180548666) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16711885015) (lf 882808887433527356) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 8560172037099036901396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826959) (lf 918813494458548240) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 9298086866831360507980) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 134155384815724) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 909820590465564714) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 9002956971651933814852) (lf 13355901063)) (node (lf 11745452175) (lf 1008905279020367912) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 105013292728332) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355080093924) (lf 972858889278226444) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571348) (lf 9297978767246163886132) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327403610195) (lf 1004400584578973734) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187076642734132) (lf 111057922768908) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 136352327729216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 972885278027612228) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 9003056024455457079316) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813457) (lf 8265123208911926280208) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 9298276018015710412876) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 7305577260705321746440) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 9002893911361545863218) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 90119) (lf 3490079) (lf 891813888537444408) (lf 90119)) (node (lf 127005875298439) (lf 7084387479601361141788) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504384708614) (lf 1080983764853276756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 765686710691774472) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3293523) (lf 9002984000946279481426) (lf 11476885643)) (node (lf 32439284441139) (lf 688168) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449731147) (lf 111063492804620) (lf 7449731147) (lf 7449731147)) (node (lf 8389501005) (lf 945849385739436044) (lf 8389501005) (lf 8389501005))) (node (node (lf 810733704834072708) (lf 3506557) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8265069185507607035956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 122606955888682) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6567806583544469602324) (lf 16712130775) (lf 16712130775))) (node (node (lf 846764701413228692) (lf 810727101253877776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8389140541) (lf 131955220676686) (lf 8389140541) (lf 8389140541)) (node (lf 68725987057749) (lf 1044946171204460618) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 7748515307749944885286) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3195187) (lf 1044936275868319800) (lf 872488965)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 122605479125012) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047274567) (lf 7969876220142187741192) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3440987) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1080977167783411752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096335) (lf 7248535564) (lf 7584096335) (lf 7584096335)) (node (lf 62129856946281) (lf 909828284765110284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416376969) (lf 1134996726765027356) (lf 12416376969) (lf 12416376969)) (node (lf 11511308765289750364200) (lf 117659958689846) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002144061472918) (lf 1004410481391730744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621024313) (lf 8117396136133673811988) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1319063) (lf 7527136352371890192400) (lf 1319063) (lf 1319063)) (node (lf 864795044787683484) (lf 136354072559706) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 121510733389981) (lf 1044953867785855064) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 9002812842170206535722) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 990895279363031100) (lf 1543577607)) (node (lf 352269) (lf 11677319208) (lf 352269) (lf 352269)) (node (lf 8634058123378647646346) (lf 1004406080123928584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 1044909887589253128) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87970662170760) (lf 3424615) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852171285) (lf 819750795330633774) (lf 7852171285) (lf 7852171285)) (node (lf 102158438002440724053245970) (lf 1004411578487455764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 909834881834975244) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684649324680) (lf 12483584058) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 94905178124558541550665754) (lf 131953878499386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 945859282216828988) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 909808495837659156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6509830173) (lf 9298077826646756917264) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705601592) (lf 1080976068271833164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 828737101985054728) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 990885383758381098) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541129293831) (lf 3211591) (lf 9002983993249698086980) (lf 22541129293831)) (node (lf 96218744414351) (lf 918834384642424872) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315628109) (lf 122606686879756) (lf 7315628109) (lf 7315628109)) (node (lf 7315742795) (lf 1098959680723648524) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 1098981675520925844) (lf 105565196386356) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995624981) (lf 1004411579695415334) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 1098993765584617484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 1008911876090396736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 1044942872669577284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 7231889380094826070054) (lf 16846315739) (lf 16846315739))) (node (node (lf 1466531) (lf 9150593946049359642640) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1080977167783460942) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 8117233999950018412552) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 1044932977333436466) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 7969939296925250109496) (lf 1106053)) (node (lf 1035927981061849222) (lf 7527136358968959959068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486173319) (lf 1117015860944044116) (lf 127007486173319) (lf 127007486173319)) (node (lf 860261) (lf 7969822176946659196936) (lf 860261) (lf 860261))) (node (node (lf 15944059559947) (lf 3424597) (lf 1098993765584830546) (lf 15944059559947)) (node (lf 11289920815357227335731) (lf 16107044904) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 131405532717255) (lf 115455096930316) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 93465736462348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237139) (lf 3408255) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 1135006070466052148) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1004406082942500914) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 6789203541226405904404) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873428) (lf 918813493921382416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810909) (lf 14630469716) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 972892974609006674) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104999932092) (lf 9002893904764476096550) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 7969876248729490063420) (lf 1409392645)) (node (lf 7181131819) (lf 9298077833243826683932) (lf 7181131819) (lf 7181131819)) (node (lf 99740291233317385788735498) (lf 122608834625599) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 9002893888271801679880) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 3293533) (lf 11745222795) (lf 11745222795)) (node (lf 3825639475) (lf 138546787287080) (lf 3825639475) (lf 3825639475)) (node (lf 6510190609) (lf 134155384815628) (lf 6510190609) (lf 6510190609)) (node (lf 16175186152) (lf 101162317971468) (lf 16175186152) (lf 16175186152))) (node (node (lf 12416458901) (lf 112161125400616) (lf 12416458901) (lf 12416458901)) (node (lf 136901614297269) (lf 918834385179476022) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 972882535221231672) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 7231970434992514236436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269911) (lf 9664364560) (lf 1269911) (lf 1269911)) (node (lf 1135011022429913244) (lf 138553498501216) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 139103053652125) (lf 1099000919121363032) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023647) (lf 8560118005998136262698) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1098981670956924988) (lf 4765048839)) (node (lf 499725) (lf 837768490630152232) (lf 499725) (lf 499725)) (node (lf 6241755211) (lf 945860934235734024) (lf 6241755211) (lf 6241755211)) (node (lf 13282196222757368004648) (lf 765693303332175884) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5570453523) (lf 3211625) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025331) (lf 11677630510) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953375891) (lf 1004421474092253204) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 1044942872669356044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 13691543628) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 9298077849736501100602) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 103361341546556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521802424) (lf 945837292856688660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1319069) (lf 9150512881256066826256) (lf 1319069) (lf 1319069)) (node (lf 12953559225) (lf 8265105227498765598796) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 909801896485683208) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7969822200036403380274) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188972292462395396) (lf 3162443) (lf 9003056050843736145988) (lf 1188972292462395396)) (node (lf 8781505959233624260750) (lf 12482723880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 97862910623756) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 846767993437601804) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1044957720237375526) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863588) (lf 1098997064119549964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127537679366701088780) (lf 117658683621460) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 113263388508236) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 6936804525309719674918) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368103) (lf 837755296490520604) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 9150548944137946316878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 6272640657369000624136) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7748479288848530505784) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 9002956965054864048184) (lf 1138823)) (node (lf 7046766631) (lf 112160655638556) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 9150566962934502342742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 9002839845076273135624) (lf 958565) (lf 958565))) (node (node (lf 5167521805) (lf 3408215) (lf 9003056061838852423768) (lf 5167521805)) (node (lf 100617462112403) (lf 112155823800360) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998051014) (lf 122610042732556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 882803388063301644) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 927831143100301328) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 837769591886659638) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748119) (lf 1004413779524010034) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 7969795161945964691476) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 1080943082922639376) (lf 778273) (lf 778273)) (node (lf 139101174472891) (lf 16912449620) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718491165) (lf 1044950569250971730) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 9002956955159259398182) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 909830486070214716) (lf 4630683653)) (node (lf 129204361715851) (lf 981870486714220572) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314784459) (lf 12818677855) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911047) (lf 9002920909869565952008) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892968591) (lf 3440993) (lf 13892968591) (lf 13892968591)) (node (lf 7852171315) (lf 1008926169741606952) (lf 7852171315) (lf 7852171315)) (node (lf 1513262256589733904) (lf 1004400583371014164) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 7718199347) (lf 909830483788398604) (lf 7718199347) (lf 7718199347))) (node (node (lf 14564139157) (lf 138549404860456) (lf 14564139157) (lf 14564139157)) (node (lf 12953526453) (lf 105565599039546) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346977364) (lf 101162318291000) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775554793) (lf 9002857866071852417044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 927853679062138956) (lf 516151) (lf 516151)) (node (lf 9298167940976811278492) (lf 127550597431391) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1827007) (lf 8117414162626811232298) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 7969939303522319876164) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 927840484519739432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 74774039224328) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 882786895388639244) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089990970752647314) (lf 81371108990996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 1044943972181000204) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 117660629778496) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 909834883244310596) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 972858890620960788) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319057) (lf 1080943082922999824) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 9298140910026889052236) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 74774038544392) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 8560136024794692288562) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79174032212100) (lf 3211601) (lf 990900776921169990) (lf 79174032212100)) (node (lf 16174817425) (lf 1116994970222805032) (lf 16174817425) (lf 16174817425)) (node (lf 120960038027460) (lf 105015977410572) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846250155) (lf 945847186716147724) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645083369476) (lf 3506553) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 123157382692916) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 1099000915765919782) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 1099005860212703244) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85837127663781805736230924) (lf 1135030262339436640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 123158993305676) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 990900776048754758) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 8560118003799113007142) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30239724199943) (lf 1008892084880736284) (lf 30239724199943) (lf 30239724199943)) (node (lf 112163408068740) (lf 9150566958536455831630) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 9002857885863061717048) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 8560172056890246201400) (lf 90117)) (node (lf 100617059360903) (lf 810733700471226396) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504854511682) (lf 981902372551442516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990851) (lf 6936741458422261956616) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3162451) (lf 1098989367538319434) (lf 80396297311661228071944203)) (node (lf 131954281660560) (lf 1116998268757737512) (lf 131954281660560) (lf 131954281660560)) (node (lf 14765629636) (lf 108864469516300) (lf 14765629636) (lf 14765629636)) (node (lf 68727060930637) (lf 846770192460890124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537312389) (lf 3391869) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 8043699249423435006004) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1004421475568648234) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 8560036929110215540756) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 8043483056850111528976) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 117661569302606) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 972888576562495562) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 8560136018197622521894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3440943) (lf 8560280143281303289912) (lf 1597579)) (node (lf 7046766601) (lf 123155772080156) (lf 7046766601) (lf 7046766601)) (node (lf 50032947060747) (lf 9298240000213807661152) (lf 50032947060747) (lf 50032947060747)) (node (lf 134155989721284) (lf 7305793433487435923464) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 3154239495) (lf 3277145) (lf 1099005860212736104) (lf 3154239495)) (node (lf 133603213631667) (lf 1135019264605519912) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510207053) (lf 127550328922124) (lf 6510207053) (lf 6510207053)) (node (lf 16040714415) (lf 846777889042399244) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659209) (lf 837759151358033948) (lf 10134659209) (lf 10134659209)) (node (lf 66524279119913) (lf 112162400469046) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571270) (lf 122607492759602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 7231952420594004721684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778255) (lf 8264961079325340647440) (lf 778255) (lf 778255)) (node (lf 139101174472885) (lf 138552827412566) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218715) (lf 990910671653404760) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1044926380263669798) (lf 909407) (lf 909407)))) (node (node (node (lf 107762072748165) (lf 3391803) (lf 972880880853516348) (lf 107762072748165)) (node (lf 1053944578863022218) (lf 8265123215508996046876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478226456770) (lf 1004400582565707784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9076870068535266164902) (lf 9002983960264349253640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035172900632860393480) (lf 3260771) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 1135043453861691432) (lf 64325255864341) (lf 64325255864341)) (node (lf 63227757764691) (lf 882786897200971796) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 103361341259788) (lf 16577880275) (lf 16577880275))) (node (node (lf 828750302433935496) (lf 12215148598) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1531963) (lf 12482936890) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1004410481660166204) (lf 16711950553) (lf 16711950553)) (node (lf 136905775325369) (lf 882786898073387028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627507527822) (lf 8265060158517142978576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 963882476215369804) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 666607512983797768) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 945849387484594218) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8117540277710028996676) (lf 13356032135)) (node (lf 16040452267) (lf 1135006070465789992) (lf 16040452267) (lf 16040452267)) (node (lf 6241755205) (lf 81370235961356) (lf 6241755205) (lf 6241755205)) (node (lf 136355549880550) (lf 990873288056143884) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161240211) (lf 3506545) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 102266661453876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972369429) (lf 1004403883113906214) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028083) (lf 990907372917112844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 927853684363739212) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 138551351017536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 1004421477313478724) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 1098959680724369428) (lf 16980599019) (lf 16980599019))) (node (node (lf 15101075617) (lf 8855419019271705673744) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 7453151213295266594824) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 891810590002561074) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 9002902921859335503928) (lf 155655)) (node (lf 819750800901554310) (lf 102265050841116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1117012562409111636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 7231925392399170682888) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3342675) (lf 9003002015344788996178) (lf 13624369291)) (node (lf 32439284424723) (lf 14362001448) (lf 32439284424723) (lf 32439284424723)) (node (lf 5302214671) (lf 111057050353676) (lf 5302214671) (lf 5302214671)) (node (lf 110016824881924623630630988) (lf 972870983906312204) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 981883680853753908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 1098983323848310826) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 7969759133148945661972) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084564) (lf 819734300642836496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311901) (lf 136353267253326) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 111057922941002) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 7969876236634862157862) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 9003056044246666379320) (lf 1409359877)) (node (lf 3959808043) (lf 918820091528314908) (lf 3959808043) (lf 3959808043)) (node (lf 99739700883462732043010058) (lf 122606687084582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274535) (lf 8117450172732132589576) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3490139) (lf 9731956871) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 119852807913512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510206993) (lf 14966161420) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 972878680487821324) (lf 7584194665) (lf 7584194665))) (node (node (lf 14563860617) (lf 102265520603176) (lf 14563860617) (lf 14563860617)) (node (lf 11511308769138242388008) (lf 123157516910646) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9076798001593970114710) (lf 1004411580903374904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 8560117993903508357140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319055) (lf 8265006115321614434320) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730676) (lf 138553095848026) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 139103322218701) (lf 118754504335448) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 6936804527508742930474) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 9003002003250161090620) (lf 2617319431)) (node (lf 892971) (lf 918829986595848232) (lf 892971) (lf 892971)) (node (lf 8634058124478159274122) (lf 1004410478170505224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044900) (lf 9003056017858387312648) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 837765193840148526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 945863679390810124) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878685320429704) (lf 1135009371618508858) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 1004418178241675324) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 7969939277134040809492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4362346513) (lf 927820693713305616) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 1117004865827668044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 846751500762972168) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 1044928579286925354) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 990899677409542212) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 1008906378532012072) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241755149) (lf 105014769303564) (lf 6241755149) (lf 6241755149)) (node (lf 7315742763) (lf 765703198936973324) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004465171) (lf 3342709) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1004413778718703654) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 990910671452045324) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1135012667535818816) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 107764958199876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 8560054953404329705510) (lf 16846315707) (lf 16846315707))) (node (node (lf 434217) (lf 9298167898639304491024) (lf 434217) (lf 434217)) (node (lf 11953940565911115702338) (lf 1117005965339295822) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13060808272824844976194) (lf 8559955857719852957704) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408145) (lf 9003056040948131495986) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 8117513249515194957880) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8043645193033766928412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442498) (lf 1135030259721961556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 8117396129536604045320) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957195) (lf 3490133) (lf 990910672525819992) (lf 1140957195)) (node (lf 11289920813158069854226) (lf 16643981352) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 113813078204559) (lf 122609640030220) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 1098971775351734284) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 35737953558581) (lf 8265123228703135580212) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 882803389875388466) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282853224596) (lf 927820693310341136) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8389107741) (lf 15033172052) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556749) (lf 1004421478253002834) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104597278908) (lf 7969885243834116915238) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 106501) (lf 3359031) (lf 882808888305942588) (lf 106501)) (node (lf 32438747488267) (lf 927827290783072284) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416455883) (lf 115461539487826) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 891787500258377736) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 1008923970718318632) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583932433) (lf 747678908379611156) (lf 7583932433) (lf 7583932433)) (node (lf 1990771) (lf 1098979471933243404) (lf 1990771) (lf 1990771))) (node (node (lf 14563942549) (lf 10939433000) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 9150503894947532996662) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 1004421476508172344) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 7969840197942238478356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269903) (lf 117657408552976) (lf 1269903) (lf 1269903)) (node (lf 1135012671898681500) (lf 136355548954736) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1135030266232520908) (lf 120953527591004) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023615) (lf 828755797172748330) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 891820485607211076) (lf 9597689991)) (node (lf 892989) (lf 864790088797028392) (lf 892989) (lf 892989)) (node (lf 7315497035) (lf 1004418174752014344) (lf 7315497035) (lf 7315497035)) (node (lf 13282196226605860044840) (lf 801722100888010764) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 82814444134824463330082835) (lf 3260777) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996995733) (lf 123156980039726) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089990970954113218) (lf 990873288258060308) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 107759387836428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107144219) (lf 13691805772) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 112163071557696) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 122608163848252) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531562716496056) (lf 9002956945263654748180) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805813393) (lf 963849490866536464) (lf 10805813393) (lf 10805813393)) (node (lf 12953559201) (lf 8855401037858544992332) (lf 12953559201) (lf 12953559201)) (node (lf 6510321753) (lf 945830694041518088) (lf 6510321753) (lf 6510321753)) (node (lf 3195139) (lf 8560118010396182773810) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188972292932182020) (lf 3195211) (lf 1098986069003436100) (lf 1188972292932182020)) (node (lf 12953444497) (lf 102260219002920) (lf 12953444497) (lf 12953444497)) (node (lf 59928551661581) (lf 122607492284428) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 882796790993436684) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182836931262867980292) (lf 3424633) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 12080283700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672078421) (lf 105014501408806) (lf 64327672078421) (lf 64327672078421)) (node (lf 9298276040563618513076) (lf 1044956066809085964) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736280084) (lf 123156241842260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 13690896460) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 1004413780866187334) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 7231952430489609371686) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30239724216359) (lf 10469310492) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 9298122896727891165262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 7969840217733447778360) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 8117540271112959230008) (lf 1204359)) (node (lf 57728185999399) (lf 113260167282716) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827461) (lf 7231970428395444469768) (lf 827461) (lf 827461))) (node (node (lf 5167620109) (lf 3424599) (lf 1098997064119713880) (lf 5167620109)) (node (lf 133602945179827) (lf 981896874993221672) (lf 133602945179827) (lf 133602945179827)) (node (lf 999912930287337614) (lf 120959097602060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 972875381952888844) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642899) (lf 1008895936393117712) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 1004418177570586674) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 8560090972305744085012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 221207) (lf 1116971880478474256) (lf 221207) (lf 221207)) (node (lf 103916399665309) (lf 119861129461846) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121531399715726983244) (lf 115455969452114) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007735) (lf 8560262118987189125158) (lf 1007735) (lf 1007735)))) (node (node (node (lf 565253) (lf 3211577) (lf 7969939299124273365052) (lf 565253)) (node (lf 129205167022219) (lf 1008892084881096732) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410282221707) (lf 74773166129160) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911015) (lf 7969939270536971042824) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 1080987063388209192) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513271052682756112) (lf 828743701672427540) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16577896691) (lf 945859281344233484) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416458889) (lf 11678277678) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184565) (lf 7527136375461634375738) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549304248486510676) (lf 122607895412792) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554777) (lf 7748515297854340235284) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1564823) (lf 136349106503696) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 8265069198701746569292) (lf 516143) (lf 516143)) (node (lf 1135028616763637916) (lf 127558314983528) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1126035162746568894) (lf 846770195682263082) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8117513256112264724548) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 98961684070440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 122604674187272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 891794094777597964) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 819754093865517108) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929206034056095482002) (lf 122605479493652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 108858899480588) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550643867) (lf 15033983072) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 119859653066816) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 1004413780731969604) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 9002983966861419020308) (lf 8389615675) (lf 8389615675))) (node (node (lf 1581217) (lf 1116971880478834704) (lf 1581217) (lf 1581217)) (node (lf 581699) (lf 8855446073854818779212) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 1098953083653816328) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 3244369) (lf 1044943972449714246) (lf 1138699)) (node (lf 12886327440) (lf 1135009369000722472) (lf 12886327440) (lf 12886327440)) (node (lf 120960038027460) (lf 122608163454988) (lf 120960038027460) (lf 120960038027460)) (node (lf 15772246187) (lf 1044926379994693644) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 1004403883382341674) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982748852) (lf 134148204101644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 103914386186389) (lf 702640709391581200) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 131955086458956) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294605) (lf 108858899685446) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329235005) (lf 828753598149492774) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 9298140911126400680014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 8117315064743311228936) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 7453367412465659838520) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 882806689282687032) (lf 155653)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 1008923970718318676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990819) (lf 7231889363602151653384) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3195219) (lf 8117540285406610391122) (lf 11476787339)) (node (lf 16107700368) (lf 13690830888) (lf 16107700368) (lf 16107700368)) (node (lf 1695823) (lf 108858027065356) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 882798990016725004) (lf 8389533805) (lf 8389533805))) (node (node (lf 12147990677) (lf 3416479) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 105014769844266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 747678909252026388) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719763613) (lf 8264843985735028801552) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 119860592590926) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 1004421477716131914) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 846767996659007526) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 990893080339775544) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 131951865233436) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979639883) (lf 9298276029010826690656) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455))) (node (node (lf 5301723143) (lf 3359067) (lf 5301723143) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 113255335444520) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583948877) (lf 127558314950668) (lf 7583948877) (lf 7583948877)) (node (lf 8855513644349823500462) (lf 882806686598234124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416376981) (lf 864780749122306076) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023593) (lf 113261912113206) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191327264458147414166) (lf 1099000916571226162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 7748461254658811691028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 123159932829786) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890977949) (lf 1004423677678944344) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 9003056034351061729318) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3440955) (lf 9002983988851651575868) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9298140883638609985564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 860288693024784392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 8560280116893024223240) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3309923) (lf 9731956873) (lf 9731956873)) (node (lf 4094074901) (lf 98967723868206) (lf 4094074901) (lf 4094074901)) (node (lf 63228026183699) (lf 1004410478975811604) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 1098981670956531724) (lf 16577880243) (lf 16577880243))) (node (node (lf 972865490509791368) (lf 1135007172595253302) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94902964506261946789871642) (lf 117660227125306) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354476007638) (lf 1004411581171810364) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 9002893894868871446548) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214830097) (lf 8855355968876922372112) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 981896874993287244) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 747672307484426248) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 972870985248866346) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 8560262135479863541828) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 864791188308672552) (lf 11745419407) (lf 11745419407)) (node (lf 7315497029) (lf 122605478772748) (lf 7315497029) (lf 7315497029)) (node (lf 136355549880548) (lf 1044916484389896204) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 14161436819) (lf 3178869) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296319124) (lf 7527109350565335220276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995625029) (lf 882796792805621798) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320629) (lf 1044950569250865164) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14698111115) (lf 112161125466188) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 9150503900445091135552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 990899676537126980) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 6789167522324991524902) (lf 16980599003) (lf 16980599003))) (node (node (lf 1368227) (lf 9298140877041540218896) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 7748299118475156291592) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9002956961756329164850) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 909828287046959160) (lf 155659)) (node (lf 1035927981531652258) (lf 7527109337371195686940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023109831) (lf 1135026961187029076) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 6936804508817045258248) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3375445) (lf 1044950569519480914) (lf 13624500363)) (node (lf 63225878470707) (lf 14630469672) (lf 63225878470707) (lf 63225878470707)) (node (lf 7449731143) (lf 122609103093772) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 990885382684229644) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 3359103) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 1008905279020630068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 1099000916034355242) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 765693307761541140) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615939732) (lf 837748699420753936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094074909) (lf 138552290541646) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057741) (lf 122609103372362) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000128732) (lf 8560172046994641551398) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 73733) (lf 3309875) (lf 1098979471933669432) (lf 73733)) (node (lf 7181033515) (lf 8043699236229295472668) (lf 7181033515) (lf 7181033515)) (node (lf 99740291179273090748661770) (lf 122607492390962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 8560172030501967134728) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3539291) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 123151745450024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583948817) (lf 134153237331980) (lf 7583948817) (lf 7583948817)) (node (lf 13577380161132323242088) (lf 990893079265738764) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14564139159) (lf 105564055535656) (lf 14564139159) (lf 14564139159)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1004413779926663224) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 828743702544842772) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1564833) (lf 112159850332176) (lf 1564833) (lf 1564833)) (node (lf 9298023808194401697948) (lf 131956428636256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890863261) (lf 122610042896472) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 7231952432688632627242) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1044938474891575356) (lf 4764803079)) (node (lf 7315365931) (lf 1135002771930857512) (lf 7315365931) (lf 7315365931)) (node (lf 1679437) (lf 1004411577682149384) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 1098953083654602760) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3539303) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447603) (lf 112161863598126) (lf 103916265447603) (lf 103916265447603)) (node (lf 102158438020456222074355730) (lf 945837291984273428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 972885277557686284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878685320413320) (lf 918839888039215168) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 1004421476776607804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521933528) (lf 8117513229723985657876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 11806492703664705601568) (lf 1135019264605585484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827031) (lf 882780298318807048) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 1098971775352274986) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 9003002007648207601732) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 1116992771199516712) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315496973) (lf 122606955347980) (lf 7315496973) (lf 7315496973)) (node (lf 7449960523) (lf 801731996492808204) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 864790090139303988) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1004418176765280294) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205941) (lf 1044953867785797644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51129237020685) (lf 1008919577168183374) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026805) (lf 8265123235300205346880) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029609626) (lf 107759388057668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 765703203366191142) (lf 16846250203) (lf 16846250203))) (node (node (lf 434181) (lf 783712100156768284) (lf 434181) (lf 434181)) (node (lf 11953868503918561476612) (lf 1135020364117213262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892581) (lf 666607518889443336) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1098976173398786098) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 8560235107285029503032) (lf 1204357)) (node (lf 3825541159) (lf 8265006121918684200988) (lf 3825541159) (lf 3825541159)) (node (lf 963883583311200390) (lf 1135043453861691476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 893029) (lf 8560117987306438590472) (lf 893029) (lf 893029))) (node (node (lf 1946296333) (lf 3539285) (lf 9003002018643323879512) (lf 1946296333)) (node (lf 11289920815357093109778) (lf 16912449576) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 131405532717199) (lf 118760074313740) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 828760191729549324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1499287) (lf 3539327) (lf 1499287) (lf 1499287)) (node (lf 31339772813353) (lf 9298167918430513791028) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1004410480989077554) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 270363) (lf 79170474672144) (lf 270363) (lf 270363)) (node (lf 106115557187765) (lf 16107044948) (lf 106115557187765) (lf 106115557187765)) (node (lf 51132995575837) (lf 990907373118521426) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 891803992932794406) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 9002893916859104002108) (lf 4630618117)) (node (lf 102816082649227) (lf 7896134290838605381660) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 120959097626716) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257863) (lf 9002902895471056437256) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (node (lf 4094074931) (lf 1117010363385823272) (lf 4094074931) (lf 4094074931)) (node (lf 7584096273) (lf 1004393986301149204) (lf 7584096273) (lf 7584096273)) (node (lf 7852679251) (lf 882808885621522444) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416360585) (lf 123156241842216) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 1116992771199762486) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 990893079467360312) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 8560136008302017871892) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1564827) (lf 119856431841296) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 138554572243056) (lf 532543) (lf 532543)) (node (lf 1008927827197264028) (lf 122610311331932) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 7231970447087142141994) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 8117477227315245695044) (lf 10134560903)) (node (lf 892941) (lf 12080021544) (lf 892941) (lf 892941)) (node (lf 5167996941) (lf 990866691188293640) (lf 5167996941) (lf 5167996941)) (node (lf 13282196226605860028456) (lf 828743699054886924) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 136351119769646) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 1098986069003108364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107389979) (lf 13825761358) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 113262583201856) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1099000917242314812) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121530463204868280) (lf 8117540251321749930004) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12953329821) (lf 981863889644453904) (lf 12953329821) (lf 12953329821)) (node (lf 12953526433) (lf 8265123241897275113548) (lf 12953526433) (lf 12953526433)) (node (lf 106390194929471084095537184) (lf 990866690986311688) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 828760195219259442) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9731907719) (lf 3293515) (lf 909835983628353606) (lf 9731907719)) (node (lf 16174817455) (lf 1008908577555300392) (lf 16174817455) (lf 16174817455)) (node (lf 59929625468941) (lf 105015708942348) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 891803990382395404) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076821) (lf 91266713640998) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863540) (lf 120953527566348) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85837127663781805736280076) (lf 136350381572180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 117661435084876) (lf 4094124085) (lf 4094124085)) (node (lf 53332555817037) (lf 1004418178912763974) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 7969822193439333613606) (lf 2072701) (lf 2072701))) (node (node (lf 30239321546759) (lf 918820090991149084) (lf 30239321546759) (lf 30239321546759)) (node (lf 125907840311429) (lf 8265123242996786741326) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 6936723444023752441864) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 8560262128882793775160) (lf 1335431)) (node (lf 57727112241161) (lf 10469670940) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 7969840191345168711688) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 1044956067077619804) (lf 81000833945388945089052676)) (node (lf 102816485367955) (lf 1008918473160097832) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998050958) (lf 120952655151116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 1044932977064558604) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 7527136373262611120182) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 1004421476105519154) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 801722104780570644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 221199) (lf 1134986279256391696) (lf 221199) (lf 221199)) (node (lf 139100906021045) (lf 123159664394326) (lf 139100906021045) (lf 139100906021045)) (node (lf 105180088500219139439820828) (lf 122609640243282) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007727) (lf 9002983976757023670310) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 9002956967253887303740) (lf 10000343173)) (node (lf 837765199679471754) (lf 1080949679992766492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 122604673400840) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781959) (lf 945830695786921992) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 4094107701) (lf 1117015860944044072) (lf 4094107701) (lf 4094107701)) (node (lf 1513271053890715664) (lf 1004403881905946644) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16846332147) (lf 972880879511109644) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563942537) (lf 837768497676632116) (lf 14563942537) (lf 14563942537)) (node (lf 16711622837) (lf 9298023806540972556346) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 1098983324787834936) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554745) (lf 7969876226739257507860) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826967) (lf 138548129792016) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 8855365009061525962828) (lf 1581247) (lf 1581247)) (node (lf 1135030266232406172) (lf 1099005865245966440) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067577) (lf 882798992701292586) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 8560235113882099269700) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 963869282075574312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 1098983321566609416) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465828) (lf 909808493555515404) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7896026217641687826484) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076883) (lf 1099000914557960212) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 990902974870536204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14698127515) (lf 16107462768) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 123158187999296) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 945863680263340100) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 9003001981259928535060) (lf 8255332443) (lf 8255332443))) (node (node (lf 1843361) (lf 1134986279256752144) (lf 1843361) (lf 1843361)) (node (lf 614467) (lf 9150593979034708475980) (lf 614467) (lf 614467)) (node (lf 123709958095008) (lf 6124985639985762959368) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178761) (lf 7969876243231931924530) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885787659) (lf 3260753) (lf 1098987168515063878) (lf 2885787659)) (node (lf 16107700398) (lf 12885426216) (lf 16107700398) (lf 16107700398)) (node (lf 13758972100) (lf 107764957872140) (lf 13758972100) (lf 13758972100)) (node (lf 1126030764498567338) (lf 91266713174028) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10182981059645553156100) (lf 3187075) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 882798991828877354) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 7231871355800711905300) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 7084252365015470014480) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107771) (lf 136353133035596) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605909) (lf 122608834936902) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 9002839861568947552294) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10847144912193109426215) (lf 1134992876326158364) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 125357547602052) (lf 8855446074954330406990) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 7748515317645549535288) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 9002893914660080746552) (lf 548869)) (node (lf 127005338427527) (lf 7600878299267658596380) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736546106338197510) (lf 1008926169741606996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8929278100447367282850) (lf 8560054936911655288840) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3277139) (lf 972892975481421906) (lf 13624270987)) (node (lf 1466419) (lf 13825065000) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 122608834625548) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 891806189405683724) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147925125) (lf 3441021) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 93465736896554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791))) (node (node (lf 121508719730837) (lf 783705503087001616) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575901) (lf 123159127523406) (lf 4362575901) (lf 4362575901)) (node (lf 53332555767885) (lf 1004423676739420234) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245757) (lf 9002857875967457067046) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3162419) (lf 9003002001051137835064) (lf 1089541)) (node (lf 10920940896786378440712) (lf 136349911810076) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 58829174300683) (lf 105012488036360) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986815079) (lf 7748515291257270468616) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301985295) (lf 3391835) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 1008919572671741992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5302231057) (lf 12818677772) (lf 5302231057) (lf 5302231057)) (node (lf 1974385) (lf 891813885987192844) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 918823944650850332) (lf 14563860629) (lf 14563860629)) (node (lf 11511056563710617616424) (lf 12214501430) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798002144061571222) (lf 1004406083345154104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 7969822183543728963604) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 139100905971869) (lf 131956025983066) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766861) (lf 1044953873624399960) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056439) (lf 1098969576329019430) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 8560280145480326545468) (lf 1006706695)) (node (lf 499755) (lf 9298167905236374257692) (lf 499755) (lf 499755)) (node (lf 8634004080183119200394) (lf 1004403881100640264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500754985) (lf 9003001974662858768392) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715081) (lf 3342691) (lf 10805715081) (lf 10805715081)) (node (lf 7852236853) (lf 810743596075876398) (lf 7852236853) (lf 7852236853)) (node (lf 102158438020456222141603906) (lf 891794096455729172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 891820483057057804) (lf 16846315731) (lf 16846315731))) (node (node (lf 972878685320429716) (lf 864793393975787578) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 94905178124558541550665770) (lf 123157785346106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1004413780195098684) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 891794097328144404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4362346525) (lf 9150503874056812068880) (lf 4362346525) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 1008918473160163404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778319) (lf 765686706262343688) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 9002983978956046925866) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3162439) (lf 972885278900027460) (lf 1122313)) (node (lf 16040452263) (lf 12214255656) (lf 16040452263) (lf 16040452263)) (node (lf 5167947789) (lf 105014500835340) (lf 5167947789) (lf 5167947789)) (node (lf 1925227) (lf 81371108376588) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 837768492375031860) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327672045651) (lf 1004410480183771174) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 115455969345548) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14698373275) (lf 1008918477656555596) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 9298077853035035983936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1004423676336767044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 6936741474914936373286) (lf 16980598971) (lf 16980598971))) (node (node (lf 1400995) (lf 8855446040869469945872) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 7969660047360073564168) (lf 942183) (lf 942183)) (node (lf 3440907) (lf 9002983983354093436978) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260709) (lf 9002920936257845018680) (lf 9518817189505810874372)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151111) (lf 1080987063388209236) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 7231952413996934955016) (lf 7047258181) (lf 7047258181))) (node (node (lf 909820593553129611) (lf 3391829) (lf 9003056058540317540434) (lf 909820593553129611)) (node (lf 11289668611578937106450) (lf 15033172008) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5302181903) (lf 115461539381260) (lf 5302181903) (lf 5302181903)) (node (lf 7584211023) (lf 1044928579017981964) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838921751) (lf 3383707) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1080962874132299828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 1004403883919212594) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282853224602) (lf 9664004112) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107765) (lf 14362001492) (lf 8389107765) (lf 8389107765)) (node (lf 53332555702301) (lf 1099000918181838922) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105000128700) (lf 882796793678037030) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7748515319844572790844) (lf 4630585349)) (node (lf 3959775243) (lf 8265060165114212745244) (lf 3959775243) (lf 3959775243)) (node (lf 99740291233316286277107722) (lf 107764958093380) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108203214782563847118569510) (lf 882780301003620360) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13892722831) (lf 3277149) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 136347495596072) (lf 1482805) (lf 1482805)) (node (lf 7584096333) (lf 134148203995148) (lf 7584096333) (lf 7584096333)) (node (lf 16175194345) (lf 1044936275599491084) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805747849) (lf 1335336) (lf 10805747849) (lf 10805747849)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1004418177973239864) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 9002839851673342902292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826977) (lf 113259361976336) (lf 1826977) (lf 1826977)) (node (lf 1135012671898730652) (lf 136354475212896) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218653) (lf 1098997069152944216) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 7969822195638356869162) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 9003056046445689634876) (lf 4764917767)) (node (lf 7315218445) (lf 819754091852234792) (lf 7315218445) (lf 7315218445)) (node (lf 5167996997) (lf 1004413776705437704) (lf 5167996997) (lf 5167996997)) (node (lf 13282160193960349040680) (lf 747678904554258444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5570207763) (lf 3178857) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 113261375242286) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 990899676335603724) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 918836584202731578) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 990895278490615868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 8560235087493820203028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6510092321) (lf 8855364976076177129488) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705568800) (lf 8043744298613848326220) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 891787497707765768) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 6936804531906789441586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 1044942872938086468) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 1135007169977434152) (lf 131403384938639) (lf 131403384938639)) (node (lf 59929625468997) (lf 105015306240012) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 828753594659684364) (lf 8255266891) (lf 8255266891))) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 1004421475300212774) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 118754504278028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85835946946058649289785356) (lf 1080977171206242382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575931) (lf 9150593972437638709312) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 122608700719172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 801732000385220646) (lf 16846250171) (lf 16846250171))) (node (node (lf 1315106070263562244) (lf 810733698323644444) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 11953940561512599404548) (lf 8265105228598277226574) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349)) (node (lf 3490067) (lf 7231970454783723536440) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 945857084065988664) (lf 1335429)) (node (lf 2751782921) (lf 9298023790048298139676) (lf 2751782921) (lf 2751782921)) (node (lf 1035941177349128326) (lf 8265123247394833252438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 828737105475076104) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3359063) (lf 1044953868054364248) (lf 42333143965709)) (node (lf 102816619602099) (lf 927853678659469352) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 118753631862796) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 846774590507466764) (lf 16175194319) (lf 16175194319))) (node (node (lf 1761431) (lf 10939924496) (lf 1761431) (lf 1761431)) (node (lf 66524279136309) (lf 7084387493895012302902) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415315) (lf 1004411580500721714) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 7748434233061047418900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270359) (lf 1008885487810969616) (lf 270359) (lf 270359)) (node (lf 106115557187741) (lf 16643981396) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 1004423677276291154) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 945847188461338662) (lf 1056879) (lf 1056879)))) (node (node (node (lf 172037) (lf 3506487) (lf 891816087560699964) (lf 172037)) (node (lf 129205167055019) (lf 963856087936303132) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 127556167467103) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257831) (lf 909801898767892488) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (node (lf 3557187605) (lf 1135024762163740712) (lf 3557187605) (lf 3557187605)) (node (lf 1513271053890732108) (lf 801722103908155412) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 7852679219) (lf 891816085010481164) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563844233) (lf 136350381572136) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498068) (lf 1044940129259290680) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 846758101054357524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1826971) (lf 123154966773776) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 138555109113976) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 1099000919389798492) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 7969840210036866383914) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 909834884116725828) (lf 11208302727)) (node (lf 1433647) (lf 918833285130780712) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1004423672310235144) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803303) (lf 846758097832804364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 81371108728852) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 909835981346619404) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537361555) (lf 14362894422) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393243) (lf 12885590080) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 1004411581708681284) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 8560262109091584475156) (lf 2056315) (lf 2056315))) (node (node (lf 15100813469) (lf 1008885487811330064) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305118368) (lf 8855419052257054507084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890961569) (lf 1044909887320064008) (lf 123709890961569) (lf 123709890961569)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 3178833) (lf 945864780647383110) (lf 9731907717)) (node (lf 16174669969) (lf 1080966172666970152) (lf 16174669969) (lf 16174669969)) (node (lf 121509793849541) (lf 122607894986764) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 909818389160312844) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981059645553156114) (lf 3473785) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 122606687453222) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498612) (lf 127550597431308) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 85837127663780156267462668) (lf 1080987066810892384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 119860458373196) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 1004421477447696454) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 8117396146029278461990) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 56628540153895) (lf 85767544438812) (lf 56628540153895) (lf 56628540153895)) (node (lf 125358017388738) (lf 8855419053356566134862) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 846777892263657528) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 972878681830260792) (lf 1204363)) (node (lf 3825541129) (lf 117658213859356) (lf 3825541129) (lf 3825541129)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 8560136001704948105224) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3211609) (lf 9003056064037875679324) (lf 3154255887)) (node (lf 133603213615283) (lf 1080976068271767592) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998018190) (lf 122610311200780) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 97863783038988) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 89620666974236) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 8265006136212335362102) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 1004423675128807474) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122665) (lf 9002812830075578630164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 778267) (lf 98965710602256) (lf 778267) (lf 778267)) (node (lf 139100906021021) (lf 131955757547606) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726917660) (lf 1098993770618060882) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007711) (lf 8560280133385698639910) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3309881) (lf 8117540273311982485564) (lf 13221568645)) (node (lf 1053944579064422562) (lf 1116978477548601372) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 1004384089891045384) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 9002956938666584981512) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973581) (lf 3539297) (lf 1140973581) (lf 1140973581)) (node (lf 3825639445) (lf 1135030259721961512) (lf 3825639445) (lf 3825639445)) (node (lf 1728595) (lf 846758100181942292) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 990895278289027084) (lf 16443662547) (lf 16443662547))) (node (node (lf 14564139169) (lf 12080930868) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 112162668904506) (lf 16711688377) (lf 16711688377)) (node (lf 15101272279) (lf 1099000916973879352) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 8117450179329202356244) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1564815) (lf 7600977371862391160848) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 9150512914241415659596) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 134148204101727) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 891806191956049962) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 945863681135755332) (lf 11208417415)) (node (lf 11745452199) (lf 981883680853491752) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 1099000913752653832) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957033582820) (lf 945837291111350284) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 8264961099116549947444) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369477) (lf 1004396186532397094) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 1044946171204288524) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627475) (lf 16644333688) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 131954281152576) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 1044916484659019796) (lf 8255135803) (lf 8255135803))) (node (node (lf 12953329809) (lf 8265105194513416765456) (lf 12953329809) (lf 12953329809)) (node (lf 680003) (lf 9298167931624653324364) (lf 680003) (lf 680003)) (node (lf 123709958062240) (lf 7231790284410349322248) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211529) (lf 882803390747803698) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3293521) (lf 945866979670638666) (lf 5033271307)) (node (lf 16107552912) (lf 918839882200645672) (lf 16107552912) (lf 16107552912)) (node (lf 14765629642) (lf 107758515421196) (lf 14765629642) (lf 14765629642)) (node (lf 7584194667) (lf 1098969576328445964) (lf 7584194667) (lf 7584194667))) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995510293) (lf 1004410480452206634) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 7748380189865518874644) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730843) (lf 85771570872336) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 138552156323916) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 1099000917913403462) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 7969840207837843128358) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10847144907794660253702) (lf 6862999529118679597084) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026932878448541828) (lf 9150593980134220103758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 747672312182259720) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 7969876246530466807864) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p37287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc28f7c0cf23691fd645987f501f1206e47a881aa367045c8d98144913b22f444e483591ea20d28f6c15b031147ae36e88e987e2218c4744f99819a46d277fceff1f3147a613080850481479e02d91e12251479631f86370e9d09be3dd826f0385478e03186410835478605a80b100490fc61ec83f0a3bf0f043858115061547762e087cd0ba926fe25789be9f133e2427084fb09ee3cea7c5c37123b13e267c484ef09d63cf27c4cf4b0a06416226bc3e709ad3c067c48f8b0a063c027c4c4fb09ee3bf277fd1dd1dfe140c7c451dd89de13ac77e51db870e47662c591aca3af071c1b8815102e54756277905aa0bb140c277905ca3a7059405481c2832f1f1c2e291d109822294453890f120a22d444c9159032e144245fc7c70a6a162c8e081c9117e05cc401c859100546b60e791aca3a305543af84c10a9d473e0ec8142a39b1d9c1b14ab38a6a14c455943fd807e0ff28e5c5cd0b9215128e4c6370cc1471e34a86930c0d47161e08115060d470e45c88f391ea23ca8e0c5c10392162c2ea51bf84be08fa8dec2670d5e09f28ddcf4520d2138c83051b99eba41b4276908aa36f1e9c3c651b587b200e407c916107e1135e36584d6a367173486291a10e2214a27cccf071f3213b47c851b199ba36842768d70a35f3ce481e84ed2069135e07284d6a35b17043e685d5224e2c828d5c3e50cf6181a1b2c3bf06c946a60d381b10285469e0d781bd0285469606d84d8a34746748d0c0570421467e2e585cd09a5467631f863b0f75466e0e88142a3330f9c06d84d6a32f1d9c1b2519587ce135a8c9c629009a19448c8c071231f23543f1c8b30fc546360ec814aa3170454186518987c618d420b518783ca18dc1065185877a076c1d183d6a307027c12e4367877e0d9a8c0c3bf0ece0d9a8bfc15b031d45f633d808d048545ee3de86d30f0145e630786509dbb1a8434e86068a77142c29d43ed87b20fb222ec9ad012a286222bcedd08ae3b3c22c8ef488af3b7422e84571da545de30783f088bb117476ecee11dba11bc764505588d6119c22a9054a2eb1e9c3a95173822e149a8b8c3bf0d7a1b041b4516f834e06c40a2516d8c260fca431c8b310c545ae0d381b1029545a687880f8a2cf22cc3fa51658d5e1eea8b1c78b0de9458643287f7909a1fda8afc5f70bf21dca8aec5ef0be21dca862c6412189456e0788172840f1eb43d4820704e1456629a85d4a2af0ef40f183d6879b1f041da81cf07120f328aac7c30795454e1ec84650c260fba8a8c4670182270a8a7c8270fe1453689687baa2970f8c2e785cd083545263a087ba904f23f441345df8b92078c2ef514783b2451605780c8a287087c10b8f72829b186430a9072829305240d4814ca283039426d42f187720bc289fc02f07de01b489ec7df10b944961da9124a27700bc1f7420f83ca018c133820ea2730bd486249bf896a12a44df5137909e207e487881ea26b06b40df80c8a26722dc3fdc9050ff544c60ed912f822e052a896c7630ec2181a895c6730d4944a60f2820ea18b0794862449d8b9e02e424e512790aa22ee45e88baa24b073c1e75123822a076c199814aa2431d7c0aa8348a23f0efc3b7911d8d261eea88dc5cb077e1dc43dd43fb80820fea88cc6cb01ca0aa20c9c6bb0c0e1c1c37b41918322069c0c951178576140c06680faa22b18440f751138c5a0144204511183b20322887c80d0fbf23fc3ef510d809a01c2885c7670f7544263b2878ca20f1f4442d4faf9f5e0924755510586a6070a881c62922031aac32750ff8e2a0484185487190e223f442d50fda03e095475550fb8032004c03c40238046004c1fe50f9825e048c0e150f78c2e00e428183f2a1eb13bc06780faa1e71c540908526a1e3203c3f9c8dd0fe543be39c87baa1db1cd4875c833121e23ba874c7650ad5439e2e485de800f114c00350e58e7e1eea06bc3e501ad438e09890d9824a070a06bc67b011a111a06ac0d701aa070a40ad0d910291276351849ca1a3173c35184a087f30f841fc50bb83d20b5c85d4007800e000c86850e1822a0cbc0a150df8b9e127240cc81910db22cc43650dd84be09fa433c8fd10e10ffe1f083fe8fa31f4443350db90ce436647e88cea19b0f8486650d7803e042286ac86910e5221e08b81c28faf1f5c44350d3800e0004314840691a319443eac7d511a120ae3eb882a90d31f5443450d18cd210b2414c3e107f9205e40b88ff1051433e47f8816a19b18841ff487581b204223edc7db10e9432e47e8814a193047408c8024a18f044c0888024a18b018c10850c38b9610cc24e50c19082243c4804b21876a0f32541c08504c20912532c2cf01b20aa237dc09501851bd637d85f10de90c4e532832106260c7c5364a6594ca2c8418a8a8294cb0c5c1918a6484d30794134823ca17f276c4eb853313a542f685e84dd09e23ff285ecfff09ca404285dc0d90d820aa285bc1d1022a052a7fdc15902ba112222dc45b201a11cc7fd445b88c2116c80250b5835606cc0c74fd79fae42dc85a50b99d2e0ae476250b785820ac47ed4fd7857a3f5a85ad0b51faf0b1c15a8fd6a16b3f3c15c8ff8a1672de425a89aca1632eb425889b8a15f12bc2528b86a15b016c02f81c2a157137c2788f4ca15300b401b80331b85429e8538eef08e2424a853c47308de3baa852c1cf0795) (ReplayFast.packedGroup 6 0x48d40ba48499002212291bc1510eb648dc0ba52918ca24a3e3ea885ca4c30efc930528d807a0154012528ba08a3ccc2819030a51300fc1fc52878cf6437a942c63d0831484e3b29212a5071fec0ba5281822a051a93fc5ef0bfa1bda93ec1d1031949ee3b18242a4f3187437b52778ae2484293ac5ab0bb949ce1999156a4e32c840ba926f90022152936d24107e149ae08b852a8543080c1508024a49f0544927526982ae0564012524f86fe493a17fc1c305fe09c28c0c15b2301499e31086f6a4cb1e9c3c852638e1a1eea930c76b06ca497e36287baa4bb1a4412d525b83aa45fa92cc65124af1f5440647db8fb61f9a92ac7650b461e4290fc38b243d494e3d78270a4a30544927c75b069549363108828910f1734443524b91962142916c10324594926115834aa48f14fc89752458eca057490952438b56479a920c81310c915460dc8142883f1d7c20f8550a47f4324186523d8ee215ba91dc115061548e645287f8a46f1e0c91ac803121548ce0aa875f069548c674582551f8948be0aa8550a45b03fc012522b835606e40a252298c6e489e02b9128a44b06e40a34837900220da911c6990d61488631b9128a43f1f0c590521d82ba15b290dc641083148660d980c8a42f1d642a85215909a2422909c4330ad948460ee85dca41f10cc24e41d783ae16b42ee520d82ce1dc42b6520b838e1f2c59052098fda2152903c5af23a548163e68b20a26744cc0ba520381d20512900c61d0cc147fe0a88174a3d71f3c42d51e783c217728e9c1d70bb9474602a8078a37f054c3ac84c10a9d46ee348825ca36718dc8d051a38c3e18d4330518b8fae21828c1c7590a9d45de0dc814aa2db232c45b515983ba439a8aac1d721cd44fe241847d086616da02ac05300aa070a007c00f0fcd44ee34b849ea23b185c8f551178d2e1ac2852c0e50d960aaa48ac01100360422137c3c304dd244e0f291b2832f1bfc0cb49118782462a487c1e5234524361ec913e920b07948f349039f1246ea47fc7c722b11bee0e286fa91fb172c8e948f58b864742476c02f22ed239e3b1911c91c307948df48df8776460a46ec3b522a922f61ec916c91670f6489d48ab8072445a1e7c3b5079d096e1dd825a88630f74218440387b6100a204c3db08110bce1dc82f284bb0eec12e425987760962216c3dd08590bbe1dc82ee868f0edc1a34859876a42921e5c3b507950f261da83c8878f0ed41e343ef87b20fba1f5c3d907d50fce1ec83f289930f7c264440587b61012203c3db080d102e1ed840a898f0f7c26344cd87be13322a8c5c30aa115362e1854c90af216442b484b90b2212a41cc8591071069645e81a481a722f40694893917a224a400c8bd1001213645e88aa8fdb22f43f64813909a204a3f4c84d0fd11f9642687e4905f2134417400f9166003a458c8b3116121fe459887e911322cc44448cd91c2237a412c8e110492076470881c918323d4460489191ea224244dc8f51135232e4828902914f2414453488f920a223a421c9051085230e48788c2914b243c4524897921e225a420c90f108120ce48788329193237447348af91ba22ba451c8dd114520f646e883c90f723b443d489f91fe227a43cc8ff10f120ee47f883a900f23f440347cf91fa1f3a441c8fd11051e9648a87a4918f24443d248c592261e92461c90d0f4918be466862e918323243174809919618ba2f5c8c30bd5201e46085ea8fdf231c2f547e7918a17aa0d2c80903491f6640381a481a71fbc06940838fce020a007c7d9001d1f4e3e9800e8f9f1f3c00751fd890611221a2c3b706890d261db834886970edc1a5454f8b86153a286c5c50a1914462e285108a1f171428745138b8a144a215c3dd085510be1ee842e88530f7421444cb87be132a2eac5c10ba942ae27c90aaa3d3079c8f451dd839e47728e6c3bf23990ff61f083fca1d3172c87451fb8f521e428d0c1e5234145ce2e69172a357079c8d55197877e465a8d2c3e72349461619c9184a273190489c51f98f9a4492103c0b5040d45063659140a1ef0f6487b5121876e4482889c3db22250fee1f083faa3ef187c4144271878609c2250c5cf094108f60f3823c8483079c120423f83ce08fa2b3c5cb0acd0fde1f083f688970f94225444587ca1112221c3e5088529960f48a648937173c24d44998b9e126224fc5cf093d0c261e08308861b0f04186430f87820c3a269c3e709a50da61df836886c70efc1b14361877e0d82108c1e5042108360f2820c84270794109424383ce090a134c08504d12a0e0f38a82854b07a415242a983d20aa226dc3e709b513561f384d484170794105441987c61062295c5cd0a5514a62e685288a4f1734293430787820c1a185c3c106150ab60f482ac854f07a415342ab83d20aaa122c1e70489106e1f1841a882f0f8c20b441387c6104a20ac3e30829111e1f2844688930f9422444d987ce1362291c5cd0a4514962e6852487af0ef41eb51f58d2e430a2b7c5cb0add15ae2e5856a8ad3172c2b4456d8b9615b27fdc3e51ff5176e2e485da8bb317242ec45dd8b9217728f1c3e323c5477e19b91dea33f0f9c8cf517d83ce45f2879c5cd21e544660f49118a1ff0f0487f4f9d80824332783c61d0de5083e320820e900b20140d24f019e023c1c7ce84f91f2147ce0bd81c2a3e300e41f85161a2c2)) (q (ReplayFast.packedGroup 6 0x8be06682b7046607e45648c7505b608bc6564ac998ce0bb456441f998ce0efc1e083c315b62b9c0fc8ac68467033415b861b007613b427f84f90a06323c64d8c95195a1afc1198c7515970b6c218c74922c508ce63382ed042a07bc40590cb104e219c149828f0bd2179c0fe8201046601140288c830a2a105426984850a8e154c2188c888463071c93840fb877e0ef4408880f22ce232407d932b0dbd08be066861b00760f6463383bf07861adc8b481ef159207d40fb81f3159608bc118800e8ffb05d439a88f30ff907e6119861b00760f640f981f9221d2b261df83c107862c641158ac8a2d303348b4537f81a24dfa1d6c78b07594dfe35c84ca8fdf4dec63c41fb98ce0efc1e181fb03f21fbc3e7866700f609129bec0cd01e54dee1298ca6a6f30bb4194537790ae23ea417c295105e1fba9afc7c90e6223ec42b83cea6631f241e751798a922c2a8a7c8650fee03d26b5c5ef0bfa1bc269bd14f0525342e0fe85e7052532864328c5d8fee03e2475c8eb0c3618546b54c518bf217c43304c4587e2462c26448eb91d631846228c7d18ce00ec10a82bf03de20448b39331191e033c27680f8988b31d41df83c10786329c129824b18f231ac166823d003e0a92475cc4518fa0f041df92a5059e0abc633803b18a223ac40981ef042a31d2628c3c1077e4a94157935f0be21acc2fc90bb266232846478cad09d61b7438c8660988b4cc463383bf0782086463e803b1a1642ec9af92a50d660abc16791151022203c40687e311921f546288c45009601c2628cc670c5619148bc81371a6d31166288c5d188a13ac36e4d9f8e461b72685cc6118fa342c01d8c670432445440888632662323c27683f09a1731f401d83d918ce18ac99883bf07820f0c15782c9054a0a9c00f86b30bfa1b041228d0b1b3e13b41f8885b100e08b41188acaa62718a4026864f00de12b42034c678f6e319c98950d580de463c3274007890e001c86a90d2a6eb31ac9a58c88a6e718a43275371a1aa10b29b7c6b105054db610685ed04164dae0088828a6d31afc8ca533fa67e07ba9b3c2c103dd4d9601783f1227a01ba3f3c86d0fcd4d8e112802f26c321943f28070a68708fc9a1823ca6bf0efc1e080d905594d762a984d29f33140c7cc535180764d440f75357809a4d5a622cc5d0e4631129adc72315f94d6601b821f25e14d5e11192f0a6ab17f43795353a4ae19329a8c80d0faa4c729a7d26d03dd4d361df83c10786082c00d82ad0bf208326dec02f009a36f29a5c3bf07864d2633d808d0489222644484c8a56700b415c9114a4b3495c3274c67a68e319a887c7cf101607ba878c61124b244526ded10f00e136be06682b721e1222644488109b4f4acc5c384a7136d34f63208063042534de69b8d3d1b5e1c8c6d34d3d8e561c946de4d379a6234dc3908d3ca68f0f041e19186a68b00dc15f90f0a68717dc00c8212a68301041fc533f9022218c1f743fb8c3e0fea99ec62908054cee28a933980b21062995c16b26554c4e1e183bd26251b6e40788c90db54cde0dd81ad02854cd601b80f8a667187c1fb5331877e0f04997c0e50d960ab2996c03f07fd4cae3ba83aea6531b0415353278e422bf2878c0f921e24452992c16d14054c8e314804d08114c8601b931f81f243c40f7531d8c5245e298dc51523314c6628a8cf38c6a1062633ccf304aa319a98bc52d02894c5631083fca6271ac413e53118c3e4c3e0208828a61b187c1fe530b8d7e4692984c74f02721d32983c3c107864c1602b820aa6074c0c574837315c54c0e1bc838516714c0642b87a4a5ff4bfc9808b87095a26da980c4b5095226ba97fc9b9171212ac5d6525f8d92497a97ec097038a05d23f8c7cf0fe203e297dc1b10add4be608b8144a5ef021c23e52f583a6063a979c02d043e186416092f180e24bbe88781eea5db012c0178071227a0fb2975c1670ee215aa8b6c7c122d94ba605480ab00494b9e0ac815725cb01dc03a8024a5c7077493a5209a4120f3a970c1e30bb94b7e389830ea5bb078487352db8e06043c1795251872608ac92852d9906a211296bc61b07e148de1bf9236919b4324012829906151ffe46687fea5ab2ecc2548b8aa5a712a45125133a2661752968d2d120521c9485152d18e421cac81645ffa2fa079c2b7808902c2090c2ff8024a59f048429552cd8dfe1cc2965c1570311037e07180df03854b262c6858f0aea2912963d23b022a0b4c0a352c58b1a163c2c38a4097ff0ce40a149e982b60e6c0c449d197fe27a425189d097ff12c42538bfea5870efc0ad81c2a583056c1b34beb93762ecc2568b8a93b72fac25589daa50f090434d9286a57f1a8c05c849ea53b043c94e52bd86de08ac91952bb896a2eba85fc0c1217d48160e7884384560dbc3af8155240a0d2c4218850a5234a441f752b9a26e096a8c0c39f23014ade0e79204a45f1d7c91752458b4e491295acbaf137612ac5c552b3894612c44d752b182b6465a957c6c10ded19960a9857f22b5198e33185ed0cc94aa6954816105494ab60258200a553446495482a6a55719e412147838eb21e0a954c6c90ad54a9e183870f055544861449120a54b036415252a3824214a2950c1170a5145b62ea916d0f014a7e17888390f494a7638182f0a53710ec0b2856ca53305840e152978ada4a560d990dea527) (q (ReplayFast.packedGroup 6 0x172c5208c0d0af2304a6ddc2551b754dd62e585cf268b023433d844aa6571b04155531388ee029296ac0c113014b4e3c585b6a59f1dd42db52b9a5aa2eba052c5cb0b9e111422180130bde0ffa050c0a1014a1f3a957c34d07554ab62e685cb1b994a7e1a683a8a51f11c41f95271842e4bb292ec79105b61e3290dc6c10df14866053925c913f227c42e51c3973a12ac5c1510fa2d2443a892c7cd224a45e60538691257145a63da86b0a21f17242e68b9d0b9a173c88784a91705443e2e68b9ea19f492c3c04f4990ca1f948864ef989be324c6edc5cd0b96376a72ec4eb1925396e35f919e9bb7036c26a4dd5992631cc6e6c3e72281370e16481ee9a17321c8f18c6899af016420a4cad9482326e2bb8a38992b1dc40b38366991f018c90d4c898b82162436888ff23861cc2641d2d3143531e6947864e98eb069c90c4c6f8c6e2c62635c2491c1131862fe824291cb0d348be488b80fa0fda444c74d102f1ebc358466f897e15c433747f18e4214da337c5670a92117c5e24421848217dc89441f78cf6112203ec03f0082009c00a8013002218841fa861f00fa108427781f71c9a09546ed41f78022004c00a8027084213bc3f8866f03ee3bea340c25f225107de2778609044617bc067824b04a63a4c762824306860d340fb8ea08cdf00440098015004e108427787f10bde18241118255019e009c0098251049241447e6824306860d347f681f78d720adc0fb829488431084323cf5f04aa3992210c4210c8d199e09f812d038510862f885ef0c1217b4210866f04aa3d8c7a486b50446199c2248447101620442a384850fa2220c3f18c5d1e8e106428484cd0182002c037466f87be01fc12a8f630d6a199c40588270d021794336866f0ce23c3440b8f1d0572034414a87cf0686012c122825f1e09205e7b18667101a1f5440590cb0446336466b83df050e205c0258ac90f9e0bac08682a9055a0d3417483110ca21c7c38d929e902f3d8c11186511e0a1c8c79682f505520b341288f368d03199c40588670d6a01fc1ef88070c523d1c20b848508aa10b2333c22311164acc78e442384be0902210c5ef1cce39a4333880b21961a0203ec5ef0c1217b40138015002600441ef842300fa191c2108e671cd21ad4333880b0fa2219c44188171cba19a440386291cb6105c20c84850a12132400684530859205e22484470a8e12142638c5d0a12106472d46818446092c728824104ae097c727862b009607fa333c2230be2094c95991151cae394c12582af102e3942210c5f10bde18242f683df0cce3d8c35a82230d023d1c0268b7308421f7404c806e884318a43e8880718ba108424284471e911a0611186b5083214244448f1d111631844058f4911061a04224488984461ad406888892565222e88a825104920abc79b8f0d102f0d3415546818a8e131a323cded04aa370a03ec5ef0c1217b40138013002201f440b86b5019e0f7c1648c6b1bb2191c26484cb0a12151c20c84491b9e374431486690a9217ac6ea88c90fe61b7c87a877502d616ea323c2c911161f5c441881311ca445436f86dd0c8e1a042f54c6b859231ac44587f721ea026c5b94c6b84aa1ad406784cb0a8e112471b8c6188aa2dca62ec629009a101a58cc2f504212b9e3b3878e959318ac956407d80fa205c6ed4ac78c52194203ec0cf0be218242f68027002a0f7c3338e4d04464d148168ac71fda4c7c15782c505520aac82882eb05ea0d347d38fcd0c56012c03e8201219e1f4a563c223019e009c00886b9056e07bc4058811101a1f4444187e30faa13242848419262641f240bc22315111fbe17a82a888471fbc21187f1a146095477c4423819e17bc2f68027002600442118e491dee0b2440b86b5019e009c00980110992132c28485470832112483d9081009a01fc3f844238d6a033c2f785ed0cce375c1648ac70fe22b24265854708923b7c2118b7295930b2440b4ac7819e013476c84190a12205c26447f18592033c1ef87f0902f317444547ef9ebe3994333c46d16e50eb608b8524851b1bbc3c7428b8e2a4b3a119c033005a3732117c2d7255d07e63d681b518de07e415a82b118f231d41178139193632541198c8f261615b420e93750496329a119c4f10c3600ec653823308de4dfc8c583f28467329c2a4824b26e907de0fb81ee83f34dec63c822f19360b7c30d803b18ce08cc9ba828d191e1afc0fc84f1192a04e498d8c7519060bb410a862d00a207bc10090cf101907e61df83c115b62b9c14581f8851b139406881f88467326c3d681b5083a15b49858c8f09ca45e2117c2df077e0ef40c383ac83fb154c8d241fb8f920f2c9bb8730801f003c63e41f7904e202a0fac1f5101607bc2f185e10526205c0fe41f5a196209c685400f8fde23ac63381bb035a00ec30d8c6f18c20adc066822f18d6003c63a82ed042a07bc40590cb104e0a4c2f386b30d720804647804500a2320c0a383bf0786145420c91950bee007c122400f801e13fc27c8503193632545658cac81f70b6c37a400f91d631bc1178c6b019a0adc30d803b07b2319c1df83c10786003c65682db15b62b9c563828d03e607bc405881303f5003e4758c6f045e31ac9a59375019a0adc30d803b07b2319c1df83c107861adc07d81ef047a08fc03d8667194e003c22c847d1661003e0fa81f7001d) (ReplayFast.packedGroup 6 0x30c45e987490c421bdc36091ef856e345a618c2c90fe718a431586450fe647bc677814118824b3c314862b27122f4c31292f119d21fcc2f085e70b9a172c015938f10162044413916718624e7c9c3932709a94e7e06784ef01f14e3e11181eea71318a431591ef19de4e043f9532780360842618c2eb05ea345c0668292985717342e78c3123c630aa967c13917ad47be314862b23de2f4c390852d0f6219143a693890fe64b3c5eb8135155e088c62052cf8c5218ac8f78bd30a5a4b3c3f9862501d206f40d78145065e4c9a99ac057163147be314862b23de396c9c351efa3de4e249c7862b0c52310431093890bc21914016822303de20448b387e300e2002c99a930f17ad4e3e3f986290c56179c312864526f633a48d0805716320bac68b80d1052620b48b39335271704d45eb51ef9f3a4e243f985e10c8a47bc5eb82dd15e54e26314862b27124e2c5e953898c5218ac32284e109f64e249c3538b8c5218ac3228e5b270e138c69547f38c5218ac32287f31a554e266ed8bd699c3345c8f18ce08fe706f40d787f301d2051a3f9c7f326124d3a9c3c5cd0b9e33b48f18d74a69f18ac31486451a554c2607491a68fe74c24956862926f635d409b8d73269e00dc06785e10c8a03e43f98861270e0fc47ce53878f624c549c3534f8c5218ac27684ef1f3a4c545e95309a61206f43d8830b0c5218ac31291a7264f4dec8d08ce8a61306f43d8830b0c5618a467185e10c4a088409b8c41005a07bc40887e325e233a4038804504214bc62e685cf082531062e685cf189a478c62052cf8d9e18a431587b10c8a1d349938cee9a570f746854ce38b9a173c69591e319c5342e2e685cf1a154a3e10c82231881440601d934ea17f42fc15882bd1a2142fe69382b51a1d34263f2886e99ab2f942c48bfa9853012c9784bd787ba31925e4cc6d26ea323251ac2a906d1278e6c685491b3922762c28591180d0f761ee87d3a6ea1c7e12a82491a111b6e24393908cdb05ac967447b8c1e0fba212c5cd0b9e01340258d7d23c633da1eec42507ba095423d82511aa511ee6ed8d9d194a00cc0e085c90b9a06bc3d885cb030e1c6c6e086b50b6e1dd4124847b0cda04e409a874d1b5a316c06484e1217d11ee306836b055e0b6469d847b0e461b6a38dc1870b92172c969466d9a7632943d88dc10e9e1c8c2a5c2c115f9131609c8d4c88f706f43d882af222a088410c822319f6349c6718c4705a6015c12f830b0415117e0e787cd079e449c8ee43dd9996117c1ee446187a20a1222fcca50f6a173c2438cdb0d621aac5c443dd99963294664845f19b6173c2e691e3196a4dec61f804b043a00a49c78ccf00fe0f746b9860b0cd21184467910088c31f3c262880688bf33249bd8c3f194a1ed40e081af0b96032466d86b101821aac4f14425994a17340d781b70b9e11ec2308cd51996062c66e860d0fa6331401a84fd251e21943f28bc9084a33248f1937b196a30fc025821d00e1109666e8cd5198a13f43068035251e216c433845f00fe06bc0db818b0a5a1094243842a884b35cc27e860d006a4a3c43088c910b61f441ee8c290b9a16fc2e585490a96333c1f3914119721adc5eb871b0e3e201c3368425118a227451a850d0a22013c2034a358b9217342e78bef0af228d26b9c5cd0b9e18ac3148cb523c633225ebc6b70db21ddc66d4bc999ba335466284fd194a17243d885cb19a21d343908bc918151f4e3e98ca4979330442bc8a3e93b7289c2bc8bae8fa71f4c6678549038206bc2e589db19924dec61f80c91ae5276e2e585cf090e2e123e9c07f07ba17342e5919f09aa17e42f880cb00360ff48a58c3f199200a4243804d0fa621a462e446188f611844ed8bd717921ec49c44bc99bb61ec42e5874d17924c242a484dd18154c262e48da109e6174c6084bc98b9636c46c984e717912f5e230847b13b6376c6278bd69ae703044da4bd78b9217342e58d731b62368426e8bd69ae732943908d9309ce35ca627c7192395276e6528d8f189e276c39187211a5a04e46c24c4f8f624c224edcd8f1bb6360427381c10b9206bc2e78c4f1b0a304409b80c913b5313e6ed852d189d3e762e685cf0c5618a467391e31aad33be2e685cf19de478c6bb4bd78a92301c2998c0297a717342e78cf923c635fa5e4c5491815278606c82aa88c3361c23f8ddb1b2e32943da85cd0b9636d423086b10d562f5c5e984c1179111ee4f08f9d08f619be12a8db488f74e2c72d87ab08f64e54337939d84aa36729cdc5c90b9615fc2c58bd48cdf1394337539584aa35ba9c5c2551b193e7623f8f9c9ae715240e085c9035e172c2e78be5180e174c24384ab1aee4e2c4ea4c4f838217242e681af1b0236146c384dd0ba630142858d7326f603249ca8c4e93c3396c0e081af036e172c66a8ccb0316333c2a489e1147213946629315187e0324060898293c3332c66a8e5b199e15243d5809513c211fc33749e19cb6333c0e085c9035e172c272858b198a278431083fd01914e6636080d905ae0aaa9cbd0bb1a454e5606089d6a727174c602539180a218b4203538f8b9a172c26a919f003617e48a547d991361f629c6c05922954e2e9bd80c8a71304e49c3c74f23954e163bb8c0ca7074dfc8d393818e92472a9bfc621261d4dee2e685cf19ad36ee2548c08994b36ec6524a418b92)))) (q (q (ReplayFast.packedGroup 6 0x46d266fc0fd01ea0abc06580cd18ae346c36082a9057e0bd46974c8d8666051a62bc5cd0b961afc26d47d981d210c43ec47498e92313e72d8d5e8e931d2431384311ac6142c07788c58b9a2e3a3a4c4311ac6189c3228bd71bb6357c28586111ac6189c2e485cd0e92312c111802d173a2e3c29a91928e93358c2e687b10c8a04d43a98d290e56088455a4431886223143a48d6e981f1b04379474988622314322874913b30f74640474988622314308862718ae440c46b88130fe600dc67191151a520adc3a48c4f1a29231662b86270f6a17242e7864513b2013467f80ef0056231430586b122061aac46a8be9181e1f8c255806e918b33fc4ec931518ae03bc0748627038206bc0db80c91a3e121c6469313031632ac4628db4991b337c6464d1f808e17242e78c5d17ce272c3e884b5119e18443274cff8c8a33ae9bf8bd699cf4dd41258c6c93b34c5432289d907ba30f24ecd31501de191462d91690d5607042e481af0b9e2fa460784ab0192276266fc0c1132932b66568a3a98af10c43f9822119ce03bc66f8ceb262a03a40d781b7044630f462383d10e920b6c67091631886062c62b82b7264933ae1108d29044605046254ce78c8a0f745eb813918ed337e218822319fe4c546a18251190110c6218822119be10c4695864507ba31ec1298caa99bf10c43228ce719be33ac68f8ce7086234ae30780ef00720fc4432881319c5347e09b8bd699bf189c3078645005e337c1ee8bd7195636f40f782b1049631cc636834d2731337e01786270c1e337a675c60f0c8a30f41ee803119c603bc9364ce7844210c6218860f0fe619146738ceb0e9204e45eb80ef019e347c6958141236a088c15b8c429a570b6c6204d1f99d6339c111814119ff31241288c3c99df097c1a692270bee08fa673cce719d731dc12a8d3a99cf00ec30787f30c8a1d2409c8bd701de0fc4432881303de0abc15b8ce719d609540a08c5a99d731cc2138c3c99cf00ec30786270c8a04e45eb8cdf81de3d241f844318c1e396c3f9864519260f7401880ef07e221944098ce71a5e1d2466f864507ba00c421881ee99bf396c1118cde99cf19141ee80310c1e03bc1f88865102608840188ce3857e07ba218c2af056e10c468d4cdf8282314a627c2d108631eac0db86c105ea338415482a707a2006c2184c4187a23382415c85d0faa440a3f9c64510561fca2dcc7750b7123160b692d4905703bc31385cf105633ac2438b8090574dd466f8c69049e33da3f9c3dd18d11c9e2858b8e834b03d429d872702a607240d2848d1189174e2e98a3a884f1eac0db805705ea2c641a0820b0bf20a9c1e884268d670f441a044318416109e12f836681df189c07784271cb61acc15782c5057e10c46af8d290fe6138c0a08d628863396c27c84ff09da364c6cb8d4b086234ba3f9ce5b006e18446af8c4b1a8613a411191931ace1c648b146b3884e00dc30880ef0c4e1acc3f9935718951fce72d80370c2213b49ab8c528d67109c72d86110c4e17242e686b309f213b46c981411a5e08849a887190a891ace2138e5b006e18440778d5f09c6358c0a08d29044207bc627880d0faa18440238650884f00dc30880ef0c4e0f6c02385cd0b96173c3f98ce71ae20b242778d5f07ce450426a919f1a2a032c00f801b0bf21acc2fe844b1ab6109c62591a105d644a4149882b0bd6097c3388cfe8fe7184407780e90c4e0f6c02385cd0b96173c28191b119f20f9c8a084d5233e3494065801f003617e435985fd056e112c6c787f305260bac10844278c220f6c026938f10161f443e78807084e31723f9c82b0bd619a46e040ef81de17c48cf86210fe613bc5e940ef87fa03ba5e9ccb1112709546e047f3a73a324a077c6270fe603bc282cc3d04aa316a077c0e921524c4c1f4804d0ae20f6c0238611044644348c987dd0fca1f7c38c87d111ae203462e84090c9e4e3c29886ff0f8a0abc16482c5057e03bc39887cf11f2224c28284c3100e109c6c791631a8d1fce5e987f309d2314c3088223005a013403887e511ae440c6ce47f398ae184411187f30fca235c8818db497a70f842e685cb0b9e450472d84d5233e007c2fe844b1882140462f8d251b1e1844111802d056e121c5e981ee988336dc62b8d871a3e088c24392b317a7317443688108fe7315c015910c8fb306f40d781448c4f191469585cd0b9e189c3f9938709de13b45e987d923c6339c3108c31a6d610523f9c5cd0b9613548cf801b0bf2452c3ecc7d91a15189e31387f3188200b4111861118624c7a313c0cf019a189c9c386cb009130c66188cef05920afc5e9938119c5338617a834098631fcc0748c2b835e06f498b47f39a164dec3ecc2551af903ce408916701e5189e2e685cb0196033c26d93868a27033c27180f8899713bc36e40478c4a18ac314804718824e349a7862b0c52011c62087f30c4a33a415b82bf00924cd46714047808e14b403381bd035e480c9a740478c5218ac3228cef26124b3c314862b008e30c45e940498b9a173c67040478c5218ac6779309027235cc9938f9d005e30ac31385e10bce16fc72d938709da033c1f8885b10ca220c3fb87e50992132c07a8153044601cc03881c50092011c3ec8512a6134d3c0339308a64f1fcc314862b264e338c15f934ea64f1914967862525e21fcc15786290c56) (q (ReplayFast.packedGroup 6 0x4b72a0ec6310cbd506e00e8416a833050c080810725d1505e0808142a7f70cbc9fd48dd838e0e2c46e93770e6150562fc85fd0d49231e2e3841f0ebe231aa09c30b06120474894541186c64c241b2540f82c6090291ac597246945ee3de81c922f5456e0a8837722b550360f281e9061145ee1c885910da645ec2ea540b8f520e9c3c7540992021e02463c8a7118d501e318865a8fb31a7c3ec47318f7a1b4439854059ea2137c7a1540385b21e3aa00c5270a46047c20b53ff87ce0f8c29153fd8f5e045c2a0874d0d7e149a9fdc29b24751e563af81550a9d1cde35f86f68e671cdc3ca8732a7f305740c553f786e61d6c9fac6d10f0125f60e4897ca7e71b5c0788506a7e31b543698ab0a2f722e445b88f311961cc43cd917aa79f14a49e78522a7df021412053ed976e2e6436a8afe97c32f8436a8b06a7d715bc0d8852aa46b1e0491a8172a7d31b5c57e53e78da61b4452d53e589462d529f1c39514e14f861a6823ea7bf007c00d80baa7bb0a5c87f53db82420c3a9ecc1e324e9443e2e884b1221d4f5e08785109a130cd43a7406f9a1201ba9eac395055a0b929e9c39907460aaa9e8c591071621629e7c11b09b147fe0e4837b23fd4bbe41a82f280d74bbc035518f809a463c9b9445b81c2070a22cc45b1d623a9422c8ea8886317d42f98430a79b059c0af84d8a79700ec0198ed2a793048418653c78c4212029e2c03b03dd4f0e01680331bb14f061cf8790a5b74a8c82b50eda1da4b6a9c9c0e127254efe0e3838b11b94ef64538850a777037c26c53b982a64a4c3c153b78e96198a2b6d39d0ad906561a682e482f303c40bbc177032a05e2146c7a905194ed607888bea7670d341d753b18ae2120a4ccc99913264ebe2548996a75b017c10853ab867e198a9d4c6850d0e2dfa9d3c5a70f194e960b38368a747018c8945379a27a01ca4f3c05f26f1273e4e789e7094627129d0c3cb26ee1cd29cfc70119114e760b3815d07614e6e030851d08314e4e1a782aaa71f1ef43698730a7131bd4311537985f608429acc141025214a29abc85b0fa210229a8c3530485449e06c82a890b347748938858a31f463c037534f8e46426a996c02f26594cd602c9188a65b01bc89e88b2a64f0374154532583a6062298fc059082d4c768be847c852b1adc066829498f331e41f7531780320902984c08904810a860f482a09b3f19cc8fe48eb8c1a367a0fcc8eb03f14b56307910099131ef46444daf806e36ba967c2bf26b14b1e19792c6832f14cc0cb490fa60e243a5f4c0e117d120ae0e4882aa56718449c74ce3806e338a8f8c60f23e1442e1df910aa207182c8814bff83b62ffa20fc155083d46fe2bf91be91ff170447f52a38c36480a905c38724154a662ca939a959308745644233807608ca936c53f0bb1487e0e3921ea427169c909524783ba491a476c3d911d921663e6885899e302bc89d47f38fe633c2901c03b07dd467e1d583b302b60da28a0c60f1165443e54b84ab15393fae27c83f09f3b185c1f84f498aa6112272ec0d5021136f621b80b3093536de38a92a29b6b18743a291c89b4b18c431987ba9b2f1b0416886f69b0f085415893788d0318dc3404d738c3e4cb2644c53519110bc638082f09acf16948e94d63974a26d42558b849ab705742b54d478f5e1ea436691c69a87018420a4d2b836206a40c54d1f8ce6112a66fc5a909b131f631c841698af01740e14c4f83a602ac0e141ff8c5607fa622cc451fd60b2478d4c4585720adc7b041f983f231f2616d19d215a08425f4c1b7036a28f692f82aa9467173c05781c2905715e42ea42cb85120b2a3ecc69b0c0d1d762d084330e9317740d381ab0ada1ea486f471d83c6176a2e9c08b0ab6112229dc1d911fa4b942e59298899307541eb4431a18e050a213c33d028d100e27184fb09f2313c6b840eb9cba3202050cd8f26ea3432027c627035e06dc3228431009e028464c83dd01d203bc075818b0c8a0f746d2816d0f6a17242e78a3b14661ac42548a3c81d71ed42e78645262636142018dac8143013c72d86270f6a173c32280a101d6324c6cb83dd262603bc6c08d9d08071ac424386ab17d103ae31386450a16443a050c6270142137428585c90b9a4e4a050c5711cb617240d781b70c8a324c1ee816d01d203bc0c585d2809f10c4322804f07ba32640508645009e2f5c6ed83dd0e92183c3138c7319263be435c80d10a1600ec62240a18c4e10c43a48645009e2f5c3f990bb05ea376c3d886450ea6183c0508dad1a6600ec110882b22a502863da85c90b9e191435880a101971cac95c40a18f6a191435885cd1a5e34ec28586ab173d013e3a4860f08621fcc077803907e221943fb88130fb2013c95686c10142032c0678cdf01d644541108d2f05ea069616882a8814303bc307803907e221743ea80e90fe6189c8da82af1a8606f40d78d2a809f109c3a480ef0c1e00e41f88861114621943fb885b014246d405080ef0c4e0adc02740a18196315c68f404f985a220c3e883db008e17342df85cb1cb6346c285853b0806102429c8b9b09921c74050804f0eba0692213c0ef0e92183c218842719fe3472213c7f30fb21d2407784310c4e183c01c83f110ba1f549568d93019e46d415782bf1a66109c38c8d4383d64c72695c719084e051a68fc0cf019a346a67fc0cd056e) (ReplayFast.packedGroup 6 0x413c10c8f86966f41c410c8f9091d3427c10c8fa08dc3185c01c850311d21b82463c8c728fa2cdc8c64fc5a4623f1259bd47d118e24dc0ec8144926f1ea416e9402918f537c35786990d2e1a343d78b3703be520c49b81e12486479c2d180c90ae251f405594d129320c346fe88c6926f537c3578b372906077c34c86970d2a1ebca3e81d928b60324a4c80ab286e49aca6883e71bfa24dca0c4b37a9be1abc34c86970d1a49742b882d128fe078492185a30192526413c80ab29a2507c1978b37118d51fe09c8c7528fe537c34c81d90d5e49741978f7f05a252648c2852d16722cdc2b894faa8ff0e9c9924b37a8fe392258fcb1f06320c9459b4dfb9bf6088c10b8f9e9eff18ec1064e1d9efe085c70e4e0d9ee2085c70654fd94fa2a4c18d8a66a8c31edc3d7926b0a8a51842ab8886a9f729f48d68a8ea8ff51fc6e354f984a23a42534caa114fe0c6c53454f784c609f2a7ad4f5043e08546ff54f59c2e085c7bd54f39d6209247d9547f84aa51faa07ce41043237e2168c7a90cea50941ce82d1281d371e12a8dc6a8ff085ca3f54f184923db2764c45308da11947644fc59f8a09247774e49a9e23e8c10b8e48a9e3088c10c8dfea9df51f48c654ed950e2a3c2548a90a9d702b40644b6f94fa0e1c4f94b1f96de0c7458f4a81950229ac18d8abca917522c5bd54e989c613d48454f4d89f613cc2708f4ca9cf13ec6ef54e584a2091c7354fb79d7a09247db4dfb9bf6086472254dfa30a537aa71c2171cf5077e0ef83a307ad538610f82171ef9537ea6f827c9baf371410c8dd6a9bf02b488854dd9e463cbc2758f24a9b7033c27691b4a9b30ba417a82e6a9af13ac88e4e278c22428a6fed4d71c4e088410a8dfc9c4f389c70a54d7843e088c10b8f78a9ab113c2328e36a9a7184430a861b20dd534631d9128a65b18ec13391289c4f08646f94def9bde140c27690189bdf401c2778ffc9bcb389c6ef8de509d637ba713ce270a0613b471f4e279c6213bc713406b842e01aa703c465265937c670382191be11b7e35a86de9c3f534470f82191be9534610b82231f0547ae06791eaa99f1bac33053a1864a4e82a66cb95170212a45c954cb8c922ebaa64c53117393dd670882171ee949ae9358544a9731a8ca5c54c796fa53161928b52a9871bbca61428d8f521e3c14694c38dce471aa51c371294524de4998935126e14d44998935125a247c7c5892aa88342bca2092b8a9832a4c559cab31511231e5428a93149229f45438a7114ce2a343e483bb118d52fe2a18662a15f42bc5d654bd89462e22a5dca93151214d454754b9a30a09f2a5bcb5316e6476c50c4f6b8446085c7b54dc78496371aa3fc24b1cd53f2e1248fca98d731ac6ec406b809601aa14fc675047e0a7c3035231849648c2819c7af28fd01ae016806a92eb3ef4123903292e7431c0a5497192ea25cc2998970a96b137c27b8e3ea6f322cc0179378a96752cc26f84f7212152ce84d84eb210d518e0f49462a96301340258e74a8c34694a3094a8a95f00e4281911c85a30b443c754ad8d965182a55c61503dd01ce0168072a9530b843c582e49f5b092c7d654a58dde188a59cd4a5141e0dec59c525d8f524972a53c579178950660ec80c928fa5062a52c38706de282aa4cc7a9019231d405494352931528e0a88230a943071ca2c549f8a8a45aaa4ec1430292045c2a2549b9d6211548065499873a0d9aa4bc2552051211e3d4878f05c21b9c22d4825908e209490c549584aa3b027ddcec304923eeaa36c7c928da0f3a59dc37b1675524e3db87b52923037c26a548f8dfe4e829ddc7b70f6a4eeaa46cf4d09d63cfaa42cb5d290a2d7aa45c4a916e1522637582e8a90f2cac59684a9164942be8578b78a90b12a45aa429f873a0a7ca0754838f5e5206375874ea8ff1bac3a8540fa39a503c8cb547d835206e406452bd968e2e9495e8ad2a5ab13dc96a547b8eb2054c2c2854e88b7116c1565479855a0b9aa3bc53f21cd51d636b916c909706c40dc808f218d1e961db8701062e0a243d2883910960d26178819b069151ce17285f10559415636885350b1245b222bd05508ad51c61bc8b3aa8df12ac5aa546da6ee1ccaa35d0a5051551a60288200a8cf1fdc46b4bfd894e2ff2966d3772599519629f81469f9f3c8415b8fcea8c7116c012546181ca1362a2fc5a30f1951766d389aca8b704148cd54598e020c6c9d05457881e0192a2ac35905c54fae3d487af27d5514e0198e6088b71edc3da80dd08b551463e483caa89f0dcc505544d8dee1e32a25c6390835512636082a8a88f02bc24d53a18f924e827c9c04d00963e4aa22caff15f215dc57b4fdda0d20ae47ee42458cea0912a1fc5790b162e424b0c6390825256e2f6943e92af25844ad853312ad510e5ac8b610a622d5aa20c53316ea128c5c1543f8bde1a92a1ec5990b0a2f5256ec6ff15b94cb6309932ca85b1edc3d487b52859443e3398446918f1c044634993a21e50f44c951058f6e1ed4a1293ef220950f62518990a877004400980baa87303841a782a4a86f017420b54358cea0902a19c289253950c62c78a98a6b34c7c9ac542f8112070aa16d19d042550ae5d98533173d505e8639417004950a630284d8868b21241a253e596ba4f945a95427839a4e7aa12c675047d508e3d4878ea8430e0c332541f8a86))) (q (ReplayFast.packedGroup 6 0x1eeaa8ac70d0f761b1c2954bcb979a2c043698bcaaa274a8c42f84b6aa2318dc10850c18f7a1d6c92790c10f01543e25e885f90f6217aa84c6bd0d761eeaa81c2db0e8e458a966c1cb0f924b341e754fd838a0e4c04a8174a3771d9c1b4477d8eb215f43be4d3383960dbc59040a7814e46ea698cd331a62070a348c69103e6237aa7dc1dd21fe14fc87985db0b4652b2a7bc7fb10a20f1aa6fc7070e0a181a19dc33b297d4086808902109d63ffaa67c11503ba1c2c8ef8337028e4e643a854c9867a198aa61c337122152fe1d084c89a0b09541248d04a9731b8c3a654a99fa20ae481054a58e1214a2a49c39b2581520e2f685f128024f3c26c801b082d51862098961281718f43dd53fb8bde17f4a0553f1a7e24fea959d303256551368b7818aa883150c2ed541b820603fc1e191e103860564916540b8ec651329fdcafd155e1b5c56153c983ca09c29ddc4ad15e14ee68be8270a747112c3b18790a4a7494c187533f8bda20a202ec05d08294b1e0e58b20a5672d8c1b68b4ca56304540a140f3806e03cc0f7525d839651b28f5c5ed22f33ebc24c50578d7e134a7b0cf6120e140ce2fd941aa02f09c41404feb9fd62ba41c48afe9fd70e041c78b629f6301e40298059093d3ebe20c805d21bd3dde02c8078966707141c9809527712c7633b844295ab0e8419c84c894d31ea43584a138cb2195c8964965a2f24ada027c04f194903f60ee854321cd03de30d84ed019e4c82002c0fd000a03da4afc6350cbd09ae135909e92af162c2b98a12929b00ac7f541978ae6065a49bc02d2565236e38793fa918f1c549e448478c824e8a3fac39f2561116e06787f485ff0f0c17f429f8f5218c4301878e851b0a343db87a90f6a1ebc22d9033053e4594331429f853e0f8446387b5051a116c0ec88db2066077c3db87af25ba03144238c7d25420ff42fa8f7701aa43e497280891f8a249ea8494c9175e14bc5d0429f8f52231c3da828d08b6076446d890f2066077c3db87af25ba0a7c0628847089a120c23e8c7d0b4e0f949508d1f292601ec010808d011643e459787af254240cc3ba82af126e530c7d748db8f521ebc91d8115258e051c16b878e853f231c03a828d08b640cc0ef87af265a24444238c7d165e1ebc95090fd124e0084819895712d61dd415794a528821a5434c829f11b5249e81987af254225ac3ba82af28821a64a1a88db91b653ca423c6a30d2e09f222dc45b108e1abca5f46e794d2249c3738b64924f0c641928b32908f1ebc463828d03be0314063845b2486479c2d18075265a244429f94930f6e1ed409581c3026e01dca4192890eea0abca54892700f6058c0458089108e3b2499f82d518fa2cbc49bc8db15a9249ea3183e51d92254a22dc8c7018e031414687af026e01d4996891108b618c43578f770cbd1b9e18e8b1c88b71ebc14688c7018e01d49968911026e03147bb83fd051a231c06280c70f5e01d49968911026e1edc3da812b038601dc0ef87a90dce502c3c6845b0116059423e85b48dcf520c3738927090611f49189460924f520c2a286e7026e3ddc3db87b50256070c29687a90f5e24dc34b895f18fa3b24295946107ce4eec3c894c302ba0dac4938967129a47644b24937965e24da22dc7a908b5180e37794ce88b71e3c172839d08b6180ca314b2fa9fa2cbc18e832516353ebea868fae965f2cbc18c8b609f5b4ae419294849eef17c437782e905ca0e7422d4f65844208547cd497188da114c75448db92e2182c35588db0d163a1433595031ec9236e46d886325463eb2764cec920ad2b568048f2d205a405c81490051ef60f6c02880390a0647ac8f849719d5e093c7d8496b92d611942368ea492d740142338eb092bf1a5c1f2910f0042530a49bc27d29ee257c22c893712d5257e35183e529be443a49bd4f30d5653fa421c15d25e91a8610c8f7c85a33ddc10c9022851b1a8434a88c70d2e1a643d782d110861bac16d814126b24b747e28957051a53244af4843867a1ea43c7839d28161a8434c82d124ba1a54463869704f21ebc0a0935925ba24dc2d38fc5288653245138ad516962ebc5d481c7108524de3db88c702521ed40ec80c503861a843d7814125ba1a5c34a935928161a64168925d126e3f1403b83f912e216d27ddd4991f751a86a5c925d118e1ebc63e86a10dde1b9c375918502824a8496e83fd04fa53dca7d94411f891a864638c7d0f521ebc3c783a30d4200fc0a0833d2542543c92183f8aa1f53dc7e2950da5725326a8485352991542e318861f0cbd1a863d4878f07461a8413e550997262e5c2998b8e8d431ea43c782cd0746502c463925d126e1ebc35080c729ee0504094833d26b2198ca528fc50f6e1ed405681c325ba54244b8c95712e154263d487af0b6a524c36694fa92e314ec2ab940312e1541e25784a512d93a1612a824b1d09541640d8852aa0708647d0549984a65262a80c673088553fe12a824b1d1d25ae4b589691db93f2e7e58ef6a0af53fc22a846720ad53fe769844f1dc153ee2d3847d07ca347ca6fc0211db9526612a824b1d0551fe7c282192099511e5488a8f095e2a1263ec05918f9506609481c2a807240c7c484f909be3d4a99fc69f2672511a918c63909224c7a84fc05729a1423e2c1858f180d3e8630d803b267d3b2e2778eca9ec3423c2768f609f0f) (q (ReplayFast.packedGroup 6 0x16746bd850109e6139c66c8dab2636366a211c2510846354415782c90572336469080d905560d341248d068b3f1f8c039407d8b3e187c37086ad0bde11b42348453193a322c1fc801300fa3d2464846ad8d5a32a22cfc62f02d617bc2e385c30b82113425b859b110221f423f8813115e1e8c6548db30b3e167436b84228f47170c2e08255193a1ddc2cf46e18b8e54e2317c61f0be218242f6862f19521aac3708015008200fc03e8c63187632441648223232a24dc405880d0fa21f5499e8655190a1c8428a8c968dc332a435585c70b86170437083f9089a12dc43b88810fa2219c409933d2a8a24dc6428c8b18764c7c91884330d622e9a370c2c918c60abc15c810901b231c2317c2550c5e1134356c46b1b6611546c583f90bde004c03e8f491b3518be12a85c70b8218bc40588110fa221fc99e84b91af602f40608c59007e3dda317c60904aa00cc2e385c104a214dc6a88d3907a218bc43b84b9096e02f435382848c5f17bc433807b1b16108c15782c9057233643178d208cff124ca1b44238066445412482191a0e33d404684228b5b16b4034462f808221d22d6c61f194609546dc459b8b8617042d485ad174914e66b6846d18fd14de1109366812714fc8ac406980d231fc12a8d6c810711a46b64069995e17c430480690106024c01c853708c613f406983eb10b60f6444184c68a6f17c43048db319a6119417980d310ee21e46d187d110ba4cf41f58d7909d64c6c6ca40938be218248c5809307b20fbc8a9842b88c636ca1ecc85b10ba1f4443c933d05e636cc6cd8d7b08c613f46d5851509a60d2e2e385c5034611e42198be285e7171c2e084650d5612da049c5c50b8213dc390809307e10a461648936834717145e1408380d232bc2f886090b8e17040418467006a034c8c583ef10b621743e8886710f24cf403d84b70d56366c6bd8d8b1b56154c28a84d2810701a40418cae81a717142e084f70e420fac049c89f0a6d020e2f886090b8e170465484650d5612dc43b88790fa2217499e90f707d613dc27586fa80f7171c2e18dbe80d332bc03d842b012601a462c8255187501a642e88790b8e17042cd8465097212dc060885b10ce5514304802f231617c404180691f420b2464887ff18c5020e43282530ae2218445187f70c121e840cf81990f3217142e080830a060b2496786850dc21ab429c87fc8107171442d87d10b8e101443395450c1200bc8c588650fca17c445592f300e2085c3f588450b8a1f442e3840504a6209c1ec86090f461e843cf819f0342020c125867f0696201c148862f10720bca041c5c50fa2171c20288672a8a18248c583d90f461e840cf81a10346092c33f8083100e1f3c0698808915717143e885c7080a219caa28609005e462c3f283d90be21e8c3d092f300e2085c460867f100e1fae35b87eb19221ffe0fe8c8a8fd7331c65d8cb7227232ca37dcc9118c6321498d8c968d5b140c164800485231adc15c82908b375544a9a80c1195110ae304842b005e22cc8a995508857316401d915281272184457809318b2315423284fd0855024e42d87d10be218242e385c5005e462c04984f709fa140c6d18d9519a64c6ca9b8d788127182443088af0f46170c0cf81990f32170404986fb2aa236cca9a95130b361674060877b02de1ffc35646fb90c222bc232842b2a9e030464e409390ba21e443088af0c12171c2e0809308ca10acaa784b7017a1a9c12982c91a9e3e8410f84611a69024e2e185c12aa236cca9a95130592166c05e86a71f421dec10f8d5108c234e203dccaf00f6119404985f390b64a8a049c883012613ac263409380f6119443395450be2182404981370be60fac37d88608be713dc27e85f28df722bc45185c50b8214e421585f39b4636440fe8d828857170c2e09548812701ec23295332a6a544c951886504a6218445787f70d4e019c2e1819f0332068c2e0825501861fac3fd86850126318c281859b02ea0012049c2c1059232fc2308cba80f7019c30487a30b8e170c0cc81a30f3200ec8c595512a6a4a8ca89885b10ca219c3fb87d11b36555403d8cd90d5a238c3f680c30df6024c1248251115610ac6838d511a4223946c5407b987217d42f985c70b8616fc01e80db004a01ec21595531b1555562e385c5008a01642028d7aaaa7022c04390f8a31713ac8c55533817a54cc2329534aa6702f430485c70b8200ecaa8953307dd55462338ca8a3170fc48c584c78b86171435a84c6aa9f171c2e084b910be0faaaa6c2c92955552e02b8680aa931ddc2cd554784462a12aa2c5c70b8619a4214533d8b8e171499e5543807e01e2aa0c22119c554fe28a8b8e9b7f01fc2154caf9b7e0954657553d81b60092a9dc5c10b8e2e1aa9ccb7b222e2dc2a9bc04d080954d62e385c1254654ce42f84b8aa27171c2e09512aa6300bc9b0d36107dd54be2ab84d909aa54b638692a0a6c7012c9b1545d8a8252926d3d45d1b4e2de42558b70a69350949a490deaa571b8c37487d8aa530f0438587ba83ef02340fb551d80c65472a93c3a70f25549632c86570c0d548e384874eaa431a5c2ee81ab093d42b68568212aa3f0b2415c8f14aa3b190420b551b8e2214a2955c355255554662fb85ef0cc1493e92f82a690930544927884925f94fb69f693e915e61b4c5cb53e98da24fa2a8bc6c70d86) (ReplayFast.packedGroup 6 0x1ee3f887fd0e92034c03485c1098e175c1f1807b21be1a2c0d989790eca15ba03dc7fd01a61d243f8856900f601a42e086971762169c1fb8b79283a1de23f8c7490b8a17045ce8caf0fe21b443a485c10a822eba2b4c5670ad21ea494a47ff82ce48f23fec7492a751fc63a482f28fd70ff423e47a3899e1f623a4c0fd0e911de66c4844f1ad11d2629f85c50e9212e42d18b8f0f4632bc36887788f4717145d047798b8a2e8a3a4c53f0b8617145cd80d30e9214fc65785c70b8a2f8c2e385c517e21b448848bf28d17126486f8515081a06cc1ec856e8baf4fac24c43d98ed21db430340db8d2e437a069c68b0a7e036c03483f701b617041ec80d3195e1de43d185c70b82036c5dd85c317aa11044b3868b01a60f940348caf0b7e14542688561099e2f1c3ec85d709fa127c6698c35193a06ac0579151251a31523d1cbc709d613f46ca4779995e034c06d83d90b82170c5ea8d651ada1ddc8848bde87b31de423483d88ef3036c03483f701a61ab237dc0830d5b35942328db28107118c041468b898e034c90845398b8a03f45d040db8b8e171429c80db0866034c3458bf1195e44245f986d117c51a2e2e285c10b8e03f45f7453981b610cc2e385390d1614f45c5468b8b8e170406d8433170d175e28185011ac914e606d85c10b8e10cc29f80d3195e14e48848c008a73170421985c70da22f9a06dc4b90a7e170c2e08c070b82170c65780db183e1b5458986d11842034c296807b230a14e45b6459d815e127a29cc5c10b861e840cc879306d64e8455c40db8a8212e2069ccaf0b8617142e080d301b614e460b85ab1806306c36880fd183114e62e385c50b8216842198bee81b7034c2e185c5098e036c5cd44c78b8a17045ce40db81a6171c2e28b8301a6036c2a9806907ee131c65785590b4614e434b80fd280d14e62df85c5093e06fc3dd873f171e2e8c3688ba0898f01ec65785c51b3235a42758b8e81b7034c2e285c1098e2e742ad85590aa6034c03d8069195e16fc2eb83f70a72124c248859d27364ce40e18c2f01b600bc613459d8b7e18d431e8c370f7514e62df841328c218d461b44c781a612e62e185c5173512de2e185c11749108e3d784910a55034e069834b8b86170429f8ba481a714fc06940db8c2e462c61940d3995e01a403d80d301b60d2c2a982f309d6366c23285c116f10d2e2ac855307ca171c2df85c10b42169c219896d17ce300428184eb0dae36646cd8c33199a2c2420287790696352206dc5590aa6034c1f2807b00d232bc2e385bf0b82036c23b85a10b4e10cc6b48c2f1aba35b44b68be7180213bc3bc84050dae330c6a08b0906970b4c3668da50c0d036e29f80db0ab6154c069807b00d232bc1fb8d691aba13bc66184230a720d2a211cc2f07ca17042a08133110e124c93589590809036e06d82f2880b18cc386860685e717045c940db8ab201ec03485bf0a7a0fdc6b48c2f1b4a1982069c0d30aa610e421f85f701b632bc1a5846d08ca01a4179434b8b8e17045dd85a30a7a2ee45e086d1177d036e0348caf0b8e17146cd83f71ada185c27584c7110a21a48c58001005e101462c931f1af5034e657842301a601a403d8db907ee35b406d85c30b8255445ea40d3995e108c33986770bee01a406983f70695108e2e385c30b8210d45fa853d0b562f945fc86d117f50d2e353807b00d232bc2e185bf069614f432d8c371ad21eec2328517178a13ac6cc434b8b8617043438bd481a701a42e385c30b82034c5fa843517aa119423682f387ee31fa069c0d301b714f4a8c40d38ce619dc03d8069195e171c2e185bf186e1ac43dd8c0917ee145c21a8d9907ee13ac6b4407b81b632bc03d80d305e631fa03ec6ab00f90bce12a807a8347097c42340db80f632bc03483fd07ee113412a860d096e30ea069c60d08ca0bcc069887710f21f4442e933d21ee0fac8a988b309d600d42ce407b995e18340d1844d00f635b40698dab069613f428184eb1b6633646cd80db0a2a35ec99e87d110b6480a06dc0db0b8a170426a85a117390d2e3068d6d089a034c6d585c50b820fac42d87d111064cf42638d7b1b361454211834b0b423012211c5c30b8a300a03dcca900f6108c6d581a3089a01a465785c70b8a17041fe8c59018212e443b87d111064c8c2638d7b2a7e366a03dcca900d20ff462c81a3089a32bc2e385c1018212e443b886700f6362c23b88291b6601042808cd88847068c2268069195e171c2e0842309e636cc23b8ca91b1601ec43988790d1612e2211c1a3089a01a465785c70b82108c450887b097232a4345c0c107fa3162317c87b10d50f662358ca88347068c03483f6834732bc30685c30b8a35b46548467006a034c2f2918b07de36ac6c58d9b10b6068c3e88db3267a154c6bd8515179d068e30680d30b8615c427e83eb03460f642678bc48bcb00d403d887107dd167664886fb190a30ec2fc859c8b5b0b0c475459da676325a25bc2230d56171c2e084b7110221e443f881311b2235449b86550c9e1b4c2f2868a80fb171c2e084532a8a12dc43c887280d316b4657807d00d1166e34b8fb0884717142e087f080fb17c42f7862f00fa1aac211844d0d59108e2e185c10846166c5bc85a516ed108e654816b0b8617046d9859d084611fc5bc8d6716ed16762e185c1101620443e888b1267a))))) (q (q (q (ReplayFast.packedGroup 6 0x49a23cfd51f1fc20adc7a247998c26183c30b90a28e933ffc80884ed1e4d1c7623684651d991bee2fb85ef0cb51b860f393c88d731c2c18546ad85320c1a354d26903111a367428fbd04923b4a345c3bf07820b3c152468388ce118c77a466f8e8a4802332c03d1cba05f487c46038c063d6483384ed210d180ea0284f909c6417a2f5c11507821eec2f589108be704541e08715118e1eec2f5c30f065e0d745f445db94562f342c88bc686931d142a243478b9a173c0cc42f18c6e197a165c487150d068625a8aa682c319bc64f410d821a3c7c2758f16821b140c2768fe481cf058407340f5862e0a243ad87bd0da60d24480877f01ea2114125834681eb1b4c3ad87bd05120c5c1a489010efe1e042b8870111de1cbc305864510620b2c9c7852d006e03a415782eb0e3220d417782f1043218ac08581a1021a1e9434686a901ea176c38e834103ba051a07ac4f50b2203d4a33864e8bb71ac455d4349906621041a445c7908e02e4a8e45c58b2207248b645c38afa23d22e0c57f0cca48e447a4569914e2262267c2df05b6051a266c1c92265066631a841280d30664266853f0b8a171c0348b82899b45640cc44b982ca133a211c11707cf07440a242f383a2062a0cfd2930f010666034953a80fb07842ed407b8f02492ca28406980f601a4179407b8b8a01a45c7853f22aa177c03e92110ae201a42e18a1d17222d5c3ae85a316e601ec5cc407d80d214fc96e89b080d3108c908842300d201f42e185c50b462e6a034c5c500d201f45d14069884601f42e284b91ace287c2119159084612e43ae84cd0b2e01a41f387190de21bd403e86cf0f421e7c0cf81990f3217142968569096e236c59485bf16b20ce48ab836b0f022424400817508da119c6b645bf863623722b4c42309721d7403e85c516e91336034861d222e108c03e85c509721d745d18b750b8a13343418b9e899b01a431084cc897301f425c453987fe3b2228ec1670ee20d92263c33f092f076c1eb442b9216215c59043e787ce108e03e84c687cf01f429c40838c6a4ce203ec0830b86170403e8ba487c71874358407d80fa06aca3b408380fa06aca3b808286974ddc3974083810601f41a583e307ce126421f83e50e2206fc2df80692a1202bc03485c112b2181c30e86b116f226dc2598bac87cf1e9c28f877887c706fc0dc85bf0f760f9c1f1840d092617044ac83d90fe22de21f3c52b0abe12621a5c07d037e16fc03480832a1206e40d9844d08661d74909849907c610341a585410e121eec293876d0aaa10ac23c434b80d21bd437882af0c3a1ac4034861d0c4217045d78bad069635b46dc86491f410d2e034861d0c421aac2f98d68810701f40dc87af092e14a42a087af00fa06e424b852b00d21afc24a81b30106484c378862108f9020e3d7807d0372125c29580690d7e0f9c2948495015e14fc2e08b790d2e17043f887d912ee12cc48d407d810617ac1a585c100fa108c86f407d80fa0d2c2f580830c06103c28e851500d217043458b790d2e1ea4248856f02c205942b486a307c6169c37a85e5004a041c23e9315228e2ffc141468b8a8201f2301c5c10936108e2198b78810711341a58069096e045c041849b093e108c2a986fa810701a422684b7069601f428d808309221e8a041c08321bd17962fa86050de1020e2df80830bca1eec2ac86ac8bd714fc03e45e5985e119461c44cdaaa235b225bc62107ed10ae3108829002e181a1a5c34b00f9034630e86f080fb12dc03e90df086617941fb842b00fa437c21985e5099a01a423280d0899b127c20690df087e10cc1f280690b7e170426689510c0e1a2c35d81bb0a4d13361f286bf0aa6181c2ec896681a3437c219849f07ee10341f285bf185e3584a84868b235607940f48cfd19ca344c335861501a2357428f855f0f7503462df8c2f2a12170c2e283df09ba1ae40688d65099a15643eb87bb0bd61c2431586f70de2180c6b445e580d21704310861d0d6210ac2f28d690d5645645d645e580d21884215861d0b8211943708b790d5617646d4855309be3662215cd6d1b56137c2788d9b0aa636ca03ec0690b821a5c3a485e50c42187403e84330aa617645d68b79101210ac6b6480988ca1aac6b445e580d21d2435f87af27fe1a6c34f88090c0d01f603486210c3a1fc42f285f31ab201f46b445f38be655146c486ab2a2517ce43385f28bcb1fc403486210c12362c6b685e519511fc603486210f471e8c6c5844f1ad91d263d787f10e9120263d78017101211341ff883921ce06a429484911d9120e62e08958901317044a8875d12b11a2e1ec87bb21be1c3421f860680f7067c3cc868a80d301a403d91588f47114c2328d588baf0cfc14144cf82c20092034c5c70b822e1c2eb807b00d216fc2e087a307ce131c26789590fb2202428f840d07b2181c21f90df037e1eea404c7d90932127c21f81b92a36181a3fec69728391e8e2e285c1173a175c03d87490f461ebc3f8c7a909224bec29347a3822e01ec3a4840d07c6175c03485c10a4e1e9c386877921be10fc4ac86068ef306cc249856e8e93149429181b90f5e127a1e5d26f07951a2e1c580970461175e03d84b7a2b212da03dc7490b86170403d8ba481a706cc2b7407b8ffa034c3a4807b0bae0f9c03485c1098e25643d145d78b8a170424c85151739) (ReplayFast.packedGroup 6 0x16a43f549519ef608648144947802e169c49d80ad0dc20a3492587a90f6a09cc1e187910752074c3f5c15d1a6a032200bc0210c0224ec9d0844b08fa17d400b88288a7324ec9d085f50042180429c895103c202b48f385a108961fac064492386d6375c491892506f6251a491c36f070e248a9e8c94f06fa251a6ebc1e903ce0d841b181b30f521b824a8c93b12a214e24aec5a1089525469d0895112aa245c256895c92a34e842fa80210c0207940f380170d3209c40d585dd0b42112c414847c8a7324ec29c8950906b20d46eb53c99cde085c6e44539a74214e29e2c21529e514e630085f50042111c00b8538a74302e435186e08ad315a447a45c38e06170a9cec5850f014d562a09354a497059c925469d8d3a09c29c7c33f06721bd29b3c3e103b2040c97480c8a6ab1c24950811703b609e419f9131028e00f47bb534f87c2284c8b24f1f8f4e0e5478f8364a6931a8c887533d874a1e42035c61b00d54c6e12f827ca62f1cec3dd530b9762288c2c28ba4a5f7323c96ccd4912214a5634c87a4a52718ac30882190ca1453e3d7874c8c871c1c3214fe18072033c8a783f097e72e445a18b99171e0de459349039f12240c5f98fe0a19f1f0c86783c8a5170f843b5876f2a49416e27b84e120b549be27984f109ba4182931c57f0b2e162c61049ab8392071c0e289aaa49707a40f3877106d148e605c9238a47b02e419f9239815e09ea91ac3e1037202cc05b814b115e051a86dc33f05092e762a18b9c8fb71c0c86d44298fb610a28adc58b22b5371e6e38c6a907720ec40652318e160c322eac7c10ba9484e1cb84c8911f1b5419092cc9043141c4478820a407076c199839907ad3b8e04a8ee292a71c0418b873087cb1304288819b23050f861f083e512a523660a98583070e23622e1d0db0ad2170a8f9c3711641159e2d08566a1b713049eb4f0fa1b62b1a415c7c710553c2678482b91e1d462e1cb9086a2ff0f447dd516d89c6416a80cc4dd1e75229e1c588a6993b327427b84df203145860e8818922a306c40a351398f860f22899c1c702a605ca3c0c7590f861e02890c215187508c604a8230a21309dc03c5101836e1eea868c61b2789421e0ad836081e7033c079505f858e0b147ad50358bbe16da455c33705510c2614b8309060e1e9c4554f9b842e3e6a808c7a70ea13ffe31694689fcb0f141424fe19eb613b48444fdb8f4e1e3a5f9c52d28052fc65f98bf09f7b0bf41084fb9874a131a7bcc33922ad20d611194e287cb0f9441a4f318732131a78fc1a707ad3c4e0ea83a507ad2ca604b8b2887c30f841f2847c9b7f03c436b92349b730774a204db3a10a418c27590949b5736ac824824b1f7136ae12382531f9136a634b84989b4702e48684d9b83a204140c64d9983a245fa6cad32b214a03848744d91866a1c2c1e0830b061206f408e932d0f75362e3ac91bf0f7a1b4445294089b134d040c54d83866e4a020cac19505d135ee0e892c29af307449fc4d6d8b2e28ba6b4ccdf0315109e08b8541084d35963b284d89ac30054009817f02d1357661a90a523bd35663dd855f17f1217e42f84ba9aa34e741ab915e9a9f4f444f94d498c7a1c5499c4d4183e63de269cc333238934d687c818a9a430ccc4634d1394e203d454a4d0789522a1a67ec53f0bbd28e62ba858f0b0e28e267ac5a708953396045844a99b318f4384933899a716342c38ab098fb1a5c63e4931926624c42c38934999b3d6c15c8f18998f154c2db48598af2216255dc5ef26a92aa655484ab1575330e07290f2997f0afc27c8c3a8d7f1afc26c4cbb810a021c33e4cb78f5e1d4a659c6e30dd2181a657d34f212d32a69458ca399463cc427b8f38994713e427d9034993f0f0c058808b03852ad629a852f156932767fe84e1200d325e7a284f31e7d32466488f5909ee3d8a648c4f90a06426a645c67906c9321631e8709083531fe233803507dd31c62368e728fe31fc477b87f108ca3b42631c7090a4d31667a084fb20e12a9e2538aa698ab00d4307862b18f130ee30d910098731a5ca25488b91160fe261bc0af01b530d608b87090a82149a619c637184d2b5e18e8ad6985f14f496e4c27822a4eb260fd1610009306e38a93da9833076c958437986f20a2489092d92539305e2ad816898131964a6f4bfb811a19ec1204bf9aa2e136232dc5f90be2196a5fbc6210df12fd62a984d897e70ae416382c91e252fc65f882b7058a3f6a5f8cf39056a3c7a5f0c2af27e12f3e19782e097971c2ca614bc18a621cd25ced4cf052e477a594c15106fe05d2584c697081e127a4bcd46b21fd24de11e80b32691242e2f785fd0df123ae01c8ca091cb173493148e3a4be0ab246ecfd715f9236604d82309183099489448b381aa042409391f291630d3c15648af807a54f2455c1b106c9229e3e181530b0a08c2451c4330b4e1a5c94b48a18ae24b8244fc5ed0bf21be244cc20d041617dc98b40f586f203d2442c5b12a4d220e11e8085285d220619a887d8e161d4a439c55509a521c66f794dc90d74f9c531480990123bec2328ed490d32f2c9f48be0908b52b414548398c92089a41ac3e11d9120c623584691da52026233846d20e51fc6233846d20dd1f5e77b87231df51e963d7909f061917961238e9085c71794171468388ca1a0a3d1d4ad26160b8a3d0c0e32852)) (q (ReplayFast.packedGroup 6 0x2c4c0f58ab893c703a41ee8cb105624e6463947d38a6204e46c947b58b9a172460e853109e630943a38da08ef7346c2858d16831b1f4c2b881af036e06346ed92f50b92278c54d8d4b16061ed4609838f07121dec58689eb16d12c0e2e485cb18420e3c1c4877b16262db44f5cda105ba52fa3dac5c90b9e15f460089eb095a308c5818d81090e35d43da83470d612c0e9ba8d01049a367254dc7d3036e15c497a89e30b922e4c4f189e50b92172c2e7857d1ac527962e485cd0b96307461084c11825278e2e789e30ae615dc5f684ab13b9278e2e585cf13c612ac66a49e393aa16244f247d38ae21eac3c844718b96173c6dd8be4814b15c43d580a50f1a5012052c5cb0b9a415c2e485cb014a11c45ea85498a921f4c12a89e28a9332ac649824b0a922f223f5cd850a92364a238c0a50ae206dc2e5847117b21fac2e580a51606501c2b981eb15352c0e58185731601501605285c90b962f64a028bd4a80f07ac54c540597be15f45e34bd9a80a16242b98bd8945b500c5188577145950165e685771789500e2bc859117b14ffe1648da0a53311d466e82b9197111d616482b71a4911c605285cb25321146228858b294d1146516857314550296052846908a23632052c0a508e235bc23a8c8088e311bc2388caaa53317242e59299147628bc2bd8a42a53317242e59299124a2f1a8e0c53523814fe619b870b17961d4c31b92272252052485b8914a7ef0fe41fb80110bda105a78fc5a323cd245e3d7869f0d3624269f38750920f539448b43e5a89e283a196c909109a241c44d83e483530cb478f81a906154fc677d8fcd84923f329f5c089027650629f3c6ed0dca181a9edc6310c3e4dac20b4f0f845e2f2c85d411ba6460894787400b8016046c29252498c3a1d1c6074c9582ce1dc464a836517f644643ff425b84b61e7492453d79d660ae474a4f1185923c429d3c765274d4f4638487509e7f3d548558f3ea4971614925492f927e24ba499c93f12654f163a39278965307142cc8b28904b08ac4129250a6cf16a40ae9366a77f187437c53af95ea2be42978af298af018462b4b338b0a2cca9d0d15b03154e763d4928b0d614d9e0e9818aa5d307448d48188a5cf0aac7eb52e583e2467431b804ea56f02dc0125281865e4a02946c5cb0b4e43bc8db87baa0ab073482a526983a206c40c4524b82a6460c9de93bea47f211c916c49d2a39478625693ae8017148c6db870d05510006000800b01f11f9e3f38406925b24fc49651c78cb24a2c1ec81688be706dc2f951bb92f25474463518b8f5e1d3a659c0ff26cd195631b81e50c3a43bca8486790c0d194e32a85e10ca500ae01580708c7318e4a0545698ad21f6a1f0c3e1196530261f08c088f430f843d048af87c222ba1ecc3e107b110161f0840489730f8425c46a987c21aa28adc3e124d1284e1f08a12a29b0f84a6f513987c2506a896c3e1247d44161f0952aa2030f84a92497387c225ca864c3e128c5212e1f0884aa18f0f84a0b47d987c21f6229dc3e10a75351e1f08d46a11f0f84972505b87c24b9a814c3e125d123361f088cc9ed70f849164edd87c23b72150c3e105413d9e1f0928c920b0f844824df187c2471a6ebc3e12299064e1f0819299eb0f848964c1987c243224a1c3e1218d00961f080248c0f0f8430344db8d8e155426d44278e12109c2a082df0ea124fe00b8cf5127e250c0f981e503ce366c60c4943865e250a67ac0171bae07cc67a4dd783d207948e2894299eb07940f38cf51b37092c12a8e6a9a7317d42fd865e905f033435b882e99eb079c9e28c1983ca079c584cf6d049239f24bbcf6b1be125be242885e92db21e425d4919923211f24b4ce6f04323aba4b3c1b52201258e2fa85fb0cc124fe0f5893e92b30e2c9ce49558392456a4a7c3892271252e279905a929300dcaa645378c2214da495c263125521ce3638872928f02dc58448b181c222c24a2c3331831250630895408d5b0464356493d8a86533a49dc70529711a2e06c868a92730f8412b801723c124ae33a910492531f0c9fb49258b2a423a491c4fb29d124860e394209233120c2d4844a85c70b8c48c491f889611fa171c91f05c607a40f391cd1291247e00b822b03ce526448f40af815e437a12ed2b7226e097248fc1e729f10b8e48c891f05c607a40f3838907264f448438924923f0b8c0f481e7129e24641b783871296421c494491d822a0c3a48dc95d088d245e7b3824b1f0906a60d483d685c7079c1718fba86c707a40f28d3885c70d8c171891686c7005c0f481e503ce462c1b183610f4e06c4a72830f123624e40f989449237005c48d839303e62482171c4c705c5246e0f481e707260df4495918b123d24660f38fba85c707a419c918505c5245e48b893d06fa250248bc38f06ea252a29cc11728b9005e49d801704ee14e448b47eb874e366a300c0210c0211f467a84828a7324ec29c93a10fd62562421d1bb07511fae2558954802f005c29c893b27421fac4b38963095225a23f5c53912764e843f5896f094625da3f5c53912764e84a834017802e210c29c893b274224643f5891a923314e449d93a1096a12b44b648439276005c29c93a1123a25bc25589768fd712a448c401792760f0c13980ad0dc21ed400b924b128e210c3f581e7075e3eea421c36b124616a442147eb83a6) (q (ReplayFast.packedGroup 6 0x4bb2328ca030ca2260e9ca8c808ca313140c680a502c22b2c4498ca5009e086430880470f161c6c72d87d3055e458c310937b0e321be432886c1119e346c68e89830fa21faa501c4c5014a05843c5818d15961f4c1578a031a3a326412483d1255e340a501c3e91126013c652861113ca00dc26280a502c21e2c72d82af08060fc442d885d0fa21f5494987191406303c2f6938d113a095464987eb190d280e3e98c7304aa348a4f2c4c5014a05843c5871b031a1f4c1578bd7249232e2262c18d098a279450182c52715280e6a9825518f51316262818d0fa60abc5018c4918860b143608c3d278a0f72501c9e51406063454d83dd17ae04e464c4a9b898a063416293811a99280e4f28ca5098a013c10e80470fa6184461580e9156a280c32888cf21962b241758253272d280e10e85c90b9a2aca4f2c4c5112727940c644c5898a35541298dc0898b063416382c91982131416382c91982063409a889293a7015c6374893912613841638a03038217340d78c49068e351463d80c90a1603044e94071805a012c10b807094070b2455a48938f5636841638d4a8f5712fc72d8ddb0af1086e9568d24831b086c0c68d3f0f560b1c69347ab84361eac10d818d1a7e0b2465e87d31a1e0abc0de87b1069a4a944f0830d0bfa23823dcc01f0485063610d87d31a1e0abc0de87b10d82063402781f1061a42ec1538a03069a1eae67d824b1a7506363d581bd035e06323d5c61d04361f4c68786c103d20abc05281610f721eac0de81b70f621c6c85d939916260c323e9c2b5056e0a1c10d80a502c21f4c4498cbd17ae540c94c4893857202940b0871b196202940b0871b11251f4e3e98a9b156b0f7463d4a9b8436349c4f2c2af0e8e314493c42dd8b92173416e8ab3156a2af2476d36311d9086e55c8b0b13ca329410d804e93cb2c2c54d87b51606279254dcb0b0c3a0c4415780a502c21ee43d581bd036e1ec454d871b281a0c2c18686c127322c4e11792e50c0e0d9c3a2823727f12c0e2968b0b062206f40d787b1162607c41868b0296272c2c18881bd035e013c30e814716160c4415780a502c21ee43d581bd036e1ec454d871b281a0c2c18686c1045e4e64972860727f208dc1b34ab995722c2e1608bd295732ae402787b50b9a173c18887b1037a2c4c18691e306161b0415782bd161602940b08e5b0b9a1e2c6a68d451a96142c5454b13862206f40d78b039536051a55cc311055e02940b08ab914062c0c3c582bf05622f5c65c861d24352c2e3d886f5277e1d4a581c2bf0582337255cc3110f6206f40f8830d055e2a6c15882c1057a34946aa92a5069a37041258d0c955700f40844a9b862202940b090bb0e3642fa51fd2ad1a1d28de15d8f989407280c65e82bd1981280e15f82c51a4d106e2e685cf0c6a106a4f2c2bf19a11f4e3e98d55056a34924edc3a50509275662f82b91885260e8f78cc8923f276c5d448eb8072307a44ecd9d1afa1fae28591128fa70ae41638d108af3172c2e692991b9a4ffc66744718b9a172c6918dcd1b390f961f28a2887d723ac87b4349a1a2186c92083ea831b1ed40a340a593ca06f40d78a03014a05144ea930d194a013c10c8349031a17242e5898285bb17242e68ab3155d029650189d50c4222740c680a50ae21eac3d885cb0b9e010416e930d026a1d4c3c882df02121bdc00f85fd123d0b760208a0313aa18841a48e5b031a06f42e485cd035e172c2e7814b05ba042400f847115361bdc2fe844b0fd615e451d8a370a6628fa2bcca0313aa396c23885cf0b96063402081bd035e052c16e8109003e188454d86f70bfa112c3f583490fa617242e68579182207ac5594a9b869227540c685c90e8e32940278a4113ee15e45564a4183e24a3a238c18d0082275450181bd035e052c16e81090036007c31083490b92172c6038a410e8e45a42384a418b96173c5f285cd1806172460386f7181617e42fe85332296112c6bb84871b09280e26e89d4930727dc55685791555137698a9382869327542e485cd130613a426e89e514060d249888cd0940727544f2898309d233aa4f5cd19090e345a4f2d3b10149260e4ea8e5b014a11344c18d5f09fe13c46678d93027234bc09b8c530f6a278e652804f26c645024c1c9d51cb6260c9bf8cce930727540c68e5b262a314c64981c10b9206bc2e5816d018203244c285731305275644e85710f561e3244ec18d13aa227452049d58b92172c93189d50ae615f452349d58b9617249318a450b12290a44ec18d0b92172c44e8c9b147522762e485cb11391f4e0c685c90b962c345858579140506362b881af036e06340c547b58e8a472a2a4d30d0d610636082818d1bb603a42b887ab0b961f4c1ee87b513c615244ea86210f1a32c49c28caa93c702942b8848119ce32aa4eac5cb0b9e2f940e081af07fa032425589d48f6b376c07483dd192632942e5857309ba139c2728c99196232040278621027207c410c8c771e1e297c1588c72831b17240c68ddb0b961524603418d9bb6063407485c90b9604143da839f0fa60f7464984dd09ce326409c854918ee278c58947d3814a15c498884828f6b04146ed80e90b9227ac4f28b1519260f743da8d2f0fa6368427e93111abd1f4e6ed93bf0d820ac468d47b58b9a172460e87b50fa6364c3a58c2493d704142e485cb0afa) (ReplayFast.packedGroup 6 0xf7c6d6818d001a119c01c8255006a186c1f9885b0fa21c7c6ed85cf00e2000400683dd266a2274aa58cf6807302940b08ddb031a00341ef825504a200e438d8d4d09be352a01cc3df1bb652cc0c6400d80020634038800d18ca3be409b8c98801b32ac0c6803b0c3602940b0800118ca376c64983e9009217242e58465117a2184129824b119231ec636871b030e4dd4658847d0b721b7a000c049031a00e400080cf09da11d465083ec8003011c2e7807100024cd40c6803907d2012423a80ef0c26454c42d87d110ce02840278e5b1aea360424386db0cd210b4676800d1b6a131420191b4809f02840c6803901de454c42d804708ea363c6d0804f043502860778047083a02840778e5b04aa324a077c04701de3702027c0cd008e173c0388001266a35fc24380490fa2209c43386db001233e4027829281df396c6ce40098bd2179c004404f85d646ca023c04701de013c23840ef8b9a172c12a8047009e3752004c42d0012101a027c41b0319011e0c6861709b900062128ca50432000420e804f008e3704050ccb1049e0282023cca501de00049ba847b0a0a0d1c02387211b5a340c1278c9888f7063401c8ca508ea11ec43088c90e4616b435a80468a0b063403885050282106c51f8d2e808f063401c8ca508ea11ec42e87d50c1e011c024864b295e1aac35b84708a0b0634652860f09bb0124a6d4001831a00e4652847508f621743ea860f008e01c40008d8d0d56192c26e804f1b1e1c843918d85028234b226ecca504321092000cca5084a000410c86268003063401c8ca508ea11ec43287f710b61f4402380490db603bc2438001080d11d60c6846708e913166d88e5b1b251096024818d21a22044431861b0072454c63f8caa87bf04dc0384347831a13ac30791f110ca21843fb88c9031a140c01c8049014a05842e485cb21ea19b436f42dd93a22efc4e384ab17b9063616e83df05ba260c0c680710b9217343d8930d0a150b764c1818d00e217242e687b10a8a4c340a0874e837b17e42f8865e836f2be42998af4835f2cac0f98ad2831b06346409395031b4c54038c1b70b9217342a28719035e063418891a71bb6314c0de87452622317c62583470d6a01c20dec719035e063418880490f6232943a784c5008e1374878803b189506be0d78bd3031a087c01680490c3207bc40887e325e615e4886842504aa342a0d7c2dd07be06340d7937f01d21ed41ee81bd190211d62328caa837b278c4ec41af835e06f40c6831102850b7629681b7831a0c4416e418d836e06342828475239519460608467121911d601680490e321d2c23a41b7836e0f7a038c03b00e113166528a41009d070601690f0836f063402485c90b9a249c19e93ae831b06f40d7818d01d2050a0c6cc47038206f42e485cd035e06dc0c68d31098a15122bcc02d042e30a2262ccbd1bb634bc01680490e3213143a293111a7e34a435a94d6898b00b40248475994a011c11190f08837185c51b434798be314c2758c4a85bb06f40d7814a831b06f40d7852d029503ae2fc86f680e30124625911d18bd01260c68049027201c40c68049059203ac5eb407180e2100402487ab0ca206342e487b119ba00dc0758ca50c2249ac38c814105ba088c8c940eb8b9217343a5854480e31eac32885cd0b9e106c8f1834726f61fcc5eb82dd059211d407591b100e111d62e685cf25e217b4618441b8ca2231466442dd8ca2317c1648c3e81d719446b882c91989012626280a502c206f40d782dd028a061c07483df0f5619440c682af0b92172c2db85b50eea113407584750092036408480110db2106c27b8578883735fc20d8cb08af315e435a8c5324e24e1a36ccc811aae106e20d83dc8af31864951886111921b643908ca5083631bc626927119d101261ef82dd0f5619443e98d251a36275468a804909c249c223ac4c5014a05840c380e90fa60abc020810901b231cc68b834707b903ae26280a502c206f40d782dd028a061c1ef87ab0ca21f4c15785cd0b9e100407593130082042406c8d251a361dec4f584e117c503ae3288579098a02940b081bd035e05140c380eb08e915e62e485cd0f62142e3a6892688eb10042e585c9014a05842da844d0ca21f4c2e685cf1a4a346c4ea8d150ef6138430c804d121a2f8c2558c0481d7172c2e484c5014a05840de81af028a061c2da844d0ca2063415780d902120044637847504aa32c461e80eb18d249c4640447598b635bca59927119ed0f7e6d68255193101c6016807125ad0b760c682dd07be04d466843df88ea0b74328818d0b9e142c94c857919ba2f5c1ef86b509c2186499a89d3199232d4028862d0fce331401d935725ad1f9e2e78bd7266a332405281611ae611dc66d8ccb0cd2121c3f3450b826a063223ac18d026a0b7466886510b9e15e45eb850b266a332216ec7ab0ca2173c9ff889305ba4cd423a850b118b0b246bf44758ca21eac9ff84e311890b7644986510f621d3423a82dc912719441648db088eb19443d8874d08ea13140c682af112631043f9489384323292328c8930ca2131405281610f161c6c0c68acb0fa60abc31086f90d8230ac68e48938ca2224c0278ca513ca131405281610e3606345658e5b0fa618444c18a03187a32644a68071a27a01c2501c2190c2209542388c5b0c0610949b28fe1012e)))) (q (q (ReplayFast.packedGroup 6 0x361608390c69b030a5c1d74d7f8f5e1d426bec4872019330e66190fe9af718d4a8d4d01877e06341278d00993f327c3324d77825630c41a986649aeb45343a64d7386ae15746b04d71859a0da26b7c47d0b79357e8f2874f0e16084a6a7c6791a9d356606e8c0a9aaf1dc49d24d559a3614126a9d1a906d1353e1aa823e9a9b17248ca4d4b827e04e40c54d45886e437a030c0610926058269fceed1a771c8c7784d35a6ce1dca698c001083134be00f80ba9a5b16e437b85ed0e2d34a602f820a9a4f1e9c1a8830e8fe71fcc22b45bf8e0216fa692c1bf0cc9348e3c4818c9a3b33440c64d1b8f4e0d441854d1980b6084268bc3af051a0ea268ac00108293446a608a7d152a353c5474cc199823cb2687c70b06625202686c32f2475342e1ee82109a130bf40c6400ba232002a683c4ff1139340e44e8503237134063b5860691cb2394388860699ff073482a879b191133ee1f0918a82371834391811a8edf1dbc3034cf983b6137265cc5f7197132be9688cae99ef13b42818ee899eb1724676c0df232933ae72c8e6909d6397a663c5bd198e11f2674cce909fe14048034ce9a002140c8134ce789fa3ca266ec5030a02418a66dc4f909f613d48364cd58c72105a668c7130e1e181a667c257002e0f0c11a835312860582666c7870319332e1218cc98bfa0ab2662c9bf198919de33b818c998b12c44e74cc1856e3f5265ecc9120cd32e62fe8716996b1f143e38bac99631cf40c6477b83a21dea655c717031932962038a6499430d4c1d44c9f86a605823a1c7430319326e364877299330f0c4a18a2c8a4306ac0dc8a370285018603085209927021405d4c6d98da324c82787252081324e391872b2089321e0e88188990300d46234c7ba15640fc27f8f32805700ac7fb4c79972650fc50e4c77a29a1d3a639c09b013225fa637c12702660582636cff91fea1c847f94c6981ae3b22632c63f1f7922e645c8ec0805700ac8264c5f8fca01ca62dd5190485315e3d3874e989321dc6248a0e90ef0e241c38a28801312ec43b87d110ce0024403462f8c5e12ea629c2bf2641313e0e88886989b3fe41648f2092db2174243896c989745341a34c4987262d8a623c60f18f1310e09d8c418252058261fc2c91d8930f6025862b21a930c6095813d02c122e63918ec487df183c227848721a60fba2a7d15b02c1143e06c80248a1b22e445a889b114a1434287879b0336153a0cfc1530eb2067a616c6110c2a3bda615ccf50f1930a61ec8bec984b26844dd831b134d308e1d993b305c915ae25c856a983f186401b8dc2983b1ecc3a841b7836e2bf251fc701147d30461978c06981f0b248224c0b880e0aa2603c911179618cc3304c058036007400c8657238d300e2b28bec9803300476d82491f7d300612582551d0d2fe6357941c97db19dc2254be58ac6259a2f5cbcb147a198431985ea97c726945a084ab168d0d7e1af824297bb12ac5434b25934212ac5924a03863207cc5014acf89562b3a5ecd46f134d2f5e3b2816897a70efc945818c9793094c5dfc2511ddd10ee25c843b011d2db619f875096d3058c0124b13877a11c2585c0c502c12c0e66682c9056e3f9a565c3a9084a0eca564c2b7057e3f42254cafb15e212a457c4ab996723eea55ac5910aee2882559c1631537057c0124a538ea21c1415445218a424a12527c08b08911e860ae87a09483298452d9427149d28fe0f9831d21d915460d58550947b0f0408a8160946f04040838938945b076405681609407089ca8291f893d716747d849e59522263c547859d1a0d034e21f876d01a612824f1c32f28b506a614b8395035127668d5847c93ab1e0c90a918293a70d3485249d18b2e03ba4e3c1dd022e51924c1c3951ef1253649c8270921f097c5fd405f80be016c0b0402b9e6e388481b802b0fbe20344a0402b809a0894015490d818e0582473c61b19fd238e8e288c5918e135a0d7c3c3078206bc63348bd8f8a0c74324929d21d61cba459c7090a821d4244ec89d11663d4c27e8f3a916713942738f44913b52347ae489381120582441c70b1a1117163ad837f0b8921860ea815b072e06223fbd3a916f61a245da47f3888e111433b856a8fcf0c4c5278afd0636294a000c00118ad195600086548c73000431c47d380024faa3ddc001269d1ed600093168f63000492747ab8002327a3bdc0011a691c7e0008d588e3700045fc46df800235ea36cc001116519b600090e48ccf000433346658002220a313c00111c517ae00085ea8c27000433245e9800252422e7c0012a2917360008a3c8b97000489c45c98002545a2dcc0012a1116b600094608af30004856450b80024742282c0012a5113760008e5c898b000487c447b800230b223ac001189d11c60008da4885b00048b244258002442a203c00124bd100e00092c281bf000406f43f380023d9a17fc00105fd0fb6000926080ab000402a426f800209ba1efc00111cd0f76000919c879700044874383800245221a3c0011bad0a4e00090ee849f000488f421b8002438a0e1c00121b1035600080d4831b00043dd41618002070a077c7bd27e902960a8875b033d02860e383710796475a038c1c7070653dc490404f864a14d422f4049a29a1d42023c49d250d00e60008c57082d00369648a2c80030004006803904aa336a01cc00d04aa) (q (ReplayFast.packedGroup 6 0x95412980bd167b123c54b496f9ce625bc73b448f96e22b345a98b79150a123c246825d8432097254bced11dbe00ec4b7c4871035258e04584b9089521ee120885f811230c23f0c2471c411f7e3f087de9037119442f91528fcb3ef41578fa08fc3535471747df9c6638bc0e98e368ce337fc719844f1c6d18be229844f8db6121c3174081889e19c404047dd87660ebc1668d56887b1e1c1d740818102121c9b886da83a7121c42f92a2835f3ecc1238ff680d7012c10b8e06801f1f943f087df00d6003ca3e8659261e1f7403586590fca1f843ef930f035e003c497913528fa09e440d8741087a074c0a2481b801e53ba3f2c00f228d1f86035892f001e31d489a947d035e195c13c9189082611d4384843c8fbf01ac497800f18ea44d4a3e81af0cb2195c357827904ee33c43ef873f0e9619b421e8e8103a611d40649221015230a411347df801e06bc6e38c01009a33c4035892f226a51f432c86570d5e09e43ef918d0e820e0c21e8c2903a6021c06447df8d1a371c05e8ec90fbd1f763a591ce887b196432b86af1a021eec6ce81f980da3eea007d30d00d607e43a3874b087a4cd432b9339185e30dc49780c5018e06bc13c8277025204d40078fbe83f301ac21e93350cae4ce46178c3700b224bc0d780c5018e1abc13c827700ee1504459931503f110f6035892f0cb206bc32b86af04f233c4986843d0e82340419e81351572003c82d8ddb264910f6986806b125e06bc13b9229018a031c35782791d02089c03a807701fa07e409b812b001e058429d866d01162fb20fcc68d087a30740078d0503f110f67e292291d022f2c21e83e52086022c2338465098a39f47338215197d10f61f2843d0be7302488085b90ea10f964a1802501aa051a113c47d1d920f9454241af84ee1abc0358bfb186e08a40f386590cae09e4322822706221d2c3a092dd1a0208fc33c8505031a44d4986806708fa3b2452581af159a364c5a9422784ee1abc0358bfb186e09e4113947d226a46340f386590cae1cfc3368d010bc319e411f422797f6195c3579229263e4c3423e8ec9044e2dc454283e5152d089e5fd8ec908fa48a403382290c8a2dc45428acd2432208c40d83e5044e40140f98d4f0a0a2c8a1f2cb5306322f2c591406d967a0f92035cd7d0d5e09e413b80bd0be651f489a8c7512de17848a381d9019202ac9109189180201ac346861f262254644b18661180e3044668847100da2ae49928d4b1a460eaa036c4251a4e3fac7dd406b9b8e0134175802f00da1f743f290cb10ca454c3ef846700d639f40f58ffe8bc325bc6be85f304f209dc35385e08fbf00bc03686258fca219495145e19b8e451c0ec80c901564624600804d230e02f4a8c8b2f1d020d0409c82af215201b43ee87e10fa221ec2f0861f0cc2189420487df0ba212f422693328fbf14242a245e19b8e013405e90a900da1f7c40687e510ca1f8443d87dd0fa202a434691530bc214242a285d1097a11342238ec88bc3013420485e1194e07ba4b7cd7d0be609e496e8fc512de451c0ec80c9015646246db8926994f085c584406b88ce11940358e7c98833a0410f8dc692df51f40ec918d019205141a080a90156040408382d905c600922f9cd7d04f209dc062922912c64c342f98141026e3a04007896f18624714070908f011611f47648b7d298a2a124b7c5f31afa05047408279165d003e682800e8be735f413b9229018a031c35792dd1f8a25bc51e85f3124d25be6be930d0d1a546406280c704f225bc597844d1d92119c34184651d02174c6538c4092df09dc13c8d7d25ba3f14821868d08fa2cbc7408927025204d496e8963018a031c357827904ee1a9c05e8d7b0cc218241f18fbf0f66003c9ac896f18fd3efe443853b0116423c071815f1f7d410e0338645150a2b345a98b791b27280c5914d7d9b260764064951923d12a5e6be9008949729fc54e8a97224a292a5dfcbbf208542b66ec84551c6d364e6c98277018e031451e9519261125c64b8949aa09f09547564e179b92095470b502784a23ac2802c2531fe709547514fd184aa40126c9c2772a324fbc88882772a3208fc1208163077e4fbc6288bfb0d5e09e4063930d02c211f47648c31110e131409486e725ba43f479d818d084a353c1ad82e11b263f5c0db4fbf92062e445a18b5715a248145c94fbd94aa259653e8a8f150e29241c089649f33079c09280d5008205840328f79811200927b3ca8b151214bc5474f5d98ae548c2d64ad7877e0d34149838305c9158e08a83c10e2a0a2c2e7818d01c6158a55cc3a91571158e0d8852b0ac613623f3c7e715fa0c9456b4e81a9e609541258e809ea7387c1298e489e8b045c38b4f3b8c661c5a794c20300492cf61c3839306f62cf240ad373102a3ffa790c5b9080e0b9a50bc381071a0e3c50b4f0f975e2caca508a229df3437ca8e4e8799a20c2a72eccd12475396e1de866f1b261e1c5894ddb8cb2195c3a0833d068e375e5e983aa816b06ac0dc80b50296051c01e80789bab02249a84dc3890616849a24d8da3524ac46c64dc183b60ef4891916b1b190fae28183ea9b77007c11e4db18a3e06326d6c67d0c0d35c61d98d71075d369604482429b43472496f4d9d8cae2f4c1a383ae8edf1f1439a476b86d21dac3b74d938c3a16e43794d8f99b63d726c6c6370af1) (ReplayFast.packedGroup 6 0x86430882510066193c81b88d727c2204c7f19115056e0ac47a381352011002600786b10d26001c004869504f201fc04081ff1d22091c0e98ec283ff09447dd81d38f5e180401f80c5018e1edc094892f14961fa40b04081801e001c004807f1f9609dc358803f213e031406387a904f21a9c0408c2d1cfa3a44028821926e6233c3e890cb0db6444c7ff81ff1dc21424175822b165e3ac4538825d0282524c14692dd1a210206007800700fe09dc35887b70d26427c06387af19e21a9c05e808103a61134887844311fa04a411941d3801e09dc358909f000e01fc67881d284bb1ebc1a08075025228f4187808b219108ce13c848a845b53047e241d3801e3f2c13c82770d4e02f4308824912da00cc9b988d511ae21fc40984bd222a17444b24081810211541248fc0810309247b6844f1f8101fe00782770d621edc004803f018a031c3d785af017a1a9c00782770d62427c0038bfb006a09e40e9807f010225c4616825d05d62cba0e9c00f04ee1ac43db8009007e03140638878810309dc3498bfb0d2a1ebc13c807f08aa25c4597825128264f8481c407fa13e1ebc35380bd091e1f7a01acbc91ded0026003800f04ee1ac484f86a7001241ec76d8f9520a6119c01a81d280130f6c003800f04ee1ac484f869319e21a9ca6980091f961a34314807f0e32192c46788d50fa2432c4318c7f07de39f47488ee127964a8c96b80510432444c226868303fe110c1168553100e130c773407f8012003c0038fcb0c521a34a6982770d62427c06286930f6e33c413c86a7017a08cc03f85d123ce4b7425d8e7d1d224f2c10c8081188e3b8422685d3186112ee63f84672a1d08ce84f80c5018e1ebc1468233068201d403b8129147a24bc187915b2192058c55c42338c521a347408b2f05d608cc12ece7d04422052119c46704423202004c00f29a6001c13b86a7017a2fec764825d0c52002438c864b11aa218c43f84bb090e4b6a004c0bd0d4e003c13b86b10f6e031400380c7286a004c5fd8ec9213e1ebc13c848f10f21f7a003c00f04ee1ac406280c70f6e1ebc0038009007e300411985af90f21802119c00f018a1ac43db80c7000e002460082770d2600fc34a87af04f221e412a8ea704a62cbc75b93e12825074e315892c8013003c13b86b1000e300467882790d4e002400780c50d621edc13b9435011230c496e40098f6e08ca003c007283e001c96e800f04ee1ac484f80c50d261edc3d7827910f605042454007800e003c35880c5018e1ebc13c800903a618042d794990f5e180449883ab076604a42014931867a18022d7c03f04ee0314063893083a7002438c800f0d4e074ca698e8529fe1194314864b11aa218c95141d384ee001c678827903a5002600782770d62427c3d782790d4e16bc00494990916329c16c82db29fe09541258e6b1ca23a4c10c910324ae2522004c03f018a031c3db87af17f621e400441d384522fec23e8ec916f2074c5b845af8d4e003c13b827919e21ac43db807f000f003c13b86b1213e33c413c828d000e479c96e92430b5e3c7c94495011d922a5c1138b5315de28645b9807116ed2a5e84f80c5018e1edc3d78ca7091e3a046bb9004800f003c13b86b10d261a5467882790d4e02f4635800714971ebc300892f07c224d60a0874c92631edc43c4601a62a1d3a003d09f0f5e092c12982550c020c440038bfb1d0a3a3c7358465007618a4496c219188d001e23e8a971d92292c00382191ced18063a7875307c214b4496893f0c0224d449891ac98d71edc146909f0f5e329c1198c6b0011329e84f80c5018e1edc3d7834100ee04a451e8879125e0c3ca4c905b069e345a635cbfb0917122c740481b8496094c701402d805a206a61ec02d167930de1ac8a3c985f2a6c6e34bc9a1023e8c22a844e8ce342b4338496f9b8e092c30a82551d1e088c4b74b3d843a30f254dc6112786206a4b7c24b005a463c74745e59f7609442f2496d843253c243cc1e700ea04a40b0866501122a6a432c1eb036d1fc65e48ebc8fd301d482d87e595660eba004c3db017a1f944b882551d523abc6168669090e18a400447e5965e00fc488933f244d1f7e806844f1ef5123e188848b92222cba1e6c5ed0bf21bc2003c007089e25ba0e9cacd16a62dfc90c91370799027673d844f1dbd01fe05e823300fe074c600907b17f602720e9d4d32796097404e8bfb103631aa04ec47d1d92551c3ef407f84664f2ca6980bd018e03140e98c011db6414c5fd825118fe119c23e9075206e219442e807f0fd221e404e84bd02d60ebc6b79079241a00320e9d3cb29a602f412e862903a62fec346848f0916311c32788d7102607bc1578be10dea2022245c22104323ac42458e7c891f2fec346824908ce320411082191d02122c7b641d3817a534c12e847d1d92123c76981d31dc1123e128848e84bb3f2c77b906f0fe22fec63f896d210108ce05e824b04aa09741198ec71db2373c23282230fc908ce119825504a6092ca698b3d17f6371c40d8e8e967b11f47648b3c9037088c8c7425d84aa092c06380c504ba2fec600868d1d1e00ec2328629188e088410c8e811cd6122e913805704160bec2fb81610116111c244c44b0ab6120a12ec47d1d9230bc12a8253017a3b5c7638ed900764a8c40d885d0916122443c84bd159a2d4c12e8a84985f))) (q (ReplayFast.packedGroup 6 0x1be2745ce8b05153d267a485fd17e92f965f28e089f675124360825d81c2037412e82a69f572bf452a864915f53e6e33b84489f2b11c48954f839dde4a8a5ded4150b7119de33986769387201c58149bf937e270a576cbed1a3e14124e2cb0d08be2bb24dfc9bf138a12ac5de426b80ae09ac7bdc5051a153dce26a89029ee319e433a8cb09cb339645fd41d38f5e074a5ddc03b177534761e08d1c9e8f4afc6344f25a32a240a78fc5f70bde17f44ec4f1b8e26489a787ca9514e22a3c2e289f29e1717dc2f7865e9cb34afc06b4d8185d236041724bdba0ca3d5c2819098977700cc01b8e589387270c5dd84ad17b51d363d3874c9ddf441c9c84ee1a9162de2641ccb9031925764ae84829553139484449999906288a0d0c999155226648f081a09dbf1f6424f4a9f953e264425a8a9c9db72a145be864916f53b668af83dc9b8341147998501207d0ad66e082c5056a3c6a6e0cfd9056e3cd245ed2291b811c0e38188bc8383088c0e04d658b2e4fca447c531111d0cb62be832c89db13b47f04427867a109a53ac1ab24691f9e3b08d648d530b8c35445cb83a2172a2c7c58f14e90e061c087e699bb13ec66e4d59837635626fac58f280521262cc8848923719ec48d469b8d9237d2069c69b01a5069636081a4945b0f0c51649e3822a278a76bc7c723811fa636487e89b7f154c23b85ef0892007c2f884d887bb07c41ee4d8b8c7e06321c8c3911b7d08c61c382308b8315fc6c5437786ee1702071c0e32a5d3b1e1bf90c090930dfc4244eab83a25132466d40d11993aa64c98a9c9d23164c5234d8f946229d451d4cdb858a0b1c7974c69889a31a238ec71d20ce119c7774bc789e2363a5dccbc7177212ac4e04c979d22336c64b4ea79e16140c7e34e91a0c641a42808f3c9d0f3a1c79184e31ff925764ae847c9b5b24bc6d647d3810a1f4a6c7c4f71b1d11a6833846920c53a1e26f84f91e49246e046891a8913122423e4da185ca22c41744c198616503460c4b6585c63dac6434aa19d0e07941834a7f9b42198252bca5714fe0c846bd8aa094ff29fc1918b6494af295c6bd8aea9a0f13a468390609d1f17dc00c91289d171b2c9e690a480f71ef403d4e37a33215ba235d40d2259115622a8e3708d63a9260ecc4b07c23072742c0e102c1242632b8c09121139de9d7831f062a2c6a73ac2e3205139ae4f98a95071629f251ac01f02c628d2247c11725421ecc2474e3788aa4002609cf0f16b929d62ca8599182503d65358abf14c22af407a8a749c671f240504e138bfa19e479d818c9b5b37c46d64bc18dfe2f02681d1b91a06475444e4a318ba24b145184e1194022ba41c58afe9c13037c38d4a318bb616242c58a309c0f1c243a948e591ca0632701ca13070537fe34c8f7e9bf30b941ce82ac9beb0d441534ddb81161112678ccf1028d374602f91289b9f114c7124d9d86a20b342e64d938aaa16ca6bec5b924f135ee18f832515f935de37186e91adf37c43584d4ba81e088c7cd4d358dfe1f241e493771781341651e80e12389340610f82151be933c63a282e8997f30a4282487f90fe088410a8f82994f140c277902e99031f241e44c6b820e04040124c3d81be1362617c15f211d2f5640b8910979328f49c991c49087210c1d94ab99d5611b480f4ab5a9a21ac2559ca3d0116423a43cc3bf10f12a6e10a8df6952f450c7074a4fa03a088c7084a4b98ea34a23f2d15b0fc9291610f82151bf128e638a8544941b4bac26b8d5693ff07c410683dd98ce0f724fbc6d1219d25be2fb85fd0e2e093a4b6d5190d611b4e3698759219d259679d87730859252631c8d30926b1ac488b8d1e92631abc496c74117a523f62ac85b291ab29c45338a8d151615a4544487ba7de21ea2c8ca95151e16444f9487f9ee208647fa4879956630c240ac2e3031e064401e915a811f06c40478c1886df0dbc1c38a0c900f135c48147e986ba038415647e786de0e1c4ff47e19f6e09441238e8a8fbf12e452747b785ce27a415646db9c26088c8114671a6a64452325c9350e9d18be1d983af0b9f0a5c68645af88a22f545e3857f145d114651c84508b3f167c4fa858713ed167e2c594308a671f24a5144c38a5a44bca6044bd9a6a0eba25dc5b90de109e65ba827916f9123e2e7951b0c0d122e7b982192005118e10a8fa488ab118c2338eac889f023c8ad8163075d0fbe34c909e84f314cc5bc4277a29a2f4a12ec3bf02c108ce18987e683ff0b8c1f0878e83a71d3416d8cb6813b4c2c55a943f145102062b98a4480ff1f84704402d9f56092c7fb400f98fa1ac2003c00f0f6e1a5434b802d000d00d62cf88d4800f31d400381d9007100b60078c7d000d003e00786b080130ebc1d9829706d1001e007800700121ac413b86a7017a00b483d8edb1c6630040148611286a2cf400c94d11f2900b6007800700121ac413b86a7017a00b4a688019286a371c54d8fca805b00b4617802d17f62a6c338402d9f962fec01a4009800e003c35882770d4e02f40048c01286a0064a68802d0c16095473a8c3d1b9d00b612a8ed88013003c13b86b1000e31d43db800929a2076402f40098d4e003c13b8007017a00245fd896e80130954616807f001218bc0168dd080ff02742298ede801300b46e24007801e1ac434982770d4e427c003800920f63b6c7ca8c010c56) (q (ReplayFast.packedGroup 6 0x11c116416f949e076c0a48047037602d460484c3224644c4064822906d603a413f826303422b048c2839922fa368c5b38eeb157a27ec536899b15fa29e40e6809502a20a241a2816e9dd753046414b678f0e16e48604ac19a7e53046418abd16ce2b02696c7871a5a063269fc2df0de9320e87e8d3f195d130e6048a4f1906011c0ed84c30fe1320e88882849813302405a9116899309d426492131a9e08fca128c829cef446c1d84dc5a126095477548bd822e36dca8d82108be7441c24f40b5a9de17cc05a88bd149e0a1413f81db2246052c089951121ee09c22f9ca4f222217ca67cc1e7200a4f9c81145f38be602d40dd8a4f008e45ac142827f03b6098c88388e1893e53b22f9c0b5022e44c48c68284837706b40dd814a816b24bc45e814904fa1abc05a8bcb22462384101827a816b05240238a4f117a17cc357800722d633e473b80b5218a371273bc6af04fa001c0ed91071b8933e632b9131207e02d22f9c6af04fa24bc32c85f30cf6431c9878cc39d922a1245ec8bd0cc532ce6a7818c917b293c02380070d5e22f4659827b04e233e46618c8f1b8b127c5ee4cc38d5e09f4661871521e636dc38f923e99f32cbc7404cb3949e1abc8b5827d2262076c883849f1813011c0038bdc948b2a4c533831714a922f6522825f117a09ea527c1ab22ed291613e8149008e31445228a4f216e231c8e294c122161fc2527c27d18a2291402394bb165e43f2522c1db224644c413a83d71e76353c216493fa2d642dc0e8847a808f33e413d8047221e37f2023ccf904f6443c02348e1aa223dec8ef901125164e62023c14919f209ec49f8a4f04fa02d41308263008e074408181050296250c11c88e113b332cc14248e18cb2195c60490230ea102d605a800721ee42aa05ac27b050a02d48924047949e33e46e28c41008e463408b80071e1653d45e58a4511c239dc84048e19b8a53d485688e0808f33e413d826304c20524527893f050a196432b90f9020e242441485fd047219ec4ec80471b4d449635782709b8b42b41824cf9949e09f48b581db224633e48ba847b1bf933e60a4931103b6293c26381492246052c089951119f23ee41cb818729ea31048be84810fee001c6e251078c6a34c267cca4f220e001c1398c411e16076c0a581490372131c13e8241047e004c1ca8cf8a20f31040ed814b029204440dc8a4f098e44c449f827d22d6371413f81bd232a441c67c80132556252488fd2bf25fd441e0ed814b0226131c898814922d6041c8c28d8505be0e5404690110bfe25242db8da30902369a6e2c27517f6371287bcd7f0c3a50726e2c1db02921964357827521ee431c6d34d7b9af62d841918ae8949f37148839131124e293a883c663220e371613d8dc5221f097c620510b85a64a7a6e2cdc529e9441e8988275117a249c52250f987520ecc11b8c1c9b8b37148404239847209c287bc14b0372437c5fd8c409c27384c11f50f58d46368c05c93b8a1df2f940b050ed893e02dc91050eb9fa63c8c27d90069eeb11c43034a45948a3dd26a1c8c70826350c31e830c92f7026c04c897a9a7f095469f50e59522263c871c4b5151d434e35190d2a1b32a1486ac98f09622a3a720c7090831293e52782211c81434e05c827097bb263c5ee8a8e909308ac4244e8f84be226413d81a9047e3a3c11e50c984e209ea863d30f08f91a7613d82370d39226612f8898a183063431c8716a17f00640b4805ea15b3714a7a50ab84f60a140568270a04f504c8c34dc5842a087c12a8dc49fa713dc27c8f2e88373cac801902b08363f4a802c6750cf20a4a462c8c5265d3ea624c849d1efd0c1680290271f5109a61e98d4f26865094134818d060a327a84cc0dd05592386740908126360e54470509786b205a2840c255279141ee12f8e80a0f30e5411e4b338d0a1efc599507584ea211a720c21f1c8141ae78982849fab40b416482b91e5a449c7ea50678b12296a832c23704f53f9e15882c11fcd418e1319434a0c3538470c5053823248c2821c05f244140fe86293ad2949408e39c9022a07305ec02f50318a46323a817c007133d148e87990c50a46149431f93aca0470d1c2dc93be84fb0ef413e501f81c20d9a80cc0dd05553ea675182551fed3d2e3ec849896cf12d44cd4081a4c616240404b51a8e22d9a1b6c36d070a2d426e1cdc3172509f61e1827b84fa09ea784cf09056e0b247d442058e16081279fd0ab1e7e13d480c4f3fa15645b479f44e59e7a3d2c2728f5498f731ec8184bc7978e325a806d17d09393ff61288ef69fd73bb412a90969fc7525482642059dba08127f0c48308fa15645f64fd996c219245af4f799ef21062767cb6316ba15dc5ad4dc388be2d5a5fed30325662bfa5dfc4c1249528ee2b9858917551fc65df82550fe11a0e6e1847c88db1a0c236483189662ff2236c83120d611b476749258d62445c887469d92721a7247bc2191f4d20e61468d22903b249451d476f9072192440e88f70edd1796a4c85e49f8f17dc8d0869c9f8308648234205840a0d1a61ccc390d613efe13d9223050909f6003827c9ef3457c31c4e8583ee1272689cf7902c124d649a847c830b06140bf81608adf12e42b74d078f0e11c206ec0dd1d09340e5338d1315252276681889d0a02341a7dec7b30e9d081610286429f7719dc2214fb78f0e) (ReplayFast.packedGroup 6 0x17cc908891b028604446a692b1033235f41e18c6900d6259470987ff0b76132418941998d5e10f48c28521035a484421e85a3230a491c0ee91590612049c35783c3125e07dc0cc431b96a62df451b831b1645066613e827b1a2612740cc443d8d5e06b492381dd22b2484418483c3020a16ec341843d04fa314413d915705a6471479d842d0aba15648838ec90c4928de5a989ad039637e2341c27d2a3247a4637808902ce090a184c6af266e4ac40a1811106122a9c3c285b908f117ce8d485510be511e699b92b115810f0e0d681d7089a491c51b83c3122a33cc34143c3946e06b492386af078610f423c91c505a624de8ab827a88f31abc0d69247146e0f0c21e92110b424b8c49b43c388fa45640ee8479078528de0d6844d03ba491c8d49337220e1a0e341862492cb09d4119468388fa1a0c95f8bfa926f09ec13e951918a2260c4b24479820e2fec8be8a37199d0f0e23e868317f645f4046934b257e11e4a2a910686131abc17482e5080e37cc15641bb8b16117a0d6c309035a39043578007078606ec2a288c7126e304e1198e80926f001c35781ad061224dc0dd8e41078652742a28c371b4e24bc4a390df010a3daa49bc0471cb6011c2a280070d5e39040d683090786379c02381270a5a19146098c371b4e437c24e849923d2146c1278d2487870c240d68f23020a39040d683091e4619140038ed30a5a049c2a288c718263cbc1e183bf126e369a609c5e51d0230941b58c13096252da797c92f1e5e251c6c28893810a224a797c0071b4d3c8e35780071bcf050c8d48551266e045c6f34ed38d5e001c0ddc1bb22d6293c8978de7a20e127c6d34309861206b4720847d186e0c847404c37a6962fec33d917d04c2011c7698305046630dc8e24309808e0abc226847d061231046f34309835a39049a58bfb0cf645f413083091da737546678c6f00850c261828309165d148613d843d8a4209c2189c31315dd06b60e881ad03563904357804704f63144296813304e23b4c79183a907664a7c21e8355084a1e348e28f3b0ae208cc28b88711b853c8e7698e4106420c12769c6af0356390413d8271008e04cc0e881ad1da610f413d8007032a45f4775c49d08fa369a21ec66f08e20d5421e4ed3835609ec1388133035a0c1417482e10c3a19bc603863508e23d1c1ad931d0dcd344e51b8101020e019468982709c83011c72d95191c82011c0ed8275092e0ef435780071da63bac0938ea918822912775cc5103b60ef40a191a90aa2045c8838f3b093e32cc6208bdc9da7546413a8497230a2b541ca823f008e14b46208a93152a2a243688f0e8c4b371c3468c01188200bc312910c9d534fbc64f4b3586460c5459a4e6f812a2652720c0471c82396e46385449c8354640238275092e1abc7548e6f1cb639040354ea9aa3209d424b8ea91c830e647204ea998a2076c13a84971d52527423e848317f6061c1d885b7224e355a754d5191cdf09d424b83951c8308fc740406b92d621a4759902d200e38647be80c100d5385606c85cc98e7355c5fd87fe88bb31cc22e4e11883234c400c816891db3bd473e8dd91dee3b4c2c988ec8ad315a4538447998a21874378866f0b56495431a84792a424e8a707c5170e3d37e650c8b5316fa2dd41c3948e9be73cec1a8842c8ad3299c54585691519379e7d0868c9b931c1c7204da3992a16da6a3cd47084935ee8ca88709aef1e1c3da4c099bfa30226a3c92f0d261a5467d4d43925e35da4c8c73b008d25ee5c689bd09562ec249fc35b127d206e4bd89f5012a264203fc81b00fd32764978bd30b99047e08f8c9c8bab07342ea4ce79bce140c7214c9d816e515a50bca171c21320e6748f2319ce3cba62ac2a51a8d311e0438448983b445c5ee4469a14e11a25eccbd916b9302600386a712d630244c7408f8372023a604cc1d181203047078c551be530266e48ea5005e30247374c1d9c2a03047574c098c563abc6238ea493db27b411589f095371d9c1d4421da0563df410e8e18932753d42329143153506be4c98ea8805b06bc129802c96cf37e4174464fa322193a561cc9d20412b0679d842c957b17242694aa78b72034254fc01108310c866bd8a7d14aa0c845494a7993622e4c2558b80932f3ebc0cc499393262a9c4cb4a6d803642fa515c2df22c50dde0e2837687db46ac1f6917c90770cac41d81ee930328ac04d8099130128ae51580951381011e8ac804694832a4c5458531151127664c7809513e524fe33c877291c32a443428a948dc30f746e844c3a92e3aba0f0c1e129d50d16a8e8d4285130374154422da44609ea0d0ca63148226220b7c04109b902d65358abd062e2982023cc0903420a140dd8047016a30240b790b7149e45ac6278149020a0684144834522ea1d5449f8cb70206074413d90ab0dc2333c64c8239045a0eaa1a2d4c1046643f2144c1a102de052460482e313b108b63a986e90e0e30720d0c16f03a2293c064816f1e2605240828a4f037645ac62790b7181202d402381a1030e0e5c1168755196e45d449f85b904fe09c437c917d0c42115c2408a9e845b1bd4a6080f5190637145578589158506860b78a4f037645ac6278047098e53043f8416f949e44446048285016a05bc65b8a4f037645ac8ba91311812011c0ed894911c105be0b78c0929de0a120b7c16f2262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6324f7ce8521a50dee4f7837b14a13ce6a5684d309b2306c13280de939b1a8c05c89cc84db09b49f74cdb93c2449c08a86de95d717e4387941295cb2c1c575837315c9313679c8cdb189925f60e6897c9e730afc15e82c11e7125363d7894c8297212c0a54faf81ba0a92607d05f181d160ea1e85829f5300540209478837f06ac0df4c0f981e3cca7d2d0df09361a7c20c4df99bf22bea7c8c0572a851f7e0d987df09353dce8628fa8937f127442389be9ec3138c27d903c96333d5484a84ef21091fbe3f785f9163106060c0817b00a9146628c851721dd3cbe0d9849f12c53c8e754849e9c870efc1524d45804a3aa46a24d15972a19245cb4c218c2606225efc015007a3dca519ca331a292b763808adc880b1014950458397be160c6104367854a1b241b34e3b9c8613ac71d4e419c8242c425984af136d3b6626989028af715ec50c8b730afe2dda2bdc57b1722160c50e457b8af616545104ed584060d02697c91509ba34bc0844d8f8b92363a683c2cf0a390a7614e834099d7341c5cc4cc5a15e3b8425794bc8b5f2ef437b437195c62ba41b88a0088a3114467585ae937f126c24c80b729a120c64df8cc510613b4e0d981ab03113b2e0f8820b18ce40e448a4e4b85ee0be44e6c35d12ce0582163c9cd058e273e72582171f492736163822304323802418c831139a12944e74ea981664ada72dc05b093d39068598b7a9c6703743134c7b9e7e31ea48ec91d0681384e5138531143d381643981bf1292155c2f44df9933e12d457c4df3828a379e0c1817d02c136ce57d899f09662bba6d8cbf10951363e8d285551b62252a6b6c4b31361349610b8e049a270dcc8674aa98d924b021aec16106ba40623ccc7990c3218448384aa3937a2ed42568b8c93fb26f42598bb493eb3b64894494b8b92466240ec81d0b2e1654551481d93fa164c4fa44e7929649bc40e84fd09cd20769378aa920d116be228881d0b5d341e2bb8b9099ef30d4879834091cb045c4728526929736cc4a5906d09be422a675c5af0af616545214c37948e15f452147e9a69a1fa22edcd8f0bb5309671882171f2123963d387af11c93076423820d1a523dfc31f81b103662f942954c0994ca0aa408881448fd3083469487e907b9206640c8ffe97c31e9c3d787b311c9097612e82a897af4afc86290d289cf139c82c4b3b840604542e5919a96473dac8cd4993841a0f743b38992958317b42fb85f913c239724c9c1f118ce08341058d2907ba006400d8bd690d70dec1c98b4c8f7305ec8d441ad9ec241747a784eb1e8101ae0d6806b008e150c2f0c007222e14822e1c395098d0d7e044835e844f19e41ad87b90c4d06b60358657125e1964023873f04fa10b41ec87bb0d5e2f4c2f085410a5a06b45e5822722fa170a2f0c06b008e150439f83bd085a195c497865907b24a2c13a85e10f7614b45e585c398822a245468a67151629c42e18a94835b302403580470e7e195c32c892f04fa06b44c986af17a60d1c435810507560c12435c3af060906b64c9806b04fa011c39f86570cde19645e5892f10d6466c97481110d5e2f4c1a381ad075521ae182899300d609f4023873f125e21aa4c9c06b04fa011c39f84c704ea1abc6598e8090d71eec023873f125e0ebc2acc6af17a508765f0886b15f901ae0358559043a3c4c1164625927209ea10ec55900d62b0410e8105102e24444c9421d8ab22b0408286f50c4a01ac591844d27da0872591c4550dea21a410ec21d205a401c8158f7d1c32182c017804b26c12b063128559146f0744508d1a903151a0e6758cf71d963b52312c6250ab2125c0c3894515aa01ac34189939bfa29120dfc1b3037e25224c5c5d301b525962a2804686370c6c597436f86de2cec508455980d6156411648ed944612ac50d455980d615643418dfd230a205c4888a448c9f012c315864e8faf16dc44e46899336262c18b89888ab31564312c06b0459156603586831bfa001c2ac845d092e263c5498a9513e62a143de86890b32071447687d7246e4f8c8b14559890601ac3128965248e1684116849706d615624b2c06b0c4a246e0038c1c911f28c46b68bde8d0701ac604462580d637f22f9c27d18dd15664f98a9315162a2454a85c1151914866fe8bdc8993341c33743c383ba4ac218dccd112210c2631a866e835b0ba4172839b0c4d066650c8e33167d01ae1e181ad2422491c0038199061201ac903891519e60c6c264843d12d611742f28dc722c652c4979880889931abc1de91570732348c62889e1238a3cea18dc1ad248e0664184915900d648442d183c3024e0774003831b03ee11e6764843c80d70f0c0d68199248e001c37a806b062610f2035c479078606b4908819906121bd4035924722ae061c48a8cf30c4a264c4048a8905824fa45314479878606b490881990dea01ac0ee924708f23b2472c81f70ab64d2c8834479835a07748ac8309024e0c6c1e1819914ad10f65a98b73135a2df45ba888f15dd0c6e1de827522ae54647544309878606b490881dd248e1abc4979337028617cc184831b0b46010c4258b1d088617f423c431b8612066435781ad266e35f492381dd2352441c3128313a7da2022184c6af266e06b48ac924703ba4ac42f983c30a5a19140038309240e31a418d827522ae0e6470943098d5e06b492381dd266e) (ReplayFast.packedGroup 6 0x533495c94851332071c8ed885f28da4d7c6c5870114d50dc6017827b00ee01d40628257002e21e4519827d1862151409b8141000e21142fc870d263e49ac36582e51d360dc2519d00d17ad211606281d9000e21124adc02f00ee01d4062827b04ae005c43c827d186204dc0a081d9000e4c5441485f1108b368474d825d06e120860ec853b1879186e42290fe8b5f2d5c5938a1d29422e5a2bccb2f055e0b9426b88711f6a2e542528b808a1f4f54174414d8c360532146ce1f051913ae7f88ff909d63fba1bdcbd704f50dd61ba837a83fb08ac76341e197ce12a201cca0115d22be48ed8af2805f14b40ec81e128fa032463a9145239e02a405580ad01d200e49238543005e079c11493ef17f636142fb85ef0bfa33c498790c718d228645ba8b7d15de2b345b88b7316ee1b5490c857f09822082017c0390a86001c331802e82c7170454a402f83b200e4a3e81e1248e28cc2a180c9015a02ac05491cf017a09ec8ab92e11456058c0838d850bea20a4017416383b20324054947d015628cc05691cf226a31d405e802f00824c3c28785ed1ba237f41838f2880730784a3e91cf00724c440ec80c9015a02a48a29135000e07f40b18fe108fa3e5433641fd999600e60f0947d239e076406480ad00724fbc5fd85ef03b2431c0b1403983b2078401c81fd02c6032405680a9228a44d463a80071fc21b846fe94ec83fb0764a3e85411466032405680ab0152473c8a2913518ea001c05e930f03fa256c6fe89e483fb0104987850f0bda477c2bc403983b2058c2a2850903b2032405580a903c251f48e79145226a31d401c85ed0bee17e42fd90c7261e3f8424181fd17c100e60ec80bd007216ba665c0070cc52da609381e701aa31bc5b4866498cf022c22346db83e2319c95891a90af11a1e3a28662806b391436d402f988200d46e3802f0d1900d63cc8e811b8e1a3460c80351802463c9bc87230d0e4fc2655c565089116be62085ae992b231c5e58544851b29545448a93151e4ed44f94225800e461414690aa810305b404040359d0230646e38225006903ae2f680ea958f44146bb486f9d1643fa01acc191b8e30043088035158d16be60c8dc7180221bc99141e183b209f42d7853f0a86032465c81e106663ef49f7826d0bee17f433c8caa82bf095c00b815e8b5f07642d78a4b867232e237dcc791b8516d604480dd06b2332a2d7c27d025a07640038d0906660cfc13983d10df6292c2f28bfb0cca32542da91470b5e11f2525c6fb1a120f44139833304fa04b40ec8fbd0cca19d46d146fb9a1209cc199827d03b2292c68483d104e60cfc199827d025a076400380bd1f7a2fec3328c9501924fbc13685f70bfa19e437d847f031a114438b851b1bf627927decd0907a21792684c1d9197132d61338d0898c302241ac8c61203116be31085ae97c3151466a8bc997c214aa51fc333238a24443628bc907ad21ae57e8fab15b22bd452a8ac5036e32d451f437184660dc41c08fce86e3198c7d583711fe90df64358a2906fa282a4a6c94d12213ed63318edb0dce033a7cfc007017a3a0425489e5062a521a065cc191d02032c7e24f99818a30c27c6cfa5011a2f5a0b1c00702c52c365868a8e9e53291474040cfa00640ac80a80cf1e550fae10a8f8c819f033c1f54ef388da3b6c60c4e9b875209ec5a88ddb84ae005a622c55b1bb5057e0af834092c3323c13890d312c128ce63a91351465058e8a28cc482bf0ea41a9815f02c60d3c794925287030e041b84be7871a266258ac7550be2051c0888117022a0aa411990fd17ce3f5462286ab28562c52749c3c1147a03746e74e438eaa390c432c8652981390e2548fe72951302e60582d099930d3466493e098bf0f4413d486f98be21ba6e7c089212d148e6e78ef2823f148c08f4dcf84aa427265cccb90191362e3248bac997302b413d436786ce3022617c5e511323d4a60cd4ff1f950a2614493ef200d302e10a8f9e97cf3eac0db901c96a3058c6174b15a9822c36a658bac960f05647fd8cb91f352c165fd85e494c3092c749451da2360be428e436d86da2d424bbc24b1f6909367248977049a387a52ccdcf1c5d002e6db800a948f1b449664a439c86302a517cdf104fd26264c48a59095629824f8c3390509233608285bc86eb0e341ba89f08adf30643d3856e8b073bc415c8e9a8b031c2c047420984122332006c583001a28bc52385811485275e0e592090185272e1068f7f22be362a251c4a313ae129c5f344a3894612c44e545878b0e2c3458a85931609161e2c38b010b122c1a2c3c5870b1a2c427c0cfc11f013cce822903b09de3cca722c21f044239127aec0871dbd3cfe88a861124b137d662689e11fad09de32c8276963f48a458f4bc78a5a2f1a2c1cdf50b0538de2968f3e9b3b0e5c92d4239816208e233ac39915cd09b633a826c9807022c601450f83d2143a227c019089d363609a8f9899e30f6471b4caf867a33c23f9c44d0fe532b67de8f5c956707645594b1fa66e36320cfc585033d20be15d882e95031ea46ce485f963e2a023d9c08510bd01863d98060986f0c446574081995a020461b5039989a449c7eb502199a2023a504d15b031d0e061c6838106ea282280fd0630319401e154901f054d2aa606c912715520a92742d1850509023e047830a8f6f4b2c3db4a51844e)) (q (ReplayFast.packedGroup 6 0x17fc21d40bd800e02f47b289e4904312e4a6647cb805e07640a38115260a045c08881b9000e09ec272c5df10d6249c3e589c30dea4da47d983d70f162b2427247cb95122cd420d47498b6e10ec2de468f9eca3c3a325c1472502045c9828b2f26d2106c25cce870e91106e5448ad10a56350459343ad860e3c6c91d419996a62df42bd819886cf106c7d5852b29523f4c3cf428d9b4a09c20afc00703c2057c19e832f067204a41b38a2d00ee01d412b801709722d44519868f005e02b43728821075a2ce4188883905b64b7414689270c964102347ca1d172a2e5c5938b5717222d0c5c0920b0f9601a41dc87010ebe1a3c9804839805e078403a8077026a057c0948367145a095c00b832f16a228cc05686e5097220841d6833d12064a241fe85ed0bde17c48d0871712c611fc96e892711ca20e43f848218252076441085e90bf21b0c9ac415f83c20d9c0af802f015a04a45168257002e2d4419b8a33067e0ea40ec8faf25ba04d40038db10bca02247b8824282bf07840948367145a01dc056802f03b2001c139815f06824b742f287f118c24c6c60d892691d307ac579436783c204a40ec836718be24bc5a886650bc923962db809d163252ec7a688e88dcb4c7c2f68cd7263e40cc2fb85f9104223921b3c1e103b204a458541e1805e011c0ec8a4b03c10a364f98a89151e52ec5b786e483c327b401781d9000e32e48a280c928fa31d4199833f0bbe09cc05583670416256c1b081e11c3e0a344f9815114e127b60ec899987a232e24add3ef191619924a6c1171042318a11dc1b107660ea442186e90ea6079c8a6823b07c924ee33181bd0e7218749df941d199922c65458531152521e6a5d87f08703285c8cb838090bf49b407183ac8fcb18e420c47df927630221b3d22b181203642fe93ef06cd1b9e98686008dcb476453e464b83be3f640dd8b0c8b5f022c65589668b3b17b49874523882a104c008933e88a3114476d852283bf27cc51386491449058e26b82e4821b21c4040c2151dfd00be01780c5005e09f461881630a86150409b812b028201dc03a81d9000e24bc29d85e9010209cc2638c9f03be4c343a281bd1e16020c9148bcb11623684740868d06ea1f7c22685691dfe043410a82b11f4115a65798a89062a2c9a1bac96306e311f466241df82c6020426381d9005e09f40958273193e24bc0ef8c1881030764017827d02c615040958543125e14ec2f4807700ea21e461881370282001c13d8081261a1d1439f8f0b01064afc4b1837506e21f921baccaf189a12a21b8cd171a4607e644e81e588ae12045b94081805e058c2a1892f03be04ac13e853b00ee01d443c8c31026e07941b885b70fca01b48238ec101023cd20efc645005e09f40b185430a8204dc095814100ee01d40ec800710f214ec0fc8273098e327c1ba81df0b6e0ec44fa8f79179615a437286ed09063b7c6624569a31638cc17241df805e05040b185430c8a0dd4263827d000e077c3c58ac7090633120efc1df0c8a462c325888319b216747cf4375800e02f498a8601231633643eb89e483f30764017827d02c604ac29d807700ea21e43228c31026e05040f283710fca0dd417080dd1b9e07e21bac27d0a8604dc0a0852d0072242c0fc87b3048500e6626803886e300bc13e8c3102c604dc0a0800706e252242a181410702179498d917d10fe11f4a23437184fa076474d8d170dd60b946878e3283cb00bc0b185430a8204dc0a0807700ea4c541fc882918ae462c2f685ef0be24ce4797847f0b6e14143c78da11d35058e017827d018a0dc4095814100ee01d40b181e510f214ec1ba827322ae4b8491389f50f120f721bac163005e001c98d807700ea03140f2827d18620dd43f285e486eb001c01780750cc60dc413e80c51862058c98d8c190a7e323c996859d25c6479c94485ae86c731147644163805e09f406283710a7e001c331812b028207641ba827322ae327c1b5856906c628fc29d918510be1f5c5458a8d1526058c4f94569925e1b9c1b8837525c215c4017814122ae076413e812b018a09cc64f853f000e198c03b80750a5a21e429d87d70ad11b9e1b8802f02820dd48ab81d904fa04ac0628273193e2662295cd1515110dd6017827d018a04ac0a0807703b209ec12b80170a760dd41838d051d2625321bac0070a5a00bc0a0807700ea031413d8257002e21e41b8853f1466256c1ba81d904fa04ac29d85e9186204dc29589ed25c6479c622878b1d921b9c18249ed8fca2cbc18245af988a3b2476d452b90e208cc17482e51a2e38ca1baca89167234542d74371805e0504095854506e2031498381e500ea14ec1ba8211218a17e431f88210a550dd698381e503b243fc30d80dd156648fa1b8c92f005e0dc413980c504fa30c40a08c95000e198c09b812b00ee01d429681d910f219945358375262a2b343eb89ec959b001c33183d70f16120c77949ed8d9e3c3a1bac1d904e61994003866306ea1f5e740822118310dd600381d904e6199429d814f0cc62b343eb837518311f5e1729185295a1f5a1bacfaf06ea3eac78489ed151e4ed45494acd80ee20a474085f11b422912535c02f04fa04ac0ec827300ee01d406288790cca2666003885f8cc621165448d1518310dc601780c50282325403b80750a5a001c13d8257002e21e451983710d9e) (q (ReplayFast.packedGroup 6 0x12b44d84375802a006c03c437180a602ea1b3c40d0a5109ce17e820c84773a3c6a542398cf23692112c6790481080661f8e5683b32be45008ae910b22bda0e9c79b0e6106665138b611752229c5db40c98d562cf2056c2f718c20582055d019061d02a6203893f031901de315820080eb4e9c5f6878c805f09f4056802f03b2001c69c81bd1e16198c07e80ab00ea4c3482d80c9044a02a4262888702c228f46438083022246cc03b89e907420e9c156827b05ca4afc30e93e7283a11c485584bd1e8e3b8203bc02f015602b40038d3920b601d406482250152131464381d9110e01dc33180fd033102a601781d9037202a40e1cf6b028d03260178007015a34e4055905b1f3102ae00380ad1a7200bc0ec947d019231d423a80a901564edc591415f82f6070a055c02f015202ac7b5922a819f2ef49df40ad82be01dc03a802f03b2033c09180ff015a20540bd80c50989033e112815f00ee01d401781d9000e1aa411d89e90742031413d8257002e416c64c8c31147a221c00f8f8d22aa335c1399315019e074c11c931b1f8a3a0460c82211ecd09ce3aa80cf28e60ff211dc15f00ea07640178077044a001c11d83fd262a4a242f885f503ae416c9d08477018a30c451e88871f4a0974721423b82be01d40ec802f00ee1aa41128007018a08ec139905b274230c451e8161110e458c3c59155196e044444f9369267227aca6686030fee4d9c23e93451f3d09ce2fa8605002e1be412b8f1304f508ee0af80c500ea076401780770d520894003823b028e1d540888117022a0d9c139930509c90d9e0a381150eaa09ec1198257002e0d9c1f2423b82be01dc03a802f025630c40c2905b0f422274499422582be07640178129018a0584497905a83c33b5413d415f805e0764064947d015202ac0af892f1645057e01781d9019202a463a80ab13322d92065c27b06660832056c1871cea379a03ec5ed0db500be13e80cb015a057c03b8075005e095c00b81e1098a01f40038663037a253404192bf1e164b74986837483c3032c03e815f005e02b412b8017000e198c0de894d01064afc0ec8ced25ba4c3403b80751b0646cc0f083e5044a1874a0e8271011a0dc2112d2bf120653320f0c07d02be00bc003866303b2360c06580ad04ae005c0de894d01064afc96e8129275653243a38a2d04ba2d441d48db0819701f401781d9000e057c03a8077261a48a40de8d390cc64b7406581e1024609ec26380c5193e253429d816109ba0f9411285b7011611b42418fa51dc1078603e815f019600bc0ec8147022e020c0038d3900ee250c08881b92452198c5e592dd1e1606f4986807504f6131c0cc91850b8608fc156874905ca11b4241861d1dbe3b820ccc083037a33b4331930d127635fc48189eb2999032e03e80070195057e017804700fa001c0ec93ab1971032e9d5827a817b2e4c5688b2714062d5a03ec02f03b2078403a807702be02f412b80ad002e0f940cc931500fa048c26287ab011212743aa800725ba032a03ec0bd015a07640f0807500ee00bc0af8257002e0f940cc928904e64c543aa83fd0be2007c0038147022e04547c6823b05d22d9c611844f08ee01f4065423b805e076400392dd162906660ec81e100ea02f40568077005e057c12b801707ca08ec1c08123098a14ec044819925ba1d5437582df0e9202746d54199805e07841c08123017a02b40ec807500ee057c12b801707ca1eac24e86e5098a02245a8853b01d208ec139819911b63ce4145841b05be439c49387e0883700bc00392dd299a53b47d68ac283332cbc22c847d03310e0605e823b04e607640f08075015a01dc017815f04ae005c1f2801f000e051c94081171f1a335c06792dd196e45d43aa86eb26d208e498d8fc710961d242b58483088508e612b80170c8608e49f340cf965e033c3679369097214ac5448b95172e2c9c5c790031e56239c38140cf965e0abc17285690af2135c295844d019d08ee0ec81e100ea02f40568077005e057c12b801707ca001c26e81470362045c08a8f8d04e6106c96e91750eaa53b47d9823b070211ec43f441b805e07640a38115022e007c003823306ce4da496e882086cf051c08a8117003e0d9c1528807046a211205ec1e100ee00bc05e841b02460404228928907fa17b42fa92272052423c29d84c50116022423f827b044a40d2228c41b017a057c017827b08a21d5416f84c688a302f40f0802f04f646142ef841b018a13140808123000e24bc847853b011616dc23f845708a1106e05e815f03c200bc0ec81472502044420d83fd262a17c417482e5055a0e5413d441b83c202f40ec802f25024c140af8147022e04440dc81b100ee01d4003892f07ca106c96e8cb722ea1d5437586cf26d209ec2e184c7129227ac410868f0bfe38dca6645ffa5a617fc3a4441ba5024c140a381170222106c2b493690c9612e42ef9185124e3d9447086028ad3201c172441b95122e5c593831d083502f60f0815f00ee01d401781d9000e15a40a380bd036206e408b811525120ff498a85ed0be217d4698825d07ca09ec6de85df1c8515a60f0807703b2031426e40bd83c2001c0af807700ea00bc0ec8147036206e40888117022a24bc98283e50f964b7465b91750eaa4da47d9827b098e25244f588210ad2001c410892f017a38dc9698cc518e6) (ReplayFast.packedGroup 6 0x9ea3a6cf6304aa39a23a1c2b112191be63158f3e8c4b06cc7fd8fa489bf106424f43bf836606ac0c5405d991e434c02e896086f309d44fa411d823a0c1a1a3d26523f60d1a1b4c28504f61a64138427784fa0fca063ce0909b2031c1ba41898016135a0bacbcd178a2d3c59883791785044e2638284819f074401783bf02b60624067811302ea051436f814700aa0cfc3a0868f125e2f4c34b8699017743ec05d417582260624067892f02ea052449880cf031205d4228814882eb062426f80cf02ea07446c1815b025240446bf82771ab20da213bc189019e05d40948625072e35fc089802f125e0a1483282768c4b04a48b044df82ea033c1cd833d05d105d606781d113d2044c06781d103121d1c0a381491b0606e430e815b077e00bc4978fb30fea242c44f86f90ed6408c0de90fb0d320902089c189022632dc3588174892b0afc1588f1509be3c5a0bac0cf10c21a3a089c18902b6044c09486df092a05d43a6836906ca16ce1308c5e82eb1254067811302521b7c0ad83bf0e7a321c0ba836908a224bc9ce4175810a05d224ac189125e12542fe85f10d8235d224ac1d1019e044c01781891b060cf41ba82a882270cf40c481d1019e360c08987df0fe9044e0c480cf07ce0444089922b067e0cf40e88d8302b612540d285b306d21ea444f8211219116ce228833f04f6098c3584495867e00bc14281891111114619f868e819f03fc08180cf067e049431286de86c3021413682250705033e08180ff0312056c1df81d1125e110400c85b30f42033c5e5870b24521d4a067c3bf02b616cc262836103a2062407f8103088242d46ce892f1d5200643d084512302041424a874320224a2c0674743946a467c36086c50ea116ce0c48046892b1d548ba9171146911460e883bf02b6062407f810308820d84042877b008d110649783f312e50d8608280ff0312056c4978187098e114422083610502061c081810501fe056c1df81d1125e24e411a8c2112e50a06017828086c3056c554836088a3040c07f818902b60efc0e8802f125e2f2c85b8a3d00be24e47548c93245245d4960444188820d9485d8a5288834a2c8ba418988a2150c017892f031203fc0ad83bf18de040c7548da6831311442a0854302b60efc0e88a0d16d22dc45c781890fea16cc3b887ff18e611049a492bf0f6a1d0c030874e831311442a18b8f03a22da43bc81890b661dc42a08b710ffe034c95f8a0d02b60efc24a8949066e045495887a50a09125649785f10d82101c63b84950ccd25261df84510a862e3c0e88b690ef206242d987710a822dc43ff8e592926034c506892f04ba0aa424a80150f6a1d0c1fc862318ed06260ad839f03111de65c784510a82150c0ad83bf03a21de42d9876712911de65b4854102b607441df8d310d3e17e46478bcb0a8611445b887710ef21ed43a1825d07360ba25c7c1d11703056c0c54b7182b60efc26b87f516e2216426a91950ee2355c90e85f91a6239625b8c4d7077e364c2d9855306d212745b78d31000217dc9f78fa496df1264136849a96d311442a18b27805e369a506c02f164e24bc2ac828488a311441cb892f0d1e08b42acc73f0ab111460e891ed02b60efc49780ff020631bc7548b6f0b5211445b785b10a82040c0ad83bf18de03fc49c892f1d522834082813903a2421c5548bcb16d23742228d34508a217bc8634b6f8a82040c0ad83bf18de03fc49c892f1d523664506c18708fe021c5fd8a0d0896120c2f7930e96d3227c8f24b51a1f60dc259ec22109152cd619f802f1796477c4a28057163e357c360837505552c9e19f9212964706c40da8c9e962b0f440234b0d9a4a3da23cdc4070f352c2e585825504a639c2585cf8504a239f214dc29b15d509ce3d383dd04e52b3617c8a428a1b14bc26085730a1a4772265c6b509952b1e8ba8cb71ef52ace0d581b910292a864d88b73094e2e0254fc9b116e612c45c94213991e4afc1094a6b83564892525d159124d28b633191c900d5280e0178f7693db47a4667824293d7187c33049e58e161d3a486c90d1d41270e017827e921b09547f64079805e01e2064c0c101910316062890c9333022c618496380be54424a6c61d0e8a24cc068493f9f36007c38d4193831a1ed493f81929277231c4238978848b3b7412249338f0a16e47ba48e59542084403540c38396030a470d3cf1db1102e205804d00a237da43acde5042e3bfa435d173124d2166497801500364e82425c767278121161fb83f90bda2a7a41cc5f70bde49fc6154075a4fe01d20cecedd050105d6955826d031902fe0ce80bf02e92086880874c902b00f40a342d185a208846054807872a05a23e5d19509cd0a360d9815b05191e8609185ca8f37392c12e47499e4e3d6c7ab875526b51cc688c92eb25511c0e49787411c06375a055c40301551b962aa8e088d471a8c140468f805e0a12325cd2d0de9190e1f0878c8c0b2eb422f8b5e8c0708940c645ff9fa23a922bccc711f1d15a6955901e8a7709ec62f8f1289cb39441258e66897b0f1413d447ba17a400480984df203511be27f846f069111d61698874889f079c4a1844e88a3049c08180ff03a2079c2278019010a172c5b4444f8486090449c86de857726ec04a8a26852b0aec14a441b85b2341a109cd3d1cb6084a1f2cb7b135a12b45b843819702)))) (q (q (ReplayFast.packedGroup 6 0xfbc0de42f7866e1c2c3a842cf859e093c8ef850506b61792167c24f098e2f2c133827a849f09f40fc81151796477c19b83350d824e4c12782cf03b628f413282f71a361b8217bc1db23be278459a42cfa3be1b040fc82f70e8a0cdc385802f019e18bc6a38284849f0cdc385875304fa07e48ef83350d824e4c017892f049e076c167912301b243ec1f9424fa3be0cd436081f9049e0bde1d583a9055627843c582f6849f1c2c19a8bcb0c6e477c360802f125e1874303824f05090cd619a833713c9109e06783aa866b2f2c0fc811523be0cdc385802f066a0364213836104ce09fa213c27d1aaa385219ac1f917960b3c8de827d03f2477c385850506a20eac1d485cd1a460bde0e88858859f2f2c31b811523be0cdc0ed8b1f0e22099c1ae850483f304545e591df066e00bc14c82cf03b6131c21382d505a6135c44191e517fe2c7c3888cef1f2243ec13382ff0a0a201c2b2855d03f10b3e13e82f70e160cdc34782cf11b62f2c49794d90dda37c419a87530caa179219ac2cf0d1e2f2c17b94d90e8a24bc46d86ed1add0bde13e870b066e1a3c16791df0532173c46d8bcb125e4e64083874f0ea247944828659220231bc6f889670cf21792167c27d23be0b5438585cf173a2f2c19b802f125e0a143a787bb116609ec1d78c8f257e278c98686031b4d0a8e8ef83370e162e742a1893d0ea221f415193be84e704148b042098c7e082211cc27d03a2329c79087b683cf09f43bc40b184fa04bc1f940ad84fa09ec13081e7005e04c4092828502c202b41c18931047102b613e827b04c204c4092825f027204d413980ad068224743d3870f059e02c42018df322fa1e4493c87cf13b90b3e13e91a316d102c61a08c1b0272456409883110bd6546430e80b115ce285c68888651c3909ce13e83d105b216cc13981310d66057c6508a3c84e709f416c83d10e061a3a056c27d01b20b3c46080ad066a09cc52883831c2a1a2c17b8d26866b02b413183348d1709f416783831c2a1d9c13e82cf01b223043458e150a3a02a2056c2cf01b2230409880ad19651f3e764847d10d102b613e82f7015a224c13087ce86c309f43578c9c866b09f416781e704f60d8419a83d5005e3ebc498827e9967299434586af0cb502c613e8243047e3694058821a814313cc05049a9838a071c01789a88a9f09f40e8854e99574a249c44ca783ba4382652c03f1405326627b84f90e991aa60e886a89927140c6f54c8b8bfa242462846038cae00bc87d8115252a180c23e4c77a57e09ea5b7d2bf17f62dba63ac697257e43b2301c659197d09ce13e868104be0064139860298e73cdc12a8e5698e309f46be4c1589fa1d32606c61f12bd2e4601790dc96d7099c9104b43805e1172599ce57057e3a8a529c27d04be353c13d83d315021b824eec9dd04a2095482849dd9df6094c762439384fa294a0cfc02f25c6077407e85dd0ae216840cf839316662dac60a89dd181a1f246344b338726067c0ee85dd0b4215c401789b116ae2e443e18c688ff31a5c4cb8da88727075c50e419f83ae2874599827503ba17742d0857101fa4b8c0178b9915a226c45cb8b91038a1ef40a98393012a53f40cf87f927da21044c19251168531a60a98230870300bc1c04b33988a4b8c0eb802f173228745ca83810eba2ccc5c84c45805e26c25e2cbf115e50aee020848283bf077c04a89d9178a0aea61fc80311291f3e13e826d0c05132e40788c90995024604887ce87ff11dc1ff460f8c1e4a425f7c60f18fd2f469a3904293bf2f444ef84a717dd30f631b902692ef0b4c9c9497592ee25d261ccefd0282085c6ef4a779d52126a4c6c98d000e29da610c55303ed302ea1186b09813431413d836917ae50da4a4ca3304f5248e65391ae90e721cc48144e99292248c28084e921112fb60178f7701c6142a5f3c1c726612f9664b8cdd178e13fc84a44f59b8213ec27a904a97c300bc8ac8da6979b050409d90e6978b19244dc4409881214249ae42fb85f634a24bbc25312ed208e9778822904b2a545388a87104a27ca5e1d42507792ef66a4830e96e30cc49184b318bf2236c1084b23807e1e82566c3fd0bda4cea3f7c2cd0fdd0ffe6df83ff002600547a44447810e3aa4223443b921e30620dac1b516610086010843a8d171a2c6524a8183662c8a122c1e7048928fe0ed8a3e90bf14fc42f47ad820a336a1aec7ad06b923063d78acc8e23016c46043678e220d9a4bec7ad1501073e0e7802f12f90f0630e9022840b0f041024b698262363256bc35515ad023ea06808e969f383c6a643bd877a32ca598c1a717c910ee00c843a96331d949464b05a96a38ea1aec6c906b92b062fd8ac0932f18d44cb42278f52089a572c61d19f109ae983826a86db0db4572481990324e42578c4b3094e2e2256fc3451b6d2aa63b2945e89532be457884a9095640ba529c8930481282617181d1141128d66818a54941b11247ae84428f7f1f143df8bb693eb340470649e9960a11f2403c3a1100d25ce29385250c7a105a447c1d1274100362b8847f00191f1e44787c70f922d72447cbaf0f9a2d82208c88f0bb502be34f8499081a104431a80af093a30e413f4961933e0254500494992462c62444cafd063a2b7a3efc2e5032a4cba3d2c61f23911e8602b80788ef700fc03c47798cda0e0c023476b892e) (q (ReplayFast.packedGroup 6 0x17bc22484d50fee3b9c8468e3d20fe41dc11180c1090e01ba065c0cb045a075c8ac854301f6474c6b3828101961114903933305ee546422183ef0472050409586df030a3b24174886914ae0db47fc4239a2b2150ca8c86af03ae4ccc017823906d201ac09686550dbe369211cd1590a86481c17b81d7266611140e8892f0c6e309c0b081850286055c0ac82390086078401243ef9ace075c8ac854301f60a04a8c84430a7e1abc55e920705ee4ccc0658445005e0fbc1328261082a11e443a8aa088f3050476494c71d0110562a195190886330a1f7c27b0197359c07d91590a86075c06582818d2e36a488b849f2a32311a065d159240e150c56a86f504ea359c222853f03ae0744017892f082a11e435780cb05020fbc1ba8cab09aa31521f7d159088a09d456a81d1240e150c29f8d67082a11e40658281284a1abc1f78c5f0bc90fbe6fe8a3481971a541f780cb0db511e613a86b12a3231443b9818d16261c5c4a29227050110562228860850300bc4a28b51147d05d639193530a6d03ee8ac853f240e074407d85a5082a05d44f187d30d3e1ac48ac81d703a214fc07d92070b4a323c20a89ef138506b69f6874c82eb456407d853f191e16940eb81d1240e10544f784450a8600bc0d9815b15ca01640ba85d3160e12442f789450bd64dba0bac445036207448ac80fb0a7e481c2d2815b15ca01640a1831103ae00441fc8c8f082a27bc0d98c1d0a86036c7648281128a4e3c56a93ab1db606b40ba4415882a104c2d6815b22bd03ee8ac853f03ae074423c80fb27ee36241fc83f7036605640ae80110bde11247d24479888a456429f81d703a211e402c933919ae17dc312818a81f711148ac853f0a86481c0eb81d10322062c6bc846d036617a45b980fb113911e60e88a11088b456409c844502f6455c017817d03ae4d04082853f0a8611b421e444583ae45649a0810301fe04e4082853f0a8600bc49785f31d52474c2d2818722ae11147b5808708f1111600c844508f112561c19518838712e424a82b115923c62059c1d1125e06e402980b303851056000841488e711cc1f54cb38e0a1d4240ac11703a2153c40a912e8943045c2928a75094132c602c8f22960331c4358456b8282177a268c02509a215aa0bac1751601317602f87b680df3174026806e86971f241a58be6994f45f423f4a9b8f262a6c3c64ca184aa139264fcf5904aa398259ec0111f490ae615c82b78e9a0adc48642b985723c424b4c8932555122e5f6896887d70fac245446788ce119473e43eb967a0faa64ec21504423e8a5f6c215044239ea239cbed12a211cc4b44bed842a088473d84731f4509f613e8bec85f709f417d4c4384fa310a637c27d2131031e13e80c6888309f4220434784fa0d1a0c0c27d0301266613e8998912709f4449464b84fa192a0c9c27d03251b9613e86e4926709f449940c584fa0312055c27d0155253613e894c958f09f4563426984fa09a2381c27d0e05258e13e8962927f09f449f456984fa15a23f2c27d0fc91e6e13e879a92b709f44ad415f84fa057a2dac27d0b69318613e8c6082df09f40b740a984fa02a2627c27d1969312e13e8fae851309f41444c3184fa3742583c27d160d273613e89cc939709f44e5451984fa146260ec27d1c09252e13e894a982b09f460e4bff84fa363a5cec27d1bcd2da613e8d2e969f09f47194b3b84fa2d3a59ac27d1c292af613e8abc899309f42644aa784fa2a9a58cc27d1c21089e13e82268dc309f43704ae584fa3de2536c27d21810f0613e83c094a309f46a649e584fa40624f1c27d220d278613e8a6c92cf09f4572493d84fa401206ec27d01b9061613e8184923b09f4676467784fa19da44fc27d1f75221e13e8e028f6709f43d9487d84fa327a25dc27d097521ee13e887a90b309f469147d384fa34c23e7c27d18611eee13e8cd48f6f09f468547b584fa32c23d8c27d1a511de613e8c4e8e3f09f4625405f84fa017a38dc27d1631000613e80008c7309f431c470f84fa1f4a376c27d0f751b6613e87b48d6709f43d8468b84fa1c7a336c27d0e35199e13e86d88ccb09f4336465584fa199a317c27d0cc9189e13e86268c2709f430945e984fa17a22e6c27d0b99172613e85c88b7309f42dc45ad84fa16b2285c27d0a15137613e84dc8c0709f444344c584fa1312238c27d08e110b613e842c880f09f420340df84fa037a02ac27d00a90f7e13e83de870709f41c1429384fa0a4a10dc27d0435035613e80d4831b09f40c6416184fa05822b2c267213d13fe13e8cf487e71684908433584fa1d9423842f798a20342167c02f21c9093e27f8c14840b465413e94150b9107fe36a874c83f30b043a64113812a289201cc02f0072436c3a74039805e436c01c40e18026435a01cc27d005e1d4c01c892f0dd21b8c76e89c2807335dc089402b80560cdc38580390e9e1ba48ef86c1125e2f2c3a98541191e081412784c704f500e613e892f0056093c5e5870b0c6e0bdc50983df03fd00ae0fc91df00721b049df827d0072477c16781f92656038400f9399049e131c5fe8d5d17960cdc3858753191e227c48582430e2230c4a4c802a85ef093c151c4c70d1d00e619b870b0e9e09f40fc824f098e0b3c1518bcb23be0cdc017892f05ee14b419a91bd04f6385459d8038866b09f41ba82ab0b9a) (ReplayFast.packedGroup 6 0x1aac12a8ee91cbe0b2437c8e790496068c744486590c2088c12a8dd290c30954772474385821d0a42ec2af25cd00369a2800c877318cc21643b78e9a326447343b587720ed41db8b1690971ec40ae89ca907315048ca48319b362c22411ca5304be1daa402cf2d04aa39523fbc0470c3a1d1451647f3848a16f23b7c89d0ede16923ecc5510fa74c44035479b841a1ec46a889fe8f331ce433b85368f2332647534009984600223b7d3190a2a006c52847498d5e24bc5e986b320a60d8212dc1510456096a034d28300d1157e2af893e8e63323c63a472794261992350c1a722a113a6350902a861f135c4639118823313546e68abd00360464a68830e80c3127402e808d0ad245f41a9806082231bbc02b81db0d52051c8d991a1022217e427491850a1e2b1c1e644e983b61bbc0a381b90d52244c8d085f9123a18ec31f91b304ea019c0f8825d0ea621943a980eb16062bf43a48add07ae1c9c2748adb161e296c18e876e8e4f216473b85b68ddf015c01e80788db704146ce8ac08d53076c08a8c8c8d4700bc4978117225e45cc0a3805921f622ba31cc91d1205179e3a78c570e1627fa264d3150ea9115e34b93da86ef37641298dca8607127c0dc85288557500429381b901b50a9e4978d44848b47d42db422f85ca0e6c31341f9a42215120f4c2bf03f107960ee8a3c833b36d40a080070e8a187409b866f18a20dd417b86950c6603ac60384c9084a0ab41704193802247da0c7c18f0b9a007c10380dc81cb43d413f40c58f0e0314072850503261b0437481e91be23b7413d941d1101039606286e90f161e1c36082d50552005441493290036064c88c932718c61f941a687312176060c01785d91f8a38dc600872718f226c47718a1c818b064c16a878b0d8207a40629329073e039441c822e81cb0b5436086f705aa031436082a9003e1e2c3989119217617bc3108e3723fa0792062c1930d820b549c9878b01ca06742f382f9060609140628157054e176449342a78bde08be7e2834d253e47a41e989e4818b0314023419d81ca00bc0ce815703261b0416a93930f16135c874822f069a0a9a117c6c10556007c117848108ae2cfc4d68b7514322bbc5bb837716e50a9e5258fc481cb00bc38a85e7032636dc16a90f3214a1e2c36080e509b2483424887872a3a18e4a1b93d313a60da20c9c02f032506ae2f987cf0085064e0ab819305aa1b040d5939905560ea400a801b00f225120d5c39909923efa0c9c02f054e1b0416a93930f160aa400f9119033a06ac3f9878703d21a8c0c983e307c91a8e16a932907321a8c34c827a8d471e2c0d592111061192e28d8a6c83571b6c16a932907321e2c3c381e90bba1aa40d586a30f0e179c36c864b0a36127a36dc2d50f0e07a472086a98d2e0f8c0c942a7833a1e2c24142458d820b5437b419d85aa1e2c36081e90c42067415582a71b2a005400f86f7219a091423f419d833a0054926419d8d820b5415486210f0e07a40ce8df10d621414638419d8d820e6431081e9033a1e2c36082d5055218843c381e90a0a20e468e469f91da25fa312c61d08e2197a2d6c3dd225109163c38505220a2bb2117c6c103d2367c68f86210fb1081e130823c82af055c1cf93990d820e9c3c582ab002a006c0f4888e82af1b0410386ef045e0aac0ab9399190d08be0ad9181040e1bbc2f781d123d228f47d94207830608bc76992690dbe060c3608207048a1bdc0f48df10f0a06346cb822f074a16b4156920703a2325494045ad802a006c35443a5860218fc108801b0c4d091642593990321081e0c18d9720d5060e37186e90306081c1224347925e37c2122c183074a1e1c12285e684af000464242458dd608e440b868e840f14ec00bc257002e3b720c7c2632849060e06786250dd61ba43718f13030616b40c887851da60b8c01781d1190e4ba48b089e502b21cec0c9830b048a0f2c1b441838c4a0b8c37186e9030600bc081818f0f0a063476e8a2e831f074478982e30f220d1c504818f0ec63694103827a8307189417186e90f4e1ebc39d914d24ca060c0be80ff0206110465d86171739189639e87471a8600e230bc1250246049c02345eb824a172a034c069100917a603488c28bcf1e1c0c645ada4d21e2c695444f83a2224c227426f84de1b8202fc05f042116965e38c9717ca093c7aa438987122f622bcc3d1098d14f63cd8bf08a6f18742dc860689eb076c97c44ed80de245225cc4710cc111e630b8f9d223a21742f388d088cf14f49e84087810e2662222c7a706ba0c2a14fd51918a20b8c068861d24f20a7c49944159046237a1f7c4670af10db601790fa862708fc5e1862f0bee17f408a8f4485033384133838284730a4c63841ad98e63d84799415589ea31ca07dc4190926180a065c22d0d1d01be22281ad22b201bc0a081d70196111429f8543240e00bc07d8239087a4b84430915716ee2dec5b98b7516fe2cfc3fb857106d613043df815513a908e60eb915900de4a24903854301f61bd4189406f819645642a18663088a01bc0d6c5a51af101be8ac853f03a2032c222806f0bd2154401784611da501be8ac92070a8601bc37a80fb95aa032c347406f83ae481c8ac85430a7e111407d80cb00de05ac01787f7035a2b5414241ad8f324fb40d6909109da41ca037c3f907ee222c8548013002a))) (q (ReplayFast.packedGroup 6 0x29540868af2810700bc87d8375261a19640c08741067e2fe421680fd01060f067f08da681071d0463b83c101061a2c61a43c1a47a036a0c0c02f01a629ac1ba86590cae24bc01591b317f203f40c083ed06d24d5499c849f0782290c2fa43ed805e19645fc80fd261a195c49789670856012466c867b1e3e0d720c0c65917f200bc015818101a629ac1ba8657125e322c1f6896715ae189c17243ed805e03f432c8bf9005646cc0698375261a195c497836926aa143c99c879904e711f41ae4181830200bc06986a1261a196432b8bf90ed60fb407e8eea830300bc26380d314d600ac8d9836881a704d409b8181005e0dd401e82730cb224bc024807900ae034c2e1869c81a700bc1ba90fb026a04dc097803d1eee01e402a8123294a10e40c08659125e01241398105196646540b480d301fa369a139c135026e0604659802f08724c3401e807900a63ddc09194a5025e0dd430984ed0f962a7a0c0c03d00f204bc02a8137026a196432b87390c1e17f449e867707be36b4602818104e6242a307c657125e18363578536887300f403c802f025e015487d930d0cae24bc2eb84390e721e6433b8697091110e621c8135007a01e42eb80571796014c09b8659125e012433d8fc70ed510e621c802f06ea00f403c8181021117d67408743095110e6017837521f604d401e8079025e01542eb805700a604dc4978105121219ec21c81690b860da22ebd30d08f912663fe849e88a31c1c3a940af816e124c05784188583009c8548bbb08a218342eb93150bea0fe423b8829261a17b48c5860f05821262307c45121522eec30685d7261a4c548c586b10d0d17d65dd90a90c1a175c98a8451004e0ff498692890bda17bc2fa918b18ae190c307847f0d62194c21986878a86012a329c3fd0bea150c04e804b111e006c658460f806e00cc731460d8a5a11445dd90a909922eec98690a88baf00dca294549805e3ec2228c54908a1005e01780170bad152e31086c1068d15268548bbb0a924c340138141249a453a2a4d0a90a922eea27bc68d183230043eb86290c1d13ce5d8845f16c50d2e37e88170c8a0d2a12dc81f1082096a265cb3b1ab5128e9108ab4885f072c135408ba5ee022c0b0442b831a45d44b3875087ff128c5dc435d9c8236a46d343598d321a5c9ef42e3802a19b2135c7c308561e020d6c8471efe127a0aad04904aa3afa025c02f25fd002e21a8f4a800700bc0258003007e20a42f89315027601e4285805300160b9c1978c6f06b21792005cf91194a012c0a0826b00064c5498681ad02aa0d745f8800b05c50d763c98a5b16223e1c7c0877728fd06b601f8ca50096050409d812904d6000c98a827d0a4a06b457982e39496303a135cca500064c54025833d066e00fc41485f106ea0aa45f883f905c609ac23b8a7701fa12a2135c04b007e20a419b8003262a0cf42f8837505522fc419e814102aa2bca025c00318e600fc41485ed262a4c34626826b0e321d54160804b206e41347fb8629006e0884878404b809609aa160cacd186a4ce2025d30d262a1d540018c4d1fe6525401f8719000631cc41486090442250440687d5220609540258eb684d74c54986800305d2313457e89dd060a1c8c7f14003a62a4c34135802f026e04d46368755026a04dc7c8887f13f6266c04a80030fe109ae98a803f105217c4986807900a604d409b81050f5a31b43aa88dc80974c547628acd1d76012c0f7c4cb183d012e09b8c728007012c98a8ec11d461cac2968ec50eaa000c2a5404b805e125c142835d0cb2195c1608ec31d7a07bc5fc824b1d06259c025901104d50d7624b81ef06423a8a160d30d1d6a07bc09b8c7316660b04762850315e50b5e1ae842c8583067434341ef83de04dc09e812b05d232bc0ce866283df07bc1748ebd261a3ad40f78ec509ee0abc01790fb1d460b8c6358057224239c20f7c02f21f63a8c17181ef18e60b5c63581231d2e015c1838e71042a0bb453341ef892e3af4157930d1d6a3a8c27c8c3b042a09ec738825f0bc9000e1578ec11d46088496a8eb50d9e0ba430688b9058213cc2708ebf1d760ffc3d18ec31d72151c33484530d56194c46788d710ce204c217800303dd0b067608ea304421b3c296875511722aba025cec51d4639c41608dcb00964bca160c52d1d8a3a8c39282c115fa1d5473882150c32274c40788c90d6a1b7427b89ca8d6b3b1435a89991d75274e86889cba61a3ad24cccec50d6e3a5c5e59118927f31cc15f8fce8d8f3f8c1298ffc8d47045c3518528841b083413a83408d7f1d1433782f7066a1afa209c6350a2a4c64209801b232a17c43638c510ffa1992499c745266619bc31a8633079a4b8c93548ed8c6a4e6a23cc72308f114ce299832691a300bc88f89c2918704940988392915f434ca1b489da5762eca445c5d302c122060e789ab1429219613d886193de097c5eb460b86ea2aaa064c0fd25fd00a6014860b019113968af847081db199425c4091994213941248f0c806300c40768090908b2d5425389a68fc70ebc2f245cd831a0d442e6453d855e14f462645939c72121c71a429199a62afc2c98aac80e74ccc9a0884510c212dc944888b1dce42447a8908d1c7a0a4411188110fc6030403948458a2a2112430c4b707ee0fe4445934126664a2485485ed0022106428a886510c2) (q (ReplayFast.packedGroup 6 0x4fb44048b7283db01a413a85df0d621a4c43d87d6817701bc03481e304ea001c8ab80bb27b2168c3c58789074603b40f68463091626042ef813725121e8a0f6c007010610b42ef853f02560dd462881571e7502ee037806904ea001c8ab83b1017616840f6930d24521abc04185df154e04dc172853f06ea3144462808116e60fbc10a896a810302046bd41ed800e01bc05d85a100d21ac42b2845d091502ee0379157076207b405d81b1836201a42ef81370b761ac488b8693252a339423e931507fa17c46d041ed83c601bc0fe9157076201a498685df026e06742dd82e5295a04340cf40bb80d2078c02a8275000e177c88b80bb0f9d01a6037806881db27842d6407d89820552034d157162a01a403e93d907e603b48ab81e303da0e540fec9e106f101f68ab827500d201f40358a53188101f603e93331bf901a68ab827504720e8c1ca8069128a041c08082d31a1a47143899075120a44ec4128a4880d309d48ab8b150a8608e41ca83a3152614fc00386a706d6095c4f98069132a2b445588a7310922a62034c81b103a07f4368899d149a29bc55b8a7b038a0eec04f810f02a201a212bd157162a14b429f8239072a0fcc970857111a907f640d881d04ae261c4ce81fd1319095e54a81c50f7a0294538423983c609d48ab8b1503da01ac11c89450a862a4c52a89f314ce0c5c40280f1151108e6003816f2622445c21541eda2ae078c13a8707128a045448a94d1087216b2076c06b1bfa187c07681e5804631020f0c06524f905f60be81e1005e481c86a41e182fa0a442b891d282fb05f42ca8a8882fb05f493b89f882fb11342cf4171a2d6293c0f241558d1605c2098c06f16b904161d4839f0765040e5ee81eb095103fe8c586b081eb54648e4831a815b01941d3819080cb03fc081861700ca02b436f8939242609ea056c0ad00ca185c08280ff02060744017813102c224e40aa83ab0db609fc07a850b26fe01aa07ac17d02aa061c30b81d101fe040c0988161127218bc082817b015a0eac017827f06d61e0403286db02ae4a94037874303c22bf407a831d11122b842c48ada81eb03d48338a6283c300bc3a7850b0fb105f608280ad02aa0eac30b81d101fe040c0988161127218bc1b5878100ca1b6c0ab92a502fa1bd43a187af0f4e05540c3861703a203fc081813102c224e4317810502f602b4032806f288a1104265856c82fb1ebc3d38155030e185c0e880ff020604c40b089390c5e04140bd80ad075600bc13f836b0f02019436d8157254a24bc754806f26aa095c4a58d5b288a1c643d787a703d61d0c0f682910472493427b417b89da092c12a8e8c82af4a9c48841558c2e074407f81030262058449c80650ed504c6032817b092e02b40828bfd02ba05ec0be80ad00ca185c08280ff020601bc2f2844f0bfa242c42e944502a902b6032861701fe040c0e8802f125e3c4c13d82851272172c0ab8161173a00640bd92650d3a1792032c0ad06660f4430b810501fe040c0e880651272179408fc1b304da290c4094065815a0ccc1e8888f015a0f442f281350c2e040c017892f0a9e0194056833303a2100c10d815d02b20cfc09c80ff00de113c31790630bfa19e413a866d14da047c97f40ad820a03fc081802f125e09ec14289390bd61a6409881e1015904c607f810304f624e4015813110fe223e44c85e490ff041407f810304f624e401782850d3202b61b480ad24451b6e0bd8187020a074476586db1861161e5d88bab0ae62e62220c0ff0206041403781d10ae251142c3815d253611022d7d2d1186e43f21cfd1b7084900a67be8e19205a00a481542a78d2e0a9a059c0b3149d0bee0d882fa84d3097c13442078cee16ba0dac1b303690086009802082af0e7c0ab4085810a081a39bc6210e6d219e0d38a808b6b06cc2da47cb83661f2a1acc00706b1031e2e480c69027256c0b047fd993a2542372c7a90dc91fd62968a4a817f071405f43ad822a0eb23eec2af2071146628c84fe82bf00fc5ef41318262057a2dac1a70b691f2e0d38c60860f0a5c18347ad88c61e8e15c850307d50c0652183010b9913a621989be88c713a411084628573201411082151e050ace3a6890d05660ae2378cb312329174604191c88b1b135443844af8dea2cc437843e3805e12bc2e88b270ae224bc72086970b1a1d9494b843f0f1a16e41f18607066a1ac22c6c58d09622dfc2c48b728b1b1e8c2c689bc8f4727242c489c08aeb4ce4647806a895f12bc5bb857316e512be25884af0aea26d40038ba68f0345fc740477787a23ab239cc3d10e864f5a383c9930f351b767a886ab1e9d1ad63b288a28d3b098c121876303191a2e61f850689df51ec89984ef12b11a1e33a927b0f1d055e3fa800702ae2b9a135c6d104d50fde9de921e80fb07749a0807d07ed194e0ed949c87f34a2499992230d621a541fc8a85002244a46fe461387a21f72076c61f0d5e03b21bbc37704aa0944710402380464aaa307c7a704723f6a2fad0fd09f220122edcbf508f9163e2c78e910bb513b677a82491f9110e63d38d1b06160b4c59a442ba8762da21e0d0eb21f9034e65e8c911e8613ec839408381061cfc017854321f64c3421683c1005e0dd404185410cb22fe4528892f0ab2195c99c874b0e8a034c9868c751796189c172818183020fb60f482b88303) (ReplayFast.packedGroup 6 0x157c627424780b21f92115cb251655087686c8007288d082e0f98fb9050907ce49781f30dda1cfc3a082018106011a0f9c1830d621a6429d8c0a834b01940c841a1813e01a20a2c0651d5504960ee853f25f1047e543898f095a2a42087d1c9230e0a6c1a38504821714b491540fb84ca28f402f4001800203ea04fc3d10bca01fc03281db024a0ce41db827507a20ccc461862f0bfa19e453283650366137203fc27507a20ce419981db023e027c322807f0216043c3588a690d265044a12410f80fe027c13a83d103b606840a2810f0fc1068603f809f0c8a0edc1e8833f005e04a47bb81a10fea1f820d0c8170a51043e322833f03b6045c09482fb049a290203fc09f023e0edc13a83d10666076c0a0812d249a191435394d30d621a4c6ff8393120e093403f89750076193a085c02f034a3ecc1ba922a813f027c08f833907a20cfc0d083e70569027e19c8a55067e0ce457e811f0d9e09d41e88333062200bc4cf8ad9158a1c0404f81f302161cbc47788f1103e20cc46588df04b20bbc3ce8229048e08ac125828715c61dfc8e68afe82170ccc19c8ad904ea2b140f9833f15fa1c04017899f023e076c1888797082a042c0878af524fe30541c98830834309d419c8333067e076c01781a51f660d649ef8c71222d047e08f812d0282080419c83d106660cfc0ed8311034209d45f887e90bca27741cf8393043a54647a941a184ea076c0178afd0bca22641c988932a323d4c34381a0835b082c02d81ac823f080419c827507a20ccc19f81db005e1fc413f812921f60dd408f427f8fe248ac97c81b7298214f43578c2e840315ac13f833907a20ccc19f8201185e295213fc27507a20cfc0ed95190bca45640968392840309d40ed8bf104fe0804a8c8c510bca0d6c144420183b609d45f887e91ea6076c13a8bf10fd2080403789f2840300bc1c682c718e608040788e6e858f0b1c70f43e78d5e31c208fc5e513ba418c120811f2a3214f457e87210d8d0ede19f83d104ea004c1db85e50777418c35843b78026546412085e4873f2fc433a827e87231fe488b437d94a63f120a5c1db02950de644e89ba86c71554216435f85ea0d5e07e86628637019455542f5805e39020fcc70b03f10b3639c90b884ff09fc359426b8e0a1b320cdcb610716289a0aac6af2516079a077c0fd01de22840aa40ef81fa00bc07789bd16c62edc51487c902a615fc11840ef812603f4017857d01de510c709838b033626cc5d086d1085d066e1fb91be81df1d640cd8a0f144e287c37f832d10ee03ba0cdc02f033646fc13588ad16c226ec42b87c307164b1a135d1bf1152226c3ed88a51202224426086d10b822564283836b142e01b458d80e9052e2f3a0cdcb591742071c1c5826a82ab00bc2ef8cfd0a5a05543ac819b13662d145d08a1f038a260c3de815307222bd20cdc75909820bd40cd8153144e282c3de86d10dfe260c196851114021df444b82cd11de254c50242f589821d648c188a9114a226c48087db05ea289c50287bd0da20b343be42f58982460c45488ad100622440178d6505ea260c5a5837d0b810bd6a7e899e82ab14b401789bd17462d3451484c1130607140a993ed15fe03c404a8154859b0ccc939806906d603bc3428bb28597165c05242b398460ba2148c36308d909fe15283591895095e4238c7484a324bc496416d80ca0f9a0b5c67906bd058e9b4816281ef46cc56340f380ca00bc305409984aa298200ec01d0ef602640a6813702821d3481680f319c620444318efb20e6053463f40f3813205048168efb003a08541108fa70522428a00ec16b0e9a015c7d3805920fa014c00880991df600bc0a087cf027a40b410a81e901ee0074986816d04ae03cc84883fd050217c442f891c81ef40b40f482150e9a05348398ce301ee202c84890cb1ffe0bac176890d0d96368488c401d80b241f400d801d00224284944847714ee0b2c841416b826e026604c816b007a01e402b8fa7042a04d4816416b84fe41cc0a6909b0e9a00dc069816b00b2015c83e8fa707e20edc42d890d0fa2444c3f5850909ae42420b5c09904a2428c017837504fe034c3a6907321363bec1db890d05663e9c10a902d02d60abc16288c120a225f42168663037a22aa0b5c74d029a23ac4ee816b059a2582159c25121463bec148c6811f99094613f90730132426c10c82211f4e40b402b8efb00f2094400a83b720a21fbc486427f813200fc98680792146015c47b409984fe4c341368efb005e263c148809915090a4613f803f005e04ec2858ca5213600bc14080fd033e217c4584281a1ca166c5ee427f9df600bc4ec806501a62a22136c5af0eaa2a4a12bc6151c4d08e606c8065021107f63ad8d1283db1bac45941b184ce06c4529884307520a141ab8703189e0d020d8c2f50d360a048c3419d9462163c20840bba2ae078c030c061257d020636a8b7c80d3001c034808101764c3435785df026e06744e3806f06ea294454489d90d0502ee2ef8069222e020413a800722ae0dac037853f0a8604dc09590fb15260dc43e792e10d621a4c94a89f301764f641f9895d03624c5410e94390566298c52f8a5b0b82297205dc00721f64a244928cc28103078c2ee8069000e24bc13a915701760e541cc81ed261a48a435785df026e06742ac853f06ea31445288081033e))))) (q (q (q (ReplayFast.packedGroup 6 0x6d410c85510466081424f847700e508ce8c584b7249a11dc59e41b5a62a462c0da4219a61e4d049bf85ed08ee462c8bc420d8a8600bc49780c924461ac440b80ff0a961a4c300924d0c423974008942d0a41081686f91790b3a15420dad28907fa11dc8f541b182924c342644189924e151487e411989c613843a640e3924631ca069c859030a16da028c051007616944818f0101c6088c10c80d30c6e04648c3951104ce006c12986c30e821c5c5fa802f024a09ca08cc1190b4a0bf46db833110e610b433141198c6e1c4448185a5031206c417e8db704a6099c5b581190036154c24d82048363240c8c3951104ce006c1298a510e8213d411941898c6e1abc12982fd0e820832069c0e30446086406985a50c82211c86289e70e2206240039075065e093c0c281b083131904388820f00c6319448185a5031a1b941ea868e81c712b47188ddf09f638a2028c03b0282240c780856500ae319402886410e2206d46214051807605047808051120616940c4824b000e04ec09480e3061e05842fc871084a7240c2d285c9031a1554470424b82820864069890300ae1aac017837515f622f4378421997b6326462c418992060abc0c4833480a3240c2d2836307ed00ee0f882170076014412585a512060a5410c8b3704a60fde1af802f06ea06f42ed425392060d8c2d2421983e2085c12582951206169410c83f71e82094c1b1c6af0b9200bc1ba830f14a219b428f836284a7034c79e82530d1e0f4465143f789f6034c12a8ecc861f0dd48ac8bf504e50a5671494e71849092e0a68219042e07c40a08c3910ea38b4612874b0a0238ac9db8217043238b42098e230c5a0f6c71786af0b92092c26b84d326ba382c2a38e2507ee1adc33484870851092e10b82191c5a104c711862d03e2142428b842d0aaa52b4705824b06860a548ae84e50cc10a563c482531c35092e1ed882f052a19ac334882d161a38944369345090a102a028c03b03e221c41e08c830f5a119c0178a970d5e0dd4187403b9932086410b81f109ba132c01d93b701a600bc230824e8077085c357803b1206034c25685c904961e443878051049f094c6544051920616942d985690276310c31c851f01c500ee01d824f042e07c40a088750b92104c27685031bda37a46f0846522a618b40288f8310b6121c3e884091bc513b601d8e351c9a391c316805108ca454c7c1885b0b261f4420444dd83e2201443883c10f5a119c0178503082601ac357801d20160dd42328b3b1f06121c80744cb97b6050464989ce895b3264673410d842a0432187ca510cda145c1b1410d88ce1eb408684ad03d2238c265830f0fbe20c2265c2e515fa0c7456c44ad80d6001c1ba88b30d5e2942233c7ad021a132c256821f08ce13b410a8df70a063772233c1bd005e0dd41af84dd14d61a848ca84d90b4a1de423385a7198d13b610f82151c0112b63d6810d099606f440283c1005e12b426ec3751071132e33187ac895b2a5c281906089330f8c8d6448b942e056c5fe4235846a15a223ac7231525113ea8c91a317910d5617281951b763322054c77301520d5417344418c7e1c4211cc0410471064e0c991a2882b1c4426e4411813e4eaa202c6af0b99094612891168327064c6e4875083a7074c4e842b1857e0ac478e40f3805e3a1407943e1805e0dd2119c23306820f0219ac79f19322c0a17dc67708f90bc649780ad0612187417886350cc20bec0a48a4f26fe0cd4357806b0f323be219ac61d12be0bc217dc6350106197a178c0ad0612187417d8149066a174417842fb85f602b420a43cd805e3ec4559849e866b00bc05683090c3a0f349868bf921f60bec535849f07c21984331863322b210b47f08b2685f700bc87d83750c3a2fe4986892f061200f409780791e46142c02983e12a32198417b8633066a0bec244889e87c300bc04180c8879b00bc05683090c3a0524527937f00d60f3424c92fe879b0c248ac42fba18e126c5f040ad8e8e02b4017865b13e249e2056c0ad125e0f3214fcf3b085902b62088747053e0bec056429f88220cbc16d809f005e24bc3a383110612187436786452a32198414f84b90c6a0cd42ec8767080a249c37d844f07c2110446a89a7009e26da208c7470c3a365c30e809f0e8e0d0408a8a7e879b1d1c30e83cd1ad6183432e430988220c22231c5f3020205a2184c3090e8a0bdc17d8482889f2ebc5b08b4b1f16289a220c73324ba23e45ad8b5d141e22ec41543e1923e1ccc47d885707c249745f3897e87c3255c5ae43098cde1d141e683090cde1d1431885fb2a3217e44a683e0861319bc2fd85f90e8a5464184861d1e960cd4506442b98d6154220ac0470fee10469268933002a1afa201c70b230d0e7e2d5839e87ef535452c42a98c6a001c13d88af06d10606003806b06ea43ec97193a7090611f442c84d908963ec401e83f7192a2d9c154818087ef29ac481849f1a922d9c15483ed15e50fbe4978a1305250f9e2e98c470ca90f869088b26876f0f84900439f947221621c9c39d15cd0e362fc85fd0be21c7c62842fb8f160a7a177c0fd17262e5425a89b0858f07141e388551002025c05f89d6856b019c1e1429b805e3f92144c02f13b50a1e032919a8507128c141428580ca11d213fcaf107c909666248e1f13e62a3453e8a9513b2229a126d0f305fa) (q (ReplayFast.packedGroup 6 0x30a068d30d090611f40418c512a32001c1ba90fb038e24bc2448bdd256a112c0588323064a169c2548bd901a2143c64a86a8821b071c5938697090a020ca8c930d015e001c7d8821d004e00f413e8b6f079a0c24600868d106205340868eef07e109f60e38b270d2e001c7d8803d043a4c3449786350a6e043454f423f810602bc24b80c2815f3a0400390fb077602bc11f800701065464628930d21f60c14740906314a637548f482f1048206042628275184502be15380af03b604f487e82b5057909e689d8b26815f09e440280af038e2c9c34b82a7047e001c24f80530172550c1828e8123d2021413d8bfb0bde17f41cc839508b216f43798ce916e509e61538278815f0a9c0578279826e09f487e40af838e2c9c34b823f058a00fc1828e81015e09e408b8603028e21f46ea83530a3609d41ef83ae84f30a9c0e385750bee37544b58278858b001c7bb423f847e4a2411f82bd1d020c1452992d9038e2c9c34b82a703a2019405782c504f21f3c30181bd08e6530455c42c582ba218443340af94d602e4057851b077a09ea13cc7cf0c0609e487e423f9d020c1411f85ef07fa0b1211fc1d1038e47a46ea87cf0c06015487e8927019e08fc121801322110b1678f8e80857b071c5938b6f1d010ad6296827d14d61a840e382b50ef2249a15ac0071d020c1452992d904f6329413e88050a5a071c15a8b2708ba3a942fa88e71d2a0d3451942b5994a11f400390fb1d020c149558a53194a31f413e852d14d6071c33d82b523ea120c497913f25a61ac41c68180856b01643dd427d800e00f47bb812f007a001c2858375024614b40e3892f124e4a8429287af0e1a09f426c856109424f345938481261e3a042f78da4854f020c14cc1c70413445c59341c781fa0a9c14c8209000e0a5c628837522b204dc29f8309100a46540e38def16e50a9e03480fd01850a6601f88290c3e0a5e034822c84131134944806901fa030c4b541f986aa0ba20e3c3f3033e271c2c6419b85f21012011c61f004620a4332801318b505460a8837f0b2e1f042978095099905b63df816d0f7a2d840348bb282db2d8c0348bb480e319141978337062204540e583cf10aa22ec40081c700e22bf45d78b4b175225542b98a2702da117a038c19b174a2be403886d5144649740b6c52d02d9071e4748a888337072c29a88ff24ba15cc36a8af6833312645bc4197838e47ca07ac3071631034e34780c3864224bc597831100122d8411680f504f617b430f80070186077403791590a7e283c5ab857516b24afc4228b5307e649d45ad8b6318921702061c6990bda187c30e8007134e04544978b5d17b212c495f80b9093a2d4c2ba8433086e251c38a8c6b05d2034c3b78b56817f04540038e8f12220c1c38988172a3227ac12190fb00d502de49786971b7a127c05b842a803f31d43314009965e0c44004802f125e0c8415e80bf032e2ebc95a84b10d2e2df400f80110036251c05b8f23174247d42008ba90a1a2e5a00fc02f256a1a5c0618015003e0dd408086ad053208242a890ff09bd030e01792b50d2e2ebc15381070186066424f854514d5066664784190c7a2442061c0c31696236c08a88c70e2a13a44df8ba9083a2e5c26c85730a4e48bc29688a5116a47720cbc009005e02fc597832111b60af43e38311064a2a3c5ee821d0186065c87f88c7128e0a6427482a70c3626fc21a841d09d22a34538892f081a181c1fa84830ae248bc45688571a65065e545819725f6323c03589112346205a0cbc0c314e236a42198a8d032e2a22061c1150b9e4f741838731102d02fe1bc832521c90026037802f058a2cbc1888321057a00241928a9513e639ac90f885510021fb40cc8a850b32025c05f8177018603a415a419980de27cc90f88511196067c2cb89d112521d645388a8d0b9e4f742d081f90bb100260e5806f176e066c51387c3164221544288801109a232c0048b7d033e165c1f984ef175100265db87c3039601bc0cd8b2110aa200451384b30b32129c04b8b2917664bf45c5819902ee2d2c88b814f0ee203a414b82f100120d92162cb2f0622481c017811529f6077490892e30b460af41628b7d0966129c5d98b8b222e0e44a8c8c4711150b163e48325150a27cc46c8a8c857b263c19289ba856f123c493429580ca28da139c0651af1094e0e281cb141d093e1c4897a848f063428d824684973c945b9423381662052117c6110ce108665568aa509562652106c93f057a0b1440241ef805e142a0dac61903dd06c601782ee835b4afc0d640c9819206c4017833f1f7d032630f8bf903621d2c986861f261e48ac19b833f067a00bc49783830192290c359801b06b64e74a889016819306c449780c9110e24bc0d883830c3e032432b83d90e964c34987922b22de45640da85b7037b07443bc89e2836b00bc49781b10706187c064865707b24a2c3a5930d261e48ac8ac80ad066e0cf41888539093e12a45f9897b0dae0ada064c1b10e964c3430f930f245600bc49781bd181a3b7c06441b1836a06c43aa937f0c420ff40a441b1836a187c98781b0836b06d439f820d0f5210b4a85420d8a8206d498693110aa247dc008933308ee3e9400a80130c3e00bc06486650aa246a41848543125e1c9c945865707b216dc0e88b6525622d3c117820587da12a20dac541041a) (ReplayFast.packedGroup 6 0x1941058b49176a16240958b5f06e64bfc8d6852d0a5e02cc3508779173d04ae5ca8009005e082c5da8589019e2d243ad89b9039a131c19d812306d651d457d40cd975a00bc4dc800901622e5451280cd01f22e7c0958afb230a170c5da8151169104ae0048a91062a00ac59640f983b6150407c412383b600240588b950a5a14bc5cf80f98e121a8a066cbad172a28942c5802f137207345af87cd1c824bfc04d91ad164214b42978855173e21340528afb063e2a42052c92f0162002461a8a75097e07b448b8bb5218651ec5d3409b96be0e1c5124009819a2ecc04d8009014a2bea004c009144a03e401789b902260714058915706d60f145d98b95230a260c5da816d16921b4416540f9972a2ecc0048a25175a14d404d80f915f646145da86d10b8a2d240d4812a81f32ecc04d80a586462a4204dc009144a2ecc0588b95014a2ed404d8bad1dae22dc3fd8497230a0e6457d89551691026e0528bb5001228945d980b1172a455c9ec83a316f62bec2ca809b01e21b544028eb314561dda052c009144a2ecc0588b950eea1ef4368859701f2455c1b5802f1372071408980a516920e5437a8eb281f32ecc5ca86d1001228945d68535039232248bd85c5273e1bf457d8b490b9e2cb2004cbb301622e54017806f00ca07444dc8bad293a073429a84ab17120024091813d1e2603e45da939f165904f65d68b950c0a16242b983e3176a49145d34123972a01bc5d6802f13720dac67f89db176900260588123176a3c4c0048b5e82472e545d9806f175a14d401789b90b12048c1b59055235a1d6c5af83971691048e5d9812302572cb418e8a90824702c403281d100de527407cc06f016207440328115028e325401781570bc902c60588339019b0a6c5af40b195f607ac54840af813a16dc6fd402980523aca051c8fd0db101de51d8cea8067001c01940058002445c03b80af038e028c0028647057e12a2051c00100ee30640669117042a001c0328137007a048c0978755099e02c4051823704ea0ea2066c07700020334095813d1832224c1dd40cd847e000403b800706ea43ec10a892f01f209d40ed8c1910ce09dc53580cc81f3030c05740cd84ea076c18982410c0625ba058c89313da028e449837110f901de0009117015e088400381c717b900ce1058426800b0854057800500ee0b7c0198091193e04ac09e892b12d21b6409e812b1126043483c827a80ef001411f800700ee024417281f9032a1a641ba862680ef02bc03b8001038e04dc3aa822104da52ec54982551a7501de0028215029a00040e38007125e30643238065026e00f4091812f05be04043aa889301623ddc1a9886702d243d413e83af274e2c9a002c23f055e08540a68001015e03a405182550ffa001460c807705aa00cc7f480cd262a534c07c932080ef0b940fc85b504c21f3c1364005829a000405182550ffa092401b80e9047e0abc05786a70c22001400e872302ea06d43158f970fbe3db2002c0af128220343ea880f107a20448b3880b104e432c308814d0002028c12a87fd01d208fc157821506d61a9c16a803302c218ac326872900ee4c5407c8fdf000a026c1a4416184aa1ff47b78daf262a03e2051c037047e053400080af17da30b4671881110c6028c73d8e7d1062058498a91531ce5058607482af1cfe1f7c39181b51cf1028e0008c2d015e05345f68ce3101a1f5401b823f042a0dac35381970c5619340ba872b01460b5477d8ef1013204ac09e85b5069a02140b040a3855e338c40590cb104e20448b3880f107a20343ea86a70c561934394807701d20b9474f93150145065e0008c2d015e05345f68ce31022459c01b823f042a306477b819701d20abc16a85b5069a1f7c0428ee50f9e144c7764197800230b4057814d17da338c407883d1022459c4058827006e03a4157821506d60b9498a80a31d3a3b44066937d05da361c2378533051d028e671880d0faa203c41e881110c6459c4058827219600dc353862b0c9a1ca403b91531d3101de01b80cd26fa0bb40fa8077051e0c9c051825b109e065a07cd4d3006e071c00382550ffa338c4058811101e209c8b38863107a08bc7f480f91f4508be12a822f17de3e3a117c0370d4e1be207cc0cd26fa0bb404a828f064e3e2c4d14033842a0b54157814d000202bc019803701f213e498a94d307d6338c407883d0532095415a8f8f045e41ba14cce731da23a64117c72b1b0d00ce35382b9006630b47278e531cca18ac176872b0652193441e88d280671a9c12a80331e0a08bc7af40f9806e0a6412a87fd056a36bc0668fa318a603e417685e31a6d0ad63538f6f045e3fa214cc0370d4e2fb46169321019a39b474e822f8c561cac117427d84ea076c189423f800205345ea418f869a063a10ac497015e030c00088170532180491189e882af015c12f90fb0841053600085650d6100060578083000248a4086c275018503460688919164d034631b8c2718ea02e40de818502ba47f2000c083261a02bc086847d01a20004184814c80031a5c0038fb1007a1a841e686350002076c061414d825605340ab930d015e043423e8083018609d45fd82151061055e057810d01a2121411f8083000e0dd452282eb02ae4b648e2834d18022064418414d815e04340688697000e3ec401e808318a20dd40e38c950a1e))) (q (ReplayFast.packedGroup 6 0x26f20bbc02f131d05d601789a082db00bc4da4165805e26b20b0c02f135d055e01789b282a300bc4dd414d805e261209ec02f12fd04ae4a18ddb04f5044e04e85b702f503b61788752818f0ac466040b5833e2e546b68b72814f224c9438b6f044a06fa003c4031879000604f849704ea000404f80c5000e0eb413a8001018a027c0038aeb07460e643c38d9107a63c4c933806b01da1b842d6816500221bdc48a8430800f00041788817013e3c4c13a80010f0e0e641d1878b05e201a449783df031a2f0c34b869519f6001c74087d702f61a2405a8a9304322624255858b062e281a000c0c70d5e09d433a809f092e076c8c28f1306d6044c18980a70f0202640958091058600046208a548257026459a874315fa1c947e281370fa5029e38380a7163d044e06386af125e020c3938b14818f027c07f809f092e0dac0ed82750cea0c4c3c08c190fae02c65498723013302649f840a7922a2b0489440a5800e445c5b44097813e0d0200fd519003e112a03bc115000a0a1a027c077137900ee0e583cf10aa213429892cd0d9e2aa41c9857b00762cfc47a8b768077213401d8a1b1442107c505403b894e025ca518b40805b0f14116802d03960f1405280c3079e214c47980c7012602941e280c3005a191400392b5164e2f7453c803b170e14d4027857324ba2e1436793a6807700b400380a503960f1406183cf109e214c47980c7164e29e45ee811718a2207c25581130f5e1a6434a8347016248044f58691014e4e9c59581f10076520c09c830c822700b4003892f014a072c1e280c3079e214c47980c7164e045c17893a71ac6044c24185710b6231a434f41138c3e47dc171844e818f191400380c725c62a840898bc116fa129c5c541139706129c5ba40c7a56a29e45e091c2805b072c1e280a501860f3c42988f3000e1a5c88b81130ece00b43fc917d018e127c6478368818f0f1491c4071836e0762016c0a503960f1406183cf10a623cc08987650ece445c178892f0d2e0e3442a884d018e1e4c2b88071005a37d457b8ae3245e10744df90df017f00143ec402d8226031c3b383c50186252405f802c80e302940e583c501860f3c42988f302261d9c095911705e202940e583c501860f3c42988f30226031c3c987650ece1d5c34b8855109a001c1a0827b093a02e495f841d22fa0da4670813d21e614fc0a08070827b15c425f8bff0a9a2fc457b40c7822e1d9c3d39117125e1a5c1c683c5018e04ac1a080d18d2e2164908911705e2546454d827b03a2127405c92bf01561eac8d180d082570cbc4a440c78f4e1a5c42c9211022e1d943b3911705e20f1406180c72a4e09ec95f8a33234610e41858c83024652b48b941238a5a1bea063c7a70d2e21644a381170eca445c17883c5000e031c141951104ca11140e88a9a818f484488b8697078a030c49780c70a5a048c988930d2346154424f412386d611542418198818f445c34b830322e6468c53a80c700d5044e88b82f12a3219144978697071a0f140618007097206343c7878d0c3e1bf42b88113128e1c543db812302560d040358fb1007a25ac0c083c116e504ae88b82f10f1e0e744a441238a5a14fc0914113a22e0bc43c685710d2e063437e84b90c3e1e3c23895190c8a24bc1c683c501861c5c3fc8113025614b41cf812315520f9a095c3c5222e1a5c178878d0ae2063437e864501864564493812388be1cd45d741138aea31da052c92f014a1a5c88b83ef0e4e221c32c8657142630ac45985050192084c2ba83cd00d5029605280fd000e07cc1e2892f0d3e358c5ee8153045a195c50981130cca0a4c2828383071a1e3411588b309a629e406483191585044e00381f30d3e24bc34986430ae208c2052c0fd0eca029459385a70f1a1b8c37483470e361ac2052c7650d2e1ad488b82930a0a0e0c9998657054e22cc109806a80ef001c08980fd014a25ec88b82f100ee47d4219923d11661fe203bc113000e03f44bd91170cae0f1403b80cf097a127495f917d0056302203bc11301fa01dc0918baa8227072c1e280c3079e215445d81130256053409e8a28829b0f1400381d712f6483c13d413d976e0fcc5d88ed7173104ae0e583c501860f3c42a88bb176e2eac0958bb1027a23fc5cc413d9756161c095c11303ae28a4095857f173104ae08981d7024731a45144113800e044c03780a482272dfc51481130b2a2e62089c1cb16fe0f1406183cf10aa28a42538b8d012e20045db800710ee0b1c0bb8067014a03a488b81250c8a2e8c69a8b98819b1b4437f853103f502ce5bf8b7d135a2dd45b98531148d02c65678ad2814b26f45bf84b11761026e64083c7039626ea04ac36b19fe2d5a03bc077174a2e4c2be8bb08013002407e800901622e544978bad016600bc0668b5f25fe02545da820b144a06ec296852f173e045c703836711663c2c1db409581662eb40668b5f23f221544268801117600bc00492ff1c8226e45ca80b1125e16242ea852d0a5e2e7c29c840f0466289404d80a515f603c404a8176819b2eb401789b9001202c45ca84c7024603e4095836b173e28942c580cd176a17540a888b716921fec2e18afb022605e2066cbad172a04ac512858b0162002407c8b9f005e26e40598f31230a2d24015811315f62cb48ff8837286502ce5d6800901622e5401780cd019e) (q (ReplayFast.packedGroup 6 0xcc2b8839b065e16a402a80cf02fe02ac32a81f9010a371c1118c18815701bc0328423124e235411d8fc4811300cc2d485b1019e01d41b5857100ca01fc188806f01550156019807502fe310c032807f00de04a40378055261a02b41f080cf18a2050401980750ae2019403f831119be240c05e808921e6249c4e2819b160502f602a80ad02824c3403283e1019e31440198cdf1206191403a817f1886019c03f806f03f62a2405c80bc80ab00cc03a817f1886019403f806f00aa04a691c8b2680ab01d409882db03a200cc0bf80550ef607bc1f08141019e15c4032807f062201bc2d4814503a200cc03a817f00aa04a40a0806502b235a40a7952c82b3445c4b9414f806601d40bf8c4303a201946b485f90cfe11f2098c1d1006601d40bf81ef188604a40a080cf0ae2019403f831100de025c09885b10b52053c38a852921e6171ca568bbc829f1bd40a2c92702be370a098c07500de046659380e38172317a067c07500ca01fc067833d04160eaa03ac03300ea0324037806501c6020c1b68c870412057449a40e380ea0cf4019820b0ae2019403f831100de038c59384a905720bb42d48385036e1d6486786d703f5038e032923d0d2e445c24f874b22de06f203ac06f01c62c9c03a832f00ca01fc643815d10c9038e03a803300ca074403791ed0b620cbc2b8807f062209ec068ca3305ba0ae417681fb012b0c0c36881fc80eb00cc032807f00de074403a85b10b5202548f68ed317fa15c4188913b015712a416e82b9036e1b4c1764095812e00cc03a85b10dea019403781d1190e4b2c8f68ed3012a11dc06d8102812b00cc2d8806500fe122c2d48571062201bc05580e3012a14b46e14095822a01948b780591a920252055d0a509aa14546548bc4812b074467b9031083217e4055407580ca3b4c643806f164e00cc4c5806f164e1a5c4b6403380ca0644068806f041203440378095034a445c03281d1031601fc01981190a760d0434c8be900ea151460d951d0ac501d603281d101a202540d2818b02b201fc019853b0d32445c139814500ea120459193fb051901d603a8ce4812b01bc04a40d180de034404ac3a701290346056811900ca01fc03781d100660eac62883410f1a46dc08a80d10316300c23f8b26823301945c740958396019403f819103a2062c0ad83ab067a1f1c19783b504e60c440e6811902622d840c0809516c504660c882db06d6056c0a783bf06220f240278855109e214445d884d038a232c8ee9183242e1e0c08c841d08a611fc5b941cd929206da0e5c06500fe06440e8818b02b60eac19e87c7065e0ed41b58273077e0c4476783c9009e213c0e283e30aee11fc0db917d06f507164208baf257a2d1c5d28b2b0d3228cc3ad92330e022e1c2f48229091a09c48628c00834b019403f81d1034a2e041d5414d839a073c0a682ca816b02d400441ad84ce0c020b9c0fd0de9058686281ac81f71a7411e40cd8d7a3eda044c32f00ed018e1c580cc803f30cc5ce4013826e4c4409c8127026601ac31b8013137e31d412b80b90aea018c86287ab0e2a43fc14782d68027058409b9311027201ac31b8133024e019407483090026040408389052a3231442f9814f003e0a445938c671432177429f8069135215c48cc808901f61ffc1b781730ff621440618a1913520f1c5a940fb80ca118c1c985ba811302240698e80803f11f404584888027058409b9311027201ac31b8065122a0844894918904ea03ec43780130522084a009c065122a462409b9311027201ac31b8133038a44a407d81cb02ce004c0b0801f08f9072e9888137027201ac31b80650266071448a912901f6005400981cb08fa305c24140fb826603ea0e5c139026604dc988806b0c6e019448a912901f604dc988813900d618dc0328915042246244bc8133225209d40e280150026058407483090c8a053c0b4829114ae2dcc50c836f039617745548557076613aa0e5c1f527ca22fc69a82b0838b18dc20a4161826e4c4409c806b0c6e04cc09380fd0e7e150432c8c8f18ea2c9c23e8677011607c4244826e82a7174c15a85f2814313ec050407d94322bbc5ba816516ee03c40e2815300f905360e5814c816b09fc15384a502c100be01780b4809f00bc02740b3805e02ca04dc02f01350c1e017869e860700bc5f1424f805e093a15bc92f056d0bbe0178378845700bc11542ed805e25ea13fc02f04fd05564978154829724bc0a54259805e096208fc02f023d082e017820a820700bc0814281805e0a02175c02f06b90b7601792b4801724bc00542cb805e2202163c02f27bd0126497804881cb00bc07242c5925e1c9a15ec92f09a1077e01781de857300bc5ec42b5925e111a158c02f13bd0a9e01783e4853724bc2ac4299805e0da2147c92f18d50a0e497882084fb00bc54f4277805e0ffa12dc92f0add09064979020847f24bc2c04237805e37e2119c92f1e4508c60178aa2845f24bc7544225805e36ca10cc02f13f9085601789d8842700bc21e41fb805e29e20fcc02f17b907d601782dc835f00bc0d741f3925e221a0f8c92f185107b6497893083d724bc66841d9925e2f4a0e6c02f1355072649783d8837f24bc50941bb925e44020dbc02f1ac506d60178bea833300bc4cf4025925e00920cbc02f134906564978606830300bc4d34179805e) (ReplayFast.packedGroup 6 0x14428c8de50d0603040b24051836600e402193331d9200b45b986af02b604943fc803b027e02b40288261010901465b9807f17a221d45424043a2b200b6357803b0072010c0098051005a195c3a082eb132e2ffc155402d80a2010c00986af007600e4016805d05d6265c5ff8cf680bb027c01d402d8076027c021803907f63b245a9805d02ca1f1c016405d80862334028c04307f600e459380db05d60144021801300761abc056827d09ce172428f91a5085a48343b68a8302bd014602180130d5e00ec05680390ff209dc4a584e680874ccc0ad86af007602b401c8ec905d6087491f899716e60c44028851510e900ee01c8043137e2c9c034815b007602cc8d481dd12c6032a021c15b008e00e40ad814f12e201ac25b807305d64ccc03480ff018500e601c8043011a2492021c039222e00e40ad804318820a5c0d74043807217941e8822c807300e405680430bca1abc02e8b2701ae110c58e849481af359c554861280bb010c01c85e518be1abc95f8bd70172017438a82070caa010c01c85e50d5e317c8698bd7257e093402e4043807202b40ad80d71cb245f45fd81f7092618d40b3811904ea27ac6288155043607dc3b880d702320234021812b02e2251c15e8025184243cc14e80e682e31fd420c871d0036092a0aac1670ca900e60ad8047002600e404680d71cb245f45fd80730c6a01ac021857502c20a8487f40398072310410e40398072011c009806904f60f0c5eb40398d5e011c74085e5164e01a403780c3007205541d7415b800a2f34593869702b6020c358415b82b605c40ba8b7d013e056c5a9831108be14d45b94175979a056c5bc4171979a056c1f18b7882b7056c01f8ec9179a05040ad803f007a0db40b880832a3202b4224846d101209f42a98f8882e32f34104415b80f2014c501815b04f100ce019800482b705648ac41538952093c1978127829a047615c82dd28b208aa08ac2dd057208ac2df8306820f0b740fc8325057104061a9865481eb00cc14a40b383ba02ca022c033050d00c63088e810132371c6008723232500be8279024803b17fc70b801d261a00bc12a8eae805f1aac0028008803b385c07a9315003a4c3401f8ca516461dec80481370ffa01141ed880502ee0a0460f815900de202c758802f006227ca07ace17261a2c8c3fe931504d903a63fe8a928167045403e8142812b02cc17a809503b604540028142816702248ab80b300d2078c03080b4816702544e340a7a1fe048438a80a706a21b248dd89cd1275029e87f81210e2a0634137820f069e25e204ac0b30e2a048487f88c701b2029c0f19157012a0b4c13781ad069e24ea053c2f50166029c46340b380fa00ac2a281db2246125c01e836d00f207bc3d0846b023a1b144bb40a784ea2c9c12b820880fb00ec09c91588077056c923803b00fa068407e821300fa4d040ae896a80fb00ec0ad924701fa01f40b885df26822cbc4b5821280fb03f401d815b248e4d0403e92e108da084a03ec03b2682049c29680fd02b6491c074806f0ae202d401780a70b4601f40408009044a12cc36a81508103002411284b3027a055c0b684c10a0e223444a8897114a200c3ed88f5124205d40cb9203030101f603e8081044901f65a1807c814f03f4017924703ba1bd405988690426455c03080a7013102ce40493e9043100ee0ad924703ba01bc083810122b2150c0939211030600ec0a986730bee17f433b86b10e2e02d42fb8673046610fc64780f48077060c8ac85432682056c923806f0316445c0d08ec916a62dcc0ae816516ea2df405987c90075062e9a08ec9030645640938101020e4d040ad924703ba534c05a822f093a029c6e3868d18823e940229530830745642a180130cc5057e04c817b09fa1a320aec1a10185056e09b915882b305040e3414f87f201aa097c14f025e0c6c06a83591601053e02386f500020c241164085810a1a320a2c0172846051401c82a2828b131c00b878f0ec61d84141868e80730b14358401785e2056c0af815b002e264401c4017802e0c240a786b10289053e37486e3068e051600b83090e7600e200bc14502ba051437186e9068e005a0a2c6e907fa0bc40ac87b50ece1e1c0c18135029e05141f0833f0fce31ec71b846909060dba0afc73d0071056635886e907fa053c37587531c0e11440ac81450e16468493280c508f6062c0af803d038629520afc14f0906057a0c5c2d107d613c47b2415f829e36e42a48cc482b30f849b4414f8dc61ba40ac814e82bb0bc465b414f8f0a18943c584c7019505160a7814502ba0a4c065415d8dc61ba41a381b082b71b8c3748159868e0fbc358414f800206c20a2c1b1037e29a2098c1d100de5272094c7af0c1d046634b825081f3019497440e3867e03e2005c5ef0015033e3d783a4803b007472640bd813e125a055c64b031902563d48438801717f4005408980d2270a042c0910a06026203fc4ff058e294203ac68f006701d4019839b065e01bc02a8b2700ca01fc4a4403380de0154067803300ea05fc0e88097023228f202ac08500aa033c019807502fe074404b80e31479021602a8075065e0e6c5198c5e80ab00cc2d485b100aa033c03a857100ca01fc0378089065e0e6c0fd80852a3231443b9809508460a7a04ac3110a5a13cc16e80950571021603780750112)))) (q (q (ReplayFast.packedGroup 6 0x34016800b05b248ac8fa804300721dc40fc8019106a09547244019800e0062022c5b3020100360058045073a0dac04f827b005a001c0078055062200e40068049093a2f5c05c867b1baa1952024c52d05da0ae416e894f10a6214418388f31196074c091400d809229a40058045073a0b641b5809f007200b40038055029a0c448b78d71009e018c17682b903f20b740db800d0eb201ec390823a80c7003c44c809f04f600b40038055008600e424e8477013a02bca5d8dc4809f011404f802d000e003c02a800b073a012453482d922de35c444c80391fd602bca5d4049801601141ce82d905b6027c13d8699005a001c02a8043055e00e4322951918a21e944f591a30c6611c495f80a902a6042c14c404586d6027c13d8699007200b4003800f00aa053402186b114660ae416e86452a32187c8d1822b28b214b415b4043813e001c0078045027e04b413d8699001600b4241847d0116010c35885a72a3202b422583931465010e01c802d090615c4022852d0622370c003800f00aa010c08a804e808b00b4241857108fa09ec003800f00aa0c440058039008a0344027913f0b6e331c20d82b905ba0c1c11581fb1f120d2c43585be808b00e400387c704f61a64016800f00aa002c18886b1015a0e4c4a4830322fa0ae418381fb1f8a028404c4043805a015401c913e8053333c1d7400f865e002e016802900aa027c0038097001e0bf400580430d322b2a021c02918be002a014c00f0016001c01c8023005200040ed82750f36029c2a2402984f6002c00280290046003c003869914a60ea41d9804500860412022c767025e03146a9404380160ecc003802d073e304a014c00700a2061c0984023800a011a00ec067003a0fa400dc4830059003e00780050036003c6fe8a550036003c03580470052002c0118065026608e4020930f02de17bc0d991e9108609d40524029800e00e4933924d0e6e17e435d926b0022445c20b402383d2003c00d8805059200a200dc00f0046006c05f8a3e8037003c002800f000e314400d8f070d5e008c0ed80390fb201ac12e91a32622127c02240238036003c00580070072030c1d980330f721f643bc81888037003c005801b000e4c344f591a30fb21a5431984250045006e007800500d5003e005800f009201d402183a900361d9c216404987a2002a021c09f00ea0eca00dc00f015a00b49d38007012e00e403a95190622002c1b587af0c661c5417c91b703d627ac038839f0c122af43fa8b030b063f7437d8135122a2c146798f930ca100661dc89ea801f027c116400b8086445c007800b03461792005c00f0c6a00b400391a308fa19fc24180390032002c01987f3263d002e00c802d000e003c8d1848308fa1abc005803900d602f4154917d00ea14742db4019805a001c00791a308fa1abc0008129084a45f4154400f817a00e413d92bf0205002e0038097000a002c0078dff0d61003e0058007012e00e42f0400b8072001c628809705e21f742548161000a179403591a316dd001e00c85790032003c0028049098e011c1848275000e01ac988801b072a0b9400586af0047011c03580390046127c62081f88017131c1ca802d03722dc43578627080e0b1c00581ba803700140238049000e01ac98880190e7e0c24263800f000200e401686af03b20ec43a480451b52127c23b83be800f0064002804904ea011c39f80072442006c1b08049003209d491084c7230e196432b833b0352043c0e483d313c1012600c8275000a01242f3806303b602f401587b10e0e0b7c8d44063803209d4024800124260754015884a8093445c002803900d1003e0248083001d0126031803900921782034cdfd03f10126031806b08ae0122031d0750031012603582f10032131c32c80630002064c476873f261e48c40ec83b105ca101c02482ac80c700cc023806311da0a1a031c033003241d4035833b0002445c6568bf70a464ff42dc405d9d1e179200cc0190459014601980f4807700cc07c40198d5e0064100833d0076010e01c81028033020c32c803b058a1d2c3328019008501161728204808700e40fc806b049e07944fa40198e7e076416280830cb20064021825f0fc630cc0224043a6d6128a00cc6570cb219940e4873f03b21d2c1628083007600b40218c9b1fc2006461988e480871cfc17d802c80771a5c88b86570cb200ec1c181c90086017463b803b0086445c32b86590d2e0e0c0e481f303da47dc0088c3515c9010e63b8697005a445c23e84350376172401d81ed22fa1d2c81882a8807700b488b80830cb2195c34b8043058a199414d81c9007611f4035843518ea058464d88ed0d7100ee01d8042809300548fb4043805a445c178865927a2012421a87f88077445c32b86590d2e19940e4829b00260b14178808323ee0044459855115ca127a01cc02d242215c41f980fd007231448ac853f09a6056497182f7033e06840eb815d009e00ec02180630da22d840288ba880c738fc0608ee880bb0b8c8fb404f976e2d8c3e4804e80a303bc1a1879500da22b442b809a8087010c5ad84c116b1010e01d825300862ea45cd8a2100c62eaa021c0ef09820d0c3af8ba1174601b44fb403b830204f40bc816d177e055a01cc1a1045900b601d809f045a00b403e815b0d5e00ec056803900864ccc764813f16e6) (q (ReplayFast.packedGroup 6 0x25145eb8c41007d004e4878071062200142f2800700160f4c0098fc50bbe015c0a386a9022e03dc5eb803a8027002c132890f0bca001c2b28057002a1e841f080871646120c3e78d730ab635843db8505100e0e6437a806e800b005448780050026179400383d3004a0bc431b800b0e22099c95f80d500de00bc03283a3227d00960328015000a10dc48780130bca001c1e9805101aa1bbc2198027072a0e8c4f08025008244fa013c90f000a00540098071062231042f2800707a6014406a8c190866042401382bb25a600c424880428027004c0498c8e802701a4002c90f003200040038005003a179469f801301321b441c08044808701c400f806f01b21d0a00ac06b000e0f4400a80730086002c1328267121e01d462080771a7e28ac000817b02fa2a74032859e80ef001c1e8800b04ce0f4c4a281432352309c62e85ed0f0e12ea03ac3d100ae4c5404a80790f6e06ac3d3820680e7010c00a82f1121e01ac1be807118321cac03a406b921e1792021c01505e2243c021806b062201c2035c04700ae2b1a021c007003a005400b800b04ce243c39d80a3040e05ec035819c802b001c4878043002a17941e9809900e2306439183110016099c13280d500de0abc03a888323ca01ca03ac221152501ce60c90c5234230046e38629038101be03885e5003e0c043a14015921e01c418880990bca0244161801f05ca005431b800700161c441e9839504ce037431380cf040e0bfa00ac90f0132024403882c3003e0c4403787a100ae00545988007012a143a037c90f18320264048807105860c448548c4100de00c4039814880e317941b58781000d01be854890f08760264346808508f1003631b800f001a1992028c2650015007e00f80510011014e8ba82f12021014602880fd15f901460cc801f09661f1438c800100de4eec577805d15ea1d7437f8af700a62ba42ef81d70a5a280457993ed237e0cb4454877d11e60142037c719277612cc577875d15ee014c67e8ae880a7000402e83c500de285c500858527da10ba028c6ab0e5900762a185de801b099c0064001a5c6456407e8051000200242598150800348442d18571012601c4028852d00a6481c00484b3003a04f436a80f1000101c6022805109663112028c1dd0bba168c029920701fa024c03e800f16e601c40288aef03fe2df2038d05716e600240288b7716ea130436e406d9d020afc048406b80ca0bca034d2bf0015019e02e8685001101760038009152a017419f8bb70c921044031c3d10d8d017602e8bb10112001467e80ba80bb002425a817880ab1c2c0768b6c80a74614003405194322dcc0788aee80030004040400980020022027c00101e5012e00082ee809300041ab404580022e52021c00106bd00fe000811e80770004a86403980020a2201ac00111a100ce00080e4805f0004606402d8002077a014c0010169008e000852a803f000411b401d8002089200dc00117210066000804a802700040da400f8002198a006c0010d49002e00089c2800f00043474005800208c2001c2cf000300b4005800300020bc40028033000e120c03586370e2230cc0c2801f05d1001e016800b00020bc400288850006001c4f5800d09ca0e6c01d400d800a00b42d48272800b00040038003007200140068013001e194a002c003000e006400280d321f900160168001000e002c00180050036120c35782f1002636041cf82e88037187c3d28c10803314b4006c0030045001600180050a5a008a002c005000200e40a682f10c8a002c003839312922ce408e400584f60004001802921fa004c17886450016001c01c82e905660dac5eb81268003000c002800d0002000c01c802d0032006c00e889900d611dc24e81f8803b09d4001800701863a0200dc003000237f444c8c408033000c00580070072011c13d8545017a076c3298395022e18bc16f8e81188202c460c400d8002000c01c800f00360064006891a8033001c0868003003a006400080030036003483d8dfc8033000c01c8051001600b4740802f060a16441ce8ca6801b4db46fe4001801600e400680030002325474780031d0100360008003000e00e4016818921fe231c38a8adf22e613a4a564001800e00e40068001222e041a006c00300ee000c00580070072003400c802904ea02f41d682d30a8a1aa2014c007018500660068003000e00e44b2400d801a000c0058007007200b409090ff118e1c5400c8029051652b42aa8557016e041c0ed826e8053000c463800720ea034a00cc003118e00e40168019068a171c12240198006231c5918039198e0a2a006c00d001f000c002400d801a00e448d400d8072003404e8003005a29a494d83bb1881003601a8003805a027c02a8043001609ec006836d07c22c8c09d877b007e014c14c81ef00060b6c0148ccf009e05a2001c09f001a00b402a804300923124001400d805a027c02a800b001a017402280490032003c17380ad04b1003e0068007001e010c01c9311027230bc43c4019801a0124022809f0016179402e802d001e0154021822700320962024c00b013e09ec34c8043001e001c35891f718a202b41c98fa8808b002c00685e5013e09ec130802d23ea01741bb80391616085c0fc400d805a027c02a800b05b6003402783af0c260114024404fa74e00b2024c00f1132) (ReplayFast.packedGroup 5 0xbc00880150bca0264006802d005e004400a80250d1a00140368ec91f4100960178011002a02641788c2d00e2003400080251b8e009c600804d00ce4dfc9678e66804f002c002922c802b00bc006800104be009c13d801d22ae0dac00a801f0dea0b32017c3110016097c0384011801a004400d80990bca00b616f800102e5004600880270132179436082d527260034003800b03c6099c13282ff1f65009e006825f126e00340008015069a09a495740258c42000402b80fd095d0046008802514a601b2010c0010a861bd2008c013004a004400f401584be09ec1ca82688023001c1d0800d003a3a3c178802d183100360138005001a2c8c23e400d80221c64017800707a200343294011805e001c1e983d10022002c1338265002a1464023401580220014013802f000e0f4c005826704ca146406f800d16461aa4489848109b60f2a008c011003601c401380050442087c60c85d71b8d004600a801b001a02440388007078a00441578021065620fc41e880f08b652ac7e182491dcd008600682c11525005600d8015013200841788c19001a02440388011000e0f14157832b107a203c4a0402180360bc460c822100e1005600d800d012201c4008802f000e0e541e883c5055e00143678013010a00dc30c883b043e033c4df8dc70dce0b72008c007005e0f4400f800d003601b2006c02f000e0f44008800d007a011a006c011005e001c1e8800d0036009c0028021008203ac01d80148083006c017800d00e2007c1428742807749fc5158285278e0902010c3d100a60f7402a801587a246840a54011805e001c1e983d1001a006c002801100420054142823f042217b41ee80cd23c90056013800500290086017800d000e0f4c013800507a2006c0108015050a023c22086668023004402d8666804300bc00383d3001a008468c82110022199a010c00d003618ec0758042801b001c01782d305b2006c013800507460e8400690ff0016099c13282031296044c010825b002b010423e400d805e0e841d183d300360b7c04c807105a60b6401380050016099c132847f008a146409b85b7001a1da42f8826b0075003601783a10746001401382d908fe0b7c00580450b6e04dc13383d3003600348f2805f0aba03240f38014808b0444023400d805e006c16f809900e20b6409b800d00774724018cc4108ea3062006c02f003604dc6e383a1074600142db90c51802002c1338f7307a60b7c04c80710bda17bc02f855d031a1c5c284800d02363062017c01b0bc9009e00289bf164d0096170820d003d005633e86230329004e17283ed003d001648780710622001400980070016))) (q (ReplayFast.packedGroup 4 0x192438c800f000a1ff4261806706460e8c00f4001800209840088719000a001c0ed800d0666348451e9273293d0036003826304c2004438c83050caa0ce409c816b0f96007c5f885b9004202ac01a400184c21f3c0d3800102820f5c00340018f66050413080110e320004009824300ca07443e7817f001a001c1d0801f031e2aec1f6401380020e5c00340018f664aac0a0826304c200141f087cf026e091c1a98169006645f40148019000214fc2b38163076100460088013000e00740008067000a003c07440138022000402e8067000e007454983d100260014a3f83390045004e20880068023012c008820b00ce001c19d801f067e484c00983e100ca00ac15280c68027082c00380670012006c87181768023012c00a8007028a0f441d180170cea0094023801f07a60dac002802b00264a9407082cd0022085407d873f1bf9004e00985511895009600b83e1009e00ac1528012802b019c00580070032000c95f80150035008e1c7801e80370014724841129e900560038005067e01640718cf30ff900463a18e80801b0014003800b00724cf40f091fb0ec60a32002c01b00e20044002802f001a001c00e800f0061004600286cf005e00340038823003a2c8c3d08049007a30640428022800b00bc0088015013201c41788c190442) (q (ReplayFast.packedGroup 1 0x177c0f1915722fa018428d823480030024003800506220f4401f800321a600042ef4009800e00340088719001e00243248062801b001c24b80090022) (ReplayFast.packedGroup 0 0xb000200240038005007e000c869849d257e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37287 : (runProg 6 (evenMask 217) (s37287,get4 s37287 0) p37287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7648,(R u1 Z3 1)⟩,⟨(R Z941 u17 17),(R (R Z5105 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z6778,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3696,(R Z7815 u118 118),(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5264 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6064 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u22 Z2762 22),(R Z6934 u70 70),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u76 Z488 76),Z3873,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1382,(R Z5552 u106 106),Z1382,Z1382⟩,⟨Z2155,Z6328,Z2155,Z2155⟩,⟨(R u63 Z3025 63),Z7063,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z709,(R Z4761 u106 106),Z709,Z709⟩,⟨(R u22 Z1511 22),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2356,Z6608,Z2356,Z2356⟩,⟨Z3200,Z7349,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z7681,(R u65 Z29 65)⟩,⟨(R u18 Z985 18),(R (R Z5152 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1874,Z5865,Z1874,Z1874⟩,⟨(R u113 Z2575 113),(R Z6837 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3727,(R Z7851 u118 118),(R u15 Z315 15)⟩,⟨Z1273,(R Z5283 u84 84),Z1273,Z1273⟩,⟨Z2029,(R Z6090 u70 70),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6970 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4138,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1407,Z5606,Z1407,Z1407⟩,⟨Z2235,(R Z6443 u118 118),Z2235,Z2235⟩,⟨Z3085,Z7107,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4828 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1538,(R (R Z5777 u36 36) u100 100),Z1538,Z1538⟩,⟨Z2376,Z6672,Z2376,Z2376⟩,⟨(R u63 Z3242 63),Z7394,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7724,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z5177 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6875,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3765,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u18 Z1303 18),(R Z5310 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2084,Z6128,Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6989 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4418,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1442 u84 84),(R (R Z5664 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u76 Z2278 76),Z6495,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3106,Z7134,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z755 79),(R Z4869 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5795,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6712 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7466 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,Z7758,(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z5231 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1934,(R Z6030 u70 70),Z1934,Z1934⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6896 u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1335 u82 82),Z5520,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2139,Z6244,Z2139,Z2139⟩,⟨Z2991,(R (R Z7014 u70 70) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4584 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5715 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2339,Z6551,Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z7171,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4894,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),Z6739,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z7596,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7658 u118 118),(R u1 Z8 1)⟩,⟨Z963,Z5127,Z963,Z963⟩,⟨(R Z1789 u36 36),(R Z5844 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2541,(R Z6791 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7836,(R u65 Z237 65)⟩,⟨Z1236,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1236,Z1236⟩,⟨(R u40 Z1980 40),(R Z6070 u70 70),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u22 Z2773 22),(R Z6940 u70 70),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z510 u106 106),Z3878,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1389,Z5562,Z1389,Z1389⟩,⟨Z2189,(R Z6344 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z7069,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4770 u84 84),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u22 Z1515 22),(R (R Z5765 u36 36) u100 100),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2360,Z6619,Z2360,Z2360⟩,⟨Z3213,Z7356,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R Z7685 u118 118),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5156 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1892,Z5882,Z1892,Z1892⟩,⟨(R u49 Z2597 49),Z6843,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3737,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1285,(R Z5289 u84 84),Z1285,Z1285⟩,⟨(R u40 Z2038 40),(R (R Z6095 u70 70) u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2860,(R Z6974 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z599 76),Z4186,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1418 u12 12),(R (R Z5611 u36 36) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2240,Z6456,Z2240,Z2240⟩,⟨Z3089,Z7114,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z743 79),Z4850,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u86 86),(R (R Z5781 u36 36) u100 100),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2383,Z6679,Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7422,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R Z7728 u118 118),(R u1 Z90 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1922,Z5988,Z1922,Z1922⟩,⟨Z2665,(R Z6881 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3787,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u18 Z1308 18),(R Z5436 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6993 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4474 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1470,(R (R Z5669 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2300,Z6511,Z2300,Z2300⟩,⟨Z3113,(R Z7150 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z762 15),Z4875,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1628 u24 24),(R Z5799 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6719 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7484 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z147,Z3644,Z7762,Z147⟩,⟨Z1167,(R Z5238 u84 84),Z1167,Z1167⟩,⟨(R u40 Z1938 40),(R Z6040 u70 70),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2706 49),(R Z6900 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨(R Z1340 u82 82),(R (R Z5532 u36 36) u100 100),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2143,Z6260,Z2143,Z2143⟩,⟨Z3002,(R Z7026 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨Z1499,(R Z5734 u106 106),Z1499,Z1499⟩,⟨Z2343,Z6559,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7297,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4899,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,(R Z5820 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z6744,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z7630 u118 118),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7673,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5139,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1810,(R Z5848 u106 106),Z1810,Z1810⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6824,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨Z249,Z3710,(R Z7842 u118 118),Z249⟩,⟨(R Z1257 u17 17),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2015,(R Z6079 u70 70),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R (R Z6944 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3882,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,(R Z5571 u106 106),Z1394,Z1394⟩,⟨Z2212,Z6408,Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z7095,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4775 u84 84),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1519,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1519,Z1519⟩,⟨Z2364,Z6655,Z2364,Z2364⟩,⟨(R (R Z3227 u118 118) u128 128),Z7361,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7692,(R u1 Z40 1)⟩,⟨(R u22 Z1032 22),Z5164,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1897,Z5918,Z1897,Z1897⟩,⟨(R u113 Z2621 113),Z6847,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1290 18),(R (R Z5297 u84 84) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u40 Z2045 40),(R Z6100 u70 70),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z6980 u70 70) u118 118),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4218 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1424,(R Z5618 u106 106),Z1424,Z1424⟩,⟨Z2245,Z6474,Z2245,Z2245⟩,⟨Z3094,Z7118,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1551 u86 86),(R (R Z5785 u36 36) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2394,Z6688,Z2394,Z2394⟩,⟨(R u127 Z3258 127),Z7431,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7732 u118 118),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5223 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u40 Z1926 40),Z6006,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2671 u36 36),(R Z6886 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z426 1),Z3794,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1318,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1318,Z1318⟩,⟨Z2122,Z6152,Z2122,Z2122⟩,⟨Z2977,(R Z6998 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4554 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,Z5679,Z1480,Z1480⟩,⟨Z2319,(R Z6527 u118 118),Z2319,Z2319⟩,⟨(R Z3120 u128 128),(R Z7161 u118 118),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4881,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u88 Z1643 88),Z5803,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2454,(R Z6723 u70 70),Z2454,Z2454⟩,⟨Z3318,Z7573,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3661,Z7767,(R (R Z165 u12 12) u36 36)⟩,⟨Z1181,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1181,Z1181⟩,⟨Z1942,(R Z6051 u70 70),Z1942,Z1942⟩,⟨(R u49 Z2719 49),(R Z6921 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,⟨Z1364,(R (R Z5543 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2147,Z6284,Z2147,Z2147⟩,⟨(R Z3012 u106 106),(R Z7030 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z693,(R Z4650 u106 106),Z693,Z693⟩,⟨Z1503,(R (R Z5753 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2348,Z6568,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7332,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z917,(R Z5061 u84 84),Z917,Z917⟩,⟨(R Z1736 u36 36),Z5826,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2527 113),Z6764,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7637,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7677,(R u65 Z24 65)⟩,⟨(R u18 Z974 18),(R (R Z5148 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1815 u100 100),Z5855,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6828,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3718,Z7847,(R u22 Z263 22)⟩,⟨Z1264,(R (R Z5278 u84 84) u106 106),Z1264,Z1264⟩,⟨(R Z2024 u104 104),(R Z6084 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6961 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4018,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,(R Z5591 u106 106),Z1399,Z1399⟩,⟨Z2219,Z6420,Z2219,Z2219⟩,⟨Z3071,Z7102,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),(R Z4781 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1530,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1530,Z1530⟩,⟨Z2368,Z6663,Z2368,Z2368⟩,⟨(R u63 Z3235 63),Z7387,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z7710 u118 118),(R u1 Z44 1)⟩,⟨Z1065,(R Z5173 u106 106),Z1065,Z1065⟩,⟨Z1905,(R Z5947 u118 118),Z1905,Z1905⟩,⟨(R u113 Z2632 113),Z6862,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1297 18),(R Z5303 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6120,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u49 Z2932 49),(R Z6984 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4250 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1432 76),(R (R Z5653 u36 36) u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6487 u118 118),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3099,Z7127,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4865 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5789 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2398,(R Z6703 u118 118),Z2398,Z2398⟩,⟨(R u127 Z3262 127),Z7440,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7754,(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),(R Z5227 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1930,(R Z6023 u118 118),Z1930,Z1930⟩,⟨Z2684,(R Z6891 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R Z5511 u36 36) u100 100),Z1326,Z1326⟩,⟨(R Z2134 u106 106),(R Z6163 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,(R Z7006 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4574 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R (R Z5711 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2329,Z6539,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7165 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4886 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5810,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6729 u70 70) u118 118),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3690,(R Z7792 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1228 88),(R Z5256 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6058 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2744 113),(R Z6926 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3863,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1371,(R (R Z5547 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2151,Z6292,Z2151,Z2151⟩,⟨(R Z3016 u106 106),(R Z7035 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z697,Z4718,Z697,Z697⟩,⟨Z1507,(R (R Z5757 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2352,Z6587,Z2352,Z2352⟩,⟨Z3195,Z7340,Z3195,Z3195⟩⟩,⟨⟨Z934,(R Z5069 u84 84),Z934,Z934⟩,⟨(R (R Z1760 u100 100) u106 106),Z5830,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2531 113),Z6774,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7642,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z7649,(R u1 Z4 1)⟩,⟨Z960,(R Z5108 u106 106),Z960,Z960⟩,⟨(R Z1786 u36 36),(R Z5838 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2537 113),Z6782,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z218,Z3697,(R Z7817 u118 118),Z218⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5266 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6066 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2767,(R Z6935 u70 70),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z496 76),Z3874,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1383,Z5554,Z1383,Z1383⟩,⟨Z2156,Z6332,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z7065,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z710,Z4763,Z710,Z710⟩,⟨Z1512,(R (R Z5762 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2357,Z6611,Z2357,Z2357⟩,⟨Z3201,Z7350,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,Z7682,(R u65 Z30 65)⟩,⟨(R u18 Z986 18),(R (R Z5153 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1880,Z5870,Z1880,Z1880⟩,⟨(R (R Z2593 u82 82) u118 118),Z6839,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3729,(R Z7852 u118 118),(R u15 Z317 15)⟩,⟨Z1274,(R Z5284 u84 84),Z1274,Z1274⟩,⟨(R u40 Z2032 40),(R Z6091 u70 70),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2852 127),(R Z6971 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4142,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1409,(R (R Z5608 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2236,(R Z6444 u118 118),Z2236,Z2236⟩,⟨Z3086,Z7108,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z739 15),Z4834,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1539,(R (R Z5778 u36 36) u100 100),Z1539,Z1539⟩,⟨Z2377,Z6675,Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z7395 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3591,(R Z7725 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1074 u86 86),Z5183,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨Z2645,Z6877,Z2645,Z2645⟩⟩,⟨⟨(R Z374 u24 24),Z3771,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,(R Z5312 u84 84),Z1304,Z1304⟩,⟨Z2086,Z6131,Z2086,Z2086⟩,⟨(R u113 Z2952 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4430 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1447,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6496,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3107,(R Z7135 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z757 79),Z4872,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5796 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6713 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7477 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7759,(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R Z5234 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1935 40),(R Z6031 u70 70),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6897 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1336 u82 82),(R (R Z5522 u36 36) u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2140,Z6248,Z2140,Z2140⟩,⟨Z2992,(R Z7023 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z658 79),Z4590,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5716 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2340,Z6552,Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R Z7172 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4895,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6740,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R Z7603 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7659,(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R Z5128 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z5845 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2542 49),Z6808,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7839,(R u65 Z238 65)⟩,⟨Z1247,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1247,Z1247⟩,⟨(R u40 Z1981 40),(R Z6071 u70 70),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2774,(R Z6941 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1390,(R Z5567 u106 106),Z1390,Z1390⟩,⟨Z2191,Z6346,Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z7077,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4771 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1516,(R (R Z5766 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2361,(R Z6623 u118 118),Z2361,Z2361⟩,⟨Z3222,Z7357,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7686,(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R Z5158 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1893,Z5890,Z1893,Z1893⟩,⟨(R u49 Z2598 49),Z6844,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1286,(R (R Z5293 u84 84) u106 106),Z1286,Z1286⟩,⟨(R u40 Z2039 40),(R (R Z6096 u70 70) u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2871 40),(R Z6977 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4206 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1420 u12 12),(R (R Z5613 u36 36) u100 100),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨Z3091,Z7115,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z744 79),Z4855,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1548 u86 86),(R (R Z5782 u36 36) u100 100),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2388,(R Z6683 u118 118),Z2388,Z2388⟩,⟨(R u127 Z3255 127),Z7423,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7729,(R u1 Z91 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5213 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1923,Z5992,Z1923,Z1923⟩,⟨(R Z2668 u36 36),Z6882,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z406,Z3791,Z406,Z406⟩,⟨Z1311,(R Z5447 u106 106),Z1311,Z1311⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6995 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z616 76),Z4510,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1471,(R (R Z5670 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2303,Z6512,Z2303,Z2303⟩,⟨Z3117,Z7158,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z766 15),(R Z4876 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1629,(R Z5800 u106 106),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6720 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7486 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3645,(R Z7764 u118 118),(R Z162 u12 12)⟩,⟨Z1168,(R Z5243 u84 84),Z1168,Z1168⟩,⟨(R u40 Z1939 40),(R Z6042 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2707 49),(R Z6917 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z465,Z3849,Z465,Z465⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨Z2144,Z6264,Z2144,Z2144⟩,⟨Z3004,(R Z7027 u70 70),Z3004,Z3004⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨Z1500,(R Z5737 u106 106),Z1500,Z1500⟩,⟨Z2344,(R Z6562 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7304,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4900,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1733 u36 36),(R Z5821 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6745,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3393,Z7631,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7674,(R u65 Z20 65)⟩,⟨Z969,Z5143,Z969,Z969⟩,⟨(R Z1812 u100 100),(R Z5849 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),Z6825,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3713,(R Z7844 u118 118),(R u22 Z250 22)⟩,⟨(R Z1259 u17 17),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2016,(R Z6080 u70 70),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6945 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3885,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,Z5577,Z1395,Z1395⟩,⟨Z2214,Z6411,Z2214,Z2214⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4776 u84 84),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u22 Z1520 22),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2365,Z6656,Z2365,Z2365⟩,⟨(R (R Z3229 u118 118) u128 128),Z7365,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3572,(R Z7695 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1037,(R Z5165 u106 106),Z1037,Z1037⟩,⟨Z1899,Z5931,Z1899,Z1899⟩,⟨(R u113 Z2622 113),(R Z6854 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,(R Z5299 u84 84),Z1291,Z1291⟩,⟨(R u40 Z2046 40),Z6107,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2912,(R Z6981 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4226 u84 84) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u76 Z1426 76),Z5623,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2248,Z6476,Z2248,Z2248⟩,⟨Z3095,Z7123,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4862 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1552 u86 86),(R (R Z5786 u36 36) u100 100),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2395 u106 106),(R Z6695 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3259 127),(R Z7432 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7739 u118 118),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5224 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u40 Z1927 40),Z6008,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2672 u36 36),(R Z6888 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z429,Z3797,Z429,Z429⟩,⟨Z1320,(R (R Z5469 u36 36) u100 100),Z1320,Z1320⟩,⟨(R Z2130 u106 106),Z6155,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,(R (R Z6999 u70 70) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4556 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5708 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2326,(R Z6528 u118 118),Z2326,Z2326⟩,⟨(R Z3122 u128 128),Z7162,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4883 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u88 Z1646 88),Z5804,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u40 Z2465 40),(R Z6725 u70 70),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3319,Z7575,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3663,(R Z7768 u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1216 88),(R (R Z5251 u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1943,(R Z6052 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2738 113),(R Z6922 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3860,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1366,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1366,Z1366⟩,⟨Z2148,(R Z6286 u118 118),Z2148,Z2148⟩,⟨Z3013,(R Z7031 u70 70),Z3013,Z3013⟩⟩,⟨⟨Z694,(R Z4658 u106 106),Z694,Z694⟩,⟨Z1504,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1504,Z1504⟩,⟨Z2349,Z6572,Z2349,Z2349⟩,⟨Z3175,Z7333,Z3175,Z3175⟩⟩,⟨⟨Z922,(R (R (R Z5063 u36 36) u84 84) u100 100),Z922,Z922⟩,⟨Z1737,Z5827,Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,Z7638,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,Z7678,(R u65 Z25 65)⟩,⟨Z979,(R (R Z5149 u36 36) u100 100),Z979,Z979⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6829,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3719,(R Z7848 u118 118),(R u22 Z267 22)⟩,⟨Z1265,(R Z5280 u84 84),Z1265,Z1265⟩,⟨(R Z2025 u104 104),(R Z6086 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6966 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4034,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5598 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2223,Z6428,Z2223,Z2223⟩,⟨Z3073,Z7104,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z731 15),(R Z4782 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1532,(R (R Z5774 u36 36) u100 100),Z1532,Z1532⟩,⟨Z2369,(R Z6667 u118 118),Z2369,Z2369⟩,⟨(R u63 Z3237 63),Z7389,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3582,Z7718,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1069,(R Z5174 u106 106),Z1069,Z1069⟩,⟨Z1906,(R Z5955 u70 70),Z1906,Z1906⟩,⟨(R u113 Z2633 113),Z6869,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z349,Z3762,Z349,Z349⟩,⟨Z1298,(R Z5307 u84 84),Z1298,Z1298⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6123,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u113 Z2940 113),(R Z6986 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4330 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1433,Z5654,Z1433,Z1433⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6488 u118 118),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3100,Z7131,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4866 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5792,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u106 106),(R Z6704 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7442 u118 118),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7755,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R (R Z5228 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,(R Z6024 u118 118),Z1931,Z1931⟩,⟨(R Z2694 u100 100),(R Z6892 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R Z5514 u106 106),Z1327,Z1327⟩,⟨Z2135,(R Z6164 u118 118),Z2135,Z2135⟩,⟨Z2987,(R (R Z7007 u70 70) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4576 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R (R Z5712 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2330,Z6540,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z7166,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4887 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5811,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u104 104),(R Z6730 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z194,Z3691,(R Z7794 u118 118),Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5257 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6060 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6929 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,⟨Z1375,(R (R Z5548 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2152,Z6304,Z2152,Z2152⟩,⟨(R Z3017 u106 106),(R (R Z7036 u70 70) u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z703,(R Z4751 u84 84),Z703,Z703⟩,⟨(R u22 Z1508 22),(R (R Z5758 u36 36) u100 100),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2353,(R Z6595 u118 118),Z2353,Z2353⟩,⟨Z3196,(R Z7341 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z935,(R Z5071 u84 84),Z935,Z935⟩,⟨(R Z1761 u100 100),Z5831,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2533 113),Z6775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z7650 u118 118),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5117 u36 36) u100 100),Z961,Z961⟩,⟨(R Z1787 u36 36),(R Z5839 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2538 113),Z6783,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7833,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1977,(R Z6067 u70 70),Z1977,Z1977⟩,⟨(R u22 Z2768 22),(R Z6936 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u76 Z497 76),Z3875,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1387,Z5555,Z1387,Z1387⟩,⟨Z2157,(R Z6342 u118 118),Z2157,Z2157⟩,⟨(R u127 Z3045 127),(R Z7066 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z713,Z4764,Z713,Z713⟩,⟨Z1513,(R (R Z5763 u36 36) u100 100),Z1513,Z1513⟩,⟨Z2358,Z6612,Z2358,Z2358⟩,⟨Z3209,(R Z7351 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7683 u118 118),(R u65 Z34 65)⟩,⟨Z990,(R (R Z5154 u36 36) u100 100),Z990,Z990⟩,⟨Z1885,Z5871,Z1885,Z1885⟩,⟨Z2594,Z6840,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z318 15),Z3733,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1282,(R (R Z5285 u84 84) u106 106),Z1282,Z1282⟩,⟨(R u40 Z2033 40),(R Z6092 u70 70),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2855,(R Z6972 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z594 76),Z4146,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1412,(R (R Z5609 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2237,Z6448,Z2237,Z2237⟩,⟨Z3087,Z7112,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4839 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,(R (R Z5779 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2378,Z6676,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z7396,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7726,Z88⟩,⟨Z1075,Z5186,Z1075,Z1075⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨Z2647,Z6878,Z2647,Z2647⟩⟩,⟨⟨(R u88 Z385 88),Z3773,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),(R (R Z5421 u36 36) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2102,Z6132,Z2102,Z2102⟩,⟨(R u113 Z2953 113),(R Z6991 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z613 76),Z4466,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1468,(R (R Z5666 u36 36) u100 100),Z1468,Z1468⟩,⟨(R (R Z2289 u100 100) u106 106),Z6500,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3111,Z7136,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z760 15),Z4873,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,(R Z5797 u106 106),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6715 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7481 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7760,Z139⟩,⟨(R u88 Z1161 88),(R Z5236 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1936 40),(R Z6032 u70 70),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6898 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z452 65),Z3842,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1338 u82 82),Z5523,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2141,Z6255,Z2141,Z2141⟩,⟨Z2995,(R Z7024 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z659 79),(R Z4594 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z5723,Z1496,Z1496⟩,⟨Z2341,Z6555,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z7295,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4897,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6742,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7622,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7665 u118 118),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),Z5129,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1808,(R Z5846 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2543 49),Z6818,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R Z7840 u118 118),(R u65 Z239 65)⟩,⟨Z1248,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1248,Z1248⟩,⟨(R u40 Z1983 40),(R Z6072 u70 70),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2806,(R Z6942 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z524 15),Z3880,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1392,(R Z5568 u106 106),Z1392,Z1392⟩,⟨Z2210,Z6348,Z2210,Z2210⟩,⟨(R u127 Z3056 127),(R Z7080 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z720,(R Z4772 u84 84),Z720,Z720⟩,⟨(R u22 Z1517 22),(R (R Z5767 u36 36) u100 100),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2362,(R Z6624 u118 118),Z2362,Z2362⟩,⟨(R (R Z3224 u118 118) u128 128),Z7359,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3560,(R Z7687 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 Z1027 22),Z5160,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1894,Z5902,Z1894,Z1894⟩,⟨(R u49 Z2610 49),Z6845,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R (R Z5294 u84 84) u106 106),Z1287,Z1287⟩,⟨(R u40 Z2040 40),(R Z6098 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2881 u24 24),(R Z6978 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4210 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1421,(R (R Z5614 u36 36) u100 100),Z1421,Z1421⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨Z3092,(R Z7116 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4859 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1549,(R (R Z5783 u36 36) u100 100),Z1549,Z1549⟩,⟨Z2389,(R Z6684 u118 118),Z2389,Z2389⟩,⟨(R u127 Z3256 127),Z7424,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z7730 u118 118),(R u1 Z92 1)⟩,⟨(R u22 Z1085 22),(R Z5221 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2669,(R Z6883 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z414 1),Z3792,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R (R Z5464 u36 36) u100 100),Z1315,Z1315⟩,⟨Z2109,Z6147,Z2109,Z2109⟩,⟨Z2961,(R Z6996 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z617 76),Z4518,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1478,(R (R Z5671 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2316,Z6516,Z2316,Z2316⟩,⟨(R Z3118 u128 128),Z7159,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1630 u24 24),(R Z5801 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6721 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7488 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3649,Z7765,(R (R Z163 u12 12) u36 36)⟩,⟨Z1171,(R Z5245 u84 84),Z1171,Z1171⟩,⟨(R u40 Z1940 40),(R Z6044 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2712 49),(R Z6919 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,⟨Z1343,(R Z5535 u106 106),Z1343,Z1343⟩,⟨Z2145,Z6272,Z2145,Z2145⟩,⟨Z3006,(R Z7028 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z689,Z4634,Z689,Z689⟩,⟨Z1501,Z5743,Z1501,Z1501⟩,⟨Z2345,(R Z6563 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z7305 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 (R u18 Z881 18) 22),(R Z5058 u84 84),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R Z1734 u36 36),(R Z5822 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2525 113),(R Z6746 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z7632 u118 118),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7675,(R u65 Z21 65)⟩,⟨(R u18 Z972 18),Z5144,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1813 u100 100),(R Z5852 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6826,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3715,Z7845,(R u22 Z261 22)⟩,⟨(R Z1260 u17 17),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2019,(R Z6082 u70 70),Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z6959 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3886,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1396,Z5583,Z1396,Z1396⟩,⟨Z2217,Z6412,Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4777 u84 84) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1527,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1527,Z1527⟩,⟨Z2366,Z6659,Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R Z7368 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7696,(R u1 Z42 1)⟩,⟨Z1063,Z5166,Z1063,Z1063⟩,⟨Z1900,Z5939,Z1900,Z1900⟩,⟨(R u113 Z2623 113),Z6855,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1293 18),(R Z5301 u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u40 Z2050 40),Z6108,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2920 49),(R Z6982 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4238 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1427,(R Z5636 u106 106),Z1427,Z1427⟩,⟨Z2254,Z6479,Z2254,Z2254⟩,⟨Z3096,Z7125,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4863 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2396 u106 106),(R Z6696 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3260 127),Z7434,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7744,(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u40 Z1928 40),Z6015,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2673 u36 36),(R Z6889 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5471 u36 36) u100 100),Z1321,Z1321⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,(R Z7000 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4558 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5709 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2327,Z6532,Z2327,Z2327⟩,⟨(R Z3123 u128 128),Z7163,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4884 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u88 Z1649 88),Z5807,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2477,(R Z6727 u70 70),Z2477,Z2477⟩,⟨Z3320,(R Z7576 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3668,(R Z7774 u118 118),(R u76 Z172 76)⟩,⟨(R u88 Z1217 88),(R Z5254 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1944,(R Z6054 u70 70),Z1944,Z1944⟩,⟨(R u113 Z2739 113),(R Z6923 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3861,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1369,(R (R Z5545 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2149,(R Z6287 u118 118),Z2149,Z2149⟩,⟨(R Z3014 u106 106),(R (R Z7032 u70 70) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z695,(R Z4666 u106 106),Z695,Z695⟩,⟨(R u22 Z1505 22),(R (R Z5755 u36 36) u100 100),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2350,Z6580,Z2350,Z2350⟩,⟨Z3177,Z7338,Z3177,Z3177⟩⟩,⟨⟨Z925,(R Z5064 u84 84),Z925,Z925⟩,⟨Z1757,Z5828,Z1757,Z1757⟩,⟨(R u113 Z2529 113),Z6768,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,Z7640,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,Z7679,(R u65 Z26 65)⟩,⟨Z980,(R (R (R Z5150 u36 36) u100 100) u106 106),Z980,Z980⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u113 Z2569 113),Z6834,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z269,Z3722,(R Z7849 u118 118),Z269⟩,⟨Z1267,(R Z5281 u84 84),Z1267,Z1267⟩,⟨(R Z2027 u104 104),(R Z6087 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6968 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,Z5599,Z1403,Z1403⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,⟨Z3079,(R Z7105 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z732 15),(R Z4783 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1533,(R (R Z5775 u36 36) u100 100),Z1533,Z1533⟩,⟨Z2370,(R Z6668 u118 118),Z2370,Z2370⟩,⟨(R u63 Z3238 63),Z7391,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7722,(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R Z5175 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,(R Z5956 u70 70),Z1907,Z1907⟩,⟨(R u113 Z2634 113),(R Z6872 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨(R u18 Z1299 18),(R Z5308 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6124,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u113 Z2943 113),(R Z6987 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z609 76),Z4374,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u76 Z1436 76),Z5662,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2274,Z6490,Z2274,Z2274⟩,⟨Z3101,Z7132,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4867 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5793,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2400 u106 106),Z6706,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3265 63),(R Z7451 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7756,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z5229 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,Z6026,Z1932,Z1932⟩,⟨(R Z2695 u84 84),(R Z6893 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5515,Z1330,Z1330⟩,⟨Z2137,Z6168,Z2137,Z2137⟩,⟨Z2989,(R Z7012 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4578 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5713 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2331,Z6547,Z2331,Z2331⟩,⟨(R u63 Z3136 63),Z7169,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4888 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5812,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6732,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3351,Z7592,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3692,(R Z7796 u118 118),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6062 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R Z2750 u118 118),(R (R Z6930 u70 70) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z485 u12 12),Z3866,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1376,(R (R Z5549 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2153,Z6311,Z2153,Z2153⟩,⟨Z3018,Z7058,Z3018,Z3018⟩⟩,⟨⟨Z704,Z4757,Z704,Z704⟩,⟨(R u22 Z1509 22),(R (R Z5759 u36 36) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2354,(R Z6596 u118 118),Z2354,Z2354⟩,⟨Z3198,Z7342,Z3198,Z3198⟩⟩,⟨⟨(R Z939 u17 17),(R Z5072 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5832,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2534 113),Z6776,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,Z7646,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z7651,(R u1 Z7 1)⟩,⟨Z962,Z5119,Z962,Z962⟩,⟨(R Z1788 u36 36),(R Z5843 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2540 113),Z6790,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7835 u118 118),(R u65 Z233 65)⟩,⟨Z1235,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨(R u40 Z1978 40),(R Z6068 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u22 Z2769 22),(R Z6937 u70 70),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u76 Z499 76),Z3876,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,Z5558,Z1388,Z1388⟩,⟨Z2159,(R Z6343 u118 118),Z2159,Z2159⟩,⟨(R u127 Z3049 127),Z7067,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z716,(R Z4769 u84 84),Z716,Z716⟩,⟨(R u22 Z1514 22),(R (R Z5764 u36 36) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2359,Z6616,Z2359,Z2359⟩,⟨Z3210,Z7352,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7684,Z35⟩,⟨(R Z995 u24 24),(R (R Z5155 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1887,Z5875,Z1887,Z1887⟩,⟨(R u49 Z2596 49),Z6842,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1283,(R Z5288 u84 84),Z1283,Z1283⟩,⟨(R u40 Z2034 40),(R (R Z6094 u70 70) u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2859,(R Z6973 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z595 76),Z4154,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1415 u12 12),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨Z3088,Z7113,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4849 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1545,(R (R Z5780 u36 36) u100 100),Z1545,Z1545⟩,⟨Z2382,Z6678,Z2382,Z2382⟩,⟨(R u127 Z3253 127),(R Z7397 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7727,(R u1 Z89 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z5189,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1920,Z5984,Z1920,Z1920⟩,⟨Z2656,Z6880,Z2656,Z2656⟩⟩,⟨⟨(R u88 Z396 88),Z3774,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u18 Z1306 18),(R Z5424 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2104,Z6135,Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6992 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z614 76),Z4470,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1469,(R (R Z5668 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2295,Z6504,Z2295,Z2295⟩,⟨Z3112,(R Z7143 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z761 15),Z4874,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R Z5798 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6716 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7482,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7761 u118 118),Z141⟩,⟨(R u88 Z1162 88),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1937 40),(R Z6038 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2700,(R (R Z6899 u70 70) u118 118),Z2700,Z2700⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨(R Z1339 u82 82),(R Z5525 u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2142,Z6256,Z2142,Z2142⟩,⟨Z2998,(R (R Z7025 u70 70) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z660 79),Z4606,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z5724,Z1497,Z1497⟩,⟨Z2342,Z6556,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z7296,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4898,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6743,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3365,Z7626,Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3493,Z7666,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z966 u84 84),(R (R Z5138 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1809,(R Z5847 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2544 49),Z6819,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3708,Z7841,(R Z244 u70 70)⟩,⟨(R Z1256 u17 17),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u40 Z1984 40),(R Z6078 u70 70),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2814 63),(R Z6943 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3881,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,(R Z5569 u106 106),Z1393,Z1393⟩,⟨Z2211,Z6404,Z2211,Z2211⟩,⟨(R u127 Z3057 127),Z7081,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1518 22),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2363,Z6628,Z2363,Z2363⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z7360 u118 118),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7691,(R u1 Z39 1)⟩,⟨(R u22 Z1031 22),Z5161,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1896,Z5915,Z1896,Z1896⟩,⟨Z2619,(R Z6846 u118 118),Z2619,Z2619⟩⟩,⟨⟨(R u79 Z335 79),Z3746,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,(R (R Z5296 u84 84) u106 106),Z1288,Z1288⟩,⟨(R u40 Z2044 40),(R Z6099 u70 70),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u88 Z2892 88),(R Z6979 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1423 76),(R (R Z5615 u36 36) u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨Z3093,Z7117,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4860 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1550 u86 86),(R (R Z5784 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2390,Z6686,Z2390,Z2390⟩,⟨(R u127 Z3257 127),Z7429,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7731,(R u1 Z103 1)⟩,⟨(R u22 Z1086 22),(R Z5222 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z1925 40),Z6000,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2670 u36 36),(R Z6885 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1317,(R (R Z5465 u36 36) u100 100),Z1317,Z1317⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨Z2965,(R Z6997 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1479,(R Z5673 u106 106),Z1479,Z1479⟩,⟨Z2318,Z6519,Z2318,Z2318⟩,⟨(R Z3119 u128 128),Z7160,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z768 15),Z4880,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1631 u24 24),Z5802,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6722 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7567,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,(R Z7766 u118 118),(R Z164 u36 36)⟩,⟨Z1174,(R Z5246 u84 84),Z1174,Z1174⟩,⟨Z1941,(R Z6050 u70 70),Z1941,Z1941⟩,⟨(R u49 Z2717 49),(R Z6920 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z469,Z3858,Z469,Z469⟩,⟨Z1363,(R (R Z5542 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2146,Z6276,Z2146,Z2146⟩,⟨Z3009,(R (R Z7029 u70 70) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z692,Z4638,Z692,Z692⟩,⟨(R u22 Z1502 22),Z5748,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2347,(R Z6564 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7330 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5059 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1735 u36 36),Z5824,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2526 113),Z6747,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3408,Z7633,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z7676 u118 118),(R u65 Z22 65)⟩,⟨(R u18 Z973 18),Z5147,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1814 u100 100),Z5853,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),(R Z6827 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z262,Z3716,(R Z7846 u118 118),Z262⟩,⟨Z1262,(R Z5277 u84 84),Z1262,Z1262⟩,⟨Z2022,(R Z6083 u70 70),Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z6960 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4010 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,Z5587,Z1398,Z1398⟩,⟨Z2218,Z6416,Z2218,Z2218⟩,⟨Z3068,Z7101,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z727 15),(R Z4780 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1529,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1529,Z1529⟩,⟨Z2367,Z6660,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z7386 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3578,(R Z7703 u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1064,(R Z5172 u106 106),Z1064,Z1064⟩,⟨Z1901,Z5943,Z1901,Z1901⟩,⟨(R u113 Z2624 113),(R Z6861 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1296 18),(R Z5302 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6119,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u49 Z2921 49),(R Z6983 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4246 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1430 76),Z5648,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2263 u36 36),Z6482,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,(R Z7126 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4864 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5788 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2397 u106 106),Z6700,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3261 127),Z7439,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7746 u118 118),(R u65 Z117 65)⟩,⟨Z1129,(R Z5226 u84 84),Z1129,Z1129⟩,⟨Z1929,Z6016,Z1929,Z1929⟩,⟨Z2678,(R Z6890 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨(R Z2133 u106 106),(R Z6161 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,(R Z7001 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4568 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1483,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1483,Z1483⟩,⟨Z2328,Z6536,Z2328,Z2328⟩,⟨Z3124,Z7164,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z788 79),(R Z4885 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1655 u128 128),Z5808,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2493,(R Z6728 u70 70),Z2493,Z2493⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3689,(R Z7785 u118 118),(R u76 Z178 76)⟩,⟨(R u88 Z1218 88),(R Z5255 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1955,(R Z6056 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2743 113),(R Z6924 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3862,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1370,(R (R Z5546 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2150,(R Z6288 u118 118),Z2150,Z2150⟩,⟨(R Z3015 u106 106),(R (R Z7034 u70 70) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z696,Z4710,Z696,Z696⟩,⟨Z1506,(R (R Z5756 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2351,Z6584,Z2351,Z2351⟩,⟨Z3194,Z7339,Z3194,Z3194⟩⟩,⟨⟨Z926,(R (R Z5066 u84 84) u106 106),Z926,Z926⟩,⟨(R (R Z1759 u100 100) u106 106),Z5829,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2530 113),Z6769,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R Z7641 u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7680 u118 118),(R u65 Z28 65)⟩,⟨(R u18 Z984 18),(R (R Z5151 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨(R u113 Z2570 113),Z6836,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3726,Z7850,(R u15 Z308 15)⟩,⟨Z1268,(R Z5282 u84 84),Z1268,Z1268⟩,⟨(R Z2028 u104 104),(R Z6088 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6969 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4122 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1405,Z5604,Z1405,Z1405⟩,⟨Z2229,Z6436,Z2229,Z2229⟩,⟨Z3082,Z7106,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4816 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1536,(R (R Z5776 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2372,Z6670,Z2372,Z2372⟩,⟨(R u63 Z3239 63),Z7392,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3586,Z7723,(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R Z5176 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,Z5960,Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6873,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3764,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u18 Z1302 18),(R Z5309 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2083,Z6127,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6988 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4382 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u76 Z1439 76),(R (R Z5663 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2275 76),Z6492,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3105,Z7133,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z754 79),Z4868,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5794,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R Z6711 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7459 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7757 u118 118),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R Z5230 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,Z6028,Z1933,Z1933⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6895 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5517,Z1333,Z1333⟩,⟨Z2138,Z6236,Z2138,Z2138⟩,⟨Z2990,(R Z7013 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4582 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R (R Z5714 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z7170 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4890,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5813,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6738,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3352,(R Z7595 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3694,(R Z7806 u118 118),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5259 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6063 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u22 Z2757 22),(R Z6931 u70 70),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u76 Z486 76),Z3868,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1381,(R (R Z5550 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2154,Z6312,Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z7062,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z707,(R (R Z4758 u36 36) u100 100),Z707,Z707⟩,⟨Z1510,(R (R Z5760 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2355,Z6600,Z2355,Z2355⟩,⟨Z3199,Z7348,Z3199,Z3199⟩⟩,⟨⟨(R Z940 u17 17),Z5103,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1763 u106 106),Z5833,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2535 113),(R Z6777 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,Z7647,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37287 ok37287)
