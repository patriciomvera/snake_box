import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027352) (lf 57349) (lf 57349)) (node (lf 12349415560) (lf 1008911876090232856) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092016033906830) (lf 1117012562677792858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 7453367392674450538516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11342585993) (lf 878307492667850806) (lf 11342585993) (lf 11342585993)) (node (lf 91882494649641645491159056) (lf 7822284270745919422504) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098999269653364884) (lf 14966882372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 111063828348996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46732801155093) (lf 864770297587499024) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023577) (lf 9150548926545760272430) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321697) (lf 990907379560972370) (lf 6510321697) (lf 6510321697)) (node (lf 3326229) (lf 111057654333488) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 954842294161932304) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 1116992771468492854) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 115458116829196) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 9003002007648207601732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 136350381572120) (lf 1204363) (lf 1204363)) (node (lf 3288686605) (lf 981902372551442456) (lf 3288686605) (lf 3288686605)) (node (lf 102157552558725185994768402) (lf 945860934235734024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 107763280150566) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957195) (lf 954870336271843392) (lf 1140957195) (lf 1140957195)) (node (lf 64325524299827) (lf 9150539916047970631720) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510272597) (lf 860285396771553322) (lf 6510272597) (lf 6510272597)) (node (lf 2023663) (lf 129757136912476) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 7895963147455695224848) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 963872580610506804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 8707493781512778776584) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 8117459203021131530290) (lf 3391797) (lf 3391797))) (node (node (lf 4362346521) (lf 92362466721816) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 9150539929242110165056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211051) (lf 990868890009862156) (lf 7584211051) (lf 7584211051)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 92369916493864) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 6862972514117985091624) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 1004411577950584844) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 13153894448) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892706443) (lf 981901280086278228) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 837765192095268910) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 12818645040) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 8117369126630537445418) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 819734300642934800) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 113258019799092) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 828737101985349640) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 8117414170323392626744) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 954858784151683096) (lf 1466531) (lf 1466531)) (node (lf 7181393995) (lf 1116998269026631744) (lf 7181393995) (lf 7181393995)) (node (lf 1974385) (lf 8707745985290935238668) (lf 1974385) (lf 1974385)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 107215269134388) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 1116985074618105896) (lf 7583703087) (lf 7583703087)) (node (lf 7852433429) (lf 990896931314827284) (lf 7852433429) (lf 7852433429)) (node (lf 8255135803) (lf 129754318340146) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 1080987066810892384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 7600923345159537033262) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 1062950674377408560) (lf 3350935) (lf 3350935))) (node (node (lf 14832607381) (lf 9150422809263519252496) (lf 14832607381) (lf 14832607381)) (node (lf 1564855) (lf 1117024657037197364) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 81373255860236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391821) (lf 7453376421863937851452) (lf 3391821) (lf 3391821))) (node (node (lf 8486322024707295297670) (lf 954863182198259736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 9150666041026793046100) (lf 6241689613) (lf 6241689613)) (node (lf 16846332147) (lf 9932963860) (lf 16846332147) (lf 16846332147)) (lf 756694357259911184)))) (node (node (node (node (lf 155655) (lf 107214866432024) (lf 155655) (lf 155655)) (node (lf 7181131819) (lf 954876376337989656) (lf 7181131819) (lf 7181131819)) (node (lf 16175079631) (lf 1117024657305698416) (lf 16175079631) (lf 16175079631)) (node (lf 112434676557187076642734132) (lf 9002893894868871446548) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5033271307) (lf 1008913531129298998) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 8855301938875533361192) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 14966931530) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 129755526299716) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645083369476) (lf 981863889643962384) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 9150593962542034059310) (lf 136902151184567) (lf 136902151184567)) (node (lf 827459) (lf 1098993770618060882) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 1062964968028782640) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 9150548910053085855760) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 8265105217603160948794) (lf 680003) (lf 680003)) (node (lf 7584194667) (lf 134149814779916) (lf 7584194667) (lf 7584194667)) (node (lf 3440993) (lf 945866979402203210) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 783718705078321192) (lf 1597587) (lf 1597587)) (node (lf 7315218445) (lf 117656066375704) (lf 7315218445) (lf 7315218445)) (node (lf 133605092925651) (lf 105012488110088) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 97867943788586) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 1008913531800387648) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864341) (lf 9150548923247225389096) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272537) (lf 1004411579963850794) (lf 6510272537) (lf 6510272537)) (node (lf 1958079) (lf 134156257230956) (lf 1958079) (lf 1958079))) (node (node (lf 1677893641) (lf 9150341744470226436112) (lf 1677893641) (lf 1677893641)) (node (lf 103916399583387) (lf 102262903357492) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 93467615510536) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8117477217419641045042) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 927833887449874456) (lf 6510092321) (lf 6510092321)) (node (lf 14430101703) (lf 8855401031261475225664) (lf 14430101703) (lf 14430101703)) (node (lf 7449960527) (lf 7748434228663000907788) (lf 7449960527) (lf 7449960527)) (lf 3408241))) (node (node (node (lf 1105927) (lf 837765199141748782) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 8043564134837543878696) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 1062972117002059788) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 14764703792) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187857) (lf 116561319788628) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1008901980485484590) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 891817741525762098) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018049) (lf 8707854088174666743850) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832328853) (lf 1008885487811067920) (lf 14832328853) (lf 14832328853)) (node (lf 4362575925) (lf 116556554731572) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 7748434226463977652232) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 1080959575597105176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 981897976786665550) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488510992432) (lf 8707809035685718540300) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 119857706909748) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446959) (lf 7896026211044618059816) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 1099000914557960212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 12348883000) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 123156242071648) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 945864786217418822) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 103361072824368) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853200020) (lf 8265006115321614434320) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 96716463925156082222497824) (lf 7822284278442500816950) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860028456) (lf 7453151215494289850380) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408207) (lf 8707854098070271393852) (lf 3408207) (lf 3408207))) (node (node (lf 57727649128487) (lf 1116992771199516696) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254456089526284) (lf 9150566962934502342742) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577880243) (lf 7231871355800711905300) (lf 16577880243) (lf 16577880243)) (lf 878301992559493136)))) (node (node (node (node (lf 1138821) (lf 116561319460888) (lf 1138821) (lf 1138821)) (node (lf 129204361715851) (lf 1117005965339246616) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843345) (lf 14966390792) (lf 1843345) (lf 1843345)) (node (lf 136355885498596) (lf 8707809040083765051412) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476770955) (lf 878307492936286266) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 8265069178910537269288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 1564776) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 129755660517446) (lf 2105591) (lf 2105591))) (node (node (lf 116558232961156) (lf 79173158895632) (lf 116558232961156) (lf 116558232961156)) (node (lf 1116998273120780456) (lf 1116988373421981742) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 1099000919389798492) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 1098999263142838320) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 981863891926204432) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 1024109) (lf 8707628891700623392780) (lf 1024109) (lf 1024109)) (node (lf 3539297) (lf 9003002015344788996178) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 963877533915988008) (lf 1409359877) (lf 1409359877)) (node (lf 7315365901) (lf 119855089664024) (lf 7315365901) (lf 7315365901)) (node (lf 133604958691475) (lf 860268902083624972) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 108863060230186) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 107215269625920) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 9150566937645734903848) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8120868889) (lf 1098971775352168490) (lf 8120868889) (lf 8120868889)) (node (lf 8658067577) (lf 7231925408891845099558) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 981890277923356724) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 103363220307976) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 945853785262669874) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 1008898681950502936) (lf 12953329809) (lf 12953329809)) (node (lf 13356277897) (lf 8855419045659984740416) (lf 13356277897) (lf 13356277897)) (node (lf 16175194319) (lf 8707691942095406694412) (lf 16175194319) (lf 16175194319)) (lf 3506545))) (node (node (node (lf 4765048839) (lf 963877534318641198) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 783718702461075496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 860285395295158292) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 101167015591986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035244966473436872716) (lf 1080981571400237142) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7010591510958326464662) (lf 7822239238048180518958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 891817741928415288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157561459784024256) (lf 945853783786012720) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10805747853) (lf 7084369458605781860368) (lf 10805747853) (lf 10805747853)) (node (lf 12953559227) (lf 117656066375732) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 9002812823478508863496) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 8117477220718175928376) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 105557411659800) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 8265105231896812109908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 9932505108) (lf 16175194349) (lf 16175194349)) (lf 3383707))) (node (node (node (lf 9740061028098951421958) (lf 131952334995508) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7583703081) (lf 819747499480105000) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 1564720) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366109) (lf 108864268189756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 131954482577520) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 9150512897748741242926) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 1062972120894373958) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 945863679390810160) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 7822347307946563190800) (lf 270363) (lf 270363)) (node (lf 96718788228421268019740704) (lf 864791192335286326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181262891) (lf 93467883945996) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 9002902928456405270596) (lf 3539279) (lf 3539279))) (node (node (lf 57728186064937) (lf 963872580610506776) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339946054) (lf 1008923972597448790) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224480056519836713138) (lf 846758097833033748) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 981891930814890000)))) (node (node (node (node (lf 1138823) (lf 123156241842200) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 1008922871206674456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 11140464678) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1116994973108994106) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 7896161319033439420456) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 16376127604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056439) (lf 129755928952906) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 6862945479326081286160) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261800) (lf 1080963973643681844) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876131) (lf 630578717843881992) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 7305793456577180106802) (lf 3506479) (lf 3506479))) (node (node (lf 1826959) (lf 9150666003643397701648) (lf 1826959) (lf 1826959)) (node (lf 15369674949) (lf 927847084676726848) (lf 15369674949) (lf 15369674949)) (node (lf 16108069098) (lf 882782497342357516) (lf 16108069098) (lf 16108069098)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265865973772) (lf 1117024657037197336) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 8043744303020015894674) (lf 1004400582834143244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 134151828045866) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 1080977173353726030) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1008898683830009896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 108864469516336) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 9002956955159259398182) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269899) (lf 8264925050528321617936) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 105561438289972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 129751499767816) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 9003001997752602951730) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 95661001654296) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7748479264659274694668) (lf 16040911055) (lf 16040911055)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 1116988376039227438) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 954855485616848936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 1004411578487455764) (lf 7852499029) (lf 7852499029)) (node (lf 140754200461496) (lf 111062620389426) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9731956873) (lf 1008926176385433690) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 7822257252446690033710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 105015709335608) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 882806686598234160) (lf 3285391) (lf 3285391))) (node (node (lf 14832377997) (lf 9150404794865009737744) (lf 14832377997) (lf 14832377997)) (node (lf 516151) (lf 119855089664052) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 7305793462074738245692) (lf 3260743) (lf 3260743))) (node (node (lf 6715398561535624495238) (lf 131948911951896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628107) (lf 8265123246295321624660) (lf 7315628107) (lf 7315628107)) (node (lf 7852679251) (lf 107762072190996) (lf 7852679251) (lf 7852679251)) (lf 3539327))) (node (node (node (lf 11342520455) (lf 10939760692) (lf 11342520455) (lf 11342520455)) (node (lf 35737416572945) (lf 8264979106917989695528) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 14966734898) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658419804) (lf 12617318460) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 783705503086870544) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 9150539919346505515054) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 1004423676739420234) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 1098986069003108400) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 8043735258429244735504) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 8855446061760190873654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 103363488743436) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 8117513256112264724548) (lf 3342675) (lf 3342675))) (node (node (lf 101166412513416) (lf 927847081589604376) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893198023) (lf 8855446081551400173658) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 1062930883168043028) (lf 68727597867093) (lf 68727597867093)) (lf 107212048400400))))) (node (node (node (node (node (lf 155653) (lf 10939170840) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1080969471201902616) (lf 1400875) (lf 1400875)) (node (lf 1843407) (lf 9150666047623862812768) (lf 1843407) (lf 1843407)) (node (lf 112434676557187077582389332) (lf 7748515297854340235284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 756683911430455428) (lf 927848737836482614) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 7896071247040891846696) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 13289119814) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792886373586534460) (lf 115461874925636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182981044251920580612) (lf 927820693310210064) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 8265123225404600696878) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 1004423677276291154) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 1062960569982206000) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 8043744265628499492880) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 9150449853951027707962) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 120955675049996) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 1062957271447568452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 136352529055768) (lf 1335435) (lf 1335435)) (node (lf 7315267627) (lf 1008923970718318616) (lf 7315267627) (lf 7315267627)) (node (lf 102158438002440724053245970) (lf 1004418174752014344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 11140923430) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957189) (lf 963877535526600768) (lf 1140957189) (lf 1140957189)) (node (lf 64324987412501) (lf 954855488301465640) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885333) (lf 860288695306485802) (lf 8120885333) (lf 8120885333)) (node (lf 2023647) (lf 134155183489116) (lf 2023647) (lf 2023647))) (node (node (lf 963870385950048390) (lf 8043537100045640073232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 1008908577555300404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 891810589734125618) (lf 3424565) (lf 3424565))) (node (node (lf 6509830169) (lf 819747494782369816) (lf 6509830169) (lf 6509830169)) (node (lf 12027664488512300269574) (lf 954868682440998976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 76972793659404) (lf 7584211047) (lf 7584211047)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 95668450787374) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 7084333443002902364200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241820755) (lf 1004413776973873164) (lf 6241820755) (lf 6241820755)) (node (lf 66528306077753) (lf 13288128560) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 1008922877850550356) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 864786790262145070) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 129757338239024) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657838145) (lf 6936804527508742930474) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 864770297587728400) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 981901273039798324) (lf 4094124085) (lf 4094124085)) (node (lf 16443547845) (lf 1062924286098276360) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 846777891995222072) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 963865983540641816) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 8265096221399022469198) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695729) (lf 7748542315054057996300) (lf 62129722695729) (lf 62129722695729)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 113262784528436) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 92367298658344) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 1004423673115541524) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 134152364916786) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1080987068958376032) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 7822284274044454305838) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 1062972120760156228) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 1098979471933243440) (lf 3178761) (lf 3178761))) (node (node (lf 14832607373) (lf 7822284257551779889168) (lf 14832607373) (lf 14832607373)) (node (lf 1564847) (lf 131949717749812) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 666609713886167052) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457357) (lf 7748542341442337062972) (lf 3457357) (lf 3457357))) (node (node (lf 1384489) (lf 963870381587218456) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 1080980467123880020) (lf 7315431437) (lf 7315431437)) (node (lf 16443662547) (lf 129752305074196) (lf 16443662547) (lf 16443662547)) (lf 878294295977984016)))) (node (node (node (node (lf 286739) (lf 107215269134360) (lf 286739) (lf 286739)) (node (lf 32438747488267) (lf 963883575726948376) (lf 32438747488267) (lf 32438747488267)) (node (lf 15101190289) (lf 860264503768612872) (lf 15101190289) (lf 15101190289)) (node (lf 136905641320661) (lf 7748542319452104507412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5033517067) (lf 1080963977066709046) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 9150449844055423057960) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839151175) (lf 14094426194) (lf 5839151175) (lf 5839151175)) (node (lf 974959) (lf 134153572876356) (lf 974959) (lf 974959))) (node (node (lf 10182981059645284720644) (lf 1008885487810838544) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 136901614297257) (lf 1008901982364893230) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 1099000918718709842) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 1098993765584617520) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 963849493416689680) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 9150548933142830039098) (lf 1614019) (lf 1614019)) (node (lf 8389533805) (lf 6567788564747913576460) (lf 8389533805) (lf 8389533805)) (node (lf 3473761) (lf 8707809069770579001418) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 107213658423336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042125) (lf 1008926169741606936) (lf 4094042125) (lf 4094042125)) (node (lf 118211795902611) (lf 1062972116733624328) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 101166478721066) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940485) (lf 1080971125838446656) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299797) (lf 963862687556223016) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120885273) (lf 945860936517435434) (lf 8120885273) (lf 8120885273)) (node (lf 1827007) (lf 882796790993518630) (lf 1827007) (lf 1827007))) (node (node (lf 3825410069) (lf 756683910557270032) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393259) (lf 927847081589604404) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 9127198728) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 909824988243640370) (lf 3506487) (lf 3506487))) (node (node (lf 1319057) (lf 954855485616750616) (lf 1319057) (lf 1319057)) (node (lf 15503909063) (lf 9150548936441364922432) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 8264925063722461151272) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 1099000914021089292) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 852016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175837705) (lf 981902379597906006) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 945860937054306354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952545) (lf 846774590507466800) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684845197) (lf 1080943082922737680) (lf 12684845197) (lf 12684845197)) (node (lf 68723839311925) (lf 981902372551442484) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 8117369107938839773192) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 7748515317645549535288) (lf 3178821) (lf 3178821))) (node (node (lf 100617059377319) (lf 1116988373152940056) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 8855446074954330406990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242032) (lf 8707854071681992327180) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 119859854393396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695688721) (lf 8264961092519480180776) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785989) (lf 12819152934) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 129754720993336) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 123158389555296) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 9150449847353957941294) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 1004418178912763974) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 1062952873400696880) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853200012) (lf 8855301925681393827856) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 96718788228421268288241712) (lf 8265006136212335362102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 8707529812508821061644) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 1098981670956892220) (lf 3440975) (lf 3440975))) (node (node (lf 57728185999399) (lf 100063880069144) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495254456089477132) (lf 981902374833176662) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16846315731) (lf 7748380189865518874644) (lf 16846315731) (lf 16846315731)) (lf 837759150552727568)))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 1204357) (lf 1204357)) (node (lf 129205167022219) (lf 113258019799064) (lf 129205167022219) (lf 129205167022219)) (node (lf 1974417) (lf 860280996443275272) (lf 1974417) (lf 1974417)) (node (lf 136355885498580) (lf 9002956945263654748180) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13624254603) (lf 963877535123947578) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 8855364989270316662824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 1826920) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105583) (lf 134153707094086) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 864791188308672564) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 134153237332072) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 129749620686896) (lf 3408175) (lf 3408175))) (node (node (lf 1237135) (lf 8855446040869469945872) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 7896134310629814681664) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 801717702841729036) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162467) (lf 9003074072938827055186) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630585349) (lf 1008898681950502947) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865973802) (lf 1080987063388209176) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 133605361377491) (lf 12818939916) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 120957688315946) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 954876383787122766) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 981877086065737768) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 122607894986800) (lf 8120967193) (lf 8120967193)) (node (lf 8658067569) (lf 7453286337776762372134) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 7084333429808762830864) (lf 3959644179) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 1008911876090232884) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 9002956961756329164850) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 1080956277062172696) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 9150566950839874437184) (lf 1630345) (lf 1630345)) (node (lf 16175194287) (lf 7231970430594467725324) (lf 16175194287) (lf 16175194287)) (lf 3539313))) (node (node (node (lf 9597689991) (lf 1008901984982138926) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 819747494782468136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 860288693830090772) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 103366038880306) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035244966473436872712) (lf 1117010366271782998) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 909832140437930040) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 990889780730806320) (lf 3162371) (lf 3162371))) (node (node (lf 12684894357) (lf 7822239221555506102288) (lf 12684894357) (lf 12684894357)) (node (lf 12886450362) (lf 1008926169741606964) (lf 12886450362) (lf 12886450362)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 8707773031077955321912) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 116553870114840) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241738821) (lf 8855401042256591503444) (lf 6241738821) (lf 6241738821)) (node (lf 17248952557) (lf 97866467393556) (lf 17248952557) (lf 17248952557)) (lf 3408255))) (node (node (node (lf 9740061028098951421956) (lf 131954482479156) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362477585) (lf 7084387486198430908456) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 778288) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329366077) (lf 111063291478076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 136350381604984) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 927837189072076846) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 1098987173548294214) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 990899676335603760) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 8265069186607118663734) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960235) (lf 9395634188) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 7748542345840383574084) (lf 3162451) (lf 3162451))) (node (node (lf 57727649128457) (lf 1008908577555300376) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322848423038629232654) (lf 9150666042126304673878) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2007157) (lf 882786895388868628) (lf 2007157) (lf 2007157)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 123158389325848) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 1080980466318344216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 860288693024784392) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 97867675353126) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 1116999922454822970) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 8043735271623384268840) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 16376389748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056431) (lf 14093713490) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 7084306408210998558736) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 1116992771199516724) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 7231754255613330292744) (lf 1925351) (lf 1925351)) (node (lf 3326257) (lf 7748515314347014651954) (lf 3326257) (lf 3326257))) (node (node (lf 8191210140627507527822) (lf 1080943083728535568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295801989) (lf 7896161332227578953792) (lf 14295801989) (lf 14295801989)) (node (lf 15906717924) (lf 891789696731316236) (lf 15906717924) (lf 15906717924)) (lf 3178857))) (node (node (node (lf 9463472261) (lf 1080956280485314600) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 131949717749784) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 1004406080392364044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440295481) (lf 11945787440) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745239183) (lf 1117005970372755534) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 9150666016837537234984) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 122608834625584) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 93465468076074) (lf 8658034785) (lf 8658034785))) (node (node (lf 1532059) (lf 8855220860888101011472) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 963883575726948404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 134149546344456) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9003074055346641010738) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 819750793317302296) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 1008911877969543232) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 8707709956493916209164) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 963862685005807656) (lf 3288719401) (lf 3288719401)) (node (lf 6241820693) (lf 1004413777510744084) (lf 6241820693) (lf 6241820693)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 1080983770423492698) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 8264979110216524578862) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1098983324787834936) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 909828284765110320) (lf 3293443) (lf 3293443))) (node (node (lf 14832607393) (lf 7822257235954015617040) (lf 14832607393) (lf 14832607393)) (node (lf 516143) (lf 1080987063388209204) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 8707773004689676255240) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 7453367414664683094076) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707362447522) (lf 136347495333912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241738765) (lf 8855446078252865290324) (lf 6241738765) (lf 6241738765)) (node (lf 7852679219) (lf 108861583835156) (lf 7852679219) (lf 7852679219)) (lf 107215269134371))) (node (node (node (lf 92918464454789) (lf 13087244340) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446953) (lf 8855274917277769089064) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 12819300408) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419772) (lf 129754989428796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 79168327057424) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 954858786836348974) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 1062960575552520266) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 909835981346619440) (lf 3195157) (lf 3195157))) (node (node (lf 778267) (lf 8265096187314162008080) (lf 778267) (lf 778267)) (node (lf 9445602264933595545760) (lf 9150593966940080570422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 8707809066472044118084) (lf 3277145) (lf 3277145))) (node (node (lf 12349415590) (lf 954868679756480536) (lf 12349415590) (lf 12349415590)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 1098959680723877908) (lf 68727597867061) (lf 68727597867061)) (lf 92369915805720))))) (node (node (node (node (node (lf 286725) (lf 13086654488) (lf 286725) (lf 286725)) (node (lf 3959808043) (lf 1116998268757737496) (lf 3959808043) (lf 3959808043)) (node (lf 1974479) (lf 1080987064193646688) (lf 1974479) (lf 1974479)) (node (lf 112434528969722038816768052) (lf 8117450179329202356244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1138699) (lf 954870335600754742) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 8043645199630836695080) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 14966898758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056887) (lf 120959433146436) (lf 1056887) (lf 1056887))) (node (node (lf 10182981059645284720658) (lf 954842291477086224) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 94298575369917379513745432) (lf 9150566940944269787182) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1153045214564941984) (lf 115461539561554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 1098989367538040880) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 864793391358541882) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 9396092940) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 9003074065242245660740) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 10939760664) (lf 1597579) (lf 1597579)) (node (lf 4093992973) (lf 1080981565829988376) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020455122562727954) (lf 990896930509520904) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 129753513033766) (lf 16712130803) (lf 16712130803))) (node (node (lf 139277) (lf 981891934036115520) (lf 139277) (lf 139277)) (node (lf 33538930286613) (lf 8265105207707556298792) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167513) (lf 1004410480452206634) (lf 5839167513) (lf 5839167513)) (node (lf 2023615) (lf 15838576744) (lf 2023615) (lf 2023615))) (node (node (lf 2214797333) (lf 8264898028930557345808) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1080966172666970164) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 8117233999950018412552) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 9002902918560800620594) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 837761893560287256) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 8043744292016778559552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 1062926485121531916) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 107214061076526) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 7600842277067709333544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933445) (lf 945860934504169484) (lf 5704933445) (lf 5704933445)) (node (lf 8121131065) (lf 13556596784) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892968591) (lf 1080980471888609364) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 954858784151732270) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 134153237332016) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018097) (lf 8707691958588081111082) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403094669) (lf 954842291477315600) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860085) (lf 1008922871206674484) (lf 68723570860085) (lf 68723570860085)) (node (lf 134156258156740) (lf 7305712368694143107080) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506497) (lf 8707709980683172020280) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 981880382318559256) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 9150548944137946316878) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 8117477196528920117260) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 116561319460916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189333009) (lf 7084369471799921393704) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 105013293416468) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 103366441533496) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 1117015863829921888) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 8043645202929371578414) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890978005) (lf 1099000917779185732) (lf 123709890978005) (lf 123709890978005)) (node (lf 3211529) (lf 882808885621522480) (lf 3211529) (lf 3211529))) (node (node (lf 846764701211852940) (lf 7896071233846752313360) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1581121) (lf 136347764326452) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 6567707499954620760076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490125) (lf 8707773033276978577468) (lf 3490125) (lf 3490125))) (node (node (lf 31339370061863) (lf 1008906378532012056) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628045) (lf 1117009264142909524) (lf 7315628045) (lf 7315628045)) (node (lf 16443662515) (lf 134150351650836) (lf 16443662515) (lf 16443662515)) (lf 89619861766160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 1008919572671741976) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932113) (lf 1004379691844468744) (lf 16174932113) (lf 16174932113)) (node (lf 136905641205973) (lf 8707773011286746021908) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9597722763) (lf 1116999922186387510) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 864783495753891880) (lf 133603213598867) (lf 133603213598867)) (node (lf 7986667591) (lf 14966997074) (lf 7986667591) (lf 7986667591)) (node (lf 115457138689183988937637950) (lf 111063962566726) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295408787) (lf 1080943082922508304) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184553) (lf 9150666020136072118318) (lf 136902151184553) (lf 136902151184553)) (node (lf 942147) (lf 120959097700444) (lf 942147) (lf 942147)) (node (lf 3391789) (lf 120953259130928) (lf 3391789) (lf 3391789))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 8855446063959214129210) (lf 1630403) (lf 1630403)) (node (lf 8389533805) (lf 765688905688498188) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 8707854105766852788298) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 878307491728326696) (lf 1089541) (lf 1089541)) (node (lf 7315365937) (lf 1080983764853276696) (lf 7315365937) (lf 7315365937)) (node (lf 133605361361107) (lf 1098983321566609416) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 103365502009386) (lf 16577880279) (lf 16577880279))) (node (node (lf 79174300680324) (lf 1116999922857476160) (lf 79174300680324) (lf 79174300680324)) (node (lf 11363716799950966136882) (lf 8265123222106065813544) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967253) (lf 1004418177033715754) (lf 8120967253) (lf 8120967253)) (node (lf 9445859000902036996286) (lf 1062940778772693030) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825475609) (lf 783705503489703952) (lf 3825475609) (lf 3825475609)) (node (lf 138001394393243) (lf 954868679756480564) (lf 138001394393243) (lf 138001394393243)) (node (lf 1597603) (lf 97865662087176) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 9002920932959310135346) (lf 3522871) (lf 3522871))) (node (node (lf 1581217) (lf 963862685005709336) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 963875881695756352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 7453313345080875483148) (lf 16175194347) (lf 16175194347)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 8855220874082240544808) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 12819005460) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 15838576688) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035172900632860393480) (lf 1008923975214694486) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 1116988373152989230) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 105015306682418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952513) (lf 882803388063301680) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832328845) (lf 1116971880478572560) (lf 14832328845) (lf 14832328845)) (node (lf 8389140541) (lf 1008923970718318644) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 801715507442368520) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 8117450199120411656248) (lf 3195205) (lf 3195205))) (node (node (lf 96218610196615) (lf 95665833492504) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 1117005965608026190) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323209264) (lf 9003074034455920082956) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 123156241842228) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362477609) (lf 8855256902879259574312) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206611) (lf 14966636582) (lf 134705007206611) (lf 134705007206611)) (node (lf 1130536563082215610) (lf 134152767569976) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10403094675) (lf 1117024659922944112) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 864786794288775214) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155924) (lf 1004423676470984774) (lf 123160135155924) (lf 123160135155924)) (node (lf 3375377) (lf 1098981670956531760) (lf 3375377) (lf 3375377))) (node (node (lf 990895282450497676) (lf 9150449830861283524624) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 96718788228421268288241696) (lf 8855301946572114755638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 9002677717688710758412) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 9003074060844199149628) (lf 3457359) (lf 3457359))) (node (node (lf 57727112241161) (lf 864793387331960856) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 9002758786880050085908) (lf 16846315699) (lf 16846315699)) (lf 878307490117713936)))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 963886874261880856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079569) (lf 1004396184519131144) (lf 16175079569) (lf 16175079569)) (node (lf 134706416615636) (lf 9003074038853966594068) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11476787339) (lf 1008913531397734458) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 9150512894450206359592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 15839256684) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105567) (lf 115462277578826) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 756683905725431824) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 963870381587218484) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 134148204068912) (lf 3440943) (lf 3440943))) (node (node (lf 1564823) (lf 9150593946049359642640) (lf 1564823) (lf 1564823)) (node (lf 6778691653) (lf 8265069192104676802624) (lf 6778691653) (lf 6778691653)) (node (lf 131957302051044) (lf 828739301008605196) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195235) (lf 9003074078436385194076) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409392645) (lf 1008898686447255592) (lf 1409392645) (lf 1409392645)) (node (lf 1351139265060618252) (lf 1117015860944044056) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 120410953375891) (lf 14966423564) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 11409358890) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 8855446054063609479208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272724) (lf 103360468844592) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658067553) (lf 7748515307749944885286) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 7600842263873569800208) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 1080969471201902644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 120955406614536) (lf 7852597349) (lf 7852597349)) (node (lf 3440955) (lf 990889781536456754) (lf 3440955) (lf 3440955))) (node (node (lf 15101075617) (lf 1116985074618007576) (lf 15101075617) (lf 15101075617)) (node (lf 1613961) (lf 981890280205271104) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 7305757406889440149516) (lf 16040943823) (lf 16040943823)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 864783491727261736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1004406080929234964) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905708437688) (lf 107764085456946) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10035244966473436856328) (lf 1117010368419266646) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9076653869361651925142) (lf 8855256906177794457646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 945860937456959544) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 1062947375842476080) (lf 3187075) (lf 3187075))) (node (node (lf 14832378005) (lf 8264961079325340647440) (lf 14832378005) (lf 14832378005)) (node (lf 532543) (lf 1080983764853276724) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 7453367386077380771848) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 8707854095871248138296) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 117653515960344) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 9150548947436481200212) (lf 7315480645) (lf 7315480645)) (node (lf 140753663541484) (lf 101165002326036) (lf 140753663541484) (lf 140753663541484)) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 136350381572148) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583834161) (lf 7822257249148155150376) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 1826864) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329235005) (lf 115461338054716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 136352529088632) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 8265096203806836424750) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 945866985240674378) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 107759119401008) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 8265096208204882935862) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846266603) (lf 97865930522636) (lf 16846266603) (lf 16846266603)) (node (lf 3195219) (lf 8117477227315245695044) (lf 3195219) (lf 3195219))) (node (node (lf 57728185999369) (lf 1080966172666970136) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339945998) (lf 1080981566635507798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415253) (lf 909808493555744788) (lf 68727329415253) (lf 68727329415253)) (lf 1116982327450206224)))) (node (node (node (node (lf 1335431) (lf 131952334995480) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 1117009263874179096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 891817738707189768) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 101166210285606) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 102265521143866) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 8265096200508301541416) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 1004423674323501094) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056415) (lf 129756465823826) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 7600815242275805528080) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 100063880069172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 7453115184498247565320) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 7453376416366379712562) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 1116971880747565072) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 8265096213702441074752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108069092) (lf 909804095509233676) (lf 16108069092) (lf 16108069092)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 1080971124227833896) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 136347764326424) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 1004410478438940684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926621122665) (lf 12348489776) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 113262784905294) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1080956277868068904) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978075) (lf 115461539381296) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658034753) (lf 1062942977795948586) (lf 8658034753) (lf 8658034753))) (node (node (lf 1794203) (lf 9150368766067990708240) (lf 1794203) (lf 1794203)) (node (lf 1548349) (lf 1080977167783411764) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 7231970454783723536440) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 837765192095219736) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 9150666030031676768320) (lf 7181295691) (lf 7181295691)) (node (lf 16040714415) (lf 7453367388276404027404) (lf 16040714415) (lf 16040714415)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 95668451377198) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 1008898681950601256) (lf 4362477615) (lf 4362477615)) (node (lf 7852433477) (lf 945860935041040404) (lf 7852433477) (lf 7852433477)) (node (lf 8389615707) (lf 120958225186866) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 1117012567442522202) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 8855274920576303972398) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1004413780731969604) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 990893079265738800) (lf 3318163) (lf 3318163))) (node (node (lf 12684796045) (lf 8264979093723850162192) (lf 12684796045) (lf 12684796045)) (node (lf 1581247) (lf 1117015860944044084) (lf 1581247) (lf 1581247)) (node (lf 62129454243881) (lf 8707854069482969071624) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342663) (lf 7748515319844572790844) (lf 3342663) (lf 3342663))) (node (node (lf 8486285992611741450374) (lf 8321925144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 9150593983432754987092) (lf 7315480589) (lf 7315480589)) (node (lf 7718199347) (lf 115458653700116) (lf 7718199347) (lf 7718199347)) (lf 89619861536784))) (node (node (node (lf 9731907717) (lf 837769597188259894) (lf 9731907717) (lf 9731907717)) (node (lf 62125695639569) (lf 9150422822457658785832) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364932) (lf 12819333180) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658288700) (lf 134153036005436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 819734300642705424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 8043744282121173909550) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1062972121162809418) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 1062958370958917680) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 8855391997673941401616) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 1008906380411404342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943787) (lf 108861046964236) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067))) (node (node (lf 11342758024) (lf 963875879145439256) (lf 11342758024) (lf 11342758024)) (node (lf 13893197967) (lf 9150666044325327929434) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 8707664924895688933396) (lf 66528305913909) (lf 66528305913909)) (lf 107213658325016))))) (node (node (node (node (node (lf 548869) (lf 107214597963800) (lf 548869) (lf 548869)) (node (lf 3959775243) (lf 105561438289944) (lf 3959775243) (lf 3959775243)) (node (lf 1695889) (lf 1117015861212676192) (lf 1695889) (lf 1695889)) (node (lf 112434676543674628493180980) (lf 8707745989688981749780) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885787659) (lf 963877534855512118) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 8265006128515753967656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653250196) (lf 13557555274) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056879) (lf 13154189380) (lf 1056879) (lf 1056879))) (node (node (lf 83418980840614172431630340) (lf 963849490866044944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719529) (lf 8855446057362144362542) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 1062972121699680338) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 990907372917112880) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 8265096210403906191418) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408225) (lf 8707773038774536716358) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 13087244312) (lf 1335443) (lf 1335443)) (node (lf 7315365931) (lf 1117010363385823256) (lf 7315365931) (lf 7315365931)) (node (lf 120410953392339) (lf 1004423672310235144) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 11408900138) (lf 16712130791) (lf 16712130791))) (node (node (lf 106501) (lf 1008911880586788928) (lf 106501) (lf 106501)) (node (lf 64325524332597) (lf 8855401018067335692328) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967255) (lf 891817740988891178) (lf 8120967255) (lf 8120967255)) (node (lf 1958111) (lf 16375513192) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 8855193839290336739344) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 1116994970222805044) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 7748542335944778924082) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 864783491727163416) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 7305712370893166362636) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 882786900221427845) (lf 819750800632234030) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 91277957943850287122137102) (lf 7822203205952626606120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433491) (lf 1004418175020449804) (lf 7852433491) (lf 7852433491)) (node (lf 8658034793) (lf 14093533232) (lf 8658034793) (lf 8658034793))) (node (node (lf 7600842263877932630150) (lf 1117009268907638868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 963865983540690990) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 8707709972986590625834) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684845205) (lf 963849490866274320) (lf 12684845205) (lf 12684845205)) (node (lf 8389107771) (lf 1080980466318344244) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 7453286321284087955464) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 9002857885863061717048) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 1008901980485435416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 9150566958536455831630) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225898279995991999184944) (lf 8707773006888699510796) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3441021))) (node (node (node (lf 1122313) (lf 117660831105076) (lf 1122313) (lf 1122313)) (node (lf 35737416622097) (lf 7822239234749645635624) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045589) (lf 1098983322371915796) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 108863999754296) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1117015865977405536) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 1004413780866187334) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 990895278289027120) (lf 3260681) (lf 3260681))) (node (node (lf 990879889287708812) (lf 8043645186436697161744) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738222010417) (lf 9150422830154240180278) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860044840) (lf 7231790286609372577804) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359055) (lf 9002920938456868274236) (lf 3359055) (lf 3359055))) (node (node (lf 26940786663433) (lf 1080963973643681816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089526340) (lf 8265123247394833252438) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16577880275) (lf 747678905225494548) (lf 16577880275) (lf 16577880275)) (lf 107212047810576)))) (node (node (node (node (lf 1106053) (lf 116553870237720) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 1080977167783411736) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974497) (lf 12818907144) (lf 1974497) (lf 1974497)) (node (lf 1117027414004498644) (lf 8117513229723985657876) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403029131) (lf 864793393975787578) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 7822347321140702724136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 14967079004) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105595) (lf 13288407110) (lf 2105595) (lf 2105595))) (node (node (lf 14295408773) (lf 1116971880478343184) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897448) (lf 1080959576402952238) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1062970465587003440) (lf 3457325) (lf 3457325))) (node (node (lf 1564827) (lf 9150566924451595370512) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 9150593969139103825978) (lf 1663171) (lf 1663171)) (node (lf 925805) (lf 6936741460621285212172) (lf 925805) (lf 925805)) (node (lf 3514795) (lf 9003074068540780544074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 963862690173468712) (lf 872488965) (lf 872488965)) (node (lf 7315267597) (lf 1117012562409111576) (lf 7315267597) (lf 7315267597)) (node (lf 120410819158163) (lf 1099000913752653832) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 107763548586026) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 105564056027200) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 8855419032465845207080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510256153) (lf 1062942977796333610) (lf 6510256153) (lf 6510256153)) (node (lf 2105473) (lf 1098969576328527910) (lf 2105473) (lf 2105473))) (node (node (lf 3825410057) (lf 6715398548333900709904) (lf 3825410057) (lf 3825410057)) (node (lf 102816351084699) (lf 963875879145439284) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 101164197019656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309881) (lf 8117513246216660074546) (lf 3309881) (lf 3309881))) (node (node (lf 1843361) (lf 981877083783626776) (lf 1843361) (lf 1843361)) (node (lf 1630405) (lf 8265123235300205346880) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 8117396131735627300876) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 963865988708352046) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 9150368779262130241576) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 14966489108) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477940) (lf 16375513136) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10035244958226898321416) (lf 1008923977362178134) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968320663) (lf 95665833541678) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1099000916571226162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248821441) (lf 909824986230177840) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832607387) (lf 79173159125008) (lf 14832607387) (lf 14832607387)) (node (lf 8389107765) (lf 1117010363385823284) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 8707664918298619166728) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 8707746009480191049784) (lf 3260741) (lf 3260741))) (node (node (lf 127005338443943) (lf 100059182432280) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 8043744303011894837332) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132188991536) (lf 93468420816916) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 123158389325876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 12819185706) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732084845) (lf 107764756545596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 1117024662070427760) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 8265069182209072152622) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 108864469794886) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 909834881834975280) (lf 3408145) (lf 3408145))) (node (node (lf 990895282853150860) (lf 864770301614358544) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 96718788228421268288176160) (lf 9150449851752004452406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742763) (lf 91268860657676) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 7453376426261984362564) (lf 3490127) (lf 3490127))) (node (node (lf 31339370061833) (lf 954865381221548056) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197556295) (lf 9150593984532266614870) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 828743699055116308) (lf 16309182643) (lf 16309182643)) (lf 963877532305375248)))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 981901273039798296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429406352) (lf 122604673695752) (lf 131956429406352) (lf 131956429406352)) (node (lf 136355885383892) (lf 93469628776486) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 13624270987) (lf 1080966176089964602) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 927833890537193512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 15839518828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105535) (lf 120959835799626) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 6715371526736136437776) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 1008906378532012084) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876163) (lf 76974940848136) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1099008059235991600) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 1008885489690476560) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 9150512907644345892928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957302051044) (lf 846753699786522636) (lf 131957302051044) (lf 131957302051044)) (lf 3260771))) (node (node (node (lf 4630618117) (lf 1008898681950724136) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865974057385996) (lf 123153624596504) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8929206034056162730178) (lf 122604942131212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 129753781469226) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 1008919579315667022) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 9150593959243499175976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248285167640) (lf 122608163455024) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067521) (lf 9002893904764476096550) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269907) (lf 7822203192758487072784) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 1116998268757737524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 9127657480) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 8707854092572713254962) (lf 3473723) (lf 3473723))) (node (node (lf 319523) (lf 92367298560024) (lf 319523) (lf 319523)) (node (lf 13289160840) (lf 8855446067257749012544) (lf 13289160840) (lf 13289160840)) (node (lf 16040943791) (lf 7453331359479384997900) (lf 16040943791) (lf 16040943791)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 1080959579020197934) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 927833887449972776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 1004410478975811604) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477880) (lf 108863597101106) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731956877) (lf 117660831416406) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 9150404811357684154414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 990896933730746424) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 846777889042399280) (lf 3219847) (lf 3219847))) (node (node (lf 12684894349) (lf 8855256889685120040976) (lf 12684894349) (lf 12684894349)) (node (lf 516155) (lf 1117012562409111604) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 8117450172732132589576) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 9003074058645175894072) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 123151745187864) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730061) (lf 963886876812034132) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 103364025614356) (lf 1990771) (lf 1990771)) (lf 3506559))) (node (node (node (lf 9731907719) (lf 136352529055796) (lf 9731907719) (lf 9731907719)) (node (lf 7583703057) (lf 7896044225443127574568) (lf 7583703057) (lf 7583703057)) (node (lf 121510330671253) (lf 12819251250) (lf 121510330671253) (lf 121510330671253)) (node (lf 68726792364093) (lf 120958896275516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 756683904919994384) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 8855392014166615818286) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 1004418179181199434) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 1062957271447273520) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 7896161305839299887120) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 8265123229802647207990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 8707773037675025088580) (lf 3277139) (lf 3277139))) (node (node (lf 101716168335497) (lf 1116994970222805016) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920488879339913230) (lf 1117010363654537302) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415221) (lf 990873288056373268) (lf 68727329415221) (lf 68727329415221)) (lf 1116999919636250640)))) (node (node (node (node (lf 1597575) (lf 131954482479128) (lf 1597575) (lf 1597575)) (node (lf 4094042155) (lf 116556554731544) (lf 4094042155) (lf 4094042155)) (node (lf 63227757748243) (lf 1004413776705437704) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 103365233573926) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 927848738507571264) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 8855392010868080934952) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 1062972118746890278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 14764802140) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 7822176171160722800656) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 864793387331960884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 8117197971152999383048) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 7748524321546269409330) (lf 3375413) (lf 3375413))) (node (node (lf 2214797329) (lf 783718697226534936) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 8855392024062220468288) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 945832893065068556) (lf 1957999) (lf 1957999)) (lf 3260777))) (node (node (node (lf 13221568645) (lf 1116999921246863400) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 783718697629237288) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206034056095482002) (lf 891817738975625228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034805) (lf 12616958000) (lf 8658034805) (lf 8658034805))) (node (node (lf 11745222795) (lf 963886881576763476) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1116985074887098408) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 122609640030256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969249) (lf 1098971775351783466) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 783705508321542160) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 1117005965339246644) (lf 4362575931) (lf 4362575931)) (node (lf 16443613413) (lf 6567806576947399835656) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 7453331383668640809016) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 864786790262095896) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 1080969472007602240) (lf 5302214667) (lf 5302214667)) (node (lf 8855513644349823500462) (lf 8117450174931155845132) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 102265520603188) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 1080956277062271016) (lf 3288719377) (lf 3288719377)) (node (lf 5704818709) (lf 1004418175557320724) (lf 5704818709) (lf 5704818709)) (node (lf 8389615675) (lf 11946229810) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 119859854671962) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813353) (lf 9150422825756193669166) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 1004418178778546244) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326211) (lf 101162049536048) (lf 3326211) (lf 3326211))) (node (node (lf 14832279693) (lf 8855274904083629555728) (lf 14832279693) (lf 14832279693)) (node (lf 1564859) (lf 123153624596532) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 1062924286098735112) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375437) (lf 8707746011679214305340) (lf 3375437) (lf 3375437))) (node (node (lf 8486322021408760414342) (lf 864791188308672536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628101) (lf 1008922873085821012) (lf 7315628101) (lf 7315628101)) (node (lf 16577896691) (lf 120956211920916) (lf 16577896691) (lf 16577896691)) (lf 107212047581200))) (node (node (node (lf 11342520453) (lf 878304194132918326) (lf 11342520453) (lf 11342520453)) (node (lf 62126769446929) (lf 837761897989619752) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 14966816828) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672121417788) (lf 108864805060676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 837748699420622864) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 8265105211006091182126) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 1099000918181838922) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 990902974870536240) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 9150539902853831098384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 9150666024534118629430) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 111060070252556) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 8707854102468317904964) (lf 3391835) (lf 3391835))) (node (node (lf 101166412513416) (lf 981890277923356696) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714439) (lf 1080983765658763354) (lf 16040714439) (lf 16040714439)) (node (lf 68727329300533) (lf 8707691946493453205524) (lf 68727329300533) (lf 68727329300533)) (lf 95668450738200))))))
set_option maxRecDepth 524288 in
private def p29663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7c19d433586be0cd2199c35f0665077e0de81de83b706f40ed41e1837a078210dc1bf04350a3e0e0828e85270704149443f872210fa21cc391087107660de81d8893f13ec24f449d89f6127224dc4fb09350b461b082d085ab0d8416a4fb586be3ed214bc1c1052d0a460e08290852b070414a421d837e08721d6c38d07590f361c783cc879f0e3c1e7443d872210f224bc4fb092d126627d849886f30d741bc437b86ba0dea1bbc35d06ed141627b850489a313e426844cd89f21332265c4f90995133e27c84cea0af0e348314437872210da6cbc1bf1b2d14b629690569fbf13ec7ef47bf83821efa7f0c3611fc13f160228fc4a0f7016c0ee50799ba241de0948d2a84ab07640ef855304a941d612880c30176020a6f4d0411bd141ce01c83969f9b40cc1cb47298f761ca2143cfcd050d41c62d985d4a0df18146f6c3970ea21ee26f4cde91bd941b60d6837ca0d71bfc3dc50698a820e72833c05700c60eda832c6ad049e066a831c0630ab20eb2830c0c3017e00aa1cbc383072d3ad6137827112d537ae223846108ba380a21dc391087537a66f48deb08d23ad26f4c45508a237a282fc36301763f6a82ec4b1095a128c51149df8b5e16b429742ed85da277c4d382e91345277e18082ef14c90bb618182ed05fe277a829c057007a020a704ce0908923df275cc3830072041c8198396887717bc21d4b6f96de414a75bc3910716120a6f6cded1d72114c75b505b9df237ec2298f0a887703ec21d5059871e160c29750578a3e007c0ef433786be0cda82ac05701052dbe5b782fd05ce29ba5b7ca8b05d62dba829c9e9136a0b94502505181e210f2827c017003e020a826d0472091412e00d8082a093015c0ef443789f213ec21b50478aae154c356428783760a1a822c22d046235ca821c39101e210ea820c391087540fe2a4804d207b1594037903b8f421ba63c186e89b9702c4123433986be0ce26cbc583013a086a12bc36304ad363e1ae81ad06ed36366c68d911b1e088c6dd4d919f36087c6c84d8d9b1a365c1138da49b7f14dc2b24dbd8b7616dc29744b7891612da1ffc3b707fe0eb21bfc6cf06fd35066a08dbd1b7e0f546e54dbd9a8236f41e98dc0a07314dc1cb4dbd87b235066e38dc507be36f2589cdef025235024e7cfaf139e40e45898301163540e617382ef166d273e7d789db139e0ba44e84d5f8d321a3c32b4d3d9a7a350c0f48d5ea06f0f6c1eb8f7e8ea31e0c3a846ff8f061bfa81ac53f0c2140ce3a987018e761c02818c3df07c23482817c51b0a3a19b2816c5130a2a19b27dbc5591f6d40ae1ae86cf036a0dea814c6cf036a0df2813c5a706b609ac0588244a04b1acc32e858b09b619fc2e590238f861f143d4436f8d6a0d540d4834d06dd40862d3858d0b95407e35b836ca03b13bc35f8502a03706c41be471d8bb611840728107050e1c7437c5019871a13f427d83aca02f04a423081068e3b1ef438e501581f610fa15bc359056d404e32c874c9ff30d547fc5011871a017406283aca01f12842548a1ea01b024c1e5500b89f61674804c02b026e066a803c73d0e231f4438847558d7e13bc2d283f70b9a1d543b341dd837a0772802c09307993ede0de8fb6a0070d74364830906fd40061ae837e9fff024c1e74ffd8cc610b42664ffb89de06a47fc85030e8a1e363c7878c9ff306a41b84ff7808203b40154ff58cc204d418f4ff386be19a42d686ac9fe313dc27585049fdf13e41af866b0d593fb60da837e8f7f17bc07d829282df02ec0d880e082db05b40c0816e82130a8c23480e502111b962a78051074d19663df86e48cab196434886549fd71b543a54fe9828a05440cd4fe780aa014c0ab8fe58652066a7f1c14b03353f8631a812105a93f7e31a812109351bf63d286fc9fbb06140c182570d420b5a7edc5b304ad3f6668b822f1a713f5e1c78583013a0f32076c0ed01d6066a7eac4950c6d3f3638e87bd0f693f2e2a58fcd0aca1c1e7e587069fa70d8c12a4fd189fa16f42004fa383823e8a7e7c59d03351c2e77983d91ddd1b86370870a8eb71e0c3ad47558fa21e9a36ac6d50ea93f3600280010a96071a7e5c7bd0f351d8e3d787629f8b0e2c7e246dd8eb6159436e87a08eef0f6477946d98db21dda003c00700021e762a483a48daf1b5c3ce47578dae1d5a7e4c6411b113f1e1d78d9a9f8b150c23d839c84a30d8c1284fc38f7a1c1a7e0c78b0de71ebc379459d8236047c01545998b3a144c2cc4fbf823a0464015437d86ba0df27dec0b104ce034a7ddc5911f7302941f44fb780c6077a7dac351035a0df27d9c7310fa21f027d8c35506dd185e077829280f701d403d802a8c27185c28a86129f5f3ebc7d882fb05c6277a7d8cfaf16de0b845024faf85ea0b7417989e89f5b35cc72682291c4d3eae7548e4f045e36227d2c4af095a12845134fa381de17941494f518306062c0b54f499e923d341eb8f509e930f6c1f08f489ea73e8c7a983e31e913e8e1ee83d71e9d3d6e1f18f5a853b0af4189429985323e9414e8e7c85333e8c15382991cc53ea671e82a71c9d3e9e34b868f02760cda14ec29d1ca53e967328fa39cda0a847284fa180b6017c0cd4f9f80860e72707c44508ae383a7cecf9d1f3e00bc6b04f9f9a463e7601880351a2d3e6e118822d044e36327ccc227045a389a7cbc1a906d9) (q (ReplayFast.packedGroup 6 0x2d8435f887710ea140c3c4872904e209845308acd060e02ec12b8b1b13b607dc0e6862301c22d3c054900b8156402a59fcb5d214a2d8459f8b5c96af04dc09c802a967f089c35f8b6509c2162c281878b0f5a172c2d28407167d2cde09e816a929b1dfc3b447b38f4e172a204c137021a05a2113c227129a2c9c204909d21b51026113894d04ee2d82113c94d0f66089c0d78b370d96102459f80a50166034437787610a0a134c2738b5716ca0eec7dd4b37964e089c8148b3721da2d82877c5991dd543b65b285990b1e0d3477550eb9b4236641e98d9c844f2c9c5ae8227213a2cdc8758b6509c20d3477350eb929a2c9c84e8b370f66134c84c834d16c943a61eb8ef6a1cf0eec872c5ab07e9438e33283370bd317a4356509d835a401e366837c848b16ac122422796ba25343d98b61044e401c20b85bd018a3f4c101909d09c22d9284ec58f20c61e1c386823493b70b6c0e181cb1636276c08a82b88f672c9c0d281a7166e40a45ae4227929a2b340588b61164e1ecc8148b370d82089c803c0a512991f4e3e983e107b63bba3e9cef307ae3bfa3d9cb61129a02c45ae86bf0fa62cdc3d9822781a2438c86086ed0e22089c81347b38fa62cdc35f85a7200e172c3d387b30e221d1c81382252139401e1188229213a401c81347d38d7e2d943e9809f2043162c87147d396ca06b481090630f161eb43e95021964e134c26b902102d5438e05885a71fd94386058826701a141962bc8216964f2c9c2099064a16f068c8595065a16e419286fcfb10cfe43763db873ea16f103c5935065929a2d7483290b721b709cc59b50d983960b5c0c98fdaa0cb0cf40d390b7166e1b0c59380a5080a419485f50b7834e0cf41a890b716c9429e13a8b36964f429c4a68411164d435e2738504a14f2d8413b8b2716c20cf45b286b30b16435c8538b36a1af2d845b2858b164e06bc3678599014a36940b18504964f2d945ae8b6109c2435c19e8351164d435e59b81a9067a09d484c50d5801a1d741d350838d7e420c83150d387720fd2868c25104ae16dc10d50cf84ee02c410280d1204e433638886eca19719841dd84bea1933efc16b50c78cd61342862c1cb139d430e2d29096a183099c05890bf9f624284068428d8cca04fc146833aa17b42542e550bb826a12fa593cb270cbe429485950b980ae077285bcb27216b197c859c6b509c21644858d0830a0542be0b88320a15b04f426750ab8b4a0fd2854c65d097d429e0d28fb10e861eb42e585a508062cfa847c65f0fa6169c10287a70e221cc484782448b9f050c33584ce8b93173c34385c8a14b068c4ed50a38d823ec2850c6f50e89427e05d8fd2a13b1b0c7d8509b8176422284cc6c320723ec284bc0b307e942563a387b2a12706bc282509187763bba847c179064142362cd9070a117140c3c687b0a11316cc7e950878b7a3f4a82dcdeb20b542163db8798a10719fc840c7b70f0d41fe0f68e4aa0df0d741bf506581662cfa826c36d20731d143c68502a06f3b8476c83e31b29408609e8b56a03f06b4800501780a601540cd47038db61c0a7fdc17f0f2d3fb606885cb0dee1eca7eec01901053ef629e906e9f2f02cc0694ebb9b463c4c1148eba9d6b1eb42e54e098b66094a6e5c0fb0bde0a526c8c36320c909560de825496df06f4826471d83761c723eccdeb1c111f5e1158d908fab00c480b47d38d6640823e8c3551ff51f161368eb48f870f7481b47bd806640e23ddc35b1b950bb61768b6e8f5f0d5480f479d830e3f723c7c6cb1fd91e0e1c2879c821300e4084437186aa0dc2122c35b04891e060d28fbc8a0713bc28143a1870a0e821d3c385074d0ae61ac82b8839306dc0e441c7836e071a123c35b048d09061ad824085770d6415d42b586b20ad218ec3570639090e1ad82428e930d547cb436d86aa0db21b5c35506d50da61aa836888470e2421143a3870a0e8a1d2c385074910861c48420897f13c425f43f589ea0fd236fc7490dbd1d1e3a487468e5b1d2439646f78e921bda0bfc78f02fd1d963c787648edf1e3c3b7473b8f1e1e0237ac78f0de9003639d800c8e371cec38d46eb8e761baa36dc7830db51eb63d787ac8edb1ebc3b647178f5e1c5a387c7af0e1d1c8e3dd87228f6f1f143e1477f8f8a1dfa3b0c7c50ec11cce3e287328e431f14390470d8f8a1c323cac7d10f291df63e8877c8ecf1f443b347318fa21cc2392c7d10e491e963d287b68ef71e943bd47058f7a1c12369c7bd0da51dce3de87728d1b1f5434647cf8fb21a323ccc7d30d191e5e3eb868c8f2b1f3c346450f8f2e143a3c9c7950a1d1c163c9850e8e071e64287417f8e0605fa36fc70502fd003636f800c8db71b6c00646d38da6003283ec04508ee0e7218fc357063d0c861ab832087e713d41f943f189ea0fc21fbc4f507ed10961c484249c1f117c7075069871641a21bfc1b506fd41260de90489f3f0e2c7cf5059837e4162828c39120a1418e0d3901c9ff31b0c7fc500d871e403280ac5ef20293ffe1c78ffe9fe306bc7f84ff586ae3fd2802c38f20091b961c286e49ffb13e47fe4fdb86c63f6a129c36304a509661b18258880313f42004215837e085210cc1bf0431085e0df8216873b0e2c1ce43d1871e0f421e5c38f07950f261c783c88c2f070430b42d386c20b4a16bc36105ad0b661b082d88677) (ReplayFast.packedGroup 6 0x308602686970d4a193c0f191a3032a12741b0835d0a923084684848b074e1b543cd8c3f184b0d8c1ae856716022eac1348c449843152429a86410aca1e6c36a8783074e0fb4245919d19ea0eec5178c1d89522fea36ec1870d2e14140c7869f099a1a943278195093a3072035cc6b00d60ed44bb8473031e1a7c83e84cd1f8a1a5c1b086a506c60d7432786dd03b2076c00c851b079e0bb418b8cd707b6334a36ecfc512ee11cc83e86970d4a193c0c38505031e1a7c26691a3032a127436e8c1d983a30a46168c2518421904650c48b190f2fbc26a8be88dbb078c36e4c4d99a2122c66a4c45944e2fbc5d58be9025e1b0c26a87d08dbb027c8d18197030e038462280cb1972330465e8cc5009a152424585350c821b741d34c458d2e1a9432781870a0a468c0ca849d06c20d742868c3f8626467a4c4c4ab09662612286c989121e12a44ca406b98d625dc0358c4c8a1314d4320903e80d70ed4607803518d611041af8361025201ac0f180a1009a01bc37386fd0a121434071828f18ed143601a81028a1300d403786e70dfa039408140a1a346320a035d1a306be0d841b1835d03b2076c02480190036146c28e821d052e01ac1878c77053631ea035c129006a11040358cef194e33240dc808701ca041c37c86ff0da61ee41c485090a1a33a48cb847119e501ae094803508820e1461f81bb01ca041c37c86fb0da61964050806a987f0e142a38035194206e40438c3f1996122c07390d4987f027c0c3818f08d6059a619c8fd05d22402609c12900dd302e2ed919692ef468c0ca835f06c21a941b1839d001e0044009802d008a00fc02181d903c2078c28d851d043a30cc1e68407093a41044bb8c31188a30fc60581290916112450a49778d4a065424e8c83189a0e144bb8087234e303a4bbc3852082304c65591a7091611240508976986730cc6438387011231346078c83234f01341af8361052e31bc63b81b901ca1b4c09486e300dd469634f818f08e211d426651a386c20d8c8d0c55900c607828cfd19f0c921914689519f99b2190466d519d86c20d8c1e483cb2337146c00c81e09fff15dc7ff519987f23f5a8cbc64108c218128cac54308ea3e7a8c9c35f06c203ec2f78296a32325b412f8aeaa31f0d7c1b19186a0cb0d7c1b19064a31b0d7c1ae8352a317008408851898c82089a8c3c091042946162a4804d074d460e34b86a50cad46062a48dbea2ff17748bec0e9084545ee0788110a2f345e417282eb13a145e64d082e714a945de1b0835d061d45d634b86a50c9d45ce1b0836322e3015c0ec516f86961eba8b6c3570cbe1e528b5c341022e188c14282dd056e1ebc8b4c7250e79459e36081a504fe42fa8b2c1bf037a094a2f6c6c50ba917a62f685e8a2c7197c33f50e5816a4392287c6d90a1d458634886a10ba9457e3c6873b0a0605c425f515d828619ac266515b816e02e4015515989d6455e3639092a2ab42841b851538c660b628a8c6b509ae140a530c1a714c1453e3118117057145360d8914b861a45028a4c25721a21a4c7da51478e521cd28a2c7330f31450e4db858d136545063649000a27f39340f88ea49a5f34bc73481f31c7944f625984a917ed44ee2ce849c9fef02440df8ff6a2730bbc08a861d057144de6c2822f1c9544d66bb822f1c7944ce2c78591180944c625584b117a144be2c68682893f048424f4f758cba42c207ccd410f863dd41f18f8c81eb03e407a819aa25b16442c78a3aa25708bc7505129884e125a893c1a106961adc179836ca24b0d84183878ea1bf1adc32e84db21bd448e1af813b0335448609d8338a23f1afc2c6865d09ae19fa878c11721e144760a980eca237024488cc5790431445e09a8731064142ee33090ba8f671e543d950f39f820342876c0c303aa095a852c42709350dfe1bf858b214a166472650d780960722852c27706fd3fd62de90f29ed309440c982d89e6f1b3c28246858b02086a1bfc227177a0dfc1a88fb520521abc60181a70b22138428187870f6e42c4341865d0c022ff45f084e90b323da21bfc37f09c2138c6018be10d031b3c7f8437f844e2e4488b902906ba0dfc2cc8591014a43b45bf828505b61b3c32f8a39022a435c33f86810d0a180415b8be10e4e13ac3998f371fea42945fe50d78f821cc47fa90d717f943b61838abb04de43b40b18da4a22f2e4432f8c03222b069c859511382ee0c82888c65d0cfd443e128820d1f7d44361449060a2171db43c55109826e04340b35107850a3fd2880c11722014416077828ea207048424e510189e60d5c3118285056e43fe39687cea1fb02cc0588af0a1631ad48585081a102140a87dc257039a075418a50f9a0c2095a87bc391071e132a87ac4a917d13b2e1428ecaa1e7031412b50f18c460ada876cabb04de392286dc3072002420e348869321b53ad62c682770d6a418c841878b0d123ad2871c6d70f25429e0e5825304a21a8485350db8396095c853c19305ad4296148828f01ee3ff284cc4271fbd421e062908696cb010c8344b6186be438a5aec03d202e00aa5a7c03d167f405c0414b278352426258dc0ef02212b367df831494c302cc068487581663fb2113c227082621d24edc6cd203521d6113841116c22cfc43a90a690ef0204070487596ba42945ae8b27044e2cfc5b284e103620df4349837706ba))) (q (q (ReplayFast.packedGroup 6 0x322464083d3191d33b6048821899cf1bac3ae4b4d99c22d344eb4ce1894e12cc4ea4be989162fa266ec2bd052132e63da8cb8996f0a4c19d4ca199fa12ec6834c0189aa3002044c08919b63282652c46d19e5328664b808921d6328465b82291949161e2c38560996f0f8c64b4ca1813e1a5435385d5033213dc0c484fd076a46c220ec5fd17c502266508c970112107465b83d7191132de8c18c8099431074044822f0462058465b4c9fa35a1d3264ec03d20960442631c54b009607b40e34c5f89f613f4026804b19e2415c64f4c5b8af2086a62cc46f19dd30762a58549178b31b482b8c84883b022462d8c1d083a324c34a86a3185a31a466c864f0c8211ac5e2848b18bd30b627b84f908ea13b260ecc59183a0ebc62b4c1d87ae316a20ec3d718ad0226631808919ba10741ed8c9319fe30b43208c1c985b1a54351864e983b45f467b84f709f613e41d78ca119cd107664083e101110ec627d84f91a01022666e8c9319f234440448d0f185a46ac6498d110a6a1a54351917d1a06193c32091af070e13dc27d84f909fa2f142458ced20ae0ec464e8c27036e012c0f685650f361e8436986e9083a30740374bc589f613e427e8be907762f12616c441235e00040018037005e3384613917d0762340c67685d9091630b2687ccf91a1e46ac834c04520d1343e1ee8d0ea35f13ec27e854b0a92327482b8cec99bb318c7e28cdd235e46aa8d8c0e1082d46be1ed8cdd99ba33e2631cc6307b6316a8d6c6d70ac146ae1eb8ce099bb0f8466e51a98bca469e0778294a34b13e427e900ca33f1b543b984230842142c1dd83a0a33b13dc27d9131896644c28cdc0510a9e0e9202cc0592031465e2388cf2984b1444612519389ee13e423c84eca307150483e517d88e633ba8bcc4fb09f213f41e583c90042148c21f50eb89f213f404e858307a1438e2f28294a1af13e427e83cb07920044289839ca1ab1a1c281506ba1ba19ea81fc4fb09f233a280ac2d90625404e51b89d70bf628d2122c0b504893f2e81981029f5f1a9c34a85d49a4719848a291069a271b041b54d0d83521b0c32e84d7069645bc684d0dd0cf921d63a986eb10e9341629f90350a46166a43ac87512ed3406078843e99f70af41874b4d89562d3261cc4fb09f2038c07380e5188e30e42f7843e99eb08f47e54cef89f613e46774cf38bc610da677c0f1087133a61c8901490eb1d3436b87530dd61d2c36a8549192201342b1806d0b4a09dc0cf887499b713e427e85770791336627b84f909d9335e1e983e11885335635a868299a719ac0a183388fa71f4c8754cd19ac637d41eb8df2999b1b1432b4ccb93121432664c051038d331e15e81e0998b34b41518d22998315e42cd4cbd8aee0f3265cc6030b161582655c583079d329e09e84ec994713b464cc13d09a132462a4804d0749322e15e81de990f152c86b4c838a92159263dc2bd0525127e31a849e98ef13048284c6b8a7e1852633c4c107953196370875298c31d2c7e181c698bb004c01080ac98a700640564c5186be0d848824c4d84be09cc5744c458a92158a61fc47b022130c60198397202601b2612c51b0b3530861af836106c61b9e10b919b042901ae03586e718d5306e28d8592981715dc80246e7a346302c37383b69817460c6054c0fa2f2294a605c36106ba273c1898c7a92ef0134037479f8b261e0e29186108dfb003c00d81108dcf07dc8b946dd86be0d841b1856f85220a3c28e84b78036078210ec4a5072d082e13b8fec80d731ac8d1836106c601ac28885310a2614542a1854103b607840f180490032006c64c835f06c20a5c63b81bb0bb63244641864106be0d8c10e85490aca31bc3cd8549070a1b5438287830ae215bc1f683cd19f5063e87185648143004c1ce406b98d6468c0ca835f0d2e0d84352836306ba25dc1da849d00d607640ed91770092006400d851b0a3a151c32b821d052e0bb46518cc719a2336460d818f19aa31342ee80a0831f11cc2388c5319b60394151818701d341ac3ea40a1870a11041d3875d0eb21b640508c5308e645f466a40a183720d7c1b1803101ca04a400689f10416270a035cc6b076a01ac05080e9181d061e29a82a3181503a61c289770dba078c220869f0d2e061c0c7804d01d2308425b8c651862319c2a485350c8215943cd86d50f060e9c1f6848b18ba464c2358c510a0a31840dd85db0f3e1c14267856b200912de02681e308820d841ae8031025201bc37386fd0ef630941898d1302520d841ae919f19b212dc7d78d050faa464c0728ccc984b078c01881290a123262610c0e903c6110434b818708e211d48d28505184200c4026812900de1b8c36a8773184a341424580e7074e142c2114c258a921e0c1d383ed091646746808cf517f60eec2538a2a984301340f186a52346065424e836106ba319462e854909160e9c36a879b184a19241898c5281d301340f1844106be1a5c1b086a50c72193c3058471052230846328c5d18a2152424580e90bba30b61d3842318531b643ac4c2180620134094806f0dce1dec25b8c8a814302846354bfb945e135451a46dd92ee0ed48d18fc520fa11cc36e8c2101411e7e29a85650f3e1e9430184e109b62fea610c1870d2e14140c7869f099a1a9432791a3032a12746108d0d1a0a122c64386970d4a193c1b0835d187d) (ReplayFast.packedGroup 6 0x66c88682d8a46f09cc4a55235976e09745835233966a0974565523184be2c344e48c4d89662c1a4b5cc4d12d6097449d522f89662432916c26d04b62ba28eed1dd0f8a249a915c26104ee47cc49e88f9096624e2914c42708f9489e32f9100a44b23ec4a492238966089a910c4b315cd487e1428d02856304042fe82b0a2171a4c350865683eb07d4885521d877635fa90dc3b309393e9635486a70076020c7d290749ff7187408a8ffaa4330c8c16c521782c6143a90ac7090eb61b92909c2c303bd48460fe85130a22101c2df81cb23ff14548f491fea41f0f741fa4dbf9d4a38942a583b3076a3a44744805117ce1c247e1875b0f361b942558dbea41b378c0b09092a41701346185169a27245a41b652099cd6170c73452078652026486852058652086a901c6a90d4e0a4c148832501e6066a8f6d1ed23c948060488250a3ff06ac8f251fd8a96158a8fdc5110d3646c4645833aa3cb47948fcc19301c147de81d806ca3eb06c480051f38b7a105a8f8c1cb23d3092c34d86a70d261a841a9813b02ae47a46c851ef89d6105a8f6c5130a22472c28991d923d70d4425a51e9a38a0cea8f3c0f5087d478e26d83bb1f19476e34986a10c9d34f60f98d3c9b6f36dc8f191daa3cb144c28886a92392038440a80bb0b7d478e1168e78a3c3478474283d91d0147861ea83df1d2d477e30e90fea3bb09cc1378a88a3b736dc75251d9817609428ebc59116c547565448abb060226ca8e8c27504c22baa8dbcabb04ea2a2a7afc24b0b7d36de28991b723a208b411191b51ebe38b26d9cdb707aa36ca8e9d1d31d020f746bd51d387c60f546bf51d1a36e144c73d91b5043e38dc7afc0910432092c0fe803b010202b26ddcdbb1ebd473e04880aca39b0ed40fe51cb880e16fa8e4c181031a03828e3cf851f1e0f5c6e651c581e60a4a6ddcdbb07ae3d928dbd1b70b8646fc0f4822d0446387c8d88e2ca36f46dc73d81e91c4a46c410f8e369fff00cc0258c631ffe01b28dbd1b71cf5470e06d91c1807602b28dfc591157946f61fd9004a36f1a4c8db869304ea41b48ddca8d069e29528dcc5db1f7946de8db834f069a41b459a51b796c60d248368bbea36b46d4116822b1b0d46d66bc822f1cf546c62898511236146ce0d580e0a363092c0ee8019043143ee06190faa17f069485f4f7589ae3dd289bd1371d4944be359912ea11f0d1c84750c1834a43025b7d17316dd1c76151871ca35b097c8d651af88ba43ca511d05d144526260d38988a0e714dc839428785460a1a873c0b521cd432e09a90caa1c306948704c1f8d9a400208ec11d183d321e0f68c868f7b0e0c3de478f86ba1e3a3a4c6c30e91428605981a50f5e428406651ad84b61f828d5c1c1037e46761a9919382760cea885cd2f03e234da881c45f072d43ce29e83969fcf13041e74fa58122014c02b8fe71e6f434410a4d118c6a440a66cc4e919b1340e30e82b699f302440468fd299e7140c88583f699b3109c66bc13d099917c6350869b0be2277a659c18b0306059a613c05d0335307e0e882d683eb019c69781ef83de07d472543f381660fca5f5c1ab0172066a5f3c54b038d23962f48294902b13f405e819a9027204c40a852e91a7234c25488e4979f06a40d08a34978b067c0d1899494473e9451a8fa5094a2fba505c285055d16d62da852e931309ac05890f320c51f4636187d08ef7163435985ca8e9f02cc2d283f68a1f06d479b44b58122086a092c2a318f1013e092804f031206446168fc502cd049602786fb232e32348cb91951f8a049462791a509160ed427b84fb09f212d460f81291442135451144b589ee13ec27c84bb08ab2f9c2708bea824b313c8d284fb09f213f46818cf909160ed4613812914420eec50540a1891645fa027c04f011230d437d839f009e33bc1db80db0d4e1a5427b84fd0baa105a027c04f1902028437d853700720e5c3a987010e961b5460e8125074e00240814125824a32945e24125809e028437d80ff09f6049422a847f0a1e285222ac4fb09f2178c21f4125809e3204050853700720e5c3a9870101c6040a027cc6d08aa3204050853700720e5c3a686d709f613e402785e3087e004c09584b500ae14dc60e808303c636fc2b184b30956049225ac45501b632040278ca522f2335c647404f8df6143c5e7812b18da115402b8c8101421bec29b8039072e1d3436b874f0ef61d2c36a8c1d09ee13ec27c84fd0742013c5f384b5024a2fb42b1841303c6020c1dd801107963222092c69509ee13ec0c4855f154a07dc0408cb32002262413f8ba6809f14dc01c83970e9a1b5c092874b0daa30741d083a7009e002425985610b4a1afc28187850ece0fd42e0877319b2036c1dd842107ae311a66cc4f709fa105a5e7cc81014214dc01c83970e9e1dec07f84fb09f2134c23f919d178a12d426a8bce978b1bec287c48b1919115637d839f076d113e2f286108873143c211428781ca176c14381868143028421bc43708be11846724437889202842208cf308be337a050c0a10882145421b854319b2113a050c44109f613e422a80a1087111562248c8c889f113c68884551a05113e233844f1a151bee27d84fd1789196632c86faa30707dc8244fff9f861b8a687c5230a2a166a680c707038d307627d84fd183933be627808909f230d47ff8fc52326)) (q (ReplayFast.packedGroup 6 0x55c8004d3d8366036c3e241e583e2079471141b381b236dc69e820103654796586825f133144d689a91e511f60b8c47e51e585de0bec4a0513592b2089c170890e836744d40d951dd925209dc55d51358d2647d449d85bd20de105a0d9c201036536fe89a8e6a83671f148f281b3123a071c8d8879d1b7d34f606c8693203e34f28dbd1b7044e2c6417789d8a36f46dc17d82e313cd46de5bf82e11471466e13b8271123d34f606c8db71a7a07fc28a85130a2247c42df840712d725ac13a827704c224ca69ec0d91b6e1f14208919b1a7a07d44d98a8905e6297a8cdc27504e248244d3858f025e34e26dfcdbf1a7a07d43ad4dbf84ea09c49048d6594ca269c1708a549a030c0c5014c6180be077a3adc9b315120b9c53642b1a36e09b41388bbc838f48fc92540d98562036404081c68dc308341a9421d9d26376c1518e56838f0ac406c81f703c636dc28985310a220ecc10e913723f6152482a805118c20dcc3ad85bf07da466c3ae86d50dc21e6c0e3826118891d6e02891370a92145429886a90d4e08ec0e387091f861d6c3cd86e50aca3114244848b0956129c2518277249a170c74e890b120a093407a843f09ca143a630c0510a9214c4630896b188a08ec6804c6184ea09dc13085c31b7e240210ecdb7056203641da807f076607dc0f185130a6214440ae91dd23d648ac8f691e90a923184622879b0f421b543a88d650b7e48ec1f683a1000e0872630d1e90a92098492a92490072117c712839700a231828f6d1ed1d1148ae71882231d21477615880d903ee078c915896b04c24772915cdb70b7a1a4c0b191ffa126105a8eec27504ee24046df858d12dd4026587825f13350dfe1bf89989c43024c0564d65a3fe0942566c99904e62ef24c3cdcb05b1037e8ee8e8881b30ac435486a70766261c06f80db01b244dc6b28e2100fa01dc1da8407062a344490b920303d22b3409c819b05864152566c5170d521a9c5669008a42f44dc92685c31fae361a8eec22f1af5388606d913701b2144c288869b0d4e1a4c1848b6f08220ed420391db0b7e18341288fd7242e47740f48e251ade0f8c71052178b86361e7448d8707ae3a628fdcd7d045e3a426b2c91d0562261c06f8db70a2e01f403b830f06a604ec8fd910c930f0ac41d98db7076a15146b28986a42307a482ace25045e35ba4c3c93b04760c5468890551f4a480c1378987121a12ac4cc520393662aec2558aa69f4b44dc13b8271249a170c47b91b11b7d359649d87c506e6145428986a90d361a9c34986a1061218345b78c9d1f4a481c80b80830022004c14983512292086c0c9924d093a3594137898712fa129448651dd93662a7c2578ab4927724ec13b826104e2244a3e2d1dd0f8a09d413b891aa0ab00ec82a8fa4a3ff02fc05651ed844638ba526cc09096628ea48eca4d04ea09841388a4285630ac46db85130a2224740fe84070b7e072c8f6816f23fd47b62899203080e10448029211061a47b41cc923d1472484e5f084af1805480e0fe85150a26144420385bf0176072c125924d249203748028ea524220c349018e6123da150c754815d0c8249541518226a3db058c8f051cb940a2ee42578ba09bfb050c19d491d8562144c28891cb1bfa0ac46db82db082234f40b7837323da0dcc288869b0d4e1a4c3508721123948362598aba9a7b0cf4909826d241a46c469e8591177d484e5448ab50e921b0c0d487450f1a140c2708abca3c3478474c8e8907a63a8269ecd3d1d49483692081f323d3491c7524a4da45a2a2412e8a4c9fc7018c0ee4d279a4e07a469b4dfd856236dc28985110822101c2df80bb1bfa0dcc0b791ed0a221aa435387211fc537f6138826104ea03242988a870b1e3a9469c8dfd1c4a152c631804b0e123f0c374879b00e212cc2b24dfd8a221a6c35386930d4246c4390924d01ba24760a58d908e43017c90942b19b6e247416d833d0d2647a46fe81fd03864834183830d129624344ab899922721c9c39082b112fa12cc7f88992a41b36dc8f48dfd03fa24744b581cb242e0c4c34986a10c9e18344a5890d133625f408085912419485e6db891d23e625aa6fec91d23ba249c6fe850f02c6493a6fec91d1bf947a66db891d0a26144491581fd23d20c349188403242e16fc7ec824b01964942918d1f3246147a66db922b03fa09cc48e896b0496490406581cb0a2a47a45df85911b0d48ae137891d23ba24ec2de84170a1e058c05291bf1b0d24762898511123a07f4929830d2456100c2df92170496493292acde10b86378a929c26104ee09d43498933049649348f9816321252476138826104ee09d448d89130b7a2474929850f02c6163c9268fd71d320eec2738922a4a709dc138826123e6244a928cd710446361a927d13703e63f62926d1370b86492e71b82211b0d49262e19247844638d2922c0ad240302fc9005243953e09bc4be47078a96318c3838562a48334e41118d28a47f08bc1118d70998b331469d51698d7a06848b44ba9976e280c2548ba8a47b48f451984ad143548f625984b117b537f68f9893a9acb297c53689b3153e29ec08082851aca08bc6fe441d8bf61072903c18d240e09421bfc37f181124ee91e892704b624ea91ec25f04de293291dc90d04be272291cc94b04be2b2a887c325052944368868193221d443635486a70d42) (ReplayFast.packedGroup 6 0x4b661d48496a5af06f40e082d2a5ab15f467652d387260eda3bfc77f0f314b462b98596a59f0c1c8fa45b987524af22dac5b90b69384670884451c0d10b62168cd6886710cc66b52cb83964b2a966c391071a125a965c12105b23f7c964c1c1072217bc29752c781764b0a86dc30721b64b160e5879ca5874764040816f01224522960c3ad00c20b6295fc1bf037a476295ec429092d4aee2148fdea07340e412f8ae6a5732b0c12f8942a56f031c0cd52b5850a4512959d2b304de096c49e52b3949e097c49452b18bfa17ec55152af85e6089a956c09504312536865894d21cd4aae2fc85fb13a52b165628af9255318041134935926a1f02562c5fb0bf22b12953c34d06021eba935c53f0c9d1a0e27186010d0549261dd865d0f9b44448af87ca8f1f2c247da87cc81b31e3c20980d8a24b07cc0f38e2299ab470c0e3492d8d6217e492449198962258a3c7c78f081e03623c7c0d90b66246466a878f04ba24b23c7c78f1232250c66ac9190f1e03642d9903915c2335412e8933127d33560d1896f0d261a841a786b50b22138428187870f6e4a8466a896d0be6193a81cc969178b097449c4ae191f2097448049338d8606842709039224d24663c780d90b662464139825f158524663c780d90b6216cc139825f137e2b9c5708aed0166067c34d859f069e1ad42c884e11eea140c57287850f0e04f43b387b707ea1a0c1dc8601099e13a4571478f923224cc3c7822701b2103c3c7926b11f612cc4a4478f81b22464499926b0f1e103c487892f8d262f144ca909d1f6a0cf44b090b513391e3e06c840f0f1e0d6c935891901b216c4349859f224a240c48584f50d763ed40d688ff12224004950865f060e1f044978794a24b49ac48c80d90b621a4c84e81ad067a400418384b312e625544cb84f50c3a1ac42c891eaa10b0c8c10b49358c3a45b2497c61d11f91e3e93580d90b6616c449a84f511f22464349859f125a4a9c892878f205224bc186833d06b224f430e8fb51262421449f52a78b6624e42598933127949ae12f80d90b6649ac95192a5881e271a842c65f0d6217ec2c89084a54716cc34981a7213a3ed419e89bd216a2732935c25f12320364951926b081e16cc4998b08a4d74a8c12f80d90b6649ac2078ac8a4d74a8c12f80d9123216cc349909d1f6a06b419e9001060e103c3e6c2fb15a62b6c95281151a061cb458585910cbe1f34358926aa54b2b4c1428adaa547067c12f891901b212cc2d98693213a3ed40d6833d2546452c85a8adea54716cc4998b10a5431aec1a785910bf613843414a438042006c06349338d261a841868656923303642d989191227290c489826d04b624ca489ca431226097448d4a4384de09cc12f8a429483048416c491981b2103c2d98693123209bc12d88f91272068c84e8fb5067a24c485a893e923316cc349909d1f6a0cf494f8919124a097c5254a3f947e09bc12d892c947f245412f8a3e923313fc52088f7123249fc85a4a4184be069c85a8a40a53f294412f892aa53b12cc47b5283a5062ad2946c61d25194a6e4e4825b13654a661388261133d4a5e90090d0a10b421433d529584e209dc47b5293957a09bc4cd52918956248287fc61d06b21a4c2cf8fb5171a3014142865f0d6243fc681528fa0da06b419e837ea3d71a4c2cf8fb512ba265c32f916d0bf647aa946c65f22da47aa691c3591a454a2e130827712594a260e581faa50f0c2432852859c7208846c4528384de264a940c277124949fe0d1819f1249477613891dca4fb2aec2588a9ea4f737849398ea6a4f312a45544ce7809a4614673806ca43f49e412f8ad5243e2b7293cc95712be487e08a921e93332aec1378998a3d347a469e52779aee08847154b079326097c5835275844235ea939c2a31cbd49c61308277127949be1308277125d485613b82611271332690a8cc8a4db0d6431190ff229d49ae2fd867a83030604266526989662eda933ca0304e62432932c30105ce2dfa8a2d145063903662cc80d8a4c712cc4805261822a340a92fca8b0966269a826c6c3209949760fe81cb24b70c4c10052598f5e43748885257a4ae098413a89bea4af280c12e89c8a4a7481c0cd40d98a3203625e9c4a917a549469009148a46348c4622524f809a49368fb8c44a49703b4091524989c61a0a923c0f7033548fe7eb8f539ea636c46d583d51b5948c63cd8fc3199148b609082d69f833f040664cc98a9e3322915c293066d485e1a88216a21f03dc88752098d2606c41be814b015206c434991f5017647b48a441378d521a9c7df91230336434409b81d5005547ee269850ea3e33fc43094d3d9a7a297a8f6c69b0d4e1a4c35087211b2147ae3e0867aa3d309bc4a54d3d84ee24520d9d0572022094206cc0d91a7a06ca8dbcc03147244d62548bf2a0ab44d413b91b69a7b1a4c80f41b39a7a06cc04080d920aa34f28d8c27504ee258a82ac96b0d261a840fd824b23d2359432b86491f4b2b346dbc27504ee25b26b2ce6b044638aa03dc13f00f534f60d980d90d2634f46db906f23ea24ec6df823b0d261a8489b8fa503e226cc55a84b30cae2aea3adc75b04ea35926dbc91d0b7a08ec29886930d42071c89b8dbf236207c482a854b076647ec0288be71f861e6c6db85430ca23eac32182b09b6f44dc90b85629a7b03646db86931a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x6b480082db1f6a09c42cf8ab711ce301c5c790db0d66197c5bd910117de02047e742b18d26089c06c85b325a23ed413b899523ba26744b090db0b1a25641428ff112fe184c08086011e76441470a413984a20ac409c866108221a4c2d98b631f6a2c9432f83570d6216f459e84f50d36167c25e894b1632067c059861d022a1e5c3b7817f026a2d5427390d32159198612882b10272104415886930b6603649688251027241b47f88613083a12c4287897d17c6058c05285911b9904e634981ad200216cc2dd85bd01b2238c4708bcb1b7a13d42808b7921b64a0c9048ab502de01f409c45018d262d6c0d6900105b6045487f44bda1b647a2158c6b904e209442d985b70b7a036434d86a70d261a8415880bb036247d41be833d1f6a4b4425e8315010210440b791bd015605740548163029644cc96190ad1b2249540e181cd0e9244e439387b70a022d7c5918b5309b6458a280c33d257e02ec2de859f0202140433085291f9e00ac07984ab02522e241428d4e8e932df45b991e316ed19866de861107220e2c242450196ea2f0c5c38bd90c3a13d469144bd8b761a4c967920902de0ecc20884ab1a222a92158c2b121b61ae413b82510b7a1a4c2cf8fb50a023fc4258850f12a6256c4b884d309ce0d6430e84bc8a031a4c836833d0d7225cc4aa8949132e13d430e858d23d512f63308978885302b40e342b184ee09c412885b301b21f8c3f092811b7a41bc18a827704e212c4255877f25762482128c5b301b212f41588a3904a2280c13689b30b6616dc2dd86a10852279c17484a7144a27640d484ff0d360d243a4923d0e8a33643c68a3b22a228b2214d2cb0f1109462d984bd056228e421482510a5614a434991f50a02020418a84ad14364aec3c4c4a71449140634991f505b606c41be85b313b21aec05d85bb0b3e05bc9048fb51f9e436c51d89f5144a489c4f342b1897a16cc2db85bb01b21a8428084b3177a0ac43c49265044e1b0c1a487490e8a1e340d1850309c230223c4d2cb22691db63b6822d043e3b123b6cec304463d123b4c24b0f3904e605d852b0a5216cc2db85bb01b24b4409c91ed23b2443425a86dfa42244da280c42909661a4c0d8837d067a12f42d98c09034642cc32f8fb5172104e62958529027204da25ec4290b660364349827104ea12f428089b5140a02040d8816f06fa4b442c78a3d09c214360b18ea08a0309d428084bd04a22f042c68bc103461a6c11384af069e2e847ba842d17651406214869323ea094425e8501062a02040d8837d067a0b6c11381a30d7e02ec29585290a1a04547da8fcf258e070c36f872b0f1a140c25484e117ed1b7e8a782b5050a2e2a286cb8121663ed432f8b668a031a4c13892cf095e12a455092bb155112f625e850d139e03642d98251085202ec13a84bd0966143413889a7010214ac29492d1140e163418989d1069e3d140d58fcf0a01143625984bd0852094434991f5062a16dc040816f237a1a4c0d8837d067a1afc05d852b0a5213bc34d859f0a1a18742538fb51f9e058c4f88ce1215a348c510450d9f9e129c4f1442d89d210b225ec27504e210a412885b70b76036435084b3097a269c9658501894e27f225ec693259e12b425389ab257626b2214c5b30d2610a425e8501203e2b32280c4bd085209442d986930d4212cc4868273140640040c184ff094e48f496e8a24897b10a412886930d4209dc25e8db72002060c48784ff095e25fc96e850c897b09dc13a84290d2612cc80f8900885316cc349850108522b341b2928e885314042d9922f0d76140441e825109fe13bc2d985bd0b3e1a840d384b313ce283c1ac861d0166129c91e8a25257a10a41cf849b07ee33cc089818b0ee21db426986df0d1a3ff425e8a2c8a03094427f85bd0d361a4c2cf86a104ee1afc2808db7121e25d40d1850d095e25fc21492bd09360e7c0c5818306fa1da428184d31ffa263c8a8899c8ed30cf43c287870ece1edc1f883b909a2263c88f899c8a0309dc13a92630d7e09dc41e82db04a216f4349859f0d4212cc47d88fd120612b42538905120e10a495e849b073e044c0c5818306fa0cf43c4883f02ea14041fb87690f6e24442fd912e907f140c2698ffd1212454448847898d261e243948d03050a3ed447f483d907a16cc86d8fa5107a436c2d9883f0966499a41fc27504ee498a41ec5b3107a20fc486826f136520fe2d984b3133120f62d9899909664a523eec80b05de2202128c2510fba036495f8dbd07160e3404083b68fbb16cc06c87dd1b7a20fc2d9883c907f23bc13b87f6907b20f4259881e907b09dc3fec4b30fbd1f763ee88ed04ee1fd23eec7dd096620723eec27709661f72128c5b301b2094495f8dbd0ffa23bc138883e905b20b4455826d107920b6138827510591ff62d987fc84a303642d989991ed209446de87fd89661ff2128c5b30f8a1a4c0df81bd04a2061418a90009ed316cc350919b1ed236f43fe84a90fde09dc4684f69837e06f40e08f688ffb207c13887fc9a7b34f413891e8933347744cc519b8d4204848cd849f071a36f40de81c105b1466e2db85bb0d420e449648dbd037a0b62865d29304e209dc495477fa336490a219c4e7086516fe28e85230b7d198627a90cb0cc21dfa96ec42909354b6e24b8471076d3f3e35486a701c202ac0a580a91f9d) (ReplayFast.packedGroup 6 0x16e42da49719a220c4a4b0c95d161212a4580495d896612ac57f495581e211f24a5c7dd05d2201a49ec8ad05ce22320a0c6a90d4e03cc923407b828201ea49ac1f720291e268db89350f1228ca49ac4b309562fb2497c551075924b61eb8e069233162c7ba49098b1642c2481c5e5052523fe02f811480cb060c8fc401d803a006400781d11f7e01923f0d2cd22751e7643088ad0bf622c23a4c48309d90ffe1ff8551076d0456354869b0d4e1a4c08a47398af60f32047c08f011a066a330c6a90d4e092c1269252897b1d2412f891e84a31aa43538661255a3f9211fc0f7064a0a3a0bfc57d043104de04c819a822b411c0f040cd826e04543ce80cd25324a6a066c0cd0822045409b879d02fe28e413089ca82ff1a4c0668115026e1e7492b92cf03620df419e859f1f6a05fc4e489b9139a271c4de89bb0d7217ec2c684ef251905fe1ad826113ce27645198a3b13ea187414284ef0d76081432f91448273129c50a4135894e204a08ac79d0fc2096c09c80cd026e036434d869325a2045448e8a5f157a2aec0d8837d0bf63ed43308a7b237e3aa40e382050c22184c0b18ec9085a136c55741158f3a1f8412e81390d2604545de81351fe249a209ac4bd177904563ce87e106b604e4066869b0d26167c0d891f506fa4b3c16d833d1f6a240c47f8251180630245bf8b91044e13bc0d186b50cbe0454142820522020c745f987350e7233643948bfd056a04d411f817e92071e7409c88ff04a2484a47fc411019920fe23f84870bc6184241ec2fb14a90dfe259837e8fc304dc3ce813901b24b445868693161e16443f08251159617ec8f88ea88fc3164457481a1069a4a9c39f87b7125a2bdc2598ff124691e7620980cd8fc2033412f8261121a096c47b890f026e140448886b10b62240c27a835b0d26167c7da909d11fe0cf447d879d0cbe081447e861d25691f8609b80cd11f209dc4e492a511f2140413b92a313911406570825f04e626fa066c13702721f8428091e5081e04dc3f08501019a097c09c892f23c91f8e7d99162819b04dc09c87e10a02479449e840f026e2c2409b8b110d6a16c4578819f21fa167c2708591014a140c67987870f160e7c3b086f307d603341c98067076d1f864b5878f0fc2097c12e84b3081e25a23f0c78f0fc212cc49c840f12d51f864b582730fc2103c57347e189661e3e3c7893d04e62baa3c7c25f04ba25b2280c251027204dc280840f24711406128840f0272140412f899b0bf61ac412881370d263ed47f8878f0cc2257c3098205196114061288139026e1a4c20784b11fe22bda128c50104a212cc209825f04b624942d8897309ea265c35886930b3e252417d834f0bf61e744aa861d1f6a2574142916d0e3f1c7c156479d8d260c1c80f45018966094412d8139026e03643498b0725a22ad49678b791f6a14043308b8d040a44cc657478f84be0d6c349859f2472266c49d82fb035a3ed4800895f060e197c90f91df12ad1d2649b826f148d0ac66e782231bc5094609c813701b21a6c349859f04a20ac462685b10966214c42a8b0b15de2b4c4ef86b11f6a41b427a861d085a2b6c564833d1a462c0a158c0d9189a12cc429885513be12ac95d8afe84a304dc25884b315e904e609b813904c209c42e080d90d361a4c2cf92d104a2293c8e88b1103620df42c6874916120ac4113813716221a4c57c8ac50c26040470a8fb502ba19840e34749a3ea089c9678ad703620df419e82db162212bc57c86b31f6a2b7c32f910116023364582911f1f66441a128c251026e104409c46618afa085a128c13704c209d4910813904c209c434981b106fa0cf42598a4b259e1e3c5644139a4e2098413b85c112d612cc90a84b10a1e13ac49b41378b66094409c81370cc2280c519827308222432330c1370272094413a8277140210444804433976e09cc4c941378866104421985b3026e04e43498acd0cc209cc2588ff112f9198621982b10b6604dc09c8acd097b12c45cf4433826e04e412885b301b2300c47188e1180a2edc6de834d04e609b41808993156a48f404084ab17da4aec5bc916903860c4c0ff42b18d263fc209bc2b101b2094409c827104ea10440d592bf017616f434d8bb911522a1c5ca8bbb0d7236f42c68433085a2ebc32e84db077621dc2de8b9509ea22a40d592bf0176167c04f80ab015204dc5b583590c3a1e543af83e888672ee41bfc4b117390ac613b82750272094434989691fe204e413a8277123236da09cc2510b661a4c09c837f05623fc451942b186fe1a4c09c825105623fc451a437f81b216cc96881390c260dfc51c89d9147610742c88ea886ff184c06c85b325a204e41588227147a28742c686011d510ac6138869320da0dfc19e8fb5027209442de859f08221ae450689b1202628dc4f984f521b6163432f82b113c90dfe349813904a20364219827706fe3fc448544338d2606b480082db20da0cf47da85b30b7a1a6c2cf881f103a28e45078a33121a276451d89f51b7a13d413786b10cbe26cc86d89e70c3a348c8808a2d086628921bfc69320da0cf47da81390b7a167c13b9295121e240c48888ff21b61ae427a858d2556197c47e82b1926a19ea09cc5b304a204e41588c03205206d41bf85b304a21044601437f867a0d941bf42b184a204e41588411257e02ec349906d044e)) (q (ReplayFast.packedGroup 6 0x43c450a8a1f229626ac836833d02fa27042d98fd304a6064c7db80728467287c1ab8a1d035a1b2480189e11f6a27bc836833d13a60a1432f831d0e6e1c3c2c8823282fb197c12d81c5040a05f418e868b0e6e1c5c12145c78a22147430a43578c72287c4e9861325560d3c1ab89e10e2627bc1a8909d143616342cc8f6c86af1c5450f89d3069e4aac31c86130d6206b41bb900120de0d443668a1913de286c27783570cbe163433d87c90f6e1eb439989ab21b627042d382610f32171c31d8ee28e670be41388ee28e2b287c4e9834f255618e4309830713561c541a889ef0cbe1ccc50d8e4f04de096c48289c1081e426c50c820309c24a842c887c10e6242bc858473384e2393a38ad09d1dda09c450d4713868a1c7a15cc6c91f5905f61a3865f040a1c4c0bc817d0642451c15c4137842a025409b4713868e081432f82410e2a1c4c394873322260ae2881c27d038a02c42d387bb219a034a880c3090c56195a87fd24b033543f629385190b3520be29b882e9a030bfc68050c794720bf45de47e38fc60c7285ec58f0b222f8a851c58f0b2230222c9c5250a2e164a84acd1115a62b5a847c6c50616195a845c9df0ba941fe1fc83cca0bb03b401e81109c23384422f84491ef541360d081a512151c0e0db8702a02b032c5e9501389ee13f406d84169fff122c8c24d4f8122470a3e1c6b704ea16346a781048e3f0b8c142865f0bf61f0c38f4ffd8d9a17523e1c7250e621f0a505ca0b0e693f9609e81af09ce05a27f1c18320013f3e306860b0a5d3d7e01d8f5e9f83148c30a4fb383620dda7d6c30906f134260a1866b066d0db6684836c9f270e3c29f8f928bbf37ac2f185df032a126a7d0c04507390f1e2138b872252126434c86310316167429783c709a13e6e0a190c68cc7198c333852e9f3330a41d14f938aee14ba7b4c6c51a4d3d7e049802a9e7706a48264f1586c218ac3564dcd8c321a8415c81c304ad32ae1398dcc8ca3027465540238c52194200ac015004602b2786cfa103c13bd62f48cdc9da70e4421590608d0b0cac3424ec99bb20a8c72a4ded8b663f6c6f682529d8b17a41484ec39d86232447a85fd10f53b0e70988c70bf6219275ec2531fa6030c0ef4e15803202fc0ef8fda9c2717e495445e78bd6179c3564ddf88c611a46ef4e07997a3f5c05f8fd29bdb02fc10d4deb8bc2177c3564dcd834a0d347d84db7821a043c8304da38c4e18942974d4f8d1219ea6a0c5a50b95340e0d28d02930f18d44c34d278c52193a681d15501a52b8613f8ae099c31b248fa43c5878a1002658cd61054635d2039c629093901c6039800100e132be78884571df107ae71e8e4b03d63862626c5a5020930ce2aa86ac97fb4ac45fe4c1b8d8e1412601d1650056418402b825697fb089c5508601157d2e7e0d28fb092fb25f41398b9e92fb258c13a897c973f46c45cf4bf797ee2cd413b894297ef09d491b4b7d96fa3bcc78884691bed2fce2888c1a97db0d2c35b8d09224d2f6e2bf83c897b315d42ca4bd58d361a3c2ea4987824234447ef8ad3130d042e34786990c9d013e0278c92820b1b0485e836a8007042c001810497a701342e1853303e649322e2c3bb0b4a1acc2c584db0cba17143d8873b0ede12fc5e5c17907e92e4635f86b5177d2e3e77a8da307ae3c025c6c03122052e2e130908e9713071c7d64b738afa2dca177c2ef24c12e1e31692bc970300cc8d7442d8cc610b256bc63524592b4e2ac8fe287ff2b4c1ff48d38c8a192478a48cd95ae2f7209ac13511a6208209ac135103212ac4664135896604d25b3cb671cf52bfe57f845d08be37ea5bfc8d111b6106c4624b679f362d9c6bc4b07956e2a9425589b08fb31f646f5845f088a384a512ca2517b50a1e7868f111da60a1c6fb460980ae2c1a266c18b099914f629e803908d237b43044b7d96fa37ec2318df296fb119c2328ef896f702ec07045538aa6076a512cb7b143612845124b7b895e2f4a56dcadb17712c4635f908b0b952bde5888af696f32de44da84a713592de6259927895bf2b7c5704b77894a2a925bacaa109662a725b9c5531ebd2d9e11482311c592d5656f90a2967b19048dc4adfa12a2b7a591ce6f07ae39ca381c0510e052c468928d26905f14f475347fb8ff620bc2548834961f039c2298eb8961b14ec29b8ea4960f154c0ee4b059e2e11a46fc4b0183da3ffa57fcef908c237ca57bcd2b20fe386257ace4324163902578c24b02fd2bbe5778f85088e3dea577c44508ba3e4a4cdc1c11335226e01c84691f7921fe44d889510fe0ba43e84ae99c7e252e7cc8e4c927b08947cd8ebc86ff472c1bf894a8fbb1f7449e4ae18d820dc256dcba7095628024a5cadb14011f764a583010fb92b7e36085ca95b712b44fd4ad797aa12a450e4139a262417409c8a1895a70e341c583b6959b03ec241493d927a208a505c72314152b2e2708502958b15ec1fd83c88f87340c0bb831e81f3350407c87c307ca0f847bb4aa989ce424a527c4a712c928b66e5849e839301440e44a0f89562cba4f9c4e7215927c638087a293c702cc0588aee9393080416181fc9337050401549939f82140a4c7c3a91a2125d64ba898f12da0bec480498f85e60bd44874975844e250c18088fa92b32564619830105de25424acc96d121e0b9c4ac49738bf617f44c045b98d42) (ReplayFast.packedGroup 6 0x341f1822f1d9910e62368494884b40ec2b244218afe13141e743fd8ca2421c1e543a1812e0ff41e54229898a2f6a006c3dd1cb208a40068dd2845308a41ee83e51f8a01141d08f391e6a14e40058f2f08e603c41ce85150e050e867e2907d08ee14c428a8c771cbe08a472d8e630017122c2a483850c82111c2ec8421001600241d387590daa1d5c3d2879b0f26161c3014229875e395a006c00d04520ebc791422987ca10940068229083211041da83af0e663512114c4b908d61c52006c425088200d4006846b04520e8426f83b50872352226fc0e7084317642a485390916190421187750ee61b5c65c43a19e62021c1da8d4c84531094006846b08ea11047998087076a3542006c3e5001a0f74794809d0451003621283dd07ca0e84006846b1e52160c114c2291d810036006842109730ebc78f4421801a108401a8f3108734054768400d884210941f2800d0871021e09480e7006a021a21cc12901ce110401a83af0872021e026848b010e142c38083a688733c8423a8f24801b108407383a1084a110401a83dd0bb20ebc00640878252039c01a848b08461a2c3bc400d9cb2395c2c18e290372021c1c4804d091600343bc8422884310941f283a1084211ac23a856b08820f741da8d491a8e35441c480e70b0614e42ec83af1a7e35140dc8d4d0916152421c4421876a352a1d0c3a107ca0f7426f43a1884a11041ee83e501ce0e8479483cf079a0ed425c83ed07f2352c790804d091610821d0c0e7084a11041ee84750e1e0ed41d78d511a8e35346a285d9079a152424583ed0742108a387c42508820f743878e5920fe395a387c0e707ba013472c83cf079a122c25c83ed08433e6421044df8e1e396a1d0c3a10ee910961ee83e5084a004c010839d0a26137c387ce5d1fce396226fc4df075e1cd42248e5a884b1c3c21284df075e1cd672f8733806a04a472b8e5b0916461407387018eba1a2e3808102884b1ccc21283dd0d151cce1f28e5c8e2b0ebc790470f884a0f741f284491cb61c0e72e868b891a3962212c3dd07ca14541ce8011084a1184224868b1e4e178c796468b8a460f3c72d85e309823ce230fc3ed1921109628a839d0022148c2eb84df07ba0f9430f83af1e6a3cac7918fe7079a0f3c0268f3107da12e4073848b1f32109230fc4df0a2a0e7400885230bae0f741f28e5d1cb20f3c1d784b91cae187c7f38e5a8c3f039c2128c291ffd137e1da8d2c87431d5c1d044958bc61236260843c8817072c12b43f1945a3f82190c5131f810ad611e8c628413013c6f5417382e628141048273121d082651e83f1146a13840b98a05069a0fc451a8173140a02ec10482571e7609b486289b482e728f41f8820906c6208c410840b121e02ec0d882571fa605cc32d865f0cba27dc517820d09f2050c0cd805f036202ec1b1835106ee0cdc16180f3062a048c0fb900b02dd05ce10480bb1fa6080c1138257036228f451a834f091a1f1c3e087290e6242cc0e1817302e20c844fb83511f6a0ddc34a8fa705b6448c14182c9056a27a2246c227147a1ad41a7859109c219fa205c3f1146a069c51e8277147242741a8833d216a27da14bc5e9052d0fc61f8890f04ee103c51c43f1882a28e41f8902908150fc61f8840b84ea28121f8ca3d081e28e43598227041241bc367833d01763f4c12b84f706c609c44da90db03ee27a40b7840b19f228447eb868509ea1694356861906a2058c85689f71a4628ba104c209140a123419e83f1146a16cc51c86930b3e0d4451e89f7019a1acc32f858d0ef61ea43db867b1c263fc450e4209891a0cf42d98a390b7a28442cf86c1092a243c13f81a5016608245cf84df0e8a1dbc907449587e2104451a448d87e228d42d98a390b7a28442468a05092a28f226fc27f16a9125634d859f019a0d342c690250ef62d5451787b102ea27cc3b790d2891b0fc48148a3487e328f41f884e10c3d0fc651e80cd0b6628e42de8a110d7e13fc27a869b0b3e0cf424a8a050ef616343d887a70f521dbc3db911f145e0d444fb916322da134c26f90ad19ae28741dc842707e21234513461f947a03342d98a390d26167c30f86218b162c4230fc1a920da281224ac5b31472167c5e78b550b66163c51c435786ca089c4e7916e864b121c7f38482863f048431a8fe105b2072c18c42d78a860e72156c4950759090e192829681ab06ac0b440cf819e05d406a423388b611646fd42098166459a103c31905ad05f61ea877682f302cc3aa41778d9a0de2099c2a31c9d028e0d68a1f06ae287436489d3229640048018fb520da26ac16d89e113de0cf4142865f02fa2704051826f04e2241450d840f21362864101859109c21ad43f140a3943e0d5c50e81ad229626ac364900105b6400c4f08fb513de41b419e89d3050a05f44e0865f06ba08cc10182070412421c5048243063e441c0bc817702e204c40998a1709f218ec48280a3143616cc1298ef51c75028e27a8285101e1acc2c685a51a823fb43d587b10f4e028c39187290ede45b415682b50e9e187c31085ff0e0518ee05d91d91fa6066c2dd8c608487287c1ab8a1d035a452c4d586c920020b6c80189e11f6a27bc836833d13a60a140be89c10466080c8438a090e6e1eb41218a1b0b4a1dea121c357143a274c3648fb513de06b480189e1050a400416d87350e52))) (q (q (ReplayFast.packedGroup 6 0xe3c1c88f650a5a086c84f869b19321212296ce6304fa0e0444f838f072214b233fce7b071e0e441a38e990beb2244296cf9b090b0eec45243f5915622c42c685170a4a16544168e4c872b09f41c0801f0a2e149428f839503be417c455882d116216542c68e4c872b0cf413e83811cc6227c0128525071e0e441ca821b1f362294458865d07ea1054454859109b60eec35a87cc87eb09f41c088b11cc6227c0d580bb0a2e149445585950b1a0fcc0b1887687e70e3c8f1439584fa14a4014909f0d360e5409d8cb6872b09f41a98381835602ec29480290a2e0094292838b07220e046e99149072a0a4c29688f12296086c308909b213e1a4c066906d0bea0fca1cac3811ba614a428b80250a4a0e2c1c890db197218441ca83510436426c84f85f5019a0fce2428ec307e90e5605d8025229206ac00f85250a3e0df41bb86931916427c478821a87030e0486d81ab0176007c01285250a3e45241ca909f04360d444788c8b06ed0e560d586a10d261a9c34d91f520da0b0c0a78d90870302ec2948029004a149428f8293229223c410d909f0d2647d4836918302c605ba13ece6307020fcc33f87ab0ec6218c4398d4b105609f41ca87b110e6218c2d2877b10f50e5605984d30f1a1dbc83190ab10de139c1ca4d4b8cfe1d8c4398e63035a14a428b8525229621ec308859504ee163478b91ef1d8523c61a88d4a8ec73b3433f8e630a52145c012801709ce13ac30a8593015a23c446488c50b1a02943b148f18b260e2c1c78dc111e218042c891c69b83163c1c5839115dd36362c58aee96fb1bcc3c5850291470b140ef47fd835a452a3fbc4b3095222ec6fd88b48fb713d440647ab8d9a145c292908c8ec70e2c6e0838f1b8e0e443d588c1077622ca33fc67f0fe61b3c28b80250a4a40a47da81630b36086c5c447618b1a458a33fc67f0ffa1fda33fc67f035a1494364914b0a5a1d847da8dec8ec31b2428b80250a4a3ed483685950436058c5c4467f835a19fc80187f68cff0e341c8849f094e1fba2fac5170a4a0e2c1c785f48bf314a428b838b0722184423e45f582ba165407c45a9835a45021fac38b071e0e445be8f051e223c2c25d88c087e7145c0128525002e02b42cd8d8c87df1b348384395877621aa1c0c3811152103c76843818fda398c44f85290a2e0e2c1c6838f0722069c6e284d30ec222947cd8891070222c435a865f0a061e1c3db83f307de0e5445684e91142183c2fc867907aa3dc21caced11b8a134c3f681a711621ad428187870f6e0e441c78761114a3e6c1ca889087e7371426987ed1cc6227c0d388b10d6a140c3c387b70f0a0e441c78761114a3e6c4488ed109ea45b41f388ad072b1b141ca865f0cfe0d1443043e7871a0e4430e861b1102127c45143819cc6227c3f680b3034e371426987630ec2229476887db071e0e442748c991162228432d868f0d6a140c3c287870ece1edc1f983f50a9a16a41c083958b0a41c21c0c5c107020e3c1c883e70cf20e5422885f90bea1c143cd85611f111d866e284d30fda069c731889f01660eec3b085851f721d8e3af87630ece1e2c86a83f48ec3398c44f83bb1b8a134c3f681a71da23c7c28187870ec23eec4584f1f8d5e41c26e2c7ed004a005c0568e63113e0e3c6e988a509aa0eec0528dc49da322ac3f682771d9a398c44f88ab0b4a1fb47688f1f0f62172c2c588b09e3f02cc3b790ab0776229477ac4e71ba53b4635988b09d9b398c20b4ec99bf6228a731c5bd1cc53b06448865d1f362292731c38d071e03142004e1d8316060c0b44dfb8c524b326e9c13d21ed36361c5838f01f1361e1348b26848b298486682449aa312cc2548d51118e18a445f4d5189524b3445f4d4d818a3f426a5cfa720d93526184862b05aa060c8014d478a2214748454b07960e24926a2d1d31b0d34fe18182ff140d2c965928de50542374a592c29f0556398a1a0cb25166a2d8c1a08f3a9a4714fc5174cb98362400a63bc3f91979318e09e832d205d2f3e365909296f31b1c32b4733892a0c3a0f2c1e50e652db6261866c8eef1ddc6b74aa389c213745514b199d923a2a532c2f305c22992586c4af124915ce2b985750d592c1e1398a86949f023c95b49f3957e2ae425989b684f727cc13e827b1201290694888f6945f36f429785791fa528b64b6826d125128262568a08921b24344d94a279776286e50384a91759285e3c482710fc528562b98579213d28464d88ab709622a72504c9ab09662a8249ecff50e7224f23c1c5130f0527ee34283750d5927de07d8fde927b3f5c12947d78fae24f417382e1166924364868279140527ce47b89a704fe26ca4f7c5e3087927a65868e890a663a1a4e0c6c9220124f64ec82dd140520867fa8fd6901f2fd460284a914751f8e5bc8b068faf2c644f382f316d91eae2228dc88f4b155431483ac8f33126c18a47938982120a3bcc0d925a11c3e2bc870e8eef07a46c2475d949e25a23aaccf901591cde05e80b707991cd694e89248e6738740f48e688e2b028c4fd470f98b6085c04a82568e0718a432b47018176095a24dc62909351a2e1138603896627422c3c5790969137e7e78d2680073f3400144c5867a36343eb893c89730cf48da90451c99125631a8a40883f0d141429107228e43c21c4c04d07121b54369841f2309021e2248086801b) (ReplayFast.packedGroup 6 0x9f20b8c4eb118d05560aa88bf02e2233c20788d707160e444688593090905c60aa88bf0a52145c292851f0f9105560aa84eb119d05560aa88d7067a14a428b85250a3e204c0d184e9119616447ba415589a613ac27488d7119e232c0aa886702e21fb215bc6c906f905c61c7834b081a22d41dd8e7282ab233c29485170a4a147c0aa401f8a52145c292851f06da05c415b84ef09d6233c00f8155897e235200fc4ef09d6233c46b85290a2e14941c5851f0722219c405848302aa204c49985290052007c1c5851f071e09f41c0885105721b241bd8887052607841868831038a3ac475983d71b15202e43384e909a617cc3b187ed8702188e364906c89df14a428b88bf0c2a235c29485170a4a0e2c28f8391102612bc467840f11a2164c6c642b786da05c440582b70fda01a4254882306da0adc40285290052188c14982b907020d2c413406991ce23ac437834b04fa0e0442a82b909de06b48a590071112206c3f9883911c6067c0349102901713ac403882709d63bd41c58391081e100c2c9880b1056230446d84858b161214577482b87160e441dd88b31172106c2c58dc907ae3dea405c38b071e0e443f7858b16fe370c1f18f728fdf0e341c783910fdd201e1c6838f0722129477a88c1081e100c46488c50b2622cc2c583bb0fdf3e2c2458f868fdb129c358c4ab103512fe2598812856f0adc35884be8f9b1f3446187dd9aa220423e6c4a1094a206a3e4c4af10251c967b9848b1edd1ac61eb838b071a0e447ae848b1eb1103673188510d621fbc2068d8711a11ac6731885104ce2c9a25fc38d072236d42458db8856f0e341c783911ec2122c7b1417186da0e341c8849f259a12646fd8691030614b43588dfb071a0e4424c8193071e4b3435084011176062c34c84d111ba208c30c81130cf20adc392873d0e561dbc39d878d09a61c9c47388f521ce19741dd885b097e09f40b88411081e0d9435b8fa506e11c9e0d1915111e91ac61c68391093e4b3424c8193071e1a84200818b0d32134429480290d6212cc40b872710191ac61b686b1259a0e341c8849f0932064c1c786a10802062c34c84d111b222dc2948029071e1c9e14983bb1cb11ac61c683910932060c0c58029002e13ac08881648cf30e341c892cd0d2237ec24f8807111a12c425988851fe22222296c2db0a590db6269838d071e0e4419e867906da127c96684991bf61a640c5816109a214a428b838b072218442418885118e204446088c91d860bbc32e86b10cfa1edc393436d8cf20db4408867906da3544461838b071e103c2c98d448f57197435b867c8f3b205c25488d88ec714a428b85250a3e204c46588d70cba2fb21b6c5290a2e149428f836d10261d863b185170a4a0e2c1c8848b0ec11d8e1c5838d071e39fc74683d71af91d867418d8107c6166c74e475f85ba3432311c38d0722396c2458e5686db0db426985290052145c29281611d6e17cc30886230952456427488d911d619745f6838106a2166c14a85911cc11c063158b788c470db4269852900520e3c1c88623052a3e6c46b88cb0cba2fb41a883808c470e2c72a833d22b213a446788cb0346235c6ba83e31ee90db60b0836d0cf2188a33fc4ab118d0db619e84d30a5200a428b838f072217cc0b0861110f619fc14982951f3621ac32e870105b60c2440283810d6e06841b647019bf6219c1c687010916399c3af8dda8e030e441c587011e96380c3afc12b10091c061c783911b020f5c74a467f8a52145c1c5838f072218446fd88670cfe122c78d8da907ae3c9a33fc38b071a0e3c78e8f1907ae369a33cc38b072219e40b087d88cf3110429485170c29188e75b88648beb04ec199452d86f61f7227ac8eb09b6236205ac0b3016a218c731884489df1b2480d44858a52145c30891590c2902d605880b50fce101c43143f58d920de21f9c62b211d0fa67f5839683d709ac42a41c98a9e07220f2c1e503d50f9e26a894c87030e04458439582c2120a1c0c591072a22a427083e711561ad41c083e90f0e1edc33c880b07e61e721f4c3951152138435a8503034e104c3f643e7872a22a41f484d304fa21342d386b509de0e041ad880b034640743c2879507ce22b41f9c4a91d910fa62e08395115209f44268dd3114a135c2c982611e1d0e56207839509d622ac2c9858b114214a428b838b072218545774395979e22ac2c9858b1dea229426d838f1f1a0eec201889e87030e3c1c8865f1d8109f6731827d0702227c28b80250a4a0e3c1c888b1072a426c20a821b0b3622a47cd85910cfe138435a88a5067a49221cac27d070222c41ca8e63113e02ec28b80250a4a0e3c1c888ab0b2a1694359858d07d2072c8ec870121a21a847cd88a510c20fcc1a7867f09a6444419187c905a61eb418580cd0ef50fa613e8381116222ac2c68e63113e145c2928595071e0e4441683e91f3622941dd8f0287d320b445888ab0d66169444883470ef640943d488a50f6e374c2698760872b09f42098e6304fa0e0444f88ab072a220428b8525071e0e4445885950b1a0fd41f48eeb1e060d1c2fa43e984fa0e04731889f0b1a078c35985a506b213d4064802507160e341c78391090a08ac1a388911f36229432e83f309a60eec2e28f871eee0fa46e391c30ebe356c3ca80330c46339a242c27d0702398c44f80250a4a)) (q (ReplayFast.packedGroup 6 0xd1413581c1037e055427885fb1dd913c60e08ecb11310d160e081bf068a1fd438f867e86f70dec84e887086f707040df909d11da1c4c0aa889685a713c439242d1838206f418382d305a21a440c1837a89e3209439588f3205212cc47441318cb604c42788ffa8e570c341fa4727835a2cda392c2df0a32149c0df91ad213a165457446b1838206fc33ec1550cf90d160e081bf0fca0d1433fc1550fd519f633e885f068e21e233ec34f0686227233cc1bd15ed183e91188028bf31adc65545c58166340a296c8af068e223a16fc2df0a3f4afc0de81bf1c12147a20ac5270a32165c2e242df85be105442b858f109609d429385190b2e393228fc5270a32165c0df80151711105629682df1096105420788530bf22c9a20ac415037e43f40e344158a5a0b7c4258015082a214c307851f1e75183e00a841510a617e6270885c8b8b06fc5c445939af20884716452d85be212c1a488428a4b134c5e7451f90860b7c42582f30ffd0b7e421852d108e0b7c42c851f10921c4c42e42df85be20a40de84be85bf14b4423851f1092149416f88428a4b164c0f185251085164e0f1852d108e147c4248843062a0b7a296c7ff038206f424a884f0a5a0c2425588588a5b07040de82d305a21a447f145298d66163433d42df850a070416f8e508a4b20a428f8849038206f41848847050a386c71d81e91cbd147e0e081bf02a90e0687e8b888287050c1c045178b6e096227ac1af09d6059a277c2e90caa18ac18744a386a2334a242c82123b1110e4948921094e249220fc33706661604676441b93b216344ee440d8ba2174c6f5438f80720e3a205c2331bed0e46313855a871f3f2c1cb438d88ba111c7bc438b88b2115c2218f7c870307040df866b06750db66ce8eef07c63c0a13dc27b12190d5e26e87d085d31b14327427d8f0243343dd41eb86a20de20becf491b5d05c6787817d1dfd05561a885f4822749dc71e40b585ee0c0c11340698176102a00fc76f0e760eec5e590a8802f005c034801f016a1f746fd85f8816b01a400f8dfb05d101a600b83910716007c1c6849903064b343488505103637ec47384b1022611f429485170c2100967078e0508923de200fc0170a52145c292851f003e009440988cf22ae17e446a84b1117d00a62218e02804b005c01285f90052204425188228053129433f4025802e374c8ab87cd10362364012886f070223ac36481ad056e0d4444a910111120b8420f4025802e374c1c5839108fa45642f9881b11b221bc475865d09ea2fb200fc01707160e4427f85c508fa17cc01284a902e2374c41388050f3a135c35a801f070206a41a590810f55007e32e85f306ca06b413e82b710020cf41a8867d003e2022012c01707220e2c2e2847d0be614a428b85250a3e204c25988d51ba6235c43388cb09ae1ad432e876304fa0e0442881ad056e0cf41a8867d1126007e3e08205222d005e0148025002e055400f80690952207c05a881f013e134c3ef8989082e398c4004069802e055401287cd0052007c40d88e3095610341ab87f3082e058c27480691cc623ac3ce81eb20490d5e012802911c602d620380b5004a005c0aa87cd0a2e14942c785970fde13a41dd879c8053009400b8155005213bc0b8c4a70cf102d645b87f7101900a600b8155004a1f3400f809f09a60e2c1c68639076e019c0b180db02be10148278eb702b213a48a585f307020fcc0b88029016a206c03488b711d621bc17990a0816b069428189930f2202cc05a8747117a220c16e916e82e31fcc3fc87e70fe21d7c3f440298d861adc4754025881e13ac00b8155003e057c77a8807080620442c9838b072238441b6802511be162c46d4025871e0e4420d83bb06ae117c7054017803e14a428b838b072237ec0af801709d6103c30787d9090a05c200bc38d0722126424f92cd003e058c3508699031614a401480250a4a005c056852d213e48ac10d452da59a1a4400f8163071a0e4424c8183093e37ec34c86a103260e3c0c584d106fa0e040128017015a104c2c9852d0802134c292821922421ac4189876c8d773b6476d83d51dc11ac63e8887f10aa23644a688b68cf312a441142e9895e0ba22e2c4ff0a52145c292851f0f9a1f2445f44ef8d62239a25fc30d03f5007e3b0801e881b16942d388b71cc621521b6c8bd0b1622e21abc38b071a0e3c1c8872482273544461401f82aa007c1b68113071a0e4424c818b071e4b3434c84d106ad0db61b681551bf614a428b838b0722164c206881f104e13ac2c588110c1e2bba206d2cd0d2237ec20681711fe212162c9838d259a1a841c783910932064c200818b0d3213446fd85290a2e230445988c51192183c1dd85c50b1619047c7440d8b2614a428b838b07221104258860f11ea3634477436d803e05541c683910932062c1c792cd0d321344207811306af110427642e9895a208a089c38d259a1a841c783910932064c200818b0d32134433c8359022618646fd84d306ae206c4118817101a1f6c35d83bb104e19748af872b0f2e16ac400827d05d237321abc38d072212640c592cd0d3219e46fd82830a52145c1c583570966230c308886f09060a140b0833711290d5e1c692cd0d420e3c1c88499032610040c5869909a237ec24f88e711ba22ec0d18727077623d43c287910ece1d1c872885b06ae) (ReplayFast.packedGroup 6 0xad661281de824b049462741898b4a061e0d487ee824b049464d4085831232241e98c81010a0ebc6424085856a062464483db0d4e066427d84f9010a0ed46068c17030e013c8cb81c31846095c25d848b22362bf411e8c14830f0e1c6498c1d0d2a1a8c27c84fd185e193c29a86410a72308c8be903f189e30640dd85db030e1ed438283bd07822f1a29cc4fb09f2157a042c2b5031232241ed8c93010a14e40278cef232e00c40f681b7009a0e1c27b84fd082e032403686e30daa3f0c6488be7077e08ec3698c3901ce446c65f823d195914e615a81891912324c34a86a30a72313c316864f09f613e464d8c8d0c82157e25d8be88a7306246448085006203fc649804d070e134c34a84f709f61a8c27c81290c9e1fcc3c48bfb090219042af903f0f3a333c37181bb01ca1b5436983bf19210ad60c48c8907a60f6464980850a72338c80983af185633c462f8cc303e61aac68a82b50a6a19046838c8322fa1e8462786e90f391aae61584fb09f23f148cb8c4f1a0e3284094848b1441062627c84fd19b606241e443b18a82165a042c3b1010a1aaa3f3c04b009a1bea355c4fd09f20f2464443b19f5e104c1e985c1102e206c64983b118ea07cc60843b18d4e1a8c1d886fb0386156c1d78c808763147435586a70d3a1a54351839f0ab61f9c6088c93183a1b6c2b187a10dd21e6c36a804d19263ffc3ce8c4f0762323240bc3d3102e206e1da8c80902f005440b86fb0386021427b84fb15ee07f440d8cef08b61f8c3b18aa31539206e27b84fb0d460ba43f14817810a0e7c409c3b7102315042cd4709957217ec55b4527882611560078c52810b149c2bb8c8907b6021461a42b589ee13ec27c82b4810b149c2bc852309ee13ec27c8811082631741d7843f08aa021465d82b5197d115627b84fb09f232a415a8cac810b148c27c84fb0a4e20442098c5d087e0ed45b283af008606642bc908909ee021467586fb097608f457e89c509522c0a042c52309f213ec2938c5d087e13dc0428c23056b12ec2458454810b13e427d8c5d087e17046468c9303e60134056808509f213ec62e843f070e134c15a8cef0db631143cd86d51ffd1b6e29a8c9a856b06e464980ff0062039c24086db009e1c2415a481187a63202293c6950a26149c406c5230ebd14e629c8c4907b633f229cc3e507b2310a0c4c51b09f213f48bc900d0796203400c90d72032062440883e51882312c62385390016324a408c4d31892022407f8480831320342698189032211ec0b3480d901a338c1f28c3c901b0f7c1f08c489017424c4bd480989c21f42403c4d5203920160088fdc900700ec59f480189c23cea3ffca1114122a8425789b484f3099c13c8a4a8c5b11cc834411b8c5a046c24c47f987ca3bda122c0a504891fde19e90b4870313845934015837e00541c047f5885e043423f47f38272288c466406180c2309a3f8c6b30bf60bd433d90dd1a251fbe13a8b548fdb138480e47eb8e4a059a04ec09d0b0608623f4c5a504ea163c5aa47e78386013c82347e59416441a151ce7d0546394a3efc33b0336092483d47dd8d6e16441a692588c5b125c688862d05251f6e09e84e901aa11cc66b401f89b6169400f47cf88de410a3e6c4e50a0a060c85247c989c218822b4c04501e211cc08845678bc611c482045078ad2141c2b3479d8062304a2a8c5511865005e00b8a2e8f2f005c6914781802e351a3b6c01721f1137e00b84de8ec7005c7e74761802e3d7a331c0170cc50f1e00b83c68ebf005c845473b802e300a396c0171b6d1cae00b900a8e4b005c5ab471f802e368a38bc01721911ac600b899a80f7005c03d45b9802e16e200ec017003916d600b85b48be3005c2f8468d802e456a33fc0171fed19f600b8dbc8cc3005c5ae460f802e277a2fac0171f7d167600b859c8057005c015452f802e14ba2efd27123c915565a682268a5b32c46c4452b8bd6130c21f44f18496071a099c1331c7504d629585190a4e148409a438d862e0bb4089437b8c523332135c6b304d50d6e22c838c841301ac104434589f6177a128c66104a10cd68d58130855b1554156424381ee090a199c1a920990c6e0d28ae085df1b0c5c842d381221a12168c01704760b7c8304299834e264a135c26b204109462be825084b713cc93641b385ce45a20bdd087036505560d286ed0de61c443a187bb0d0e099c1b8413182aa05ec09882df037e223c12e90fd15d105560df815504b60b7a0aac155026207040df834d0bea14b20aac131038206fc4578299067e055214cc2df037e05ec44e825b840a38b20bdc1c1037e17d20aac5f51139050e3658ff08263055428c85270262276c2ca814282ab055428c85270262276c2ca82df037e20ec12d8ae882ab1464293813113b616548a690290286207447684b311c1050e16f81bf04c22ba2098c2df0382146429381bf0e4a0b441698131213a222c0aa887d0b2a16341a382051d8d04c60988143026214ac0e0851905320fd43084143a05621b41bc86c90c1d04c6169872505be0d6c186837b0b4e1acc1a287e5044e200c058861d033e1ac4098885f0cbe050c0bd868d0f9e1c5c396902706360bba0a1c2df0b4e02c40cf826b06b632d47fd413185be0d6c0e081bf02860cd4199813110d10d160e081bf0cfa1c94169830d0a3214ac308837b05be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2448e081c48427084c4e741c59b1e12e4048821519da146c1168c95103a04c40fc8d39038a14040938de30082051420f8561042613f20e2c4b9045a32541b38183030a07146f182a5257120962f6882507ea25aa412c4b901b60802411c91302ee24ea40ece65043e08b41158e2b1cd6446c6bb481781de00aa33bc6710cee3bb2401c1ab0276059a3f3c2a91c9d084e144821300551f7e6c1912b1c911ed6079812284c724e413189688f0b088c719477d8b3a1262027c763009d1d7e4c189851316259426b8f3a8eb313dc14944cf8cc6133a37dcdcb0b9e33a236bc6d70a0d1bae08c80fc8db71b1483846d98356113a151c2a31bad17be25384b31441158602f805b01fd03ee07d85ef18f509c629b8549230209c42b046ad865e03fa355d153023210fa084c469021240cc87946a78b3a043c65946a386ba0b14161863b013203fa34ec62b250d111e06e84468007000c3ef40618006018234ac003167d19fe00188028aa3000c2a8440d80061032330c0031d89194e0018a4e8ae7000c2b9463b800627ea2f4c00321fd04de0018136852f000c14b45e7800618ea2afc00320b9151e00188e4811f000c047453b8006179a29cc0031bd513f60018f0c89f7000c78a44f980062faa27bc0030bd1114e001911c889f000c8914447800619fa07ac00301e910de0018660884b000c5a7441980062d821f4c003202d07be0018d90838b000c7f4419b8006411a0ccc00316dd06460018ff281db000c076413580061ab207fc0030335022616d81ef03ea34aa042c0030bce479a037ca01094227f202cc05900de2a742548a9880df12bc5bb4059935626b425089b0809f1c7c32940498af2085c04e85ce800703fc0278425072602146478c93009201646528c5907d2313c839874d0dae000a02cc049084a03fc027848b07260214647869509ee13ec351815f00b2193c037404981fe013c2458085191e0124627808918b2311a024c42501fe013c24580591926012464d8641083101660428c8f194a3232001c425072610dc01c8537183a016402490130b821584255800281ff32141d98058809f114c223813509ee109427d83930d2a1a8c6498191234a113c8bc8bd1009e193c2418bef01fe19040448c4a809f324c2128085191e013c23c86e5189e1b543a590728323324c2128085191e13dc27d8191194a013c67b86e50daa1d2c222907317a211e4627419199261a5427b84fb0d46193c67f864117dd04d62298447191213ec27b8191026a016434a84f909fa336c1e485130a460664040875f082d066627e84f9084a13ec27b81910792146c1e58019234a336c8758c930d4e06643f18fd303ba31b40f48cc307c630da0c8c6950d46195c2298447009213ec0c88b2f061a0c2452d8b150a720124353819909f6095c56381c518d914e634a86a30386013c3274191809213ec4ea81a309f22d2c16d8059010a1a9c34e819903220d943618f3b0a060cf43c287670efa439485d8ac71642095c19b81f719f5114e02484fb09fa2cea227c4250726021464783e9088a10dc6528538888f012427d84f907762d2a212c4470849002e29a800a888f0ed402c4425884a1a54351864f084a33940249189192510964158c8088331ed444d41398dae311202ccc11027201621f4c085191e10dc1f48ce518d2111462c8d0a87d310dc0428c8f08ba111c62b8c5919bd04e60428c8f0d2a1a8c3278ca5191a20740948449010a323c6528c930092274c23a8c81191a207429b8b0e824b1bac3ce4059809213dc27d85548093016409c812507d210640248c9b18221bec62780310252324c60e86db03da190481e441987d2049409c80591936321460886fb189e40642a38c930db607b43208425089d049620c8059024a02146478c9b0f6a3234245844708a61d6436c842301ce058462744538272304420c8c8d1ffe324a1f4c825024904e60928085191e0584627805901fe10641da86950d46193c27b84fb00df120c3f94059810a323c65283e9105601bc649804f183a32346408453007214dc1cb874b0ea61d3436a86eb0dae206c642844f00b2144409c444f8abe30443f3879c80df01bc63c43e9904e049209cc44f0c721aaa092c1250272013c20c8c8d1926021464783e908ea320429b881d007211241cb874b0daa206c41643e9824a04e40378c790bca207420c804f18d620ac6468449076632346428c971902206c29d803907d104e66088c93024a013c0f6806f102e31e440e85e501fe31ac09c8533192d04e664987e7183a13dc27d8c4f0f3a04e421248179926049402781ed0fce0214647844108f211d4627879d0dd61d4c3de8c80824b326c63f8085191e0aac0924419810a323c20c8ca518b2205a037c06f053e20760428c8f024b313c044815f186901be41180e501fe0a0c0428c8f19260494652804f191a112440e882d1822157c018804b025201ba416c3b3190920ae0428c2d191d20a64858907094e243a411c823104f313c412c08502c2323a411cc55010a323c044815f1875208616e88fc903f04ac75c481d8916206c614917e8cb30b845b5406f80de196408146ab8d56159240dc48b0dc9205e27c84fb024a33a464647b58bb2176c646903f18f11aae0f48c748abf07b460845398112311a105c0b30b4a163410544bb84be2b8a1e0c26916a9) (ReplayFast.packedGroup 6 0xd9e138800100a2421c045841720523f9480691e123de117c4be42719bc608b46eb422b80120e3a109c00100a208ac109822d043e000401d80db0b32208a109c00100a2084c115c5b319f2470a109c00101b600ec2cc8592805f421c20b400599f24702000d1b506ce00bc1158d850002345c0f9822b0af200146bd8541075e165c6be85c10a92001c2b185350425001e026879b0f421b543748fff0f3a36043168d60800b07cc11585790b3217040fc81d11b1100068da83670af200bc1158d85076a35ec1d98d7d000214dc1f684050b2e14fc6c4845d0c8209c43cd87a10daa1d440038396800300bc1158d85076635f42a483b51af614dc1c191b506ce15e47eb81f91afe362422e864104e21e6c3d086d50ea20e5c83983d3000a00040038d611b060e9c1de848909161c146c085d70f9d187e495834d123500be1b38d79236a15e473c86e51a6207cc065802f0c3e39bc2a085970b8207e473e8535249e0ebc738461f9a62032c73c81f30c3e1c1c738461f872600bc026806d0dc62c8c36a861f1fad1c1e1c9919916451b9637283b51cdd1b968da83671af20e4c5918fd7080a166236bc08704ee2c022e1c447028a1582182c291052603cc227429f824603fa11ec413038907465c086410dae1d320e2c043015901d602191ce80e3201488c405180a246d4038823d060a087c1168e37192a34e475292d519da024410a851b00ea40a47fe838901ae0374203882b0192087c1168e37236a33b42c085130a36027474c81f30122085403887071c4a07141308b01148a29445258e8907761384021839d149213a475041c583e608b48da8a93010e0eec7448aaf00861f6c1ce407580a246d4182821f045a38dc676851b0122085464a823d00e201d40fe81c50826035c06e86e503a20af42e184471cc209d41308de3053e2b0a2e1c0d7045a325410f8e3703a20af491984471cc20a7c6f14305847a01448da807118fa39e46988e7b0b8607cc1118e2d25aa33b404882150a360c147fe838901ba46fc415c1fd060e1b9609d84fc871333b4291851b0122085449d81fd060e078400d8c7b11e10c1602891b51cf6088c7168ced0a2602747398e79047a34c4038807503fa0714064841301ae037420383891ce20f541ec8bd31cde39dc018907d1bad0716676851b0122085496a896b0baa07148e7423d80a246d4038803b047a036c182830d019a3ff42ef86e5043e08b471b8ea519da190428985230c223aa2411d1cf1c6d1b9602891b50b2739ec11191cf1c5908f602891b5007601c42b880db122617048e7823d043e08b471b423d9cf208f4716457192d6020448e43a583ee42e21c4c1c300d601c409880630ab20eb48d08fdf058603d492b808f005604a40208dd680a305dc02843678b26087c1158d70811739bc10f8e2e80a3207402840878096152c0f980330a6e0d9a028c0870456087c0388131122625ac207805103fa022c88d8e3507124b4c4158e2e8713070c035896b0ba210142e989130ab2468482b830b058a3f7c3c785730a761904297853f1c71022e4898071010e087c115805103fa25ac2e885d30b82078c0988d851ae2345c04e91190af235fc0108099042e10640458d7d071220446bd43898a9201340198537188a1e6c3d086d50dd21d441d283a700da1ef4244827304be0eec2208ae520823e6a045c9130ab24684297830b0a7e3f243c7405192d6103c2e0891303c60ed40fb83b30a02022c88d8e351c2e38bc0288e30811725ac2e0891303c636146b78d7b1afa014629b8051188a1e6c36a8fc30dca2f9c254825d2071021e40e8087223638b40dc8e7900e2244c4b581e30b8210142078c5d181639cc1c38571011608f469881fd104639c41c48e6f1057010c0568019184a07841858d1110561e3c280825f12b920ae489830b1a22332c28043898a9201340198537188a1e6c3d086d50e0a1d441d385d707121ef42448e7508824102411c96b0ba210142e9891318fa01c4031855923420eb41858fdf0f1e14ec32090351cf908f60f183b503ee0ecc7378e1f1ce214dc11e9230810f35e41108e2d2232004404e8e73104634c41ed8b231cee0ebc2a0839d20fa11ac7388dd7010e39d2411c3b51645207684e85988e0f1c8422743678e0e158c12f91f6860b427449d41c5801e331c7d341778826166203ac075122504fe01d91ce80f70aa473e4071827e0c14038813f103a39e410081fb00f201ec324817706f21b242ef407b92d601c463e813f103a209c324878e80e301ec182807080f701ec038c21f00e231bc41181c506ce08040fd8057104f1b146af83f3104b066c0f04367903a0d9c0e281772322087c03886491c691cbe04780ac838b363c4b54071838a104c038430581020802038c59900e107160388579038a0c140988595999a195429f871e860b07140bb80710af2446c115881d06ce46446c28643042736240fcc53f0b3507160388579223608ac40e896b06f21b242ca85df0a7e36143218d8880e301c409fc82300f73ecc03ac413123901c625c8091042a33b428d92d5103a08b489f8367104a07140648fb300ea07e469c807b001e01040f08de305660a9409383050e5e1ba4038407b897201ec05c805f01ba113a03dc1310056078409f8289083d01d6048821519da04c401d807500f6084c20f41c58972)) (q (ReplayFast.packedGroup 6 0x436c036859903c608ec16f8363005e44dc7ec81c7049209d47f883a707361c94108822f02ce05cc23a8faa84230e6c1cc81c704760b7c1b1800108a60a7c01582110a5e0ebc5c343a79fb200044f480df001208bc219829e805f001418680cd19f207f40e790db00da071400081630a1e033467c83b7005e0d440a5837306c6092431d84b501fe148c7ea429f828e17a213ac613083a3eaa09cc04d0f7a30c43a682770271001600281fb039613d42cc8dbf00da0ec2002c06d000a2fdc1d3829f03ee3fd427a8599000201fc13a8161045e04048f7897c84eb08ec16f915704ea12bc4be86b104ae1db40c291088d6308ec16f85bb0b6e1a9e3b191da89eb01b414f800509ea00ec88587548c3f31740568123011d15fe2bf813489eb01b414f803b03ee4912002c06d0b323e94002913709ea19246df44f5819a0a7c0fb82570002481c002806d1f4a08ec16f83a7096212cc4be82750e5a13d2002c0cd053e01b4002429f80da16640fe81cb039a0a7c7ec81c7049249741d381c704760b7c1b18001025208bc0a3816102a6455c07f85e904ea12bc4be86e10d4d10ce30f83b6853f000403681fd0396073492e816308660a7c8ab8075005d0a7e000816302960d8c8ab83b718ba105c06283a9053d10ce0ab800084eb10cc13a86e480db02040fe81cd0396073c1008363000201b48a6816f019a33e484f863b036202ec11d82df06c60d4439584b50a4618da278c22713a6092e2598b4480db07f42cc806d09e2092c34d81cd0176000406e8353232602ac05486b082e719040948172845f35841178de280db02ec8d988230002427c169820105b607f40e681cb03c60d8c189882b082208ec16f8cf9008600ac000909f05a602ec1b180dd088e052c07a816301fe335c07983af00d920ae325864d026901b6000804302c618e40648481073a14c44158cc5043a49ec0268c830f361e8436a86e9230a01b4018848b1bb920ae000833d10562cd45b1880116b520ae000833d04ea2cc459989d11672068c48c482383fa073467c80bb04760b7c1b183b701ba101c3959056883327a47528e911a72106474447db88d2119c7bf47cf8e1e094a3aec5790a5d1d4e1b182490b26316c07f87498042048a383ce3504423612372c27712d11b5e06687548d53143c20b4209841240d22c3c20d0b0d1a5e4a384a71291107634b841d12fe09dc5f0441d8d5209dc20e8b468d5325cc4a246979c261a5c4ce82771811161e11d82df06c6086c2ce85868d2f17f47098b6304ee253a30fc3a9082d175e2298153028e0a7a2e1c32b0269165e06284168b270ca404c8c5a8b0f0ca407f4485890a19243228f6a8acf1a5c35485d48a13442c2f644859e8e19047a144438ae6166a156c2ad076d021e36b8261010d107e048841f0429106643a87bc877b155c45143b18fae0e9c13a827712a20b844a143a7874e09d493343a7920209dc501438f838601ac27b82cb06cf15cc297431f9e7a3cfc1e98f4084e346841db423d83be1c94109c5f501fd079e00d873a811706340c2816880a30c7c92d81de8003000402881e70b6633e4045905f038a01440458213047608f46988e6f1c3e1b5c73c423d83ce0144045905f1fb60614803821315ee07f430f82732375022e0f3800100a2022c092c5b319f208f2045c08b024908b6688822b845609cc1378a871516129c541422b945a110c136875c843f05640a680fe824b000402881e70b6633e420980ad008209c41098125045a087a092cd311cf207cc092421f93d23a241de8d38833b373c71c81091c51022e000805103ce16cc67c8213045602b4020808b1a6239bc73c83671bad022e109821f076e0004115805103ce16cc67c80ad0082084c0ce8249011634a471a8dcf06cf14dc1c7419d800201440f385b319f208ac0568041080a415c60585d3081e42740078c5d06c642242bc858703f204ec7b4841906ce121c0ce827306fd0d9e09d815901fe0ab42488fef0e91067609d81690b9e121c0ce843d0fb23f7c405897912c626044ac84e10fb908ae20981e6841f25141378a5883cf00040288131045648040f38043015a02ec8ec929704ae083c350869301b203342dd864f0ec60e720f3c00100a208ac90082130b320d9c056804104e20e9c6988e1f03ce04921d3c05104561664109823b045a3a2469c8e250dae3a921b3c59900a208ac109823b019212141b3822d074e39ba1b3ce891a7238945808ea48457084c000805106c608ac06480bb0b260ec42848d311cf6088c7168367075e09c473c8e7100622f4a284c00100a202ec064821306c6087c1168e371a7206ac1b383af04e23a94748803103e6339c09484890916142474e8ea901ea159a1d8ca150761164e11585990b2639ec73782231c5a101c7eb83a68b271664028822b0176084c0008363043e08b471b8d3906ce09c41168e8913d20ef6752838f83e600221b3c0dd0b8508ae00080510456010c03a80ad210e33e420b869301b23fc41ce422b80020144115804102be02b48e78cf9210e1a4c8ff422b8b3227a41098271045609bc092822d1a720024744412593d234c4737800988be04a45c6838f0ea60024092422b8b3209c44f4800104260d9c8e7802d077a08b469c8e891d4a07cc22f8129045630c21decd311cf639bc73c8bd31ce246641d3c3d51ce5) (ReplayFast.packedGroup 6 0x8ec16f81ab06c602ec000814b01fe17d40f2830f03ea1d6c32cce6b0c2f163c8df452d862e0bb46df41b380020cf42968a551342294c113905f038606ca0f2c001000a07942cc8c250b66164c1b181ad06a2307c62d870f0e42185a317c9a12446297230bc0bf01fd119647b827713650b3e82a83151cd9079600085930af200141a9832b0b32166c61285b30a7e0b3c232826d04de25bc4a1890105ee079418c896d0bf639b20f2c6c509f60c3c0f2819903e9119600280010b260d4c1958599184a0b3c2bc84648a5b2954139891488cb16642078005160e1194362828088cb001458385b306c604d4232863509f61f8a232c00504760b7c187859505010b3e2d98363017606ac82f80ff0ac2077c16785d302690a060e7925e83a3000419e80af160e073c48d862f14e5073e139929d145905ee1738a7081f7066c0ef40af951a09cc4954009924a09dc55a4005800a00242d980af081e42247fe80011c12070c36681852296307c1048465250a07dc1b281cb039e17040f183630476074414083510cc203ec2a08811075e110c2918637091214b207dce0900b602fc0c9818d04760b7c023802b01fa0edc14680fb02f50a060e88005001242242328185031a059a08dc7bf0235074600280090b6602bc8448ffd1c12070c36681852296307c1048465250a07dc1b285c103c608ec16f872d20d21c1c32085070f461c6c14080a51a2e07446bd452d8e0e119c29a8c450f361e8c36a871b230a0a040528d1688d349d471744679afa08847184465800200142d980af1ffa002470481c30d9a42240c2914b183e08240fb840f039602fc84d85c103c6058c0ae81c518ba0d4414784870446028c125927b163233140e881291bc910d621a81091a763a9c09c8e92886b34b472b81391cbd088e11184351d0a119c745443588ca11a475142239bca377c6ec419d844606747174419838e027c20c42998532119c2328e8a85331e143ed8f94815f02bc1a98000851b08ec16f8047076e120c769817a81f710d427640af800a002484480bf015e33540578005001238240e585b30bda496a057c001000a002470481cb039e03ec8c18067211202fc0c2818d015e426c2d9823b05be0cf4207807f0e760a340568113139e1b141bd84f70caa0cec7d18c6b02ce13a4269852d04e60a64297cb330cb22802296c4310a5a0bcc41044f78d3249ac15640fb8b0a00140048e090396073c84480bf032606140c6909b210e16cc11d82df06c6000419e840f04020b6c29782ad067603ec18986c5093613dc3ac8cbd0c2e317464c816709a619741398a270dca2ebc5ca80a524391b960d38f75174a12a44ff452f840200140048e090396073c29f8541076e05ec7b48312855b15d40f3c6650a5d01b600781e6801300142d9806d1ffa000400483510e1d0026002806d0d9a0ab4288800921b6460c370c1ad183d161e4b789671eea25a2296c94311f60b9c4a0406d80120014040807f00da0ed420291cf08573f5c6a2406d801201fc03c80050b660d8c00085790b26161c1a98323065614b40fd81cf039601b42cd837f0a2a14fc2e981350caa120c31b8493085501b629681fb039615e40048005081e02042cd853f0caa273c036452d801200142d9807f00020d4c106873b0646161c2c9840f0102019c11d82df067a0b6c0fb8fdb015e06140c9874d01fa0ab429f91c302ce134c3708ed3085e19741398299166602942964299814a0a6435a8a1a8cbb10c41998f3b132e1f744c6443192de259c4b4865d08611b862698001067a13b421a86e504e601be03786e08dcb1ac479d890b12f612944c246b18d62258a2c3c579001201fc03c836300021b940fd81cb04920d4c0a985870bad1b96004807f010200142d9823b05be000416d81f71fb61c3c3b681930e5a0c8c078816122ba1b943a6c6910d8a24d2372c001081e0cf41d984990dae1b84139880b10022602370cb9b173a12a438a46d780020cf436b827300df01bc25784a5174d1b5e3af84a50942242a358c969095e2402317c1a721690ab66609070801308040fe81cd0396070c00285b30b82078c1b18001081e18bc7fe86cd061a0dcc2c984050412104c15682d306561a14660837f0cc21d4c00880210a6240b400484e924510026088816709861f6405186690496331493d8b19019607440048d6c8497092c1134669930225144bf89530e26256a31dccc524f6493c10e42ad8b260d8c12480ff0d9a16cc09a837f055918be0fe81cb0402001431783128c670edc20290568c5f16cc2f68579080a07e47b4905710250dfe2a08cc080db000419e837f04e601b4317890b09622652317c4dd1e7510c6218855183462402218c969216625ba215c23b05be0d8c106832b005604d407e842b086218da27ad09f0d2647d2219c6690a5d10761b1855120210ec67e88416874f1e941db429f925a3832108cd671ad60f546b4417381ea058c240406d920a25fc259897a805f18cc317852e800b00143fe802f0b3205cc6df800521b601b482a4173805e080403f800500da1ff436b413f999620a2017c59900da001486d800106ea0c34066802f03ee0d8c1298257017e18ec09f8193240e08ec16f807f05a20d44330821b04ea146c291872d0c6e3b4c07e413f819a04fc129402f83fa073c002830d019a43ec000837306ea))) (q (q (ReplayFast.packedGroup 6 0x2474002840708220d840fe820116e60b1418583530da2170a002c003123a07f4001896b000a30848e491b303560026956851b09f90016001891d03fa000c676851b0002052c8c7896b03c2017c27c4003800a00241d9800300a216cc2078e09213642240368185032601f403b8c1f077a1274612904920061f8c137813e80fb000c0289089017e33540044077800a01442d9840f0006426c0d98e0904760b7c000807700fa075c1a980af0632044c4ba827304de497a057c6c509ee13ea03ec0050012000c0288e09184a412203bc00300a2422405f800921364702028c0030012014403b800500fa1de40e3803b0106015c83a407d8006002402885991fa602fc03b91c1038d01de84f91d9036213d406685bb2006460a028c0090006001411d82df06c600043e280bb213e476403b869b01b201f412a4009800600141b18009015e01442d9840f0d9a3ff4704909b2112070c0eb81852006307c16282090ae604d4408865b01be4a140e881f117fa07bc14641f18e0e07cc68b82211a5107be11d82df0e5a2ff20e8c001067a07bc0e8826f129e42dc4a440df80a216cc05786cd06c6000c70480092112061460f82c5026a196c00090031ffa070c10482bd2136103c002833d02ba037c0f78cc524f607cc4db89b1222a23da0f7c8fb04de268206fc0af00a216cc7fe80010006426c0b19089031a02fc8438cbd00120d8c3668e09030a307c16285730b3604d41a8902d0996057432d88112006070c10482bd081e001406f8cc524f607cc24381e584462dd206fc001067a089c06f842703a209bc34b41d194ba49fc8598a6281bf088c1074051815e00244e080cd000602bc84f8599210e000402881c6815f0024001800500020cf406f85b3081e426c0d981d10c561b1427d865b015e0d4c8598fef0352069c21841d1800a037c2078003213606cc0e880af09c216440e3850d000100be017813483a3001406f80032112064c0c2818d00123824000831906a6073c8c982cb0ba607ba0e7c699064e0b520d9cb0704da09bc4b440df8012000c002823b05be00043e2909f0d36036403ec67d06a60a2c8c940098006001400481c700fa000c00280df038d06661b182531fa6016c07d40df97e61de475e403f80b6077a004c0050006002401f85b31ffa01f6704908900b60ad201fc001000a000c004803f210e01460b186a8807f0d8c0d8816f0296179a004c003000a00243e28e092112016c0ef85110a3600fc362908c807f001400487c500063824844805b03be02bc17683170a3a144420781f5160e06cc30881cf1cda17ec5454009800600141b180010176476412a805f09f2052c8d94003800a002402881e5007e27040668ffd00da000c0668ffd00022664041801100760d4469e821b21961e0c2fd8faa800703341d98001017606c403e8257045a08f48fa868f00060fc450b400383ae08ec16f83630646083419485f5000500fe0008005001201440d6835103a207940f8822b0d9241c4103806d0332020c7f8803f007a1dfc06f845f045d081e2db880504350666000800500a200240d6835103a207940f8822b0d9241c4036808300221a140cc406d803201b20f8c001000a014400481e5035a0d440e89137076608ec16f8363017601dc03e84110e4a03fc0f886c919c2081c8a4825700421a8406c91db024619f42f18496840f412407d83bd0a22147481786850c9e008430a83c7024507c6000833d062a36fc0f8864914fa26d455f8ab70cbe04b485941d184760b7c1b18091029612d433f83e90a3615f405d820704ad06660cc82ce801301440f28009138203347fe805100122704002805103a205bc4cc80cd0012079400091371fb207cc2328d3d04ea0bec6df8375074e3fc420b43a79fea031411e400983ca014400281d102de08ac364907104760b7c00091371fb207cc23283511b2e04a411781610a1e0e9c00483af095e1dfc39683b0874f0edc7db82cf9fea105a115c0cd1ffa415418a8dbe83a3014400082d303a208ac364900306121da427d422b8456000402881e5019a3ff416781630a1e165a167c005045601440f280cd1ffa26640e8800104ae08b411e81f508ca12cc004423d86e61a8a116c1b50d4641ba115c36304760b7c0028091017601440d881d11972033412b90ed03ae081e055823c83a30004169805103ca00141b181d11fea081c11580c3049a3ff403a822d0d920a061d38134845b432c4cc800106a234f425a85fb0f060b3a115c1d101224524028420783a2024402880bb229107460008051000a0d8c124815706a2052c25a80ff0a363182028c00503ca10ac83886c50456014429683b30d9608b4209842a80a3197421581e520e21b1434885b3000a014412b8193040d01460f2842b080a16cc32e90ed050208ac83886cb0d8a001400091371fb207cc0e8832300a20ebc1164051876e075c02890568cbb08ac21581e520e21b14002852c815f02bc136826f12dd0a0611580bb236508ae000842b03ca41c40a580910d961b1434885b3000a470c140841302ae08ac12b8af703a2064c90c422b8856079483886cb0d8a00141b1824901fe04841154281800a10ac0f290710d8a0c5c365841303ea0a04583442b800a079432e87c5017646cc1da84070855197604891c30cb91b96187910a8cbb024400287c50156) (ReplayFast.packedGroup 6 0x1e038808700060334003893b1ffa244a003c0cd00e201dc7fe840f000d01de0028071010e000c2b882070bbe01dc0fa82fb1b7e00046b2809106a2085203bc005000615c404385df041e000418380af03ea1c4c1a881c680e3021c001859901961b1406f8913203e032c00285990006021c06f891306ba309485c83b50c7217040008373036e01c4383846900ee14dc28387a10ea207bc2208397005a029c01c8695028e35820f7c40f00b23da40cec53f081a185206fc59901961b1420785d1000a0ed46128087002a000c000807f00f20fcc0f084bf03f60d4c28080df05b61c941af84f7026a20ac31481ef232612bc3ac87bf01de120c0ce41ef80020d4c1af91190af24ab401085d7024603fc0ad8049090e1b5c0ce41e982ae187a0cec19d04e6097449b419d89761ac2065c599081e174c065901f000d032e2cc85d3019a103c0438001000e0d741b9807d033a000c95980050002033418a81b7019615e411741b7829619fa0cec0cd0b32174c207800706ba01f40018c25000a0e941da85c1010e078c183819d036e1c1c065928508d2141c22e85350f421d441cb80a71ade33d46b841b7800215e490b419d80020cf40b1815d090e0d44111866904be067457c8ad915f61c4c5684007810e000c00341398a7e1e7a043c177000a000c0438b89013a0ed46a2408781b6001203ec539206901de383877703d2088470b4007845a037a002c087000601dc00286c5000e00543c085d50d3616b409c807d03ba2bdc0f284bd081e06da0f2c5ad0d4d01f60fe820100fa078209cc00f003208642144087800601dc0028007019a3ff43c7840f0456037a003c0870a7e000c03b8007122604e400286cd06ba166c2e885751056407a0dcc91705c223da0dbc1b704be292c257899e836f2c3447b408783ca00140018077000e244c09c81ef184a076c31c85c115ee021c38385070f361e843a8929f250a14d451f85f70c0207c440883af0ad6119c1c285490e0a06dc0dc8e1683e311a487987bd014e345a043c007000601dc489813903de30940ed8af7000a3da420784050ba218e4366835d0b8200040b18c5d18160d440ae8297147e49ec66285070f421d4404385230aea42b421f848100b1021e2cd88110a2a2c6424380871bd21ef20f2c0050272000c03b8007122610142e886cd06ba000488c857906fe08ec00c8280836700643a44139800a000c03b800712260d7409c840d206904e6002800300ee001c48986cd203e00140018077000e244c06692b30d9a0d74000837302720dfc40880cb0aea15dc2b9816316ca0714856815d090202340478493010904e60038005000601dc48986cd25660d7451f81b303ca07c4660859b0ae60b141608af7043a001c0018077147e00040ae8139105e2c620f8c1e5000601dc0038913036628fc0008373019a001436692b306ba14c4289822f027207c410ed2850bf64a7a09cc007000601dc51f800512260334366835d0002058c0ae8c5d06a2151c58c927b198a08740f98223027108be2c992ad047603fc163813483cb000c03b8007122606cc0008373000a3094207840506ba2b4c57b81e50b2601841d68579210a12520f2c00325660004065816302ba121c0f28223135506ce003831481971c1c3209284800f0804002822f0ba23094366835d03c61704001800106e60c1c186823d026a09841bf8811075e07f4291878309fa078431b8243031606cc24c8707250a18b432085351f3a089c283863b043a3314065800684c308bc1838c25000607f412ad06703c108f661285750b3607f427e832d027a40b211dc32b042d08be10081fd00ee0054001800106a63094117854106fe166c1568523232631ec15e84b6845f000c03b820103fa001420780df076e4684185822d8f1e08ae259850081bf40e41398bc480ef104c002c003000a08ac03b80de833b2b3c0ce865f158108ae002800106a2000c03b893b03ea02bc10787fd0bbe1c4c0e3c1c712be097c56e41c784ee09844984077800a16640008351035a01dc1ae800300ca04dc0e340afa4de02ba107d00904ee098449f42098a2213f2103d23b04ee098447c41f5a51648e2057c95704be2b5203bc005000601dc05780df81be24ea0f7c6c90d3902be002807706ba000406f81ef015202ac0a580ae83df0b7c33c82611075037e183820080ef00141ae80030002037c02181ef002a24ec0a581fd040246841b9837509fa06cc03b85110c3e0e741a883c7205d07be000800503620d74001814b06a202a40ae82150b32490415881f5229a074457b81ee83eb00040ae8003015200141a882150b320ac4920812903ea098451d8a3913ea276438989e683eb26e44e589bb139a1c4c4de419d959226e485b8ace81bf001406f80031276078c0fe91a104020e2418685df000205741ae8373036607845f985110a3a184492082b1006227a40008c5d02c60d441478299033a10d47c18f850c7a10620d9c14b0ac1037e2cc80df000a06c41ae8003000206cc054814b02ba08540e88af724820ac40f7c129253226ca0e8c56103b106ce00283510001037e001827103f901de0cd84fc800b001403b8599038d02be2fa805080fb070c03582c50616033409a407780060014000815d0b324904158812924ad002661081850011014606e80d701fd0016001896b0002)) (q (ReplayFast.packedGroup 6 0xd841da828b005a11641e1830f06c2100c22e853c8787105c1fd83c30c9a15ec1e78fef1b2e2e221e1caff064a28942c78e4c864b0c942418523078610fa22cc5bb076a0db622c836c8b7f0ed418c822f206d16ee016859888af115c22f8df6887348344d943d188721304236802106420f422dbc793090d14e629c86148aff476c3ac81328937130424d45398b7e14e22bdc57b0afd00e6264847e806f144c1e64035806a00e401b8d628b271f9c6e8425d8556393a117c25d045e0e1441e8a8a8b0313ec07d457193f212a45c9456b81de2b322b3cb89040e3cdc0a9844e8ab716042be882a8a7b476c3638655021614ee27d830e8a5f0d8431585728a5b1934296413382663742285cf491b5513de324812b136900be1b0802e85cb0bf417289ea87af35cc72083d71c89116622c90e91b4911661ea845888bb1ce41e683cb0cce20aa1f4c3e9226d11661ee8d9882f705ec1464433a10e365c6a64425a3aa3404863440b9c82117c24e43e995fe12747d58e411136142c24e8e41007212747d58e41084a3ef429e85db0b1a3b52175c09d171109d613a83e916d20bac38a42ed995e117422c8ef2846708cc20584611e210b7e4698edf0c823b8a01acd99006a37ca084c1091c750a2e009904a847f121c24184e5087d00b62098805047e00b414586cd1ffa41c40bf428b882600b4202823f1fae0ed420783b3100a0a2c362907102fe1752145c3191ea60bb412e843280db467c37c402d847e15e42e885d3082610147eb83b50766201400a85c12232419462d806d0106004c016803d0a5e18e42ca82df0ab60e4427b882b0eb20004145813319a10a2e57f8b8f05161094720428b8a16152c145452f8ba208fc83285d300fa104c1da823f080a3f5c40285d1223201b4041803d0a7600042978cd111a61f9c11344258a6e327c1cb438d871a109474283db1af510961e983d71b050e366bf8e8107c23a5a11fcb89071a1b14212901f043a104c1c686c5084a195c31585d11abe1a9400a85950caa0ed4190919d0f7e3e8c11f815b08fd1096212821c8a5b192c2b98762884b0e3420983b5080a201465e85d105be0c3c1ae86c504de0dcc11f842500022bfc1218b8f19a204cc01c852d1ae510960a38424847f1d6411f80130d29156e362917300ae03ec1de857503f2193a16fc6c506c2270431582df09dd14b61eb8f05167a3b3a1c6c52d0a761b841c6453b8a5a0c52297cedb1b2a0f5c76c452d88260ecc688840f0a57000409f850d814a35ca280cedd1b2a0f8476c44d180023922223c0d7088d132e26d87dc802f147c00b44c58a3e1e5a124c0011d7507962d781e480130924004410980720422133c4e90fe905561338154898745943b644bf8002252a25ec00115d112ee000877a846f000411b4235800208d211cc001047110f6260846b0a260f3c0108515087912e603f807901020054015436f80020dba0cdc1c3033512de2bb8324893f0d343e1427d84ce09f221ac25d0869031e06380fe893b00046e844958076314c041449385423972233c46714022ccc17b8a8688d30bc417b8a0688cf119c17982f11361119e4eb82fd14b911965dd84e317390b5616a92d70be910d65508a81060226aa219cd110fc510c65438ab7060226c2215c4ab17e110a696b871687cf27fc4f68a01137e0f9c4fc44198a5e10644eb82dd13c9106617382f3162d03de07b80fe84eb09d44d543f194ea2a6c5478a4707ce2a721f4c2fd05ca2782146c28d140d05ee0bd89b6876329ac55c8a5d156e1c4c53c43a78d6e41ac3d743a5a34207f21cac3951a3a0f54690439587c60f5c6ad431186ba0c42111c223090d0e2627084dd17450e1618092ae86ff1b143c0414182820a3a04dc09b07950cb605480ab00550c9e7d48ed70fce37c218bc6d906a50c0e26184ec85ff047c00342f9a0d63ec216fc57303f10b3e0e181db033701ac0cd42b5892a2b4c24f42b190060d4a14cc6b70cf64374893428d951a0bac5b8428b9bce3aac44d8eae84df14fc8c6826e85033dd454242778526467213aca8105ce299a0e3c1c7150d09ce55589b709522ae2137c1f5105509b60a7848681130224697425d816a097417882f91409097612e822684c318c42ad425f872a13b212ec30305fe2742121c0011c8108f628d83ac847736cc1ee8f5a84570d84115422f9342269c17a89b4845b298c4db82fb157d08ae09086ad1fc108962628b66844714ac24142179c2a085a10ec001043a08841128e26844300046b9421d800238fa107c0011c79081e00084b91c7d07d62ba859a824718a409141f1800231c20f7c10d0d1a46ca0f4c635062500366c9800d1da9079e04c9204838f269c2548a82836f271c4ae8b08832317d418a40df8676199421940d989061f6405140cb81261002057c5390a76120a053c9f71fc1021e0c881e680ef1c7c327407183f6015c0fd8ccd0d4a209a003c0a90e5500162c0823a800719ac6fe4001800a000c0008087002a01c400380771276244c1d985670d8a3ff420787810d4203640f2860f0c12442c8ed85e306e6125c0db86df00b101de0038071010e00540028003000201fc03c80770ace103c36285ed076a0ecc3c086a10d3603640f2860f2216476c1f985e30bca0c3424b835323261c940f4809d09a213b407c4077800e001400187fd0ae1) (ReplayFast.packedGroup 6 0x13c209801500521f8c3ff927f124a101454880a50166034437886ed0de61ca43b38743022e05f41fb86870b3e3ff40bc417d873e0edc6888399073629ac1e39139155a439c66441178966013c2098925080a2a44059927f01a21bcc3a185d31dbe045c323817986e22a1a096c0890052013c2098929156e49fc0008405152a029405980d10de61d0c7fc8a8b0d9a045e589837902ba3652053c58f1dc1013e044800100521f8c3ff862f009e08bc057817d131e42547f080a71a22426495d8439052a0e7c0c481b9136a26a447b864902f1013e014862f0ffe1f8c027898f212a3f840538d1121324aec14a839f022e04b421c81c7134e26a41a481a90fd1071e0d184b315162ac455f83491231045e3f18fe10506062408b84390d7e06e44d489af11ee16940d380b319e6135c4db41b98d7e068c2598a95156224a42d280b319e6135c55f4117956e045c4d84189836202ec11584f4822f2ad454885a50d720004492927f0e9e02cc3b587710ece1c8c37b87a71f2e03446a085cd025208c432082ae809f00a43ff81170312013c21c85f3027206e41c8404f809e18ba0c4c029031210e408b862f0ffe04e40dc89b5136e268c1a7858d0e263d141a889a4837312cc55f858d1aa604a46ff847909c23d520c4c11700522ad43178ab9076204e41a7858d06a23d1208bc029031210e408b862e831300a400082df156d045e2cc8117157e16341f4417d956e0bec4d840af815e26d417189a2815f0bec057412d93622ad45438a91069206843f44117896626cc4db85fb0b1a3d5a027c299136100a632a80890052298c52e89a1095e12a452c8a5b06f61c0c3148a5f0d924b6c2c68a5507520d340c48a5680530224014841306f6333436282730c560d3c027821103720f5c09689b0809f022432a802906f609cc1a780590c1a104c00a8ccd0c4e1b14027862b0002357c8858117038e0ccc1b487410e520e045358aa521e245ac1418a79232615e42ea4117811200a41bd8273069e104c3628117136223dc096c1a7078642ca08bc08900520dec139834f08261b1493f8117095242cc32f8396822f02241bd82730826249408b8591014a354c7a28db1025205746ff41178826022432a837b00b2005466686270c4a00047c98b1308f211ec0be815d063d00a604486550be6102c08b86c900521c0c3068058822f045c4d889b3134e26dc1b7873f0e861edc3d68382822f084409682f3038e2a245438a8d095e0d3c2c68a8121320a02014c0010caa17cc36489c10e06195c01487fb07ae09cc4d686190e3e26cc4d1834f0d6613cc08b835903d6269432f828517161ecc294899f0b4a1f1c3e089a90e521cc406282bb063a070c1018516881702241fec5990cb10fa60008ee0853300042f98ab5150e2ae42c6834903420a64149c68915bd0846108829287af0b8453584a914d10e464d38391136d0f0e32f81eb13490e5e0f58a76872300047fc873f0f6e127a1c1c34f09761a24294402980520b848a1402994da163453840259c1e009422d8028864f17145e14325972e2bac5d9894d17050a8674582a11ca90a8e59282a285ef2f7c8078bd685e327f42538a0482b7056c0a780fe801b003406d82f084bb055c0a580fe81ef09746e840f381e603da178c49500190a7e0768110853718ac327429393460b744d3417d9e9205f428583d31b59084617b8a64813b084414f83dd07c63802006c001001a201420383b501390a2e0a4836c83af0bac1b641498af60f22006c3b5001902867f38523091900360068407013b16ec11f40838f060f3201cc5931c79003600a828b076a02741ae800d007a414c64e8083035a01540298437089e051c0a48d8f06fa1a44364831505b2438c016cdcb08f900361da802d0b760284006836d007224f417540398b8e4122006c0a1051600b448185bb013a0d741d983b5002a0034364836d203e1834305864b08ba15ec2da876310560e448b88d4d07fa108401c400d862a0032057c0b505c229ba006c00d206e02bc14d8dd0815f089c324913681430ed42dd802d013a0a2c1ae80a1015e18e436491db0eb20fa2057c35d01421b242bf40a1862a0b7c113859302660c9c1478323022500b6057809d1382184c05782930766344404e89c1076a00b4201850f09ca0f2c1b6402d87660ed4145802d0fc61e244f48e4b0aba02841e790e28143110401a800d1c8206ec1c181d7072e11b43a587731c8e177405087050b123bf2057c3b505260ecc688809d138202bc3f98403047f0db47eb8b88815f0a4c1d98d11013a0ed41ae828b005a121c17886cf047e13940578ac506d90bc620b832506d90a4e04e89c1005a04e41d98d11013a27041da82930fe6100c65e83d6852712dc1eb427583ae36643fc8ef283af075c1ef83e11b49075e78783e31b4102762dd809d007a020c029805520a6159a04ec5bb0b7e0f0c32a910b1abe0ed404e86c70cae13ec31386c7002a09d4306804f1712160c1b6409d8b760f0c1d983b5005a02740eb8275a06e102c13a41d79a2240dc02c806f227e0bc417e841a813b16ec2df83c30caa0ed4145860b08b202741498b890ca211044f484e90a02390424e800d0536039440f409d878611642dd85bf0caa182c306802d082e2e2404e905903ae3fd21e7cb890646081a1e1c5bb0b7e0c3c31583b31a22)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed41c540ef8fe640d42e885d303ee00541af8361044603bc34c82c1058e0424392833704d903be0fb9035060e088c1b0813505420afc077833105b3042410e42a18aaa0b6421c847d1a12132418f82a106860f4c73942d982be14aa111c42b02330d8409a822302320b621afd09d06250c0e1b78b2d0fa22d1217cc56b02910a861508e6e857b0a740994047808e1662146c38908c90a1e270840c83d3069c2a84047805e005402381e91a1e124c6358f6883d30edc3628c250926349c296836307ed03f600a80fd005505261af8758808f00bc6878047076e05e42e985d1206a05240fe849323460c4c15986351fbe04841f482bd026a0c0c0f483910212414463b91190b9e0d4c10e41e980020a1c09984b6829300bc2e885d3076e011c0a481fd0926468c0f481348293343c81a802f076e10142e9869f09260a3423e848702921244084838c851b00bc68781fd092640d40238313053a3f7c237825f8002028a084c04105f1028e72081091c9d011e01786cd000205e42e883b7008e028c1c8906d02ba31dc0b087d28147343c81a8aff03fa028c0998fb519b9011e1db86cd1a1e40d41ae8493008e097c23e848f084e13da12fc1612139011e1ae848709063ed4247838b026900be68780470a7e18540178047002a45dc024cc250a59000e024800280bb118c2258f0a808f16648bb800d080a1744207802f1ed21b1461283b7021613bc1748633051a0eb4023801900ba115488c821d06e6018409e808504be0e32129d089007e094a136c70f0439011e20e8256805f0c6400a8047206a1e0c0178138808f166440e8179062a00341ba837306ba005420285d1076e3094023815d02c23ed40a38061075a04844c380ff0e5a1402023c00d076e1744202881d02f20c541ba83731a1e309413680470a1631747da8295000204cc0bd450b8ba2101400685018ffe309457b906703ba381c1c64047984a343c1ba837306ba058c6538fb500c2011c4c383ac84db0d741368061075a18d484c84f78ae604d47da866c821304246e844f580021432168c04900060b047f740478f9e053c0b087210ac23374023815b03be0ef4168813507161baa279cb5109522d7a278c40f0fe5137610081fb00f2066c0f044d9876a0802249c63303f9103626a8bb485330a6452e431189262cca017c5e10a7e174c2e8840d005e0c4226bc4d7131a136c4cb44d789c213544c844c3889e1fca228cf0708a23c4225bc4b7168a138c5af44b789ba13845a440fd8e4a03f2105c6b3041508c67eb8230875718c41d5438b8aea0e2a004c18d00110dfe290837e849b15f412641c18382205a0dfc1bf0eb912b600a841310750e3e0e0838e894f0d2c3f84497895e23da24ac72502d50d0e1a48343069e2e121bcc10f021a00aa126c24d25590dbe1b78379168905ee0bd84f088f319f47e942a788f2089a152c4d5146101ee24a82a500f6375a152c2a7054a379224ace651cda0aac6ea4493834e250a246c00d011111e617d8301137111b6079828e87570eac24b429185220d84160857287373edc6a6839a88b3443c0b3444f875e3442226c82f1d1614d4743435f86be0a3a040c081001911161ba86d0887311f4127843e88570b041518554836f06dc4b0842b1395093e4aa8486828315bc330824f028110de1ae830709fa07f2125c1f31a69028e12580a2874b0c1c1d2442b894e12cc4e1442183e634ca205cef11df2113477944018a3a33a435543f783fa0c2c8d040c78ac20b0c06343e9839607f21f3cc65190d05960c6818502c909c60fe830b04e10f5e0fe830b09f90f1e0fe831887872b4c1db43b185a23f4a16cc56b05b10e6e56981d90aa6016c20043258fa20c9425983e6852f03cc14b43978b4e04121c8c01123150e2e2f58b6c8707006c645435b87160d6a1bcc4d516850dc67ef87f286b70d6c7c084451f210dbe26e84d916a50d664c78416863f39dc2498ea2863b070c0358159029a158417242fb95862bac17d89be85f3054439742e582b2053432942e3a06235641f28d1a8577006462d42af80c203fc04a802a81df03bc2a34299950e0d2c55c428d8f4a006465e42838d6e0be2140ceed1dd619c4773424587c6355a065c08d019508460c2872d02cd07fe108824503fe2802122c2fb05e62ee20e3c1c7048a0f841f18f54848b36c41ef8dae846344846698bda84571ed43564211844e2ccc18089d683ff0bd451a41eb83fe00a20ebca29146e129c51e41c79e9e3d341f28daa83732904494417d8b66130a0bdc227095a12c44eb4149884e123c0a4402982fa00a205ac28d05ca05ea014c029016a1954044906f0e02071c0eb81b91b7d075e8ca9156838f00a405a86c70cae442c380841100020edc20187a51f6e003c00c801b098602b40eb41b98422303a05ac0b502fb05e401440b582fa00040448dbf226e192405a418987a63c0a0bec00102fa00a4207815d0112185c7898ee109ee37e20bec029205608bc1074179881e1662096cb7d14c1045e7d48e3e816b26d40978d2a815f267c4d882451351013e2158c06805300a40278413015e101405a8089000218bc47b89b11352029453086ef0f6e4a844db40b5811226d2057c04f0052045c11780b506ba1b343f1862f015e18d484a81211fbe3f842d98dcb026a073c1bc4117811204b425584b30002) (ReplayFast.packedGroup 6 0x43c01e841303620d742cc82090d923ed406e8b88841305bc18a820906ea05841a89093130e1fca104c4130b32081a0f7c10d021e06c41ae868d01c205140548212839b11bc8bd41b9882607340dc8928839b104c20787348373104c20789250372248400a86c506fe17542d684df092e247a0dcc1b908261b142ea8015081e24940f284a1123d06e620984890371060627284270f9a141434c818082d70b140ed413782be424a07cc591039903ce2b083bc81bb019407080bb026d00de5828ef68013001406e8009035603e2004c0f301ba00140048569021610440b5847720fa328c1c88407006d05ae0d591c902d503ce00280f30356037407ccb7b04e103ce00481ab01ba2dec002914d008a042c079839d16360444289919d255a114a079c10b066a01140f740df81e6275c0d08b32800b05dc11d8009028e058406e81ab16f646cc1048005086e146c39b80f8800b08242a281fd037a00240d5814701ba01942088b7b08260c4c14e82c503a60d4c222800501bd082600482390356051c06e841116f6130c104423b81ba081a11cc0dd00ca472400481fd037a13e48d980b706f1089609a82c51049037611281310012035c06e814501da0cb42b081fc844b057400442239a6e04a46f04005800a094409a41cd8b1e2efa0b9c46b073903ce0d181a913a100260bb800881ab12cc8994063882644b2004c1fd037a03540d8914b00120e9403180bb16f605cc15e80f3065905ce00480d503620e9405d830722960dd411582231f6a11b2004c0d5060e06c40fe817301c200245c44173876e03540d8817306fa1a3c348902901ae0c1c8a581fd037a010c0e682a308da089489041cd897a02443f0855482e7035418381b103fa078c06481cd02e6113411d417381ae06f4021814b047215841ce8173065908ee000823a839b07f40e680d701aa06c48a58411037a001c19681730fe508ee57f8af51a5508e6288814b09f9002e0058e4681ab104413682db04760afc185810b23b6037406b81fd037a101c15081fd037a104c1db80430472073484f8725044a035419b82a309a6092c2c782c18002393211cc4bd047204ec37342bf847607f414e82bd854608ae0008048844b0894236811b0ac208aa157c69b05a6427a11dc26d01ba035c0fe81bd080e08ec150c0630ab2001c1d6423b880e09b406e80d703fa06f416d83b70086052c028856113920c4c08591db0542427c67c8fd7047600ac0b180f5215a1204000813304660c0a150c9c907ae146c28e8ced238a4672136c26d040d0a2e05d831684db09b418581fd00ca2e24004831684db07f400082bd044e44dc3208faa847b104c5d440bd817202f411e8736849f19d433b8f1682133c3c3398f10813b0424094809c84970d045ad423fa3ee159211dc32308d9026604c855b043508267d0820903f904261ca810882f705ec720423999da107c2918304844b0cbc236409b898e026a0f4c23b1b7507261258e9e832b0d748e4816f03a1056e19981e8812f0ccc11c819f12d101e655a858b157100b6077802d02b601e40e48c510ad608940ca916106260afc0a3816102a603fc23e823f0972486c04b86fa847f08940778079039200b40b08153032a0c4c15f8c51028e03fc00a815d076e01841bc809701f100b603c81c9044a05841a8802c839301e4112823f080a0584127847d01de065400a831302ba09b4087814702a607241d98d11087e148c1e480f8839345845ea8361076e072424882af233909b6077823f17aa01e4112840502c242b47eb919c847f0894077819500f23ff40ae80cd04ea005423785450be1089603c80ef044a01048e784bc844b03bc103415b89de0c6203cc483090e08fc136815b08aa03bc0ca840506260c641b0916100f2048490d83e905c9056e243826d01de0654241823f080a0c4c18c916100f204841898361044a056c1d08d44844b35147eb822480f3078c15984050b8207241d981f7000201e2136c4e9090d08fe136823e810b0214521843e84db121c366826182c641b211fc0ef0d9a0d74202823f00024584145425f930e0c5211fc5b71a8908e619981e9140107261db8ce90c6610049604195a2c20ba20bec001047d05ee2108e86821335646aa83dd1a3503be01785988093089c023ce4b0c82393a017c049005e011c0fb80150766174c2e8826101de25c400080150092011c1d985d30ba200bc0fb826101de103c03f835d00fa04240bd811b02660e448bd877c8237344408d4109808e0d7403e80491a220be40848e41026641b40ae81611ae60f84724410980ce161491280a5019e1bbc386906d067a08e2077cf6900e618a429f8345032a0d9a03cc44d1c3201e43cd8fc30392390a03cce1923fa392a024c599005e03bc18681791a1e011c0338405009231ac085810900f204660008afe82130b6c17b806f069a1adc0008801064e25ea03ccc6b0722410c65e8ca306b501262e885d3005e03bc186830b008e01fc03c81f7002a04240f88048821300548ba810b05f204248ce857904be175c39692ac8213005400080a30e4a0de419b81b30e1e0b62077c59902f2343c023802f00fe01e40fb85d30ba203bc3f9903502120c1c1a98555023204340b0817d05a210e208cc1190582088e0008132821340d4612863706260d7409a810902ba14aa084c4870906)) (q (ReplayFast.packedGroup 6 0x149c1d7804b0d8a104c1d98405081e1e9407382e90b8e0eb42ea8bd520e20a945698af7004a1b947ef8121130e27bc11585ce804b42747da8163215a27bc01283f08437012c2ea40e785aa039a10bc21704350cbe209801506a6021c8ce405380a60972193c0011a550a7614e83c683bb0b8c692419b83360772178c413002a183a168cadb05e212a42598baa85770c9c3ca42a99712057425e429b9be637d41ea8df883f30b240fe4125859e155c0ef82bb0331012e0258413002a07e409283b516ca30941668028824b104c07781f9001a012c2e8853f082611542cd8575024907e6025829b076a07e214dc41318ba174402581f90076353c1d880ef00e107e62e8820103f215d416541258d8a080416881ea8097012c20980ef0ca9012e2098c5d08aa174436283b500861504092865503ea193c14d822503fa012c05c823e84f30204140418183021a4434782a880471b1c011426584f22a1c1328ae6864f000463943258b1e475a191c00d05b600a218fc13b06a205a218dc6cb0ba90c5e28e8276860b067403b43039f3e0eda17fc34d07010bee00391b285f30d241a68b4885ef020400442ed86fa49440a582e5859203ea0f8c0010c4102860f880a0807307c401c429f83e20a7a11dc1f1047508ae0f8822a839b07c40e6400983e20022112c1f1044902660f8809885b307c4236421f83e2087a003c1f1000d09760f8825c85ab07c42bd42d383e21172168c1f10b010b360f8852c833b07c40ce407d83e201f2028c1f100a103ee0f880fa859707c441541d183e20742164c1f10ac10b1e0f8844280c307c403042bf83e2198215ec1f10ca50ade0f88572856b07c42f442ad83e2157a047c1f1011d0aae0f8881481eb07c407a40ed83e203b209ac1f1026903fe0f880fe8553429421384cc81673b9c77283df1dd500f60d2827f0b4a02cc01e831a824f350c0938df8810f1a6404342898006166a136c01305120b5212dc1f10a7104e60f88138847f07c4397422383c6003457b41bba3423f7c82b41b9800237c20cbc17701dd05ce0188ea4820f16cc8f9404b835a0c3a019c04b006614dc2a5823e81e3104c4d940e98372249a073c3f920090396016841681430b0c0e8406d8406334a035c43d08d60e740088013014100c60cb83d91d3e065c1ea8e8700620ed469b4031832e0f746c2815f032e378401883af1d1d00c61ee8d85232a041c7538531073e01b474d846b0062176c1368e5e8063019c1118ea708c201ac16d804d073e00c42b6838701ce18fc13692731cbe06ec072871d0faa1be437f86d50e0a1b4c3dc854f0a9a0efc30383a30cde096a073c26d08c249cc72f860501ca03a2035c65500d62872036cea708c200c407385d900da49ec1548e6900ce088c245919f08461b8c3ba89770eae078c40d80f11c45041e1ee8d85008646541ce8173075e110474d8ea71d1e01b415581631cf101b607380310252122c0368106832f00047804095832e0252022c045187d03ce35280f282b707c422340c181820f1204bc09709fe056a0ecc1df0a3a06f4288847903b1031e1b080c6854f0e9410042a587ee0802003c1ab000d0a8e098849482831b740a042918a460a42150c4b1044d0a5e3068654850300ec710424f808202b2084c281049e04220c4c3df03110a5627082a484d727440cf826a840b0814192427196b6104c4a4426d823610ea128c34304a22ce419f8b2884a30d1c1a68b1e8383010c7104095812a0702126c4d509b62ae2125c4d30f562aba11dc009063108e60408028807303fc19c8039026901ee03d822682d71a64348819b02d508ae22a82e4842b00c42458ce6827314fc5ec92d1105604e2109c4c10ca103de07b8e3e837f0ab40df838f067508361fc83b684130a9c17d82f505e6272a102c4d50bde43d45fd41ef83de317414a41ef88b205b20e7c4b5039d0076189801d0631073e0f3816680bb102c02e8450839b04c417f8f5083831a1412681348247078c246411187660372042c081236500e616682968007166401780390ba6150429f8003081e407c32a8123067a058400082df05da2f945d0838117b901ae00082de800700bc06e80390a7e19542e985d10826150428c85150a2200340fd86e10386015c0358379080a0ecc091815d02a605841a9847d0382072c6888111000602120e0c9cf03c2083408941238caa08ac0008116807300bc29f8038822307ec16582c9026a073c086c6e106a500e6000865500720122017c4130a8200ba078c5150a220e0c63d40dd840200a2016c413005902e627d812280b30eec861403d95be1d1437a876f241e0342013c03d0362003408880e100ca05bc05b80b9038201640788027056a1e6202cc00d0362038420984150d19009e01380dd09fe043402c411182ba00f40d8835d039a03b41048110839b04c406e84ff007a06c405b80b901761a340e080f106fa1b24109831481bb073428781b103de2adc364837d001a0d742098fb502ba03742cc8b8883df297441a800d007a06c41ae8639062a07bc58d811107222ff430988f101da29e405d8215149600041028ebe84270ad43f141cd82c206c4109803d039a3f7c18490290fc5084e15b8314841304c4086c00d007a06c40f7810d062a1a3436480e102ba0df201ec03d021e0824002c35d229a184c00242098082) (ReplayFast.packedGroup 6 0x30c4e48115004a0c4a08ac091082e421c1d481150271063609080ef01b605740af81510a1e4274183837d0d26063467c91a102710646075831281df064406d83b501de05740ca8091097906568e1819183fa04820c6c0db049d03ae8bd837081b704840ae8131028a054402080a900a2036c07581f9005504860ae8131028a0104090818d00a217d40c88195033300fc1874195804e0c3a0c6c24f024302440908025031904860a88121012206362cc82a882430574090418b9a3e09146ae407180e208020c1c51904c5021e3478086806707b401940a1831602820b5c18302d5033e36080ce830b008413641178826045a0c0c4ff040905b60de81be817302e409a4071802601c20b5c1930399059613483968283050455b840f15762afc2088929014a26d40cf820b08062a520a0c1411516000417f8abe82832afc0a0834f044d050627081411576059475a892882cb16440b28001082643ba0b2c33d06a229f455f86b50b2213848b187cb0f1a26d40d1814682830504370414989c224220a3c6b5159505062098929034e2afc0a086cd1f6a41b43fb8a7c8283104c49481a7157e1ad427085030f221d1c16d8a8b22de089a09dd1a703dd04e60658416825b0e1451e82f513b9049612b82c301fd045e2d985b11485040e22082d70465004628f801119f21faa03dc4850caa01ea07ec3e70f7903ee08883b681cb051c0a980fe81c713940c040d3856205b2067c6bd0d6e3022066c19b0445030e04789c9036501561268055156501de5518ab909c62a72017c3b50fa5005e28783128027005c20980150d8a41c42ca802f00ee004c6128762802f004c8ac85b30d8a41c402585850826005428d85130a460adc2bb85790a5e005c8438253030a030c396914b09d2059401a833d0002025c2698629019a033c1b487450eca034c052899721be2632069cd9507d6192c1c980e4819f2e544b48baf014a0eec6ce40cd812e2c9c2c38a270ae21ad4052812c80271b14838804b0b66104c066851b0a26148c2bc852f002e094c0c2914b019e03bc834839d02ca004c0a4832e819f1b1483880cd06421952066c413002a1b142ca802f0609030e0c68210817f15dc14440b1800237ba04cc1ad063d019e18a8028807f078c0068af70c46078c00686c902460dcc066803f00ce1a6c172814b02de041a033c03f03c61b24311812306e60264066800d016241c420b8195055e02ec0338134816309bc08580cf05ca0ca40cc403f807e00042078599064a393204cc0cd1f6e02c4219403f83c60034014862306a2188c1b981e300021b240a080d3026603340f1862306e61b240a08fb7037a02640c68193018602ec01f80bf05ca40bc2e384e902ce038c015842f01f9038e0f1800d00860eda04cc0e300be0b2404c908902720972071c0fb03be076428d902f0b8e13a40e740d383c61b2431183731f6e06f40a382e5059203cc0e881df205e034c2e391290e5a0ad2069c1e30c460dcc364814702160b92067c64f23b6042c09240b1873602c484380cd83b6074463182ce8163160c0f3832b05c9019e34c82ed02d500d616d86e1006a033403382db06a609440008eed1dd2190c08b822680cf038c066803506460b6c370810322c2436410480670002104c4ba80b105b62b5c20781ff05be029411382d100021b0c1a490be80cf070c01a82db0dc2038c0818001082625d4191916121b20824100806701a6167c06787ba820704ec07183230ba6174420982db03f6074c00a8d0f000606fa071c2db0dc200d44e740cd85b61b8401a89cf019a0c8c0fd82012512070c1048d0501a7104c4ba80b100ce00045ea85d506361abc04b81ff01a61bb437987110f161d0c12085030406134c5c484bf007638847d890ad050d03362d982db0dc200d4104841312ea0c8c066859f016207ec10081c300ce091c067c7190dea029406740358826005415180350a460b6c2ca40358546104c00a82db006a146c2ca403585460b6c32a80030c2a0b6c666862b0d321b1419184dd05b61b841518413002a33343158655088216542bc8f930d32067402586390646078c2e084c5031a06140b2816704ee11d40718001006a33445c7812b020627c4283419d85461b141918413002a0b6c0ce82010cae0a5c313862500e21cb400b419d85b619540ce82a385b6142212ecb8904ba12f214ecd3f136e0c04546426583561024098832d02da043c15142638a22144c26f425f89760d3c811912e84371c2c77b41e584ca098c49240b383b2088a02ac4e115590096012804b01660792029c05500a502ce12f86c50096086c36d83f3053a0c342f691db076a058c059429d8096142212fc04b0db617b496a84bc8167104c62e80b283cb17b4209801523b6079412f421b8436009420980150b5a16bc8ed8763001a097e1db8543060502ce48180b28457115c22d8df28243401c18c4111875e044420283b3004a104c22a80ef024224bc3198ffd078d0486209845504560c6492e8313053a07f4090831d0166097c09d8fa702ae0af212fd18706a612f2059cbd50002175496a9193233a0944059422b8d9a0fbc7da82a704bd009620284130d8a0094020804b002a05440a280610456064c14f81e504371b1410d422b882641c415e4025804a012c36280e7882600540f285d4804b00942098c5c804b))) (q (q (ReplayFast.packedGroup 6 0x3e7c03282070826184c068816f0515026e7e283af02ee0204064847101ca026c6a18f131bf23c2410a8efc81cb018c6e8808120ed036e04080dc81a3193412d40b989522fd204dc0db1d49025e114809b07962b141d080ff0032008405c407d94762f8c2578c0480ef08040a0405f89e6277202dcb3304e202d45644051893a04a41934049812e04fc0db82d10302278c0aa80d0808f105c04d8050804742f4077401b8036011c660401b9a1e01f42cc84130046065c2a081f505e2006c22a85d3044a473200dcd0f184a01dc2cc81970a820bc40fa859b00fa008c000821d0ba60ed415b81fd058a089400d805f00b631ec13b80e5061a012203ec19701e6008c03e83b524b901f62cc802301e615042d98307213a1b341a8807d19823094687859b05220ebc7e982b70002064c31b84990ad20126099804881e7004c2cc40778b32104c00a9035059a31aa023c541032d008e2cc80230002174c03b8223008e066418a4047858a011a011c5d10ba6008c18c830f0a5e0a22011c0230446174c83681ad029e03cc023c2b70511008e01181410002174c03e804680471704011410b83923922078c0010b1a049a075c0b1200a09d2071c45704563bca062c1c7025604bc0ee40b182e2062410d4023804603141a8810d004603140718351035a1b1418480b101d6003400085d104de04cc83c89a081d700040b0807780ee3922071c0c5004612b407180251711038e1a881ad0d8a400c1bf82170a262032062d09d004502c606282be804703ac54f89b3157a297c25884af02822ad43638023067a0d2c8368a8880472af44d980eb153e038c5368a5f05c212bc55a810109620504363860100462a2405884e7155e1f9453d840302f20d44549823103720eec09b8f671f8a07a2058c023151226cc0758a9f095e143c55a4023936603ac54f80e314da297c17084af156a0404258814106ca0c3c058915709a6058401140e381d62a7c4d9810b01e21b1c4d98abd14be045454491270e7e1edc07180eb153e18048ab8aa90495045607881b5200603ac93e89b281c72af40758a9f14be26cc19e834b15120ae40854023957a26cc0758a9f01c6249c0cf87af095e2ad439f87b71e82139c55787ab0be6008c2528aa681d703ac078cab5157a1ad40718927034e185c03b80a5028e1e1c3c8870d0f6e1d1c0788237222217e48b18203155e2a242518a7a81e32af41a78a5e81d7038c49389b3033e13ac2878a8922b22af421284cb0241038e55e80e3151203c4075833d06a229ec32f8411216e2ad2075c0e3151206c4078902906fa2ad436480ea821712c40a040e38472000416d8411156a01dc3e8400f801e00640ea8428818b0a3c08b82d8816b169c1e0409993a212cc599407989b61eaa03bc4d3022a01e403b8099016a138c49581af081e2af460d8a8d02820a7406240b5813201e403b811509a62a0448f9157086a103c54f803d08062a3a04cc07923f601da03cc4d300f2143c03c80b509c204542698055027a297421681ad01c602640b38001027616440998e4d009716640258d0481c7249427a80c302ba363a03cc4d3022a02d427080e300aa01e454386b70532042c32d8689215a33641dc87e3150e24940a88b9f0e8a1dbc20290971521042e07180b509c20a6408a8079150e1adc1aa8925034a050c0b48151173e1d1439e86f50ede0aec30c81450506042c52590e107b64394092410b8be61b142d9810b0269051635b84e1028905a605a80e3022a138402a814305322a1c35b8355124a06940a084310f5e1cf415d861d0c3629ac84c8aa48287038c05a84e10532297408a805500f22a1c49281a502861c2421883a70b0a2f5466c87e2828713840a1414587ca43040a24151802607920a1c143028b004c52541438b5604962028a9080f32a1c35b8925034a20dc4198079156a09fc52e8299173e2d543a186890b42168c3d684a7050617242fb85ff031d038e05a84db022a45642928121150a038c0a089a709562a0a090c12122b205040928143028a248c0719290828b06842c59159028200f413f8adf0d12129c2018a568287162c47b827b1342069414984a6824b2abc07192028243456411740b5822a24ac05a915902821a04546829d018a050c55e40c5807a100c54b40b580aa04f42698115016a298c0d6892b1572069c2168121157a05140a883510002166430b8a7f02763b5405290cf082e0a1452880c50b7a04945384151835a04f439380c302d1051605a83fd136e298c0d6842d05b608b417083f514e20d4409d8d488243045449580a5136e2ae4110802501d502d605a8abd136e2ae413984b321320504187837a816b24ac4f98a8d04e6109c84c8629016a4b6401e8a96822b104403b8055022a210455c89b7096609cc0a0842719b20eac34781830cc5045620884e1082601e4077c599058103ae25981408167078c05940db9c9a07cc69c40c785c6062a061c151028a048406d80ef03ee030c07589c90396023c20180c681d7057c0619157031a0c4a061c18d024203bc0a88145059207dc06d815d026201040618379053e045407583130b2e0a940f08511060503ae0a8814501de0b240ae8131018601041bc8121061603aa08ac151028a03bc164815d0262030c0208379031a00940c840c3831a04840778151028a0b240fb80db011e) (ReplayFast.packedGroup 6 0x3c1638699003e353c8e0815902c6057c0a68261184a023401c804b000e01ea00fc0030036330401a8112801f002400680bf0002002400d807103f600bc0bc807f00ae070c00183b50ba6174420980150036027c6a78c0b18ba343c1448c2507621b8401a8725056e133c12a863502da00040244009803600a400d8200800f0cf41288087066d00160bb84130012007c00083251dc2104c00f8325000a104406f8001001205dc0038081001e2ce45af8b6313ba04b417e82e714c62c74315811d004e2b3c2d380b5025e12bc02f8b11067a0b8c17c807304c9009e0bb80810176429c9628037024d003e209801f064a0014000800902ee10440408027017600cc1a6838108ce10640ff89d716b618ac853800f258a03c401bc15b01c100ce00f80050002104c192802702ee10440408b33166a274427081ab16f603c40af8f0e804f001420880df082603240138b33166a2b0c27085a703e1009e1a6838100b5007e000800902ee007c01385911dc1009e00f8009000a05dc209802701f23b82013c01f0822104c0138c050fa2036c03e84d309aa011a013c01f001205dc053401f800a1044209801f08d2009c17982dd0692018c4db8a37147627ac5938187006602e2013c00508d2104420980f917762a345df8a0703460b845b8802709522c445d6806521320a1a013c413177e167c2d3806915d9007e00284110826007c179802708ce10645db80370b3e169c0348ae6806f007c1798413000a10440138bb70d6607fc20c862b08ce002408e88a7069e164481285cb175e1ea43db8683173a00240028177000e0204274826506a60614196812f018d009e00f82f3069e16440028411082613840d184af21663dd4068868903e21f5c5d890990479007e00480050822104c00f8a03006e2804270825f0be6191432a8a04803f0d3c2c88009000a104420986b70702119c20c81ff103218ac08e8a33003e12ec81287ef0f621ea451581750ede1edc3418a1909d209941a985cf030a0ee419690ab01a628341bc83fb07f2030200fc59f0b4e01a44e34009800205dc2098411001244cc726400980c2104c00280f9000205dc208801f051a3c3c0028061003e1044037800900e6009a032cba3095e281a013c001000a104403784ed02ee001c040806509360db200fc02709d2009c209800500c203e417780010822019c513823d080e15c42d285cb0f921ec40d1801f13fd019e0008177000e019c1b6807381ae058c05580a9043e04c42ce406782ee194403381630979019e1d08084804f104c002806101f200040048177004e138478740278826001407c800108222efc5038a270346101c5cc85a51622009c14340618002002416d84110fa220241ab84d309aa0184033834905f22d64013805e80cf0b6c1ab841300460b6c3e884d502ee039426988090012011c0828c4d0b3e019c01384071791019e0038081080e0edc04d8fd720ae02f412c4027800a009a023c0050822104c0234061800a104420990bd0b1e011e0398bff004f18a4852842702d645741a940098822019c0008081000a08ec30985f306260c6416d8411082600240138047069a033c1b5873f0f6e127c33d807917f2196c66c8788808f0b6c0bb8081000a08ec2f983190626184c004802700021e0c003841108262ccc5db8407172a169412f84d301d5009e00080051012009c30180011012009c2708005082612cc501825f006f101c06a402789c200142098227140a2ef41a781a304be1a240a44009800200142088037004e2f043e88009180100de00080050822104c6028bbb16be0d240b28105161600ce2cf8068804f001420884b30002281c3e88295001342640274005800202042088177000a00cc0338d42800b020406e8009000e02041db8037000a020406b8407000e0edc28f81b10296018401340378102001c1db8407001206c406b803302620df4349800521f6009e054914905f6415a002c1b10012009c0028047006605dc003808108260a9c18a800115a6185c1598ef71e2603f4756402782ba030c1bb4009808e001c040816f00120edc06e82a7004d00260d88081001203848e48065006605dc00380371a8a02dc0d882ab010500de0d8808101c202dc03291c9055605dc00380d900020db46338274801306c404080e1016e01948e482ab02de00cc0bb800701de02741e683cb0f0600240f580c5098206ea004c1b10102038405b806523920aac1e580470066001c20880090b6e1ffa002c441008e00cc0bb80070102104c00286130002185c01b40ef8102001c1db404781de088c09181e300660c54161840702ee001c208808108260004726817b07aa39141ef8047021503be11181e3000e02040b783c2806745340d890030102001c1db8fb70446453431c8177000e020420980c90002185c01940e5800e134c05840db8826293206ac5a513f103462098022817306a405a84e1139900ce7898d431d5a00cc77b400782ee001c160409b882201cc04d8adf034206a451b409b8b4a169c57940738826203a003c0070822019e209806301aa428a003c09b0caa0bdc00384130c2d001e11183af0172019c0398081037a001a033c0b9089e078c0408066809f075c89e804e8173018c20884132266163c2c880b8800f047c0c9800700c9026e00080db0a86101c0bb80810136)) (q (ReplayFast.packedGroup 6 0xb6c2d48054801b003417982e7163a04bc16d82fd05e6003c009800304e5004e315800f0cae420c00a805f159e2b5c2d381c304f900360078035007200342578048801b004c017800f00b600d403784a9006618a4006805700f5004e0d687fd0d92400c8008199008d003e000800b0806001c000800f09d602c413a80eb0126144c009801b821e0182009c4eb004220fa007c00f0042006c0138013140e012c0128a12804f12c4011400f8042006c01c800f17822f34012c12d007900863638aa9035e1414201809722b20004010800b004a287c5188a1308be4242012c02308be04045a08eef07762d62010c6c7155206bc2828403012e001c000800b06da057c14d401f8b1e004a00dc00120de006c72680270d020004837801b1c9a184c00b801d005217f472740038006021200ec0030649005e00190bc802b000c5b14013800628ea007c00318110026061801b00122e241038153001e0e4437e861306421a14326864b0596086404a8af1229203b415681fd008a1ccc1ff400f8036081c0b0800108f609d2005c01f0026003c6b983dd002a004c72580171c9e002c1d78e42802f01ac72240159f8a3744009800f002a35cc1ee85851712391c1098e44802b000c0098475089242f2007d195001d004e00980430b0a0ed406e80710061004e6b9858507ca1f7a007c003005a006c061800f1ba2393401f90bc801f00b400d83af0022009400e84030042010c00791db0196005c02f400f873200b400d83af0022009400e84030086003c235804f00ce032c00a400f803a100c016802100363934007800300250076001802d0022030c1d783b5008600dc81481af009a4564275808b1c3a1024047801d0055013601680c31ba2008c01fc4611c9d008e0018022801f00b400d800f021100b61da865505be022403b40298006428a013c00306120c3401f86168043004406180f6803f001c726401987c63932009c227083612cc5af400d800600da004c3cf2351000e006801300ca000c34986cd0059000e207801f00ca04d42d880690012000401080030b822e24101817f0032009c03f80af00d2007c03281350b5a00a40018021040e2e24842817f00a23f141c884730732018a014c003000200a4010836c80270034009402d80120c64362853b063100a6014802100062e22014c4051fad0086010800d80120032012ce4d1c7e19cc7274021804a002400983190026004484e40138052002601680210026000c25c8091001200c600884bc8043008401691c3002500b601684d9005a004c008800300e612f2016c0fb0027101402c84d9005a004c1da83e900a60c4a016c0030002393403a802d000200c402685491f8e00c42a483af07ba3bea026c0310a6601d4016800100da078c2e08563075e1e6c3d086d50dd201341ee8e44809b34646cd8fff009a367c3ce85691ac501d600182ea805b01b40008079080a01d42078003076e07f40dd802d04e901e6000800306d901d6100806d876a000c202817c80b3000c0be402d880a13041e8802d09d900c602c8031000603ec13c817280b30164018c405000600040368fd700623c4a036c00304910166001808302e5015e1d4912880ab015c1f6805500da2cb402c9159006d016602b83ed00aa089c02c8075013201b459689d11fe21a3c03c8cd680eb01b4596805707da0154274805880db274403684af166501b602b83ed00aa016427391570542274202bcb2b08062ce402b80a500aa2cd42c7807d16661fb427080750f0e3ad4386833d04a201b411a4055881e2ccc4e8808100aa12bc5964081881e1a2c5994079884e283a03ac05916622cd459c80791586015c052858b210e080c03a81a7100e1e1c386823480f3015c052826a80eb100c599405980ae2cd45988b2b0b4a01643b387a709762ce2037c2f30fa101a6001907080cb000c5ea40558d8a000c073405380060fba00bc62900c9004600080170222009400780c30022184c051811b09e1005e00b80118186003c0b1848708fe055c00d80b10126014c008820d05a61e0c075405384ce0e8407a40178036058c00780c301c642f4726401180a601ba007c3b502ae052c00781fd0592058c06180430206006c03a807100f202344e480111f3e144472681e1211242f2008c00f02ae010c03c89c902c600448ac80168023003c0ab804300f2272403a81fd075e055c03c807100d2052c16481630186006c02a80871ffa00445ea831703c1015604088fe801f006c00780550c2e393202ac14b02ae088c1648223008601d40388079011a0b0c059400f80362f54207804302c6055c0398075010601e4856808d21120284111805509a10016002800e810f001409c4085800a0d62041c00503810206002810680ff0014074407d800a0c4203dc00509ad01e6002823e802b00543be4075800a0712039c00500e901c600291ce80df00543b04069800a3172033c0150b71019600a87e080c700542f84061800a02b202dc005129d015e002894280570054015404b800a2442024c0051301011e002892a807300144ce4037800a105a01ac005132d00ce002898a805f00144b74015800a0052013c00317aa033200fc00322c1003e71080b0801300d41da84050006104c000800905021aea004c003247e044a003c5990007101400185d30ba2002420980150036) (ReplayFast.packedGroup 3 0xe00047268591000a002c25e80912386003c0068005000200241078d8f0246080414e8003136d003e0008e4d093a34ac094801e801b0014000800f002203dc00640118016001425e80910035003e0058005097a0004007801102be008c039805c8023003c0008e4d0022416c00b4011800a12f4039800a801f001425e800b002201cc0074011801601048bd400f8002393408c8016801b00747264005801a002c1da803b00090036005801101b9001600081630009002e00380011ae6002c00c8242801700040054003800e393401482db0b52003c00680130006289a009c00d05b616a45b882e1001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29663 : (runProg 6 (evenMask 217) (s29663,get4 s29663 0) p29663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4064 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5008 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2029,(R Z5868 u126 126),Z2029,Z2029⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨(R u100 Z186 100),Z4428,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1207,Z5261,Z1207,Z1207⟩,⟨(R Z2185 u108 108),(R (R Z6196 u18 18) u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3202,(R (R Z7249 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z475,(R Z4740 u76 76),Z475,Z475⟩,⟨Z1413,Z5497,Z1413,Z1413⟩,⟨(R u44 Z2467 44),Z6658,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3420,(R (R Z7543 u88 88) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R Z4888 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5652 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2744 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7765,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1079 22),(R Z5042 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2105,Z6006,Z2105,Z2105⟩,⟨(R u63 Z3036 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4528,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1295,Z5296,Z1295,Z1295⟩,⟨(R u44 Z2243 44),Z6298,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3257 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4778,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z5526 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6729,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3564,Z7601,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4923 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),Z5736,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6955 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4250 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1150,Z5210,Z1150,Z1150⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u44 Z3085 44),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4656,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5419 u90 90),Z1371,Z1371⟩,⟨Z2326,(R (R Z6390 u88 88) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3273 63),Z7419,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4813 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R (R Z5565 u90 90) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z6794 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3616,Z7639,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1879 38),(R Z5752 u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2859,Z6999,Z2859,Z2859⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4380 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1186 22),(R Z5233 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u44 Z2152 44),Z6154,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3140 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4710,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1397,Z5456,Z1397,Z1397⟩,⟨(R u38 Z2362 38),Z6556,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3328,(R Z7510 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z716 78),Z4847,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5584 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z6884 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3672,Z7697,Z3672,Z3672⟩⟩,⟨⟨Z969,(R Z4984 u76 76),Z969,Z969⟩,⟨(R u38 Z1942 38),Z5850,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4076 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1032 22),(R Z5029 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u104 Z2064 104),(R Z5872 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2991,Z7136,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z201 1),Z4456,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z5265,Z1273,Z1273⟩,⟨Z2189,(R (R Z6204 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4746 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1427,Z5504,Z1427,Z1427⟩,⟨(R u49 Z2512 49),Z6670,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3505,(R Z7555 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),Z4892,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2756 38),(R (R Z6916 u18 18) u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3760,(R Z7805 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1086 22),(R (R Z5046 u76 76) u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2112,(R Z6018 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4540,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1304,Z5301,Z1304,Z1304⟩,⟨(R u44 Z2249 44),Z6316,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3261 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4782,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1481,(R (R Z5531 u90 90) u126 126),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,Z7608,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z768 15),(R Z4929 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1796 100),Z5740,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2820 63),Z6965,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨(R u44 Z2140 44),Z6096,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z353,(R Z4672 u126 126),Z353,Z353⟩,⟨Z1381,(R Z5427 u90 90),Z1381,Z1381⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨(R u127 Z3297 127),Z7484,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4822 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u22 Z1511 22),(R (R Z5571 u90 90) u126 126),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2597 49),Z6812,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,Z7644,Z3620,Z3620⟩⟩,⟨⟨Z941,(R Z4963 u76 76),Z941,Z941⟩,⟨(R Z1918 u102 102),(R Z5831 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2882 u40 40),Z7025,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3877⟩⟩,⟨⟨⟨Z158,(R Z4402 u90 90),Z158,Z158⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨Z2156,Z6168,Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4718 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u78 Z2381 78),Z6578,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3357,(R (R Z7519 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z720 78),Z4855,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1627,Z5601,Z1627,Z1627⟩,⟨(R Z2673 u36 36),Z6893,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3682,Z7728,Z3682,Z3682⟩⟩,⟨⟨Z977,(R Z4989 u76 76),Z977,Z977⟩,⟨(R (R u38 Z1948 38) u40 40),Z5855,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2953 113),Z7058,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4096 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R Z5034 u76 76),Z1065,Z1065⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5964 u18 18) u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z3013 u90 90) u126 126),Z7161,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4472,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),Z5288,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3249 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4750 u76 76) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1442 u90 90),(R Z5508 u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2525 113),Z6700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R Z7563 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R Z4897 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5705,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6944,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,⟨Z3764,Z7839,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1096 22),(R (R Z5050 u76 76) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2119,Z6030,Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4552 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),Z5305,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2258 44),Z6347,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3265 63),Z7322,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨Z1491,(R Z5537 u90 90),Z1491,Z1491⟩,⟨Z2541,(R (R Z6753 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3589,(R Z7620 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),(R Z4933 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),Z5744,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2840 127),Z6980,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5221 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨(R Z3119 u116 116),(R (R Z7215 u18 18) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z377 u40 40),Z4684,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2347,Z6458,Z2347,Z2347⟩,⟨(R Z3316 u126 126),(R Z7495 u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u78 Z708 78),Z4827,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u78 Z1529 78),(R (R Z5576 u90 90) u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2632 113),Z6817,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,Z7663,Z3639,Z3639⟩⟩,⟨⟨Z951,(R (R Z4968 u76 76) u90 90),Z951,Z951⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,⟨(R u104 Z2888 104),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4410 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u22 Z1195 22),(R Z5246 u126 126),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2170,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2170,Z2170⟩,⟨Z3194,(R (R Z7239 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R Z4728 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,Z5486,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6596,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R Z7525 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),Z4876,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1631,(R Z5607 u126 126),Z1631,Z1631⟩,⟨(R u49 Z2719 49),(R (R Z6902 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,Z7740,Z3688,Z3688⟩⟩,⟨⟨Z988,(R Z4996 u76 76),Z988,Z988⟩,⟨(R Z1998 u40 40),(R Z5859 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2961,(R Z7084 u88 88),Z2961,Z2961⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),(R Z5038 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z3018,(R (R (R Z7174 u18 18) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4506,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,Z5292,Z1289,Z1289⟩,⟨(R Z2237 u108 108),(R (R Z6230 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4772,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5518 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),(R Z6717 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,Z7588,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z755 79),Z4901,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1752 100),(R Z5731 u126 126),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6949 u88 88),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z5054 u76 76),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2131,Z6052,Z2131,Z2131⟩,⟨Z3071,(R (R Z7201 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4640,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5309 u126 126),Z1366,Z1366⟩,⟨Z2295,(R Z6366 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3269 63),Z7387,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4809,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1497,(R (R Z5541 u90 90) u126 126),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3595,Z7629,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4952 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6986,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4362,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R Z5228 u90 90),Z1181,Z1181⟩,⟨(R u44 Z2148 44),Z6136,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7219 u18 18) u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u104 Z386 104),Z4696,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z6482 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3324,(R Z7502 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z712 78),Z4836,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5580 u90 90) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6846,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,Z7688,Z3647,Z3647⟩⟩,⟨⟨Z964,(R (R Z4976 u76 76) u90 90),Z964,Z964⟩,⟨(R u38 Z1932 38),Z5843,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2920 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4418 u90 90) u126 126),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1199,Z5254,Z1199,Z1199⟩,⟨Z2181,(R (R Z6184 u18 18) u82 82),Z2181,Z2181⟩,⟨Z3198,(R (R (R Z7245 u18 18) u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4736 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,Z5492,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6616,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7530 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),Z4884,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),Z5647,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2733 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,Z7755,Z3706,Z3706⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5004 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2004 104),Z5863,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2977,(R Z7093 u88 88),Z2977,Z2977⟩,(R Z4048 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4066 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5009 u76 76),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5869,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2986,Z7131,Z2986,Z2986⟩⟩,⟨⟨(R Z188 u76 76),Z4440,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨(R Z2186 u108 108),(R (R Z6198 u18 18) u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3203,(R (R Z7251 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R Z481 u14 14),(R Z4743 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1414,Z5499,Z1414,Z1414⟩,⟨(R Z2478 u40 40),Z6660,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3465,(R Z7544 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),Z4889,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,(R Z7766 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1080 22),(R Z5043 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2107,Z6008,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4532,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1298,(R Z5297 u126 126),Z1298,Z1298⟩,⟨(R u44 Z2245 44),Z6302,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3258 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4779,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R Z5528 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,(R Z7602 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z765 15),(R Z4924 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1787 u36 36),(R Z5737 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4314 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,Z5211,Z1151,Z1151⟩,⟨(R u44 Z2137 44),Z6072,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3086,(R (R (R Z7206 u18 18) u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4660,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5420 u90 90),Z1375,Z1375⟩,⟨Z2327,(R Z6396 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3274 63),Z7423,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4815 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1505 22),(R Z5567 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2575 113),(R Z6804 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3617,(R Z7640 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z917,(R Z4960 u76 76),Z917,Z917⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨Z2872,Z7010,Z2872,Z2872⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4392 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R (R Z5234 u90 90) u126 126),Z1187,Z1187⟩,⟨Z2153,Z6156,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4712,Z406,Z406⟩,⟨Z1398,Z5457,Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z6564,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3351,(R Z7511 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z717 78),Z4852,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5585 u90 90) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6887 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3675,Z7706,Z3675,Z3675⟩⟩,⟨⟨Z970,(R Z4985 u76 76),Z970,Z970⟩,⟨(R u38 Z1943 38),(R Z5851 u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2946 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4080 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1037,(R Z5030 u76 76),Z1037,Z1037⟩,⟨(R u104 Z2065 104),Z5954,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2994,Z7146,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z213 1),Z4458,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z5266,Z1274,Z1274⟩,⟨(R u44 Z2191 44),(R (R Z6210 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3241 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4747 u76 76),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1429,(R Z5505 u126 126),Z1429,Z1429⟩,⟨(R u49 Z2515 49),Z6672,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,(R Z7556 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),(R Z4893 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2767 38),Z6919,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3761,Z7806,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1090 22),(R Z5047 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2113,Z6024,Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z284 78),Z4544,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1307,(R Z5302 u126 126),Z1307,Z1307⟩,⟨(R u44 Z2252 44),Z6326,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3262 127),(R Z7310 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4783 u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1482,(R Z5534 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R Z7609 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4930 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u100 Z1799 100),Z5741,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z6972,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,Z5218,Z1168,Z1168⟩,⟨Z2141,Z6100,Z2141,Z2141⟩,⟨Z3101,(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z365,Z4676,Z365,Z365⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨Z2343,Z6426,Z2343,Z2343⟩,⟨(R u127 Z3298 127),(R Z7490 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4823 u90 90),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1513,(R Z5572 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z6814,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,Z7646,Z3632,Z3632⟩⟩,⟨⟨Z948,(R Z4964 u76 76),Z948,Z948⟩,⟨(R Z1919 u102 102),Z5832,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u40 40),Z7032,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3878⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4404 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1192,Z5243,Z1192,Z1192⟩,⟨Z2167,(R (R Z6170 u18 18) u82 82),Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4720 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨(R u78 Z2387 78),Z6580,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3359,(R Z7520 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z721 78),Z4856,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1628,Z5604,Z1628,Z1628⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,⟨Z3683,(R Z7731 u116 116),Z3683,Z3683⟩⟩,⟨⟨Z979,(R (R Z4990 u76 76) u126 126),Z979,Z979⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5856 u126 126),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2955 113),Z7062,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1069,(R (R Z5035 u76 76) u126 126),Z1069,Z1069⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5970,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z3014 u90 90) u126 126),Z7162,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4492,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),Z5289,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2231,Z2231⟩,⟨(R u127 Z3250 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5510 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6706 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,(R (R Z7564 u88 88) u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z751 79),Z4898,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6946 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3765,Z7842,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4237,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 (R Z1098 u18 18) 22),(R Z5051 u76 76),(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨Z2121,(R (R Z6034 u18 18) u82 82),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4624,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5306 u126 126),Z1341,Z1341⟩,⟨(R u44 Z2261 44),(R Z6356 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3266 63),Z7324,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4802,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1494,(R Z5538 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,Z7622,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),(R Z4934 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5745,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2841 127),Z6982,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),(R Z5222 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨(R Z3120 u108 108),(R (R Z7216 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z378 u40 40),Z4686,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1389,Z5439,Z1389,Z1389⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3317,(R Z7497 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z709 78),Z4831,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5577 u90 90),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,Z7665,Z3641,Z3641⟩⟩,⟨⟨Z952,(R (R Z4972 u76 76) u90 90),Z952,Z952⟩,⟨(R u38 Z1929 38),Z5840,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u104 Z2899 104),(R (R Z7040 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3882⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4412 u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1196 22),Z5247,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2171,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2171,Z2171⟩,⟨Z3195,(R (R Z7240 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R Z4730 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5487 u126 126),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6598,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z7527 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,Z5628,Z1644,Z1644⟩,⟨(R u113 Z2727 113),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,Z7742,Z3697,Z3697⟩⟩,⟨⟨Z989,(R Z4998 u76 76),Z989,Z989⟩,⟨(R Z1999 u40 40),Z5860,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2965,(R Z7085 u88 88),Z2965,Z2965⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R Z5039 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4508,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1291,Z5293,Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R (R Z6232 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4773,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z5519 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6721,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3551,Z7591,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z757 79),(R Z4902 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1753 100),Z5732,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z6950 u88 88),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4242,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5055 u76 76) u126 126),Z1129,Z1129⟩,⟨Z2133,Z6060,Z2133,Z2133⟩,⟨Z3080,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z334 79),Z4644,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1367,Z5310,Z1367,Z1367⟩,⟨Z2300,(R Z6368 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4810,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1499,(R Z5560 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,Z7632,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5749 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),Z6990,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1183 22),(R Z5229 u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2149 44),Z6140,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3124,(R (R Z7221 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u104 Z392 104),Z4700,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1394,Z5450,Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z6490,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3325,(R Z7504 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z713 78),Z4842,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5581 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z6861,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,Z7689,Z3649,Z3649⟩⟩,⟨⟨Z965,(R (R Z4977 u76 76) u90 90),Z965,Z965⟩,⟨(R u38 Z1933 38),Z5847,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2921 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3930⟩⟩,⟨⟨⟨Z179,(R (R Z4420 u90 90) u126 126),Z179,Z179⟩,⟨Z1200,Z5255,Z1200,Z1200⟩,⟨Z2182,(R (R Z6186 u18 18) u82 82),Z2182,Z2182⟩,⟨Z3199,(R (R Z7246 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4737 u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5493 u126 126),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6622,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,(R Z7531 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z734 15),Z4885,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1655,Z5648,Z1655,Z1655⟩,⟨(R u113 Z2738 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3729,Z7757,Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5005 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2006 104),Z5864,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,(R Z7094 u88 88),Z2978,Z2978⟩,(R Z4054 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4068 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1025 22),(R Z5010 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5870 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2989,Z7133,Z2989,Z2989⟩⟩,⟨⟨Z194,Z4444,Z194,Z194⟩,⟨Z1236,Z5263,Z1236,Z1236⟩,⟨Z2187,(R (R Z6200 u18 18) u82 82),Z2187,Z2187⟩,⟨(R u63 Z3233 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4744 u76 76),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1415,Z5501,Z1415,Z1415⟩,⟨(R Z2503 u108 108),(R Z6662 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3467,(R Z7545 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5662 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2753,Z2753⟩,⟨Z3758,Z7768,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4118 u76 76) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1084 22),(R Z5044 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2108,Z6014,Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4536,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1300,Z5299,Z1300,Z1300⟩,⟨(R u44 Z2246 44),Z6312,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3259 127),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4780,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1479,(R Z5529 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6744,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),(R Z4925 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6957 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,Z5214,Z1153,Z1153⟩,⟨(R u44 Z2138 44),Z6078,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3087 44),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4664,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5424 u90 90),Z1376,Z1376⟩,⟨Z2329,(R Z6398 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3295 127),Z7432,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4819 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1507,(R Z5568 u90 90),Z1507,Z1507⟩,⟨(R (R Z2593 u82 82) u116 116),Z6809,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3618,Z7641,Z3618,Z3618⟩⟩,⟨⟨Z922,(R Z4961 u76 76),Z922,Z922⟩,⟨Z1912,Z5826,Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z7012,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3875⟩⟩,⟨⟨⟨Z139,(R Z4396 u90 90),Z139,Z139⟩,⟨Z1188,Z5236,Z1188,Z1188⟩,⟨Z2154,(R Z6158 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R Z7227 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4714,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,Z5459,Z1399,Z1399⟩,⟨Z2375,Z6568,Z2375,Z2375⟩,⟨Z3352,(R Z7512 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z718 78),Z4853,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1606,(R (R Z5586 u90 90) u126 126),Z1606,Z1606⟩,⟨(R Z2671 u36 36),Z6888,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3677,Z7710,Z3677,Z3677⟩⟩,⟨⟨Z975,(R Z4987 u76 76),Z975,Z975⟩,⟨(R u38 Z1944 38),(R Z5852 u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2947 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R Z5032 u76 76),Z1063,Z1063⟩,⟨(R u104 Z2066 104),Z5956,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3005,Z7150,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z221 65),Z4464,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1280,(R Z5267 u126 126),Z1280,Z1280⟩,⟨(R u44 Z2197 44),(R (R Z6212 u18 18) u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3247 63),(R (R Z7257 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4748 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1438,Z5506,Z1438,Z1438⟩,⟨(R u49 Z2521 49),(R Z6690 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3528,(R (R Z7561 u88 88) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5702,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2768 22),(R Z6932 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3762,Z7813,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨(R u22 Z1091 22),(R Z5048 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2115,Z6026,Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4548,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1310 u18 18),Z5303,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2254 44),Z6328,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3263 127),(R Z7318 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4799 u90 90),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1483,(R Z5535 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2539 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3579,Z7611,Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4931 u76 76),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1817,(R Z5742 u126 126),Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z6974,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,Z5219,Z1171,Z1171⟩,⟨Z2142,(R (R Z6102 u18 18) u82 82),Z2142,Z2142⟩,⟨Z3110,(R (R (R Z7213 u18 18) u82 82) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z375 u40 40),Z4678,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1383,(R Z5429 u90 90),Z1383,Z1383⟩,⟨Z2344,(R Z6438 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3299 127),(R Z7491 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4824 u90 90),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u22 Z1515 22),(R Z5573 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2606 49),(R Z6815 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3633,Z7648,Z3633,Z3633⟩⟩,⟨⟨Z949,(R (R Z4965 u76 76) u126 126),Z949,Z949⟩,⟨(R Z1920 u102 102),(R Z5837 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u40 40),Z7036,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3879⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4406 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1193 22),Z5244,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2168,(R (R Z6172 u18 18) u82 82),Z2168,Z2168⟩,⟨(R Z3175 u126 126),(R (R Z7237 u18 18) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4722,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z5463 u126 126),Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u126 126),Z6588,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3392,(R Z7521 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z722 78),Z4857,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1629,Z5605,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6900,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,Z7732,Z3684,Z3684⟩⟩,⟨⟨Z980,(R Z4991 u76 76),Z980,Z980⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z7067,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5036 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2076 104),Z5972,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3016 u90 90) u126 126),Z7172,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4500,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),Z5290,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,(R (R Z6226 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u127 Z3251 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4770 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5515 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),Z6712,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3539,(R (R Z7565 u88 88) u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z752 79),Z4899,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1729 38),Z5728,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6947 u88 88),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3767,Z7851,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4238,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 (R Z1099 u18 18) 22),(R Z5052 u76 76),(R u22 (R Z1099 u18 18) 22),(R u22 (R Z1099 u18 18) 22)⟩,⟨Z2122,(R (R Z6036 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z5307,Z1362,Z1362⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6359 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z7356,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4805,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R Z5539 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3593,(R Z7627 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z794 79),(R Z4935 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5746 u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2846 127),Z6983,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R Z5224 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7217 u18 18) u82 82),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z379 u40 40),Z4688,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1390,Z5440,Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6470,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3318,(R Z7499 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z710 78),Z4834,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5578 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6840,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7683,Z3642,Z3642⟩⟩,⟨⟨Z960,(R (R Z4973 u76 76) u90 90),Z960,Z960⟩,⟨(R u38 Z1930 38),Z5841,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7041 u18 18) u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3884⟩⟩,⟨⟨⟨Z173,(R Z4414 u90 90),Z173,Z173⟩,⟨(R u22 Z1197 22),Z5251,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2179,(R (R (R Z6180 u18 18) u82 82) u88 88),Z2179,Z2179⟩,⟨Z3196,(R (R Z7242 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R Z4732 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5490,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6606,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R (R Z7528 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,Z5634,Z1645,Z1645⟩,⟨(R u113 Z2731 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3699,Z7744,Z3699,Z3699⟩⟩,⟨⟨Z990,(R Z4999 u76 76),Z990,Z990⟩,⟨(R Z2001 u40 40),(R Z5861 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2971,(R Z7087 u88 88),Z2971,Z2971⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4110 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R Z5040 u76 76),Z1075,Z1075⟩,⟨Z2096,Z5994,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4510 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,Z5294,Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6280,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4776,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,(R (R Z5520 u90 90) u126 126),Z1469,Z1469⟩,⟨(R u113 Z2531 113),Z6723,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,Z7597,Z3553,Z3553⟩⟩,⟨⟨Z758,(R Z4903 u126 126),Z758,Z758⟩,⟨(R Z1763 u102 102),Z5734,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6951 u88 88),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R Z5056 u76 76) u126 126),Z1130,Z1130⟩,⟨Z2134,Z6064,Z2134,Z2134⟩,⟨Z3082,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),(R Z4648 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5311 u126 126),Z1369,Z1369⟩,⟨Z2305,(R Z6378 u88 88),Z2305,Z2305⟩,⟨(R u63 Z3271 63),(R Z7409 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4811,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1500,(R Z5563 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6777,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,Z7633,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1874 38),Z5750,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2852 127),Z6993,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4366 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1184 22),(R Z5231 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2150 44),Z6146,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3127 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4704,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1395,Z5451,Z1395,Z1395⟩,⟨(R u38 Z2359 38),Z6540,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3326,(R Z7508 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z714 78),Z4845,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5582 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2654,Z6879,Z2654,Z2654⟩,⟨Z3651,Z7691,Z3651,Z3651⟩⟩,⟨⟨Z966,(R (R (R Z4978 u76 76) u90 90) u126 126),Z966,Z966⟩,⟨(R u38 Z1934 38),Z5848,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2932 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4422,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1201,Z5256,Z1201,Z1201⟩,⟨(R Z2183 u108 108),(R (R Z6190 u18 18) u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3200,(R (R Z7247 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z455,(R Z4738 u76 76),Z455,Z455⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6624,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7537 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),Z4886,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z5649 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2739 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5006 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2007 104),Z5866,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2981,Z7105,Z2981,Z2981⟩,(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4072 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1031 22),(R (R Z5011 u76 76) u126 126),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5871 u126 126),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2990,Z7135,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z200 1),Z4448,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,Z5264,Z1259,Z1259⟩,⟨(R Z2188 u108 108),(R (R Z6202 u18 18) u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3234 63),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z483,(R Z4745 u76 76),Z483,Z483⟩,⟨Z1425,Z5503,Z1425,Z1425⟩,⟨(R u49 Z2509 49),Z6668,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,(R Z7553 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5689,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R (R Z6915 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3759,Z7774,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u76 76) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1085 22),(R Z5045 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2110,Z6016,Z2110,Z2110⟩,⟨(R u127 Z3049 127),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),Z4538,(R u38 (R u22 Z266 22) 38),(R u38 (R u22 Z266 22) 38)⟩,⟨Z1301,Z5300,Z1301,Z1301⟩,⟨(R u44 Z2248 44),Z6314,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3260 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,Z4781,Z579,Z579⟩,⟨Z1480,(R Z5530 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3574,Z7606,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z767 15),(R Z4926 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),Z5739,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6962,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4318,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1154,Z5215,Z1154,Z1154⟩,⟨(R u44 Z2139 44),Z6080,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3088 44),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z349,Z4668,Z349,Z349⟩,⟨Z1377,(R Z5425 u90 90),Z1377,Z1377⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R u127 Z3296 127),Z7442,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4820 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u22 Z1509 22),(R Z5569 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2594,Z6810,Z2594,Z2594⟩,⟨Z3619,Z7642,Z3619,Z3619⟩⟩,⟨⟨Z940,(R Z4962 u76 76),Z940,Z940⟩,⟨Z1917,Z5830,Z1917,Z1917⟩,⟨Z2881,Z7014,Z2881,Z2881⟩,Z3876⟩⟩,⟨⟨⟨Z141,(R Z4400 u90 90),Z141,Z141⟩,⟨Z1190,Z5240,Z1190,Z1190⟩,⟨Z2155,Z6166,Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u78 Z2378 78),Z6572,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3355,(R Z7518 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z719 78),Z4854,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1617,Z5596,Z1617,Z1617⟩,⟨(R Z2672 u36 36),Z6891,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3680,Z7711,Z3680,Z3680⟩⟩,⟨⟨Z976,(R Z4988 u76 76),Z976,Z976⟩,⟨(R (R u38 Z1945 38) u40 40),Z5853,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2952 113),(R Z7054 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4095 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,(R Z5033 u76 76),Z1064,Z1064⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5962 u18 18) u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z3012 u126 126),Z7159,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),Z5285,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,(R (R Z6220 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u127 Z3248 127),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4749 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5507 u126 126),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7562 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z749 79),Z4896,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5703,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6935,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,⟨Z3763,Z7817,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1092 22),(R Z5049 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2116,Z6028,Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4550 u126 126),Z300,Z300⟩,⟨Z1311,Z5304,Z1311,Z1311⟩,⟨(R u44 Z2255 44),Z6343,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3264,(R Z7319 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u44 Z585 44),Z4800,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1490,(R Z5536 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3586,Z7619,Z3586,Z3586⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4932 u76 76),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5743,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2837 127),Z6978,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4346,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1174,Z5220,Z1174,Z1174⟩,⟨Z2143,(R (R Z6104 u18 18) u82 82),Z2143,Z2143⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7214 u18 18) u82 82) u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z376 u40 40),Z4680,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1387,(R (R Z5430 u90 90) u126 126),Z1387,Z1387⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨(R u127 Z3300 127),(R Z7493 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4825 u90 90) u126 126),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u22 Z1518 22),(R Z5575 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2610 49),Z6816,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,Z7650,Z3637,Z3637⟩⟩,⟨⟨Z950,(R (R Z4966 u76 76) u90 90),Z950,Z950⟩,⟨(R Z1922 u102 102),Z5838,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2885 u40 40),(R (R Z7038 u18 18) u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4408 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1194 22),Z5245,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2169,(R (R Z6174 u18 18) u82 82),Z2169,Z2169⟩,⟨Z3182,(R (R Z7238 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),Z4724,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5484,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6590 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z7523 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u78 Z723 78),(R Z4858 u126 126),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1630,Z5606,Z1630,Z1630⟩,⟨(R u49 Z2707 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,Z7733,Z3686,Z3686⟩⟩,⟨⟨Z987,(R Z4995 u76 76),Z987,Z987⟩,⟨Z1989,Z5858,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z7083 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),(R Z5037 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5976 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7173 u18 18) u82 82),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4502,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5291 u126 126),Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R (R Z6228 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4771,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1445 u76 76),(R Z5517 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2528 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,(R Z7566 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R Z4900 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),Z5730,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6948 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1100 22),(R (R Z5053 u76 76) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2130,(R Z6048 u88 88),Z2130,Z2130⟩,⟨Z3068,(R (R Z7200 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4636,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5308,Z1364,Z1364⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6360 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3268 63),Z7361,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4806,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1496,(R Z5540 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3594,Z7628,Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4936 u76 76) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5747,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),Z6984,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R Z5227 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),Z6132,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7218 u18 18) u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4692 u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨Z2351,Z6478,Z2351,Z2351⟩,⟨Z3320,(R Z7501 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z711 78),Z4835,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5579 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6844,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,Z7687,Z3644,Z3644⟩⟩,⟨⟨Z961,(R (R Z4975 u76 76) u90 90),Z961,Z961⟩,⟨(R u38 Z1931 38),(R Z5842 u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R (R Z7042 u18 18) u82 82),Z2912,Z2912⟩,Z3885⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4416 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u22 Z1198 22),Z5252,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2180,(R (R Z6182 u18 18) u82 82),Z2180,Z2180⟩,⟨Z3197,(R (R Z7244 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R Z4734 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z5491,Z1408,Z1408⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6608,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R Z7529 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),Z4883,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z5643,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2732 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3703,Z7746,Z3703,Z3703⟩⟩,⟨⟨Z1004,(R Z5000 u76 76),Z1004,Z1004⟩,⟨(R Z2002 u40 40),(R Z5862 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2972,(R Z7091 u88 88),Z2972,Z2972⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4112 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1078 22),(R (R Z5041 u76 76) u126 126),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2099,Z6000,Z2099,Z2099⟩,⟨(R u63 Z3031 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨Z1294,Z5295,Z1294,Z1294⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R u127 Z3256 127),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4777,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5521 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6727,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3563,Z7599,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z763 15),(R Z4922 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z5735,Z1765,Z1765⟩,⟨Z2806,(R Z6953 u88 88),Z2806,Z2806⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,(R Z5208 u90 90),Z1135,Z1135⟩,⟨Z2135,Z6066,Z2135,Z2135⟩,⟨(R u44 Z3083 44),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4652,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R Z5312 u126 126),Z1370,Z1370⟩,⟨Z2319,(R Z6380 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3272 63),(R Z7410 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4812 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1502 22),(R Z5564 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2572 113),Z6780,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3615,Z7635,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1875 38),(R Z5751 u126 126),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2855,Z6997,Z2855,Z2855⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4374 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1185 22),(R Z5232 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u44 Z2151 44),Z6148,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4708 u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1396,Z5452,Z1396,Z1396⟩,⟨Z2360,Z6548,Z2360,Z2360⟩,⟨Z3327,(R (R Z7509 u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z715 78),Z4846,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5583 u90 90) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R Z6881 u116 116),Z2665,Z2665⟩,⟨Z3671,Z7695,Z3671,Z3671⟩⟩,⟨⟨Z967,(R Z4980 u76 76),Z967,Z967⟩,⟨(R u38 Z1941 38),(R Z5849 u126 126),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2940 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4424,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1202,(R Z5257 u126 126),Z1202,Z1202⟩,⟨(R Z2184 u108 108),(R (R Z6192 u18 18) u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3201,(R (R Z7248 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z459,(R Z4739 u76 76),Z459,Z459⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,⟨Z3418,(R Z7542 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),Z4887,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z5650,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2743 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,Z7764,Z3735,Z3735⟩⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z5007 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u104 Z2009 104),(R Z5867 u126 126),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2983,Z7116,Z2983,Z2983⟩,(R Z4062 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29663 ok29663)
